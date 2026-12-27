import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s24517 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (node (lf 11745419407) (lf 9150620974244193681436) (lf 11745419407) (lf 11745419407)) (node (lf 16443416773) (lf 13288865862) (lf 16443416773) (lf 16443416773)) (lf 8855513644349823500462)) (node (node (lf 117108525703317) (lf 878307491728326696) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639465) (lf 9150611976940543574062) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 1153051260133146692) (lf 123709890928797) (lf 123709890928797)) (lf 974951)) (node (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 98418103189540) (lf 12819325087) (lf 12819325087)) (lf 130307497681061) (lf 141304359002353)) (node (node (lf 8412526040113556504708) (lf 9371702679952213475356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839325892) (lf 15570419816) (lf 127556839325892) (lf 127556839325892)) (lf 132506789388489) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607917) (lf 8855211866882985787432) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150809) (lf 1062946280089419812) (lf 14430150809) (lf 14430150809)) (lf 132507057856689)) (node (node (lf 14429642899) (lf 963877534184423468) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9150539933640156676168) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938719) (lf 129757942218856) (lf 52232909938719) (lf 52232909938719)) (lf 16712016057)) (node (node (lf 88521357631641) (lf 1035945575126450262) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695649) (lf 135804450734140) (lf 141300197695649) (lf 141300197695649)) (lf 9003074083391570215076) (lf 9482770506747171700928)) (node (node (lf 1384489) (lf 7895990175650529263644) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 90169885884436) (lf 1794243) (lf 1794243)) (lf 16040960235) (lf 3195205))) (node (node (node (lf 368669) (lf 1135014318682636312) (lf 368669) (lf 368669)) (node (lf 33538661720085) (lf 8486511172588747358248) (lf 33538661720085) (lf 33538661720085)) (node (lf 1117015867253227672) (lf 13288996934) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2007251)) (node (node (lf 10404369013426501156891) (lf 1144021519413788718) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 9298276029010826690656) (lf 33539064504349) (lf 33539064504349)) (lf 15101321437) (lf 2072701)) (node (node (lf 2617548835) (lf 1117024662070427760) (lf 2617548835) (lf 2617548835)) (node (lf 11953940561512800755778) (lf 16577822828) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9076843046387410583718) (lf 3326217)) (node (node (lf 1044936280432255140) (lf 9297996768450533867548) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7449731143) (lf 8707854076080038838292) (lf 7449731143) (lf 7449731143)) (lf 110016382146554406048989228) (lf 3490133))) (node (node (node (lf 10403111059) (lf 1135014318951071772) (lf 10403111059) (lf 10403111059)) (node (lf 1515699) (lf 9150422824656682041388) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 15838576700) (lf 14832853147) (lf 14832853147)) (lf 8389566549)) (node (node (lf 51131384569883) (lf 1008913531397734458) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899516968988) (lf 1112519959777230868) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 8634112179769926238370) (lf 2089087)) (node (node (lf 10773348927599370608674) (lf 8412426952121298173980) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118210990497927) (lf 882795696448110628) (lf 118210990497927) (lf 118210990497927)) (lf 62129454227497) (lf 3326235)) (node (node (lf 15906218149) (lf 9371900838335818137628) (lf 15906218149) (lf 15906218149)) (node (lf 51132995510293) (lf 120956614574106) (lf 51132995510293) (lf 51132995510293)) (lf 1957999) (lf 3195245)))) (node (node (node (node (lf 1161964990027153414) (lf 3473785) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 16040452239) (lf 9372026939125384740892) (lf 16040452239) (lf 16040452239)) (node (lf 9003002017000365523092) (lf 15839002732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1974385)) (node (node (lf 117110136348821) (lf 1008913530189774888) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 9298023803242437673012) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 129755660517446) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2023655)) (node (node (lf 88521357582479) (lf 1080973874818842696) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 107764153450564) (lf 17114325151) (lf 17114325151)) (lf 130307766132901) (lf 141304358904001)) (node (node (lf 6912548903) (lf 7084324429206577840156) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 999920073085534300) (lf 745551) (lf 745551)) (lf 136904835670185) (lf 3359035))) (node (node (node (lf 581639) (lf 878287699444989976) (lf 581639) (lf 581639)) (node (lf 1080969475564880044) (lf 8264952085320225423400) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430052505) (lf 107763145932836) (lf 14430052505) (lf 14430052505)) (lf 1085498367919587504)) (node (node (lf 7895918115861830975622) (lf 1135014320024813612) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751533025091634) (lf 8855464086054305038408) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202699579599) (lf 17181802604) (lf 140202699579599) (lf 140202699579599)) (lf 8389615707)) (node (node (lf 123705863954585) (lf 1080987068958376032) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231119008) (lf 1112510067393658948) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 61029808365639) (lf 9482761497348356702400)) (node (node (lf 97318121824421) (lf 9297942725255005323292) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9932603412) (lf 1679437) (lf 1679437)) (lf 16040943843) (lf 3342661))) (node (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568007182266614972436) (lf 9150611973642008690728) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 15839133804) (lf 1794139) (lf 1794139)) (lf 2056419)) (node (node (lf 120409073901723) (lf 954870335466537012) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860061) (lf 9298276031209849946212) (lf 68723570860061) (lf 68723570860061)) (lf 141302345490593) (lf 114852565098911132447113276)) (node (node (lf 1351843) (lf 1144050657881211000) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 2097399) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129454243941) (lf 3260685)) (node (node (lf 102266259734690) (lf 8265042150715703230492) (lf 102266259734690) (lf 102266259734690)) (node (lf 13893165199) (lf 10738679834) (lf 13893165199) (lf 13893165199)) (lf 139104396091621) (lf 3490135))) (node (node (node (lf 29138736029715) (lf 878297595452440606) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023609) (lf 9298113870836938735660) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 108864805060676) (lf 14698569883) (lf 14698569883)) (lf 7852433461)) (node (node (lf 6241624093) (lf 1116999922454822970) (lf 6241624093) (lf 6241624093)) (node (lf 4362592287) (lf 1112510064575086618) (lf 4362592287) (lf 4362592287)) (lf 59930430971973) (lf 141304358985967)) (node (node (lf 125906229436579) (lf 9371657643955939688476) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1441934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642313) (lf 3227941)) (node (node (lf 166030416928806) (lf 8412724189696705167388) (lf 166030416928806) (lf 166030416928806)) (node (lf 12544200348022960848916) (lf 130852219371546) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 69826572574767) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 97318524526761) (lf 7895981169550786134046) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 1044957170078908510) (lf 14967038163) (lf 14967038163)) (lf 202317723697256)) (node (node (lf 7822230218758660702340) (lf 1116999921246863400) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 9298113878533520130106) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 127558113624156) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1693419988264583224)) (node (node (lf 122608365609119) (lf 1008922877850550356) (lf 122608365609119) (lf 122608365609119)) (node (lf 175926223028284) (lf 1441911) (lf 175926223028284) (lf 175926223028284)) (lf 134706081079493) (lf 141304224751809)) (node (node (lf 11342766215) (lf 8412490002516081475612) (lf 11342766215) (lf 11342766215)) (node (lf 12175328519692063703106) (lf 1062977064938602600) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 9150666052579047833768) (lf 3350935))) (node (node (node (lf 13355901063) (lf 878304192119652376) (lf 13355901063) (lf 13355901063)) (node (lf 483379) (lf 8412616109902717845544) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 129753378816036) (lf 16711852233) (lf 16711852233)) (lf 1007733)) (node (node (lf 10805780631) (lf 900827139535339566) (lf 10805780631) (lf 10805780631)) (node (lf 16845889723) (lf 9150666034429723279432) (lf 16845889723) (lf 16845889723)) (node (lf 9371954918371161194654) (lf 1153049062720471132) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114833147)) (node (node (lf 123708011454617) (lf 1080989267981631588) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 1112519963132674118) (lf 581699) (lf 581699)) (lf 131407277777095) (lf 3318163)) (node (node (lf 128104984289445) (lf 7084387479601361141788) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315628109) (lf 8117450179329202356244) (lf 7315628109) (lf 7315628109)) (lf 2056427) (lf 3293511))) (node (node (node (lf 113261375774854) (lf 900827138327379996) (lf 113261375774854) (lf 113261375774854)) (node (lf 1098979476296319140) (lf 9150620980841263448104) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869851) (lf 1071978768916922462) (lf 6241869851) (lf 6241869851)) (lf 1859763)) (node (node (lf 981886983818403986) (lf 1035935128759353396) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738221912093) (lf 1163315) (lf 35738221912093) (lf 35738221912093)) (lf 17248821409) (lf 141304224719085)) (node (node (lf 1351717) (lf 6198817663272125448220) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1112518865902731368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642343) (lf 3195157)) (node (node (lf 128655344124066) (lf 9150485866255372320796) (lf 128655344124066) (lf 128655344124066)) (node (lf 1071978770998018190) (lf 90170288537626) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564823) (lf 8486529189186280128556) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 129755526299716) (lf 68725718605853) (lf 68725718605853)) (lf 16980549861)) (node (node (lf 121506840682645) (lf 954870336271843392) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341883) (lf 1466528) (lf 8523341883) (lf 8523341883)) (lf 64328745918501) (lf 141304358756543)) (node (node (lf 125905424130181) (lf 7379454319987958022172) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 13154500676) (lf 57729259987013) (lf 57729259987013)) (lf 108807751488355205487820872) (lf 3424553)) (node (node (lf 12819243183) (lf 9298167905236374257692) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 11007164452) (lf 14832804051) (lf 14832804051)) (lf 110620845065368920025317422) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 9298167906335885885470) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430036119) (lf 96768029589540) (lf 14430036119) (lf 14430036119)) (lf 141303419363561)) (node (node (lf 10671562903) (lf 878300894926897196) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 9150611983537613340730) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701915) (lf 127558247841886) (lf 69825498701915) (lf 69825498701915)) (lf 16712114409)) (node (node (lf 7010483411371519295630) (lf 1117009268907638868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197744817) (lf 135805659381870) (lf 141300197744817) (lf 141300197744817)) (lf 9003074085041039229124) (lf 141303956250817)) (node (node (lf 11745419399) (lf 9297933718055750565916) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 87970862825492) (lf 1925325) (lf 1925325)) (lf 7315742819) (lf 3473729))) (node (node (node (lf 598041) (lf 1008913529116033048) (lf 598041) (lf 598041)) (node (lf 1466531) (lf 9298059825442386935848) (lf 1466531) (lf 1466531)) (node (lf 16711950489) (lf 1153049058962374692) (lf 16711950489) (lf 16711950489)) (lf 111830139851395718072385586)) (node (node (lf 828750302635278484) (lf 1026927929101942830) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738222026797) (lf 9298167937122211463254) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 1153051262549065832) (lf 1843297) (lf 1843297)) (lf 17114816731)) (node (node (lf 1008911880453079196) (lf 1080990367493259366) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1859779) (lf 16577790056) (lf 1859779) (lf 1859779)) (lf 127008828350631) (lf 3383707)) (node (node (lf 8560118009301034123428) (lf 8412553052910864777244) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 127553281785876) (lf 15906480325) (lf 15906480325)) (lf 68727060930605) (lf 3244363))) (node (node (node (lf 1812111379) (lf 1026927927893983260) (lf 1812111379) (lf 1812111379)) (node (lf 516153) (lf 7084360466799689891884) (lf 516153) (lf 516153)) (node (lf 8255135771) (lf 1044943972181000252) (lf 8255135771) (lf 8255135771)) (lf 8121131109)) (node (node (lf 33537051025429) (lf 1144021519816441908) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810909) (lf 135805524885612) (lf 68723570810909) (lf 68723570810909)) (lf 15772459235) (lf 1153060609606975724)) (node (node (lf 55528894308389) (lf 7379409283991684235292) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 10335928346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500754985) (lf 3195163)) (node (node (lf 7315234853) (lf 8412670146501176623132) (lf 7315234853) (lf 7315234853)) (node (lf 8043744303020015894674) (lf 990876586591354906) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 10182981059645553180693) (lf 878296496611885096) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 2023575) (lf 9150666019036560490540) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1153042464039993412) (lf 68725718556701) (lf 68725718556701)) (lf 16443547829)) (node (node (lf 120957017759892) (lf 1035935129564659776) (lf 120957017759892) (lf 120957017759892)) (node (lf 12953575599) (lf 135804585508958) (lf 12953575599) (lf 12953575599)) (lf 130307766132963) (lf 9445881521099733975230)) (node (node (lf 6641602578041397330052) (lf 8486258964412544385052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 1071964472984059972) (lf 13490512069) (lf 13490512069)) (lf 128108608659625) (lf 3408175)) (node (node (lf 131403519221927) (lf 9150611967044938924060) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510330785941) (lf 127554087092284) (lf 121510330785941) (lf 121510330785941)) (lf 131407411994799) (lf 3473779))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 9298194926834138529820) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 14765260892) (lf 14295802005) (lf 14295802005)) (lf 9372026984762365821102)) (node (node (lf 99516071190661) (lf 900827139132686376) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 9150666020136072118318) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218701) (lf 120959567364166) (lf 139103322218701) (lf 139103322218701)) (lf 974935)) (node (node (lf 88521357615247) (lf 1008916280780783688) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 98417297031204) (lf 17114325179) (lf 17114325179)) (lf 125909316706469) (lf 141304359002337)) (node (node (lf 8412526040113757855876) (lf 6420241642551826022428) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 630851) (lf 15838855276) (lf 630851) (lf 630851)) (lf 136904835899593) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607913) (lf 9150359772062875484200) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255881) (lf 1071953479344177188) (lf 15101255881) (lf 15101255881)) (lf 141303419347121)) (node (node (lf 10671546503) (lf 1026927928967725100) (lf 10671546503) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 9150593976835685220424) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364451359) (lf 130857453863016) (lf 69825364451359) (lf 69825364451359)) (lf 9445854497302812360888)) (node (node (lf 106113677910173) (lf 1117010368419266646) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197630113) (lf 135805256138812) (lf 141300197630113) (lf 141300197630113)) (lf 9003074085041038983332) (lf 9482770506747171569856)) (node (node (lf 7046766631) (lf 8264925057125391384604) (lf 7046766631) (lf 7046766631)) (node (lf 1925315) (lf 11812372500) (lf 1925315) (lf 1925315)) (lf 15906726115) (lf 3227973))) (node (node (node (lf 630813) (lf 1144021517937393688) (lf 630813) (lf 630813)) (node (lf 64325524299813) (lf 9298167911833444024360) (lf 64325524299813) (lf 64325524299813)) (node (lf 1117010369560772760) (lf 14765391964) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2007219)) (node (node (lf 10404369013426366930962) (lf 878304193998700596) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 8855473108646722584676) (lf 68723570860085) (lf 68723570860085)) (lf 123710025212065) (lf 68726792364093)) (node (node (lf 6644080675) (lf 1135039060579942512) (lf 6644080675) (lf 6644080675)) (node (lf 11953940565911115702338) (lf 15973376110) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9076870068535266164902) (lf 3178765)) (node (node (lf 12550791341) (lf 9371783744745506291740) (lf 12550791341) (lf 12550791341)) (node (lf 7449862223) (lf 1153042460818767892) (lf 7449862223) (lf 7449862223)) (lf 110016824881924623630434348) (lf 3359063))) (node (node (node (lf 14161240211) (lf 1144021518205829148) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 9297996777246626889772) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 15972810812) (lf 14967070931) (lf 14967070931)) (lf 8389566517)) (node (node (lf 4093878293) (lf 1026927929907249210) (lf 4093878293) (lf 4093878293)) (node (lf 1564735) (lf 135800021286938) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 14093884496544902529086)) (node (node (lf 10773348927599370633253) (lf 8855148809891132719132) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 127007083520135) (lf 11007016996) (lf 127007083520135) (lf 127007083520135)) (lf 66527500738633) (lf 3457315)) (node (node (lf 130304007577765) (lf 8265105201110486532124) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327672045589) (lf 122056126218266) (lf 64327672045589) (lf 64327672045589)) (lf 62129856929895) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 9298275991627431346204) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 15973220462) (lf 1761367) (lf 1761367)) (lf 62129856946281)) (node (node (lf 6641530511650192507012) (lf 1026927928699289640) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 8412616116499787612212) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 130855172161606) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2023639)) (node (node (lf 122606352326807) (lf 1117002671837872200) (lf 122606352326807) (lf 122606352326807)) (node (lf 1581121) (lf 135802840809540) (lf 1581121) (lf 1581121)) (lf 134705812644037) (lf 141304358772929)) (node (node (lf 6912598055) (lf 7379472334386467536924) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 1062970467868835932) (lf 876623) (lf 876623)) (lf 9150666052579048063176) (lf 3391803))) (node (node (node (lf 10134610055) (lf 878296495538143256) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564880040) (lf 8412553059507934543912) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711868569) (lf 108862657576996) (lf 16711868569) (lf 16711868569)) (lf 1153054011731837104)) (node (node (lf 1253401) (lf 1144021519279570988) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9150611991234194735176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699579551) (lf 17181818990) (lf 140202699579551) (lf 140202699579551)) (lf 8389615675)) (node (node (lf 123708011454623) (lf 1117015865977405536) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231053472) (lf 1112519962998456388) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 61029808136231) (lf 3162371)) (node (node (lf 128104447402149) (lf 9371729701549977747484) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241755205) (lf 990873288056471572) (lf 6241755205) (lf 6241755205)) (lf 16846282987) (lf 3162439))) (node (node (node (lf 113811198697607) (lf 878300893853155356) (lf 113811198697607) (lf 113811198697607)) (node (lf 101716973625493) (lf 9298185926231953539112) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376104027) (lf 15973351534) (lf 6376104027) (lf 6376104027)) (lf 2056403)) (node (node (lf 837756402579759250) (lf 963877534721294388) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977645) (lf 9372063007504822370404) (lf 35738221977645) (lf 35738221977645)) (lf 17248821469) (lf 141304224768237)) (node (node (lf 15235063971) (lf 1144052856904466556) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 1112516666074136668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500755045) (lf 3293453)) (node (node (lf 128654538801314) (lf 8412616103305648078876) (lf 128654538801314) (lf 128654538801314)) (node (lf 16040845519) (lf 990879889287249946) (lf 16040845519) (lf 16040845519)) (lf 139104396091565) (lf 3277149))) (node (node (node (lf 29139004497941) (lf 878300893987373086) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 120959433146436) (lf 16846119067) (lf 16846119067)) (lf 16980582645)) (node (node (lf 88521223397525) (lf 1135014320964337722) (lf 88521223397525) (lf 88521223397525)) (node (lf 8523358271) (lf 16577200188) (lf 8523358271) (lf 8523358271)) (lf 59930430971941) (lf 141304358985951)) (node (node (lf 99517413531813) (lf 6346436651858344083484) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 120958091378780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642281) (lf 3309861)) (node (node (lf 1360147564766552102) (lf 8486511165991677591580) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12544308438262509879316) (lf 17181130778) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 61030076833839) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 8264916051025648255006) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 140752387833950) (lf 14430134471) (lf 14430134471)) (lf 132507192107241)) (node (node (lf 7822230220957683957892) (lf 1135014319756378152) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 9298167921729048674362) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 129757136912476) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 13872496543863466164280)) (node (node (lf 87421577519247) (lf 1026937276360065108) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926223028280) (lf 2023600) (lf 175926223028280) (lf 175926223028280)) (lf 134706081079461) (lf 141304224686305)) (node (node (lf 15503532199) (lf 8486276978811053899804) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 693635710502256660) (lf 1695949) (lf 1695949)) (lf 9150666052578913616040) (lf 3375425))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 13356032135) (lf 13356032135)) (node (lf 417827) (lf 8486403086197690269736) (lf 417827) (lf 417827)) (node (lf 14295834777) (lf 130852890460196) (lf 14295834777) (lf 14295834777)) (lf 958563)) (node (node (lf 101715631349909) (lf 954870335063883822) (lf 101715631349909) (lf 101715631349909)) (node (lf 16845856923) (lf 8855464092651374805076) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 1153051261743759452) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980599019)) (node (node (lf 864779649745649816) (lf 1117018065000661092) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1614019) (lf 14765416540) (lf 1614019) (lf 1614019)) (lf 131407277777063) (lf 3326211)) (node (node (lf 128105521160357) (lf 7379535384781250838556) (lf 128105521160357) (lf 128105521160357)) (node (lf 761933) (lf 8560172037099036901396) (lf 761933) (lf 761933)) (lf 1941613) (lf 3342663))) (node (node (node (lf 113261375897743) (lf 954870333855924252) (lf 113261375897743) (lf 113261375897743)) (node (lf 1098979476296319124) (lf 9298194933431208296488) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8255168603) (lf 13153894460) (lf 8255168603) (lf 8255168603)) (lf 9224480056518695862450)) (node (node (lf 981886983952621714) (lf 1080971125033140276) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311917) (lf 1466510) (lf 68723839311917) (lf 68723839311917)) (lf 1153045214564941984) (lf 141304224719069)) (node (node (lf 55528088969251) (lf 6346391615862070296604) (lf 55528088969251) (lf 55528088969251)) (node (lf 1630279) (lf 87970863497236) (lf 1630279) (lf 1630279)) (lf 62129454243913) (lf 3227925)) (node (node (lf 1417261) (lf 9298059818845317169180) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 11812421658) (lf 5839167571) (lf 5839167571)) (lf 130307497500845) (lf 3514795))) (node (node (node (lf 10182836931263069331474) (lf 1035935127282958366) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 2023615) (lf 9150611975841031946284) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 130855037943876) (lf 68725987057749) (lf 68725987057749)) (lf 16980549845)) (node (node (lf 87971467575444) (lf 963877535526600768) (lf 87971467575444) (lf 87971467575444)) (node (lf 8523341871) (lf 1310839) (lf 8523341871) (lf 8523341871)) (lf 59930162274341) (lf 140204578824415)) (node (node (lf 99517413499013) (lf 7822176177757792567324) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528773) (lf 990899679691243588) (lf 4899528773) (lf 4899528773)) (lf 108807456308923179341512744) (lf 3457321)) (node (node (lf 11879702671) (lf 9371954881531346681884) (lf 11879702671) (lf 11879702671)) (node (lf 14295916741) (lf 1441952) (lf 14295916741) (lf 14295916741)) (lf 110621361574202983892762670) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 132504104607919) (lf 8855464062964560855070) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 882802294994272292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 132507192074417)) (node (node (lf 10268893319) (lf 878307491996762156) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9298194943326812946490) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 129757271130206) (lf 69825498701911) (lf 69825498701911)) (lf 17249018089)) (node (node (lf 8191210140627843104918) (lf 1135023667417153620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744801) (lf 135802839924796) (lf 141300197744801) (lf 141300197744801)) (lf 9003074085041039229092) (lf 141303956119745)) (node (node (lf 15503581351) (lf 9371720694350722990108) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 10738630676) (lf 1695939) (lf 1695939)) (lf 8255283307) (lf 3522881))) (node (node (node (lf 598057) (lf 1035935126880305176) (lf 598057) (lf 598057)) (node (lf 1466515) (lf 8412670153098246389800) (lf 1466515) (lf 1466515)) (node (lf 16711753881) (lf 1441852) (lf 16711753881) (lf 16711753881)) (lf 2023669)) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 8855464093750886432854) (lf 35738222026781) (lf 35738222026781)) (lf 193520556818524) (lf 17114816699)) (node (node (lf 1008911880453079192) (lf 1117019164512288870) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1613893) (lf 15838576691) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3178761)) (node (node (lf 1044931881915957412) (lf 8486340029205837201436) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15906611405) (lf 129752305074196) (lf 15906611405) (lf 15906611405)) (lf 68726792429613) (lf 3293515))) (node (node (node (lf 10134659219) (lf 1035935127148740636) (lf 10134659219) (lf 10134659219)) (node (lf 516119) (lf 8486313016404165951532) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 14764703804) (lf 14967087323) (lf 14967087323)) (lf 8121131093)) (node (node (lf 51129237069845) (lf 878307492936286266) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 135800424661012) (lf 68723570745373) (lf 68723570745373)) (lf 15369789603) (lf 1153060609606910172)) (node (node (lf 55528894341157) (lf 7822131141761518780444) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1310862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731273269289) (lf 3244315)) (node (node (lf 7315365933) (lf 8855392004271011168284) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 1062934181703024666) (lf 1744981) (lf 1744981)) (lf 9298240007368015970476) (lf 3424615))) (node (node (node (lf 99516071190675) (lf 878297596123529256) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361316282518) (lf 9298276000423524368428) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105180088500219139439820828) (lf 1153043563551637572) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16443416757)) (node (node (lf 1302559) (lf 1080971125838446656) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 135805256597608) (lf 12953575583) (lf 12953575583)) (lf 128108474425541) (lf 9445881518900173848766)) (node (node (lf 8412526040113757855906) (lf 8855193845887406506012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 13288718406) (lf 128106595147973) (lf 128106595147973)) (lf 132506789404841) (lf 3440943)) (node (node (lf 105015240155279) (lf 9298185919634883772444) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832804037) (lf 129753110380604) (lf 14832804037) (lf 14832804037)) (lf 140203773452463) (lf 3506547))))) (node (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 12819226767) (lf 9150666010240467468316) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206597) (lf 14899478622) (lf 134705007206597) (lf 134705007206597)) (lf 9372026984762097385646)) (node (node (lf 117110136316053) (lf 954870334661230632) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 7084387492795500675124) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 122059079008326) (lf 139103322218653) (lf 139103322218653)) (lf 2040055)) (node (node (lf 105014166282395) (lf 1026930679290298440) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 12013830180) (lf 12819226783) (lf 12819226783)) (lf 134706081112293) (lf 141304359002305)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 745549) (lf 15973073006) (lf 745549) (lf 745549)) (lf 136904835899561) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544936) (lf 9297933724652820332584) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101255833) (lf 882795691481989156) (lf 15101255833) (lf 15101255833)) (lf 141303419314353)) (node (node (lf 14429708439) (lf 1080971124496269356) (lf 14429708439) (lf 14429708439)) (node (lf 1531963) (lf 9298167929425630068808) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 17181769832) (lf 69825364418591) (lf 69825364418591)) (lf 2056315)) (node (node (lf 123705863954589) (lf 1026943873429831776) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 135805658841148) (lf 869299194036617376) (lf 869299194036617376)) (lf 1892455) (lf 9482770506746634698944)) (node (node (lf 7046766629) (lf 8412499009715336232988) (lf 7046766629) (lf 7046766629)) (node (lf 1925339) (lf 990888684977618964) (lf 1925339) (lf 1925339)) (lf 16846266603) (lf 3260741))) (node (node (node (lf 630829) (lf 878294296783290396) (lf 630829) (lf 630829)) (node (lf 93091568025198314593337380) (lf 8486529186987256873000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1117015867253129368) (lf 14899609694) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2056439)) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064438813) (lf 9150621013826612281444) (lf 33539064438813) (lf 33539064438813)) (lf 17248821471) (lf 14020088513050675347516)) (node (node (lf 10699552943005363372067) (lf 1144046259834699888) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 112713432342661) (lf 16577839214) (lf 112713432342661) (lf 112713432342661)) (lf 9076870067985174806694) (lf 3195149)) (node (node (lf 12550774947) (lf 7822320292945868685340) (lf 12550774947) (lf 12550774947)) (node (lf 14966972615) (lf 1153043560330412052) (lf 14966972615) (lf 14966972615)) (lf 110016824868412175078228012) (lf 3408215))) (node (node (node (lf 7748434236364146507923) (lf 878294296917508126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515687) (lf 9298023798844391161900) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 2097212) (lf 16846151899) (lf 16846151899)) (lf 7852564565)) (node (node (lf 6241361941) (lf 1035935129162006586) (lf 6241361941) (lf 6241361941)) (node (lf 4362592315) (lf 12013748250) (lf 4362592315) (lf 4362592315)) (lf 59930162520101) (lf 14093884496544902398014)) (node (node (lf 99517145063587) (lf 9150296715071022415900) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093634) (lf 1044925283033743396) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 66527500738601) (lf 3178789)) (node (node (lf 129754184655012) (lf 9150548916650155622428) (lf 129754184655012) (lf 129754184655012)) (node (lf 64327135043605) (lf 127553684439066) (lf 64327135043605) (lf 64327135043605)) (lf 69826572574823) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 131404458745999) (lf 9372062967922403770396) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232641470535) (lf 2097312) (lf 52232641470535) (lf 52232641470535)) (lf 1657386792662171752)) (node (node (lf 7822122132367603810436) (lf 1035935127954047016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639529) (lf 9298023806540972556346) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 17181491270) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2039929)) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047702584) (lf 1441843) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 134705812644005) (lf 141304224751857)) (node (node (lf 11342766243) (lf 7822194192156302082076) (lf 11342766243) (lf 11342766243)) (node (lf 876611) (lf 140752253468764) (lf 876611) (lf 876611)) (lf 9150666052579048063144) (lf 3522875))) (node (node (node (lf 11208351879) (lf 878297595049787416) (lf 11208351879) (lf 11208351879)) (node (lf 1080969475564863656) (lf 9297996775047603634216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101239497) (lf 122056797306916) (lf 15101239497) (lf 15101239497)) (lf 1153054011731804336)) (node (node (lf 3825410069) (lf 878300895061114926) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909018) (lf 8855473093253559795784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9371954918371161194702) (lf 1153043565162250332) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8523833435)) (node (node (lf 106113677893785) (lf 1144037463741677664) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027619828400288) (lf 13289021510) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 108203214782563847118798886) (lf 3195139)) (node (node (lf 128104984289447) (lf 6862999529118679597084) (lf 128104984289447) (lf 128104984289447)) (node (lf 7315497029) (lf 1062930883168141332) (lf 7315497029) (lf 7315497029)) (lf 1958123) (lf 3211591))) (node (node (node (lf 95668115988614) (lf 878304192388087836) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702322458773) (lf 9371972902526925963304) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241869907) (lf 2097328) (lf 6241869907) (lf 6241869907)) (lf 2056371)) (node (node (lf 981871590655615122) (lf 1008913530995081268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738221977629) (lf 9150666050922397696102) (lf 35738221977629) (lf 35738221977629)) (lf 15101304993) (lf 141304224768221)) (node (node (lf 1368227) (lf 9297933715856727310360) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1112519964609069148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731273498697) (lf 3326221)) (node (node (lf 128655344124076) (lf 8486403079600620503068) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972559) (lf 1044923084815794202) (lf 14966972559) (lf 14966972559)) (lf 132507057627309) (lf 3318163))) (node (node (node (lf 46731190542357) (lf 878307491057238046) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466535) (lf 9371909854331165917228) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 122058944790596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712114405)) (node (node (lf 121506840682651) (lf 1144021520219095098) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341807) (lf 135802840678468) (lf 4228341807) (lf 4228341807)) (lf 57731139018789) (lf 141304358887647)) (node (node (lf 125905692598437) (lf 6420223628153316507676) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 1163324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129453998121) (lf 3326245)) (node (node (lf 1360147564766552102) (lf 8855446047466539712540) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 12544308434414017740820) (lf 8191345245313766752282) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 69826438291503) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 132503030849709) (lf 9371720695450234617886) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038151) (lf 140753058922600) (lf 14967038151) (lf 14967038151)) (lf 141303419363565)) (node (node (lf 7822230220957885309060) (lf 1144021519011135528) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622745) (lf 8486529196882861523002) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 130856648556636) (lf 1826911) (lf 1826911)) (lf 1693419988264484920)) (node (node (lf 105014032031887) (lf 1035944475614822484) (lf 105014032031887) (lf 105014032031887)) (node (lf 175926223011896) (lf 127555362750568) (lf 175926223011896) (lf 175926223011896)) (lf 130307497435301) (lf 141304224686273)) (node (node (lf 11745419427) (lf 8855211860285916020764) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 84672327663636) (lf 1679555) (lf 1679555)) (lf 1925227) (lf 3408193))) (node (node (node (lf 891803995751956615) (lf 900827138058944536) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1482931) (lf 8855337967672552390696) (lf 1482931) (lf 1482931)) (node (lf 16711852185) (lf 17181212708) (lf 16711852185) (lf 16711852185)) (lf 958547)) (node (node (lf 10805780629) (lf 963877534318641198) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 9298185950421209350228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 1153049062854688862) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980599003)) (node (node (lf 1008894837821505688) (lf 1135032463510175844) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1630403) (lf 14899634270) (lf 1630403) (lf 1630403)) (lf 128108608413863) (lf 3350935)) (node (node (lf 128105521225897) (lf 7822257242551085383708) (lf 128105521225897) (lf 128105521225897)) (node (lf 893005) (lf 108861583835156) (lf 893005) (lf 893005)) (lf 68727060930661) (lf 3162443))) (node (node (node (lf 927837191354310790) (lf 963877533110681628) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002839869819446395028) (lf 9150666016837537234984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087579) (lf 990899676335603772) (lf 6376087579) (lf 6376087579)) (lf 2007157)) (node (node (lf 1286173) (lf 1116999922052169780) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 1163383) (lf 33538661785629) (lf 33538661785629)) (lf 6913040483) (lf 141304224653533)) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687899719) (lf 9933275156) (lf 56630687899719) (lf 56630687899719)) (lf 62129454243881) (lf 3277077)) (node (node (lf 4094009381) (lf 9371846795140289593372) (lf 4094009381) (lf 4094009381)) (node (lf 6107619411) (lf 990888685380272154) (lf 6107619411) (lf 6107619411)) (lf 9298240007368016167116) (lf 3391845))) (node (node (node (lf 10182981046451145187346) (lf 1116999920575774750) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1368215) (lf 8855473077860397006892) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 17181474884) (lf 53332555767837) (lf 53332555767837)) (lf 16980549813)) (node (node (lf 120957017759898) (lf 1008913531800387648) (lf 120957017759898) (lf 120957017759898)) (node (lf 8523341855) (lf 2023584) (lf 8523341855) (lf 8523341855)) (lf 107598678076773038304280612) (lf 140203773386943)) (node (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1044942875219787844) (lf 7047028807) (lf 7047028807)) (lf 132506789404901) (lf 3522857)) (node (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 14295916693) (lf 1310780) (lf 14295916693) (lf 14295916693)) (lf 132507192058031) (lf 3359091)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 106114751766697) (lf 8412490009113151242280) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 11812503588) (lf 15101255893) (lf 15101255893)) (lf 141303419363505)) (node (node (lf 14429659287) (lf 900827139401121836) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 130856782774366) (lf 53332690001951) (lf 53332690001951)) (lf 141303956185273)) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288670369) (lf 1466428) (lf 106115288670369) (lf 106115288670369)) (lf 8707908163813707907236) (lf 141303419248833)) (node (node (lf 15503515783) (lf 6862972507520915324956) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 990879888884596756) (lf 1794255) (lf 1794255)) (lf 7449960547) (lf 3547567))) (node (node (node (lf 4899282969) (lf 1080971123154092056) (lf 4899282969) (lf 4899282969)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 129754184122428) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2056437)) (node (node (lf 32437673631771) (lf 1116999921649516590) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311931) (lf 8855464099248444571744) (lf 68723839311931) (lf 68723839311931)) (lf 23623114846) (lf 16846119099)) (node (node (lf 1008911880453062808) (lf 1135033563021803622) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55531042054213) (lf 15839158380) (lf 55531042054213) (lf 55531042054213)) (lf 9076870068535266394310) (lf 3211529)) (node (node (lf 1044936279962468516) (lf 8855274910680699322396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 130851816718356) (lf 1695823) (lf 1695823)) (lf 110016824881924623630630988) (lf 3342667))) (node (node (node (lf 10403094675) (lf 1080971123422527516) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 9297969755648862617644) (lf 319511) (lf 319511)) (node (lf 14832853203) (lf 14898937916) (lf 14832853203) (lf 14832853203)) (lf 8121131061)) (node (node (lf 4093878299) (lf 900827140340645946) (lf 4093878299) (lf 4093878299)) (node (lf 95509714830349899919622172) (lf 12013699092) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15772475619) (lf 1139548161054703836)) (node (node (lf 10773132750418941878306) (lf 7895918118056491204636) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 113812943986823) (lf 120957017636956) (lf 113812943986823) (lf 113812943986823)) (lf 66528037642341) (lf 3277083)) (node (node (lf 11879686309) (lf 9150539909450900865052) (lf 11879686309) (lf 11879686309)) (node (lf 51132995624981) (lf 107762474844186) (lf 51132995624981) (lf 51132995624981)) (lf 9298226494919463764140) (lf 3309929))) (node (node (node (lf 117108525670547) (lf 878300894658461736) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 8412616113201252728878) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726917660) (lf 8781695121958818873412) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 991351)) (node (node (lf 52228882915351) (lf 1116999922857476160) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 135805525033068) (lf 17114341567) (lf 17114341567)) (lf 128108474425509) (lf 9408965512754617893054)) (node (node (lf 8412490009117514285188) (lf 9150341751067296202780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 14765113436) (lf 15638012103) (lf 15638012103)) (lf 128108608430249) (lf 3457327)) (node (node (lf 131404458762415) (lf 9371972895929856196636) (lf 131404458762415) (lf 131404458762415)) (node (lf 16443482325) (lf 13154648132) (lf 16443482325) (lf 16443482325)) (lf 9372026984762366017742) (lf 3539315))))) (node (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 9298239962830412316700) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 15570567272) (lf 121510330671253) (lf 121510330671253)) (lf 9372022478413690945710)) (node (node (lf 117108525670533) (lf 963877533915988008) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543145) (lf 9297996781644673400884) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 127556637229126) (lf 139103053717661) (lf 139103053717661)) (lf 2089207)) (node (node (lf 122606352326811) (lf 1035937878545055816) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325167) (lf 16577232932) (lf 17114325167) (lf 17114325167)) (lf 130307766132933) (lf 141304358969537)) (node (node (lf 3154452519) (lf 6862963500321660567580) (lf 3154452519) (lf 3154452519)) (node (lf 876621) (lf 2097294) (lf 876621) (lf 876621)) (lf 128108474212521) (lf 3424567))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328744) (lf 8412499016312405999656) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711868617) (lf 11006345252) (lf 16711868617) (lf 16711868617)) (lf 1153054011731837160)) (node (node (lf 14429642887) (lf 1116999921515298860) (lf 14429642887) (lf 14429642887)) (node (lf 34638710399003) (lf 8486529204579442917448) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612375) (lf 130857722298476) (lf 140202699612375) (lf 140202699612375)) (lf 8523849851)) (node (node (lf 106113677910169) (lf 1035951072684589152) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119024) (lf 13154803780) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 61029942616135) (lf 9482770504547611443392)) (node (node (lf 10920940896786378440740) (lf 9150368772665060474908) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053962173398220994) (lf 882786895388966932) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1941739) (lf 3293509))) (node (node (node (lf 147339658756124) (lf 878296495806578716) (lf 147339658756124) (lf 147339658756124)) (node (lf 93091568025198314593337364) (lf 8855464068462118993960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867118911640) (lf 15570698344) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2023603)) (node (node (lf 102815008776339) (lf 900827139937992756) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860077) (lf 9150666049822886068324) (lf 68723570860077) (lf 68723570860077)) (lf 15101321377) (lf 14020088513050675216444)) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 2097331) (lf 125908377182341) (lf 125908377182341)) (lf 1908841) (lf 3244301)) (node (node (lf 12550791331) (lf 7896107269240841109532) (lf 12550791331) (lf 12550791331)) (node (lf 16040714439) (lf 87971265478682) (lf 16040714439) (lf 16040714439)) (lf 110016824881924623227781164) (lf 3424599))) (node (node (node (lf 1220629) (lf 878296495940796446) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 8412616112101741101100) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1062970465587003452) (lf 14967070875) (lf 14967070875)) (lf 7852564533)) (node (node (lf 51131384569877) (lf 1080971125435793466) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 16577151002) (lf 4362592303) (lf 4362592303)) (lf 55531981545509) (lf 14093884494345342271550)) (node (node (lf 99517413499043) (lf 9297870667660967264284) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 1062939681543258148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 57731139051561) (lf 3195173)) (node (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 129752707727386) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 62129856897071) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248672278) (lf 1044956070567280732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 202317723713640)) (node (node (lf 7822230220957885309074) (lf 1080971124227833896) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639513) (lf 8265096210403906191418) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 122060555403356) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1693419988264583272)) (node (node (lf 122606352326799) (lf 1144024269602144328) (lf 122606352326799) (lf 122606352326799)) (node (lf 1441187619047702584) (lf 1466544) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 128108474179749) (lf 141304224751841)) (node (node (lf 11745435815) (lf 8264916049926136627228) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1044957168870948958) (lf 876635) (lf 876635)) (lf 8855486620552901755048) (lf 3309885))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 13355835527) (lf 13355835527)) (node (lf 434227) (lf 8265042157312772997160) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 127554355527716) (lf 15101239449) (lf 15101239449)) (lf 1153054011597586608)) (node (node (lf 88520954929301) (lf 878307492130979886) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325083) (lf 9150620998433449492552) (lf 12819325083) (lf 12819325083)) (node (lf 8265145767599913156766) (lf 8707908158857985982556) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8523833403)) (node (node (lf 123708011454621) (lf 1035953271707844708) (lf 123708011454621) (lf 123708011454621)) (node (lf 565315) (lf 16577511494) (lf 565315) (lf 565315)) (lf 128108608643271) (lf 3227907)) (node (node (lf 101716705222821) (lf 7084360458003596869660) (lf 101716705222821) (lf 101716705222821)) (node (lf 630853) (lf 107762072190996) (lf 630853) (lf 630853)) (lf 1925347) (lf 3227975))) (node (node (node (lf 113260302033030) (lf 878307490923020316) (lf 113260302033030) (lf 113260302033030)) (node (lf 828761849185206420) (lf 8855473075661373751336) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8255152219) (lf 1062970470150537308) (lf 8255152219) (lf 8255152219)) (lf 1859795)) (node (node (lf 981886983952629915) (lf 1026927929504596020) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723839311925) (lf 16577052732) (lf 68723839311925) (lf 68723839311925)) (lf 141302345474209) (lf 139105067180253)) (node (node (lf 1859747) (lf 8412616101106624823320) (lf 1859747) (lf 1859747)) (node (lf 8412670170696942895236) (lf 1112516666208354398) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273498665) (lf 3178773)) (node (node (lf 128655344107682) (lf 8855337961075482624028) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714383) (lf 1062937483325308954) (lf 16040714383) (lf 16040714383)) (lf 139104127590605) (lf 3375457))) (node (node (node (lf 46732801155093) (lf 954870333990141982) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564839) (lf 9371954890327439704108) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 127556503011396) (lf 1810525) (lf 1810525)) (lf 16712114357)) (node (node (lf 121506572230805) (lf 900827140743299136) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 1310771) (lf 4228341791) (lf 4228341791)) (lf 64328745918533) (lf 141304358887615)) (node (node (lf 125906229469349) (lf 6862945485923151052828) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 120955809267772) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3408169)) (node (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509764628) (lf 8707854079378573721626) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 110621361578709332567834702) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 9298113863140357341214) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038103) (lf 140753461575790) (lf 14967038103) (lf 14967038103)) (lf 132507192107185)) (node (node (lf 5838725143) (lf 810742495423397932) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 8855464078357723643962) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 17181671516) (lf 53332690034775) (lf 53332690034775)) (lf 17249018101)) (node (node (lf 122606218076303) (lf 1080980471888609364) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691323553) (lf 129754386006124) (lf 106115691323553) (lf 106115691323553)) (lf 134705543946405) (lf 141304224555201)) (node (node (lf 15503515811) (lf 9150359765465805717532) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 8117261028144852451348) (lf 1794253) (lf 1794253)) (lf 7449976939) (lf 3440961))) (node (node (node (lf 335897) (lf 954870333587488792) (lf 335897) (lf 335897)) (node (lf 1532083) (lf 9150485872852442087464) (lf 1532083) (lf 1532083)) (node (lf 15101141145) (lf 8781695104366632828964) (lf 15101141145) (lf 15101141145)) (lf 811091)) (node (node (lf 12416458905) (lf 1008913530592428078) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026805) (lf 9298276022413756923988) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 1153051261877977182) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980598971)) (node (node (lf 8265006124671624773784) (lf 1144039662764933220) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 15570722920) (lf 1728707) (lf 1728707)) (lf 131407143526599) (lf 3547567)) (node (node (lf 828759099802173604) (lf 8264979100320919928860) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832738501) (lf 120956211920916) (lf 14832738501) (lf 14832738501)) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 6862999537914772619308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107586587) (lf 13288128572) (lf 6107586587) (lf 6107586587)) (lf 8389599349)) (node (node (lf 1946378261) (lf 1135014320561684532) (lf 1946378261) (lf 1946378261)) (node (lf 68723570810925) (lf 2023566) (lf 68723570810925) (lf 68723570810925)) (lf 15504023779) (lf 139104664527069)) (node (node (lf 55528357437477) (lf 6862900449926877265948) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 990873291412176916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755017) (lf 3162395)) (node (node (lf 59927477723173) (lf 8265096193911231774748) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 10335256602) (lf 14430134419) (lf 14430134419)) (lf 9298240007368016167084) (lf 3457381))) (node (node (node (lf 10182981059645553156114) (lf 1144021518340046878) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 2023591) (lf 9150620983040286703660) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 8560280149878373056580) (lf 68725987057693) (lf 68725987057693)) (lf 16443547861)) (node (node (lf 120956816408724) (lf 1026927930309902400) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953575611) (lf 135804451291228) (lf 12953575611) (lf 12953575611)) (lf 107598678058756990325784612) (lf 9445881521099734106302)) (node (node (lf 125906229436549) (lf 8412471988117571960860) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047028805) (lf 1062957273729302596) (lf 7047028805) (lf 7047028805)) (lf 128108608659657) (lf 3359023)) (node (node (lf 97318524477583) (lf 8855464061865049227292) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785989) (lf 120957017227324) (lf 121510330785989) (lf 121510330785989)) (lf 140203907735727) (lf 3391859)))) (node (node (node (node (lf 873787397950718084) (lf 3408255) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 132503030833321) (lf 8486276985408123666472) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150857) (lf 990888686051360804) (lf 14430150857) (lf 14430150857)) (lf 141303419347177)) (node (node (lf 10671546515) (lf 954870334929666092) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 8412616123096857378880) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 17181687902) (lf 69825498701855) (lf 69825498701855)) (lf 17249018041)) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 2023484) (lf 141300197695665) (lf 141300197695665)) (lf 9003056068993060733092) (lf 9482770506747171700960)) (node (node (lf 8486285992611741450374) (lf 7822203199355556839452) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 1044923084413141012) (lf 1925327) (lf 1925327)) (lf 8255299691) (lf 3178821))) (node (node (node (lf 1188989886728962054) (lf 1116999920173121560) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 33538930286613) (lf 8412724196293774934056) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008923978503880856) (lf 13154779204) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2007267)) (node (node (lf 10404368998033204142098) (lf 1135014320159031342) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064504365) (lf 9298185957018279116896) (lf 33539064504365) (lf 33539064504365)) (lf 23623114844) (lf 9372081034554964132026)) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 11953868503918762827842) (lf 15838666860) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 9076870068535266394278) (lf 3227913)) (node (node (lf 1044936280432255142) (lf 9150422815860589019164) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6375989319) (lf 17181081620) (lf 6375989319) (lf 6375989319)) (lf 110016824881924623630630956) (lf 3391829))) (node (node (node (lf 14161191059) (lf 1116999920441557020) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123072213014) (lf 7084387488397454164012) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 15570108476) (lf 16846135515) (lf 16846135515)) (lf 8389566565)) (node (node (lf 6241361947) (lf 954870335869190202) (lf 6241361947) (lf 6241361947)) (node (lf 95509714816837451367415836) (lf 1112511163684077588) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15504007331) (lf 1153060609204256988)) (node (node (lf 10773348923201055662114) (lf 8264852999531353325596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127008023060679) (lf 127554087403624) (lf 127008023060679) (lf 127008023060679)) (lf 62129454227529) (lf 3293467)) (node (node (lf 15906250925) (lf 9298113862040845713436) (lf 15906250925) (lf 15906250925)) (node (lf 46734814781461) (lf 108861986488346) (lf 46734814781461) (lf 46734814781461)) (lf 9298240007367613317292) (lf 3178861))) (node (node (node (lf 99516339658901) (lf 878304193193394216) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543157) (lf 8855464071760653877294) (lf 4362543157) (lf 4362543157)) (node (lf 105181121517887267174711324) (lf 1153049061109858372) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 1040503)) (node (node (lf 52231030431771) (lf 1144021520621748288) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325103) (lf 135805659250798) (lf 12819325103) (lf 12819325103)) (lf 130307497681093) (lf 141304359002361)) (node (node (lf 8412526037914533249156) (lf 9297915703657241051164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 14899331166) (lf 15638012101) (lf 15638012101)) (lf 136905372803301) (lf 3391797)) (node (node (lf 131403519221903) (lf 8855473069064303984668) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832803989) (lf 1044942876427747396) (lf 14832803989) (lf 14832803989)) (lf 9372026984762366017710) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p24517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16542cb8c63079e18741058d1d0c01369e0ee8da583e605240e48d0b073e16c415a80528d473184351837518be369439a46a39b4a318439a86a29aaf0f3422d84c31aad1cd61db833306fe0fec6f283490696309c271800b03b21cd2351cc6118be1a8c3ab83b7066613341fd848b09260d4422f8de68d47318462f80f10eae03b45eb83b7099a0fec35147578016009461381d909d61cd66a7859718c61cce1e78d688d472ea402c833318c20ed41a884e30d46309c0ec80471a9e1d0c1c78597101e318c3ab83cf03fe369c05f46a380522c7c58e851703ba1a8c0d781a91aa21ccc09d80b104f607ec0298229079e189a399cd51062e085c13d802b00991a8e3518225045a07fc31346a386620c740968d230d4605e4220813f081600241ab87350e6537c6010817c9b4b0edc19980d5099a0fec249848b08c2117c5eb86d901ae19c46d28ba89bd70c5c0fe822a8f570eb419884e906821e8c3cf87ff101e1d1c3d580471bd60d626f7c3411bdb33ec2e04deb83a607642938c2718c637a60a48de28e831e443a04de78ce21b626f2c333076e0fec012834a9bc716b40fa81ca88fb1b0c23e4183836609ea0bdc183001e05ea105c02d041601426f0c6710db9377e148829b01153776089827a9bb711743294d999b320efc1e08c9c9bb30a6c14880909baf03745e44d8f8e4a363c3934dd58d36111a3acc8110eb1374e1048db29ba30a641924d958b5e365267ac4470b2633d42c54dcf8b26164426b85449b9b119c08b8dcc978f2fdc06f8bc68e8b20443a24ccb866600941a647e9846e332a3e5c7cb0fd21e926e6cdaf01992fb606e80e917d9372e0818d709b931ae437c4dc7840a09ea6e2c09101ed370e377820d0c050ad611b83010569370607480dd179536fe32485ab0a82181a6dec02d00a136ee11b82b49b7316b40e548078292073a3edc8070fb536de09c813505360c9a6dac0ab00e51fde3fb86389b6716b43014db1802a05f26d7c013009d366e10485ad1b3536b610480529b57138c2e04da98e7a1d4640887509b4f03ec0294da580460d426d1c7ff0ea536863ab880f0f3d1f1e40387c69b3f05240bf4d9d8b5616a43294d9b83a2005402a4d9999160f0c6424d9788ce033a6cac14f03a1364e37a84b29b2318fc32486dc9b1f19ac36e4d05876e34126c6c3390ca5362e2d683a69b1305240bc4d87816e04ea6c2c29b0649360e00a8d6e9b03357c09d4389871235126bfc3db08fd35f63c8874c9af70fec2454d79802a01426bbc20900a135d634d87269ae708242d68d0a9ae3017436f4d6f8b5a07426b6c68b0d0e12b26b5c26d0ca214fa6b4c1ff00a11d763f4875c9acf05240f24d658c3a180a6b1c14903a1358634f84449abf0c6c190827a9abb08ec11c801e9ab7334c2e14d598a620dec1b44d57821e12ba6aac023076e101c1a54d538776169c1d34d518212043413d4d4f876a011c66985c08fcb1f343f244b5804a0d3a258c4b5073a12c26a6c39f074a12ba37cc6870df1352e14f81be9a931a9c33f85e90dc534ae11a807f052a094a3dec7bd07211cfe3ff873e903734ac40d47e190221f82123cd1b048d0aae11882aa9a8f207440d4d4580b202fa3d0c8110f41350e05f8d4199aa1d0a40cc74d0f221ea23cdc79b0f3a20623c0c8070f011e2640e87889a7f15ec69ec1930a8134ee13880b89a7313e43294d3787e2194a690c67d050a348269ac0b5011534ce18386009a6302142454d2f8cfa196c66786930f8734ac3e14247845e091a3dfc8170f7d34b611a82910cea094a695c81d10011dce3f887729a53172c36d4d278f2e2016403880484af08d412b4d258ee61fc44044d23846a0a441294d218d26091468fc77f10052eae184811897272e4c06f8baa8e6f1cdc3cd47f58d0a19bc14b86a28e731ce43fa86389a3b135c2a04d1b8f2a1dfe40b877e8f071ce43c1825e8ee31e5c40387708fb320743ec47ef8fe21fba68cc64d04f5345e34383070df21bec32681f904f5345611b86870d76194a128c23504a1095611a8254855308c41544d13903a1f0a688c6b10ded343e2d38d0a9a1b133405a80f10279342e0a481ca9a13051c0cf47558fd21d5236fc4610199093e11a824e8db71b7c31e86da8a4719cc36e451d8d12065c26f853e865b147431f852286570cb4131832a99af0e440238cd70f69341e131826f0379341607884070915340e02e80cc8cef19dc28c4d01853a06fa67fc31f063209ea67ec41506cd1f762b987318e621f7267dc7e319f31ffc3d1478783da1dee12f877b100e1e1a1b4c33506d11df63f8877c8383064c2a141bb837609940e04cf78336135c29f4cf5853a333239ac7350f6533ce0fa860099e30cbc1d684e9068133be1d684e90b8133b6148832899d711f4674c74919cf1fa43e54ce5865e0eb4279834099c7065c0ca860099c319c43294cdf8f4e1dae3e6876a99bb1b0c2e24cdb853a06e266cc80f0f55335e407874299ab203c3ab4cd38fca1f343a54cd18e8e1da63ff87688fa31f4c3e84ccf87a6103a666c689032609ea665c3030d760ad2664c6650b6e13d2663c6870bf633160cd854494a33314566856114a133162a4854f14a9330e2a4854d156113d62a484d509e9330613f822f02b60b2c1224cbf836a06b413d4cbd84fe0adc1864cbb89aa14b2347c67d0d1d) (q (ReplayFast.packedGroup 6 0x94a718c21703951cee66c873a9c5f0ee431085070bb138b605a8dd589a23752715c05901b602fa714c6bd0569389e13d80a3813e028c00f4e258a620d92711c3cf1b5938866dd8d949c3f058c03b84e307b60d4270ec41506c9386e09f82a5039d38660e581cd027e0a94397875b0185385609f82a503a11e76228844b17ae1e7462e4e1186e60cfa632c37d06d1318626884448f4703ac68146a38d361ca2059cb6d01660ef463286a301651e563c58794816731845b687a30166316c1da8e1101f6043c0818c5d17ae112c06f8e151c2f1d0c02347a38f4630ea70ac0b318b6037c63083b519aa37340608597054a318c1048d6f079e32f400a8d689c2331840598c5b16da30ec1da8d9b18c61e8c7088e091752011c06a80df17ae340c709c39d03e6014a708c5971afa07cc0268053005e0f3462b8c5d0662112c3de47a383b2309c3ff87a29c1f051c00f4e0d88a20302705c3230c3a08aa704c0e5008d348601183508a2f03ac69045038a06145c3294dfb87c20d0a6fac0211bf537a60ee817c9b9b33542288dcd017d374e66a845101863736002872c9b97114402c80c29b7f149c1ac4d878be21d343d840b381660ef46c38b6d18cb043c62e83c3077e318c62b802f1aed205e1db8023080e0d42351cb6d102e30ea1c4ccbf045502ce2668c3b1b0e1a8c1c48c61076a2c7458f8b6d021a040c5eb8c6518c636fc10588151aa22ea418e80b3027931960818bd70212043430483b5163a2c7c3058c6518be0c8c65f813d045a08ac0e981f7102a02cc5d44dc386f635526a1c4551a8536fe0e981d91bd2309a059c0af016609ea6c3c4cd0712361a6cdc1ff1b270f3c0294d87987631946b3c323027135661e4802f00a9348602e808c99fb117422f85030ca514ce299819e997b16b46b78d67039932ee2988368871330ec06a8c61076a03c45d483891976011c3a18cd501da2f5c02c8b6d102a32f2667c3c9005e013a661c31d1b0d32f60f98053009a0e7c1e6801503a231741528455018532ee30481d303b2309c61d81491bc6318c3058c6518be0c8c40ec1b104590e261c48c3a902b03ec0878d4308aa31723dac2a5079e366a0a2c1450f690e2606a8c61076a03c45d48815008e1d0c66a80ed17ae1a8c1c480fb16da205e1de8053009e07fc0178c630782315a40acc6103a607646138c3b0d4605241de8de318c60f041e18c5718ba2db4087802f03e60152408c6451b7d203e32e8d208fff077470447fd879e370a3fdc3cb1b251fe61e28cfc8d031a0465d452d8d0214b219fc32f067d0d0e197834286830cbc1a042ad84620ab2207c683081d1b963418cce8d2319f434846958cfa1a52349c67d0d2519fe33f86e48dcf19fc37346e38cfe1b8a1adc33106b50d6619883588fef152c6614245845e0912124c22f04910d5e19883568fe30b9465e47d781d6372a3e9c3cf1ba51e761e68dcc8f230f1c6ac478d8f3a1e323bac79d0ee91db63c8876c8ec31e443b0478590221e12004c81100111d9e40887668f931f4c3e447c18fa61f020a2c7f102891f563f887d68f9b205c3fb47bb902e20523dcc8170fa91e2e40b878a8eef20743bb478f8f9a1e3a397c7ff0e5d1ebe3ff87ae8e5b203c396472b901e1caa31cc7fd0c711ede3fd86388f6b1fe431c43918f720e423c2c7b707211d8e3dd83908e5b1ed41c8425f8f0a097a0a2c7630289002639680088e5f1cbc004472b8e5600226f7c32f06ee13a41d68dee9a930bcc6a44d3d8d1234f269fc6891a7d34463438d10896b0ccc25a4d1d8d12347267bc68919ed070634481c099e30ddc678436d866a0db21b2c33506c91bf634386fc8def1a1c37b43d9866e0f621a5c33306951bee34386fa80cb08ec0324253846a094a2a0c6890a8133163448cc48a8b1a242a2453d8d1214f2660c667198114fe344853e8a871a242a1436b866a0daa1b3c33506cd138619c84e086930ccc1a4435186660d421a7c333069d0d36199834c88371a2c20d4d6b866637d2105c3cf0415191e3238d6a9aab0ccc6aa4d0f83c2343a704c1f30206014c1cf8d0a9c0f0f6c24546a38d46315c702cc3b1c072db4700c02f079237fe0f980509a87035c02c8d43008d071600c81c501a137f60ee8d0a9bf709ec059824b011537e629786529bef06c40be4df5804a0edc202851706a11cd626687349bb70f1c1d34d7b88be376a3d5c33506f2355239ac3b71af5136e26d801e8d4730ec5b68c61163e2c74351873501aa1eac5d48de7899a343405a83ff063a04d46a8802d03ee01446d2c393073a122a3d5c0d5163e2c7406b8bd7099a1faa39acc5306e600a458f8b1d0f56317c39a8c650646133c312813d027204340848cbf016e08ac0fb8d508fd7040c36f81390026018418b831d009a1d4e0fb827a8e9b1f343f547358f56317c1da8331163a03b40788bd71752016439a84e309e6309c0d887a3008e1d343a387910ffe1ea43d98753067e0d5c1ed840b099a36940ee817a9b4b08f403980ab08821a6435082528f47074c6d24735876a0d046d387a3184e1ffc0ec8747008d1a8e63086a30646133c39a80d5027a04e40818bd701ae37da3abc4fb0a16194a39ac3530e6a133c1918c5f0eae37cc6fa81390206379a6fbc0b5175137d60768de69be70edc19983fb06a1379e58f84e303e6369c61381d91a9e) (ReplayFast.packedGroup 6 0xde41a54e758a1e05fa739c7af0eb539be26084889cd708f40ae4e679afa011a28dc6710a35392e1e1872c8ea7013c3a980509c7f0a541294b1d963a011a71ac14903c205f26e3c2011b8d1d4e182875297eb03bc02e80d080d301a45fa4df186960d3427d84009bd307cc0e8478d82d2007a31cc78d0c71377622a80be9b7f132c2444cbb805600b413d47c5804a0e5c23584690a060d423e0c3c11b7d116608a8ddc88af115c22c83eb0f6f1f043db440f87a6103c1f587bf0f89318e1dc84030695317e019827a98bb169c0ef86210bb1316e20883d898af05246f44c53829e138261dc3c71975309e0f781ca97af1adc15a4b6d87fe023a58fc4cf091d2c7640c8340902b16942d186528f7b0eec62e473f8116023433d82508167053c28f40698e7e2db403480b318751ece6be87bc89f335ec32985a5074d02ce0598e0118ad02ce27c8c5b163e2c7405986211752318c19883c10f66314c1b988148f672c7c58e80b30c422ea463183c106620ee42838e6e89f338040598c57066200a473387b309f2314a3d9c0b3077637c2034cb6d0e7e1ecc0348c3a8f3b158c4be46b984120742034ce0118b6317c03480b3163a2c7c62b802906ea1e7463185a1079e366c0ff861704161ae46f381031aa218046298bd7063a347406f82291396078c2768c269bcf0ccc1dc83a68f3b0cc4034879d07660f0429383590f5a1d6473587848f671cfc5b687b3187531762ec85dd0daa18b23d9c069163a2c7c3d984cd1bcd1ece62f8e350166315c01487b318a60ebc7258c271c821e7c66c8d6918c616841e78d9b03fe185c087860118ba14941df83589ad30f0471f47b398ae317c71a80b31996309c0d287b31ad2318a738c41307b1332e1dc8cca9c6b02cc1dd8069163a2c7c1bb8c53099a1cd41fd849308be11741a486d71c6939a600c817c999714546654e6787760dcc6298df18a0e0fec1a440959be2094a047c095001a023a732c45f08c236ea702c5a703be072a39fce050e7d379e01783c9199e01440fb8d51063a35e605b813c8e7f02cc58e8b1f16da399c62983810e7e184c61d8ba99b3607fc105810d0212354465f831d04551cfe62b833106de318c1e0873f18b630ec40ac3af1cd21d0c3cf8341067e138c1f08ba91cde0e4c1cb8399102a011c06f8bd70f47040c3d1481583a607cc6bc81ca8ebf078c0d8802102fa0064046473f98ae00a4198836f187613e658f8b1d016601a426684f907760ebc3108de70fd62ea45eb805901ae1d7c6138e65102a011c09a87430e8e02ac395873f19f200fc0a9834089f30eec28284f91af6123c24586cf1a6d399e1bf8e669cdf0ecc05986211cca39a43a18e09008e2ea406f8bd71cdb040c70987a29cd301a43ce83b319aa39ac3964e679cce309c05983b90666315c1b78c5f034a1ecc63185a1079e0e9c6b48c3b0d730f3c2d08d9b0c2e07fc105810f0206180430185410d72193c2364d698166168419983b9079e0e9c0348b1d163e0fec26684930dae35ec27f8df3001635a23d9c029066201a41e0852706b21eb43d987590e8200fc61d80ab1cd2316c3ce8e6b07661e12735c0690f3a02cc2ca81df03e607340e582a5002a013407d810317ae037c0604e6980d22c7458f8735099a379c2248461026a2ea45eb80fb1a8b035c6a2475f83c61d7a733c0b30fba30ea717c5a703be38ba732c1d30b4e176272dc3ab1cb5398e1e480509aef0f3c6bb4e618da2194a72fc3bb0daa175272ec4ed0681396e1f0833e9cb30a4c33d825280d302cc03481df1875395e34d84d10e51395607d830b027535a66b48c3a9c93009428a8350844b0dfc1a6406980d202cc5b68e49187501a60348c53044a30ea729c7290e4e380e35886fc844b318c1128e0318ad393618186bb0df9089605985a7044a03541d780470e8e33e43a18cd9163a2c7c014837307820d041ac84e30a4e317c31085d9072639345b64d398a0a34e2719c4d70a7d1da61c9839f0bb101a661d8e03187602cc7198c270b4e01a409f81cb03e62db2034c0b31c5e317c62b83b9044a03540348ba901e2008c62d83b3008e1d2c3b587690ec9394608180f69c9b188472681b5035a35440278053005607ec13d4e4d845a089c18b8123063a07dc722c04f005609ea3b4c4e30a0e057c0d28c5e8ecb100c1a8406986ea06940148331044a02cc3b2815f02ba138c2ec861718c60f0429383590f5a1ecc004874100d200fa3b2c22501aa1d943b4872b0e8e01640238bd7076603b462d42259c9a08945b681d3016630ec2d381f3039a072c00a814f009a01440918103056a0e4c114863d0d6e18847224e4d9c9a30ea727c057018539365b68e4b8fba02ca724cd9b0c2e07fc09182288fbb07cc687476188aa1ef43b080be8ebf0eec31081b10a12177c116817b0dae348a112cb6d03a6035405983b91876169c0f98e2f039a072c62f82a5002a013402880fb0246043c08182b5079e0f24114822518ba2f5c35b8c6318ae18240d084550bba149c06084e306ea1f743af4e33804a0ee428a83510b4e052471b818102fa0a4c7194e478b4a168c200c3f30802194a722c51f0bb9390e0f8827a9c7f13b41b88e3e9c8313b41bb83409c7f0d04293879f19b20d6271ec6211c7714242ec4e3985fe36ea71bc3b90a22177433983509c6b13fc3294e338112))) (q (ReplayFast.packedGroup 6 0x78c71e422f845e203a302c2fb0c093d362a48f589e7b0a147a64f1f85e23cf2767c65d1e3d37de0ee8df69d1f008c74742ab85e20aaa62dc3cf1d9d118e2318c5a9c130ecc7044dcb81b6372a6f6c3ad1bda0d02403c5a7100d314e2d78c5284ab0a5412a4f858cea34aa7c1c39f0bb5025604a817a9f030dc43e04f7f88c203b42474f7d8cf214623fcc3350ff134ce69985fc820b041418b81388987130c2454f7b8a1e12d26b8c0ef1ae13de622f8e789cdf116c7374f77878a0e9a7bac07b003d3dce0178e8090271ce440986c69ee300bc73f4d8d866e36327b7c5ad03993db60178e9a9ed716b430d8cf29ed30cc422583bf0e590e461ba83909ecf138c1a4476580461d92752c4671d493d962838a5e8e6b118407687349ec7112c23f4e778b4e072a724c3b91c9138a61db8e76819303247144e8d9d1a0d027b0c415087d392e2258e4a9ebf0dd43e04dbb8b2e182c2e04811902236ea302c12716c117fe302839f0bfd3d7602e80ca9c1f0cd40198e0e9eb7105c2574ecb83ea3b2a362c6a70d8a0c3a5e3cdc1178d38fe24e86e4810b19ec0428e3e9eb3062c2f386809eaf19642b28f55851a1a4a147c28f14ad3d4e146856b0d293d462f086e29e770bc479d4f4f9a26204a7a1c65d1e851e6e32b856b0d251b163cd86c49e9b19741224f4b85223d2633a82508f0f025c3c340f380fe03ca786c65d1e193d1e2f486af1da13d16353867e9e87349c7864f418f26351c371481d8c4a207279fccd102c13cf6357867e9e771abc24f867e9e730bec1944f3780b201da3b8c2870ee2069a79ac29704a53cce14b866f04a1348e33d80891a453cc61da80469e5f0e8c3034e4f854a393a777c3351ddd3cb614a824e9c3b0f1470e4f2b8732073a794c3a3003d3c9e0ff8e629e4b07540234db1801636c2791c3c106b1361e1e08d8706b136a626b853c8e7700fc6d4807282031cec01f406180c204040664f218a2614043294125824a333a758c3971d613c7e14282489e3b1b0c2cb8d5a900f07844034f1b875e0cfa52fc37f07f6297a1acc02906b1381e06a8e069e3305240e44f17809e04ec015802d1abd3c56753813a9e2714242eb4f118206333a74dc33506f21fe231ac45b07df0eec74d43e987de18d41f446e5812e1b92787c4730cc20fba786c2850d21318634d8c6098bf00c462f4f0b822e034a712c45b078a12b26edc3c106ad367e00c800f0121350600a81c89a77069c68fcd250d252e466cf81e487d70f4c1f54b77866a376a5b3c02f07920d9a5b2c3c71c492d8614d832894cb0a6c69d832894c7347c1244a5f876e0d2252cc6d70da632a252bc65b0d2126264c48b6116ca13a45b34989931213b42798b9093132ddc2758b748a07140c16ac02506a10b4616882d5058a2a124c2ca570582261415b89888583295c15d82c114b1297602c80c31a82011a52bc98714ae0b3452f47998f32299452e82b714c51e663cc8a5f058629623ccc2bd059e295a3bec77d0f31171e04c811e84ab021412a45bf8b7e0e1c2e3420781e2101c01180928407080c103827a9e1308240fa8b689e0f14640f0851e9e0b20640234cdf99be058a781c68b0d0a1102050c0a1003d3c0611c814f1af5095633d82549833076c0ec8c18987b30f40ea8c209dff0ebc6374efd860a0c046b74efb8d4e3b1436387bb103d3be624d86e48f9f351c3e74a3786ee0dd46344a35946e28d277bc5b513313a1632e8e849deb20143f64ef38ab227fa558c6890d0e17f252ac03106d128de51b8a550ada157c5244a55946e29542b38ac6946f15a42b78563148d28d651a8a37155215945584a378ac215ac5554a35946a28dc2ae8a308153003400580a89de3106c1af84469acb1bb46b24eef805e1fe2776c0df08a202fa249c7a11cb51236246839709253bae35b8ec29dd30a740de4d5b876a356c0234ee781da1b7a772c467020e12ba771c21f1dc308640e54edf9b9601dc161847e9c5711447154edd8b4e073a3e5c7cb08fd3b6e3f48d6e9db307cc0264ed7867e1f2c23d4ed580520d5a2efc6590d1d175e2eb83990bbd3b4e0cd853e9abb007c6ae819504f51dc63b883128d671acc35a83a698c7008c1bc8c629da30bcc3714ecf841a04340294ecd86660edc1d34ecb8b5a37f2155c6af05553b2617b8dba9d8f04bc1944e63805e398a762c6a70dc50c3e175830e9d87031415a4ec18d3613442204ebf8b42176a75ec6b10df137de01281490a1e37da74cc0251d310e4619883909d7715cc39887b09b4f1ffc6d34eb98d6e073a75bc3090df93a6e2658e9a9d6b1b042444eb39a9a12b418486f69cfb39f46814ba98c362ea23f5c0ed0fd53ac61d285d89d5f03b4230848a9d5b0e942454eab805633fa754c3f107fa2052753c0b7016209ea752c0eb020e340a3afc5090ebd3a8e342858c9d430f34087804e9d3f0c8c09e4e9d864608b23b6c76d0fcd0e463e0859707213a6e36a84889d3314546f94e978a2a078c1a88e470bb11d8602c87609d2b043c6cd4e9388ce0472743c6791d0d1ae62d686b89d231adc6dd4e8f88060dfc1a54e8d99be057a745c4d70ca51d8e3f287628f5f11941d343918f5e0e42744c41906cd3a1e0ba82509d0b0a143494e83875a0cfa740c37d187539fe19a837d0ff139f618080d09cf711ac2348e7989fe14443294e7787f6) (q (ReplayFast.packedGroup 6 0x10541e284ae8d473a0c33885928a1b399c1b9836f0d46189419185b3075e2df4268869b1d0214345b181d91c0e1f8c67c83431bf60f6c5aa80b5088d1436312832309a21a6c39487270d6206c42c9850d0db9399e31283231dda399c35183af16c62df467287a91afa3dae25080469e3b1a6c2c9469d878e14c461d859114aa00cc34e827b1e3707f437785fe9d07164c2c884d70a41381e3128b7b0d361ca43608e810b8a165c7038b849d03138c2798e830b251a8e267862506462b4c56b8eed0d460dbc1b98b7b0d361c9c78d8e810a621bbc0188cbf0b213c6e1d783230c4a3bb46868b55099e1a6c394806901c6011c3a587e50d822e14733859716c613cc2e24eed83a607641168e8383622d8a351c4cf06460ebc3518e8316c633943d48d7d0e82011c06a813d015607d470581a11fd23a32741cecb0d47133c3128323170a165c7338b6309e633ec36086a29ccf189419181b103ba08b2703c3c70a623daa6d6c3af0e8a1e840238e071d05355e055803e9a6f0ebc3d48d7d008e1e7c19785971fce11c467d4bfb89121f5e1fe8d368dbf122424783db01aa2062294c6f10e4d128e06b83ad1c2d126660484f317e1125e06e8bfa826731241068bf3026631241d7832f09462e8c29484970932011a294cc4709d20ebc24b8fcd1639128e5f98133079231241d7832f0a5212640238e090dbd12667b88c451ee6312c1e18c490b2e00bc63285250e961d0c3a68e4b075a1cb46218bd30892133408180ed1ab2033c0f385f30932128c0e18a128a530f246238fcd09d20ebc1a087a9201a399a099cc49026608360ed806882672fcc62483af02663074279852917463f2467287a91afa011c06a87d7189608342cb8cfb0d8211c41198c428faf35dc009800b1ff61f5a294cfc9075e3394277c7a908af35f40d9c183008d04ce5f98c41161a2c4462483af065e3f240998c4b0b2e0f040d98ba3092e011c3a1874719b21cb467c835908920d0478d85290f4613bc5e9845108ad125e24b87d7988612860748068892f1f5c03480dd17a506ce1d7832f1f56310c2668183008e1d0c66c872d1daa102c0d98d57188906ce7cf8bd3092e128408180ed12bd060e071806882672fcc6248c410266311c7e48b13161e0f3c62d820b1c8a3a9c13386a10366060c5d1824b054635dc0098df5024636b20c1c20b079e2c3c5898c5b1c8a1a8475383af1f5640346218047099a1d0c3a38cd919f20d0478d84e307b6111c220840b1daa0efc62281831f2504ce5898b0f075e0dc478e879f0f52335466c8d7d008e03547ce8c4b079e316c1058e451d4e099c8068ba30042092c0998df5011e03ec081805707fe2f4c7768c42a01b3eac36fc0d718861b7c5e94f1d875e13a478e500b89a21c92804c69b09a21c9a7e2c0ed1f8908ce26683ff091905161198144a00f03c42464b9d81da11845ce4ffb816a0ffc7fd500588aa29727cfc3bf1f3d167e2cf8ca282970ce40a5801ea00708d4048459f86e2322a229c59f08a61cb2800c19b0a8502a620b80a89fff19c429047cf8f9e12ea2f8c5250be11d6e2d881ca8bf70a4413d44458d421112213c003017d01d63ad8da3007201d21d6c3c31f3d08361d6832f183a312c6208ce51fce1e7a0c1c20d098e043c1e78d5708b6105c21384b3030617dc2fd858c8f6b03ec3da4fe39fc63b02099c04f0026022c14881329b0313446c04ffd8d161a1c2584edb8412052476d4ffb81e20232632c3c918c93fe62058ec09fef07940e54d118e0a34427fac1031dcd3fce04282530cea12327f8c2f9064d3fbe7a4808e99f70eb41a08cfb0b893fb60458b9a9fd7165c7254fe9800200fa7f3c59707821cb23c2c59707821e127f2c71d06553f7e265848e8df70bf437d43f587ea3f7a7f1c40b1da93b6e76d86069fc314ec1b64fdf80be118a7eec69b0b19030607d80c09fb700bc20a836c9fb30e7c0284fd78e7220027eac3cf0d0e1a2410485ad0c0d3a362798e8c9fa708d411c817e9fa3026413d4fcf803e016c6e340c780a20e6c1cf83cd003e0744026809f813e031a5fbc3c917ed3f361bb8c469f970a947064fc986e631020c1c1ab03053f1e23084909f8b11840674f8f88ce3e3a180c2091cc5031e18080c702353f0e1bb8373190d2fd62308bf49f83038c5cd4fbf83f6014c17d82288f1b05dc3c64fbd82f634b41164e69801a39a27ddc235047206027dcc0e918053ede07c8f8f01e93ed61cb83a50bb53ece01687529f6307ec0294bf78d121a2c017836c973b040c0674b99973a03a40728b98973b2fdc0718b9c9033011c40c833e9f5f07ec086804c9b43396c6d08e2a9f5b0c740da822c9f57396c40c8e089f53169c0ef85d89f4f123404786d704a12e7e60780e5173d3e96344836c89f30eec27c4fa3877617541d284889f070e4c7c14fa187823b527cfc4550e593c4e3108f129f3b00a47c04f9b88a2112c5f14f998b4e07cc0e64daf847608dc06847bb8f761de236fc0ed020636bc36f4f9782923e560e78e3903953e4e1e6810f00a53e46008801d02f13e3e02e80d29f1b0e4c1cf85dc9f1719e41284f898c7a192428f4e459aa23912751c6891d453e1e1138229053206f27acc5a7039e201c0594f1d86e20d02763c6710a3d37c60ed8f1c85a30dfc6f842c185a20b0252ec0d714b938f61488ec6901f) (ReplayFast.packedGroup 6 0xc8c114494f835e06a413d431d863a2e02277c1e317810c76570831d19ca0ebc5aa894f09c613bc1a0494f929e0eec62e4ce595c20c740e98bc116c630e60ea8068978318840d885091f7a3c4a5d6c0e318cd2bbe5d680e917811d7e75c8f94863b0c745c044c388b603c4261431d96b62bbc570831d075e2df403480e9008e1d1c67c833f075e01a407480470e86336405a83db18722dec3af8b7f077e3f8c5c3475f87b60ebc7528b5901be011c3a38cf90682138c0ef80b5098e2b4c56b86211f5a2a7c75885d70ebe339418b81231eb632fc13d81ef044d339609d822d0222042c65f475f8ebe3fba61cc0b506fa37545c34c37898e3d8218ecb5b07fe03c405a84cd1a1a1d7c18e8fa6969b0e942484af3829a0742577cb8100d207545708b63004206c42848c5695c3009c5c14a9f8c421da2545c3f50ca5299e3548227045a0be467f8b60929f2d547d58b7c902707740f882268f5309ec0fe822b0f4f0bf430141fd83f207f23bbc23b20051d0634486850b211aa611a823902f117ee2d68cf283fb07f413d44e983e6299a24cccbf044d0f56751817f036b08d42fd403f83ea35ba013c001075e06d42748cf10f4e1ea43b58d7d0e822d6c1ea9021008e302c39980130016009c01f8ecb17e100fe06a81a502c600fc11e806b01563fb21eaccf10f3e336400081d917e23b2c7008c0b1f3a30020dac1b50002301a16cc1f51b65071666c8742836b070400085b3075e2bbc5798af515e207140d081b1035a06d45f8849903b2339474687a7027e050c3b581631c0207cc60082d918160f3c30d894e85b30ebc3d48d7d008e1e7c66c832f0b2e34dc7f38fa119f61aa41ea866305b2204a0e2c1c51d961dda53ec6251fb91dde00081c1041a0714605859703e61ddc2718ded0c12299e0ee82268eef07143bb81c08e7b10dc24641c5838200041068af115ea0ebc5f88ce50f5235f402380d5038a302c0ff83cf0c361ccc105822b00a6004c005802b05f609ec14d829100d2022c7e041c5875e0704000873d180208345f88ce50f5235f402380d50f3e33642d9849915e22bd41978d371fce3c8c60690231806112429281f3044e08ac18f80691f82375c6b88459038a00b40cf494f80a6116413e477d879a014a3bbc1dd03e637f46d88fd88e7b38040e044718c4a3c72158c099017107065ad80018002406c73181c11f86000480d8e6303820a7c312869b09a2404419187270e521ac47c98e531c9a3adc7d78053002a0e7c0e8429f86e632320f6c10301a5070600081c10e6600546cd810303da187413ec1ff1ade1f4c35d82b483db0704765800103823fec0f681ff1cc60cec1c087330016004c1058d9b0bc216cc1d7832d18720d045338a7d0f5235f402382b108e208ac54f81bd053a0a4c14f82e704fa253c5458aab0626197403582cd048d11c606a900f1f990ac610f822114621df454f41ed8002070430d8733002a07fc1058d9b03da0c8c70581b51c0e1cf20f6c00103820f3c30d81ff1f26316c80685ab0df217fc3448b471751070680c84710676000480d8e6307020ac42d9832d186e32ac53e8323153e0b9c3be8a3103822a9c0c581ed0eee1e4c189827f05162a2c7998aaa8efb0b9c0c3828703da1df418944718562406c57081b108e232aa570c00120360ac46558b430646189411581ad036a1cf4026802b002a004c029839f073a08340e88d57055e1e8c7fa8cbf15c23eac5a64d57875e30cc0348be919ca0374782473da03e3542158c2b1203608340008e631b4e0cec1c090210b2e16cc1d7832d1dda29f41a08ded0f3e321c2f38cd91e450ac60008da7056111c6191862504550ac680d820d204600047318f931b3211c4191822b036a06b40d085b3204a0e7c39e84d11aae0c8c11581b5035a3e4c4c48d51009a005401582b103a1355e11b823903a11cf61ce83930b2e0ebc2678dad13121b7c39e86c119f613cc5828d51009a04ec0138d56a04b3e4c02984d10b2e26246a8864d1d6e1c943608cfb09e62c123f5c0e901ba2f82158ce4d197e0ac46c744718b2e00041d7832f186a2d1c2798ce50f3e11c45a48c9f075a325c3f58beaa047165c30486251bda13cc61a50218b2e13a43058deca03f13444c4501d85d61dc26fac0eb1be9406e0f980009a770a3469d47eb899a1faa80ccda70001405e0f98f92a02b13cc67d501383e637f2806c1ff1f26316c558900d0c054046399801503fe3f547038ba8a01f0c74093873ea01b2ea432686f89ff7074c39980151bc530e627984e918713fa608387e298b30dcc62c4c3789e613a461b45bd8b2e182c2de4fcd80d2038c5df472b80b21caa7b5c6870bfd3bb627984e9185d3a0e07180e9178537d602e8df49d0307740e7400180022e1a677c0e3008d262634286870e4d143662f87f8800333bc00081d916c500061d7850d19de16cc19d89891d020d043d48d7d1ed6143474083af0b660cec677898906821ea43a08d7d06462e041d78b6316fa07640d284cf008e3a3406a80011aae04f2677c50d1d0208347658e8319de165c5c24cef875e13a41a087a70fca33bc3058b849bdf165c3058dee9d0714345c04e8186ee2e02733c793062511c63d3879f0f521f943968d7d0b8a11c4023469d8c4a0f1c298869d14aa3c6c65f4e07846e35ba34ec6250d3937c60748df08fc7)))) (q (q (ReplayFast.packedGroup 6 0x291c2a58a4e9fc715942ac8ac29fbf1574535ca6b0d253f762b585510aba29127ecc58b035a15127e7c5491f9b17947cb4fc19f2e3efe2f08cc49f7b17a42b58a6b135d3ee63578fa98bd23e5e371860f10471fbc4114ef584de098c0db4e6f898e119c7f443fd87fa39ba701c5a71f2d1ebe1cb87ae950b006406947af86661ebc16845ab873216aa537c7db0fd929b67a98a6b9dea183a50ac2931e910c5611a829304f50c461838e0284b30c5412c8310848f09fc123830e94270b5c1638a84942328445358a13094a29ba508ca6d1422126c50a4a6d893a127c5364a8785720b4c1658a8689870edc2614d7989a235e21a1c3af06852c7e1dd8b1e9b5f00946d74a71866629c27cfc3311f3d39f602e8e7c850719a41414f3f85e23cfa0d1c46903453a060a48e8098cb00bc632479b851a1e6a6fdc3ab1bf53a5e1dc8e969f4f0dc45704fa3884a12da094c4610046101c6b88d050252145a7cec023016a100c28b4f99879e082c62d8e449af30c846bc4f8f86623f9a6b2c3cb1ac93de6191900a8b5716ac1684f7786fa1a7224cc733005607fc30d8fbf09313aee1e78f769d571ccc1058eaa8f231e440058eba9eef35dc2d68209002a005c1d38053019235ba7b4c1490ebd33ae0728ceb1c113d860748f249a1b306461e43438686011a2fcc46101de122a1e0c5f903360f0258fc6d5163d2db636a8fde846734340788b6d1e9608ca705c1ff1c153d7e23383351eed130e20384c29c533a6c0058e2895c7065c26f8540936305247e749af8ad63a124d6c13116c20cac17c822685070a0c0378248930b037c57142c1930a0b044d889ad057226ba4d8c2cb057e26c204dc0990136013a7adc051060a013a79fc6af05513c7611c823703ba07223ddc02503621eea789c237100d3c0601783c906d12db607880b516d936be11a8f011b5d34d611a823b1a693c060f181b10a1205ea2b8c0ed0ae136be13682611b5e3c040f181be9d770ee475d4f0583a639d2780c239046a14540bf4ebb8a0e0dec1a64eb988ce041c0694eb1804a0602754c239046e1ae273ac239046e3b72702c5d10a4137ce136826b047208dc0e481cf0b5a083a01fc239046e00fa6d7c239046a14540c04d8786fa00d262ec239046e077c76e47bb847208d473a476583fe0f3c2d086170c0115c62308dae89df0ecc1d78c6a89bb009471443c189ba14fa0d1c41309dd053e0a7857100d2301c28287ad0ece0cec1e081a318120ee43b284e30a2a2fc40d281d51c0a057a0d1cc070f82182c6f88bf10346300a2b8c14f078207cc7178df718122fc403481d9076a165c19885bd18063ee402387431fce3da42288c050ae22f223bec69b0879053e5fe8373004e30243ee8af5029e2fc2398c02308060dfc1a746c78a2a0ee43b246ad8e8617be66c85048b7b0dfc6aa45738362143c2384571822e1df2277c06318b90fe614a8ff2878313bc1fc835307823f0c0138ea8878313bc1fc8eb1034711bc1e08bfd180e149c1ba85050f5a1ec43f0874d0e623a646048597076a182c1c88d870bde0bcc3568df309c616f42b885730b82195c0d181db0d8e1eec0f44df3804a37ca758c4ef1d62301c75acc030c163ace6f880689d630fe4754c7dd181110461cf84c108223aca1a1c3430e8d13be75483f906e6009c2778c089d530fe46fb8bfc88c7188c2314e939af63ad2746c50f14bd0fe65f883f906762bd40a74e4b89961b541dd8fa31d5217521fcc3f917e138de1fd84cb0c461b541f78fa319f711747bc44638daa175a1fccbfd18722e6c2318c031c121d0c66c8505180e0fe467d450580523d7a1fccb9b180638243a5878f0e860ecc07283310b2e3f9c7258451180a0fe45e444638bc2118c60385270f8214146044e05827e29ca282cb9b00d20904282446387f60edc57a8af10bc20dfc52f834b0a1613ec0068463181933ee7178c088bbf20142ef44639af6132c312869b0912111c21e86cd013a194c05c846304c60a6c7294a9f801a118a52dc3b906fe141c1a4450594e6077c2d3800f0a3a296c71b825687f3045c03480f90d8609046cb82a505bd053e5fe8e05029e302401483af1ad20dcc0348fb91e4a1d1c67c834109c6301c0f98a7303be005454f8050829f33ec5fe8e050052302457883af1ad2301c31083bb06e629cc0ef85a71f5200640a785db09c6141436783411e02194c3cf83f907b2336472ec40b1f4133ee5fe8cfb06e601a45cd8c0303aa3eaa67dcbfd1c0a30241dd802900d22e6c1d78d69180e18840ea8a731f5204fc2718cfa9c0f045c7c7439180520f041c84e0597fa37b61b980268f83149c3058375034a13ac75d8f2282030dd401481a502021f026d9c28d034d1db63b685c09b5b0e740694d7d83be3e626abc0dd1e49353e1d98c909a6f188c7d44d19913205644514cf189d633c2612c1db03b230920b0c24102c133ee07182411e7e011a66fcca106e23222539c1f31c0929c619c83950746176c76385d8868733e41a14a1d94e228742ac8a7297b339742768cde975b035c5ec4aef95de03945d64b978646133c09e4b93972603740748b9699e73e2c7a485d699e307642cb860b1a9d319e3228d1897df1a6c5b04bdb81a603da02fc3f900be02325e7cbcf01ba03a45f74bcf97b6037c6334497892e2f3a672ce9301a131761f883d89783) (q (ReplayFast.packedGroup 6 0x15042a180350b520f3c3d44a4786be027c54c8d2d159228e616480688d7b0a5409686bc943b18ec508c0b504a50d7e1af8165843a027c10b81eb02ca07223fbc3c70c060e947388d9c8abf1fdc2af8aaf0aba2ab23bcc4e3148e1de21afc35f09c607ac14a80b90106315a2b1c0e3172513a60f5829502ce05cc11080c70d1206d40ce8a3300ca007a1afc09f03d60d7c1cc8e8086bf04b40f58323024e0c5c09884e3013e021414a82d506be088410d8db11cd2032c05a82531a5a0fe431d863d036a34242748a1d0852151c1c0853b0dee158c2b2806905b70b6c4b7897f058e25aa16dc4b117da284416d82c51459158e2b18a7b1416292454e45638ac6265c4df8a2f858e01a22b1c06905b62982274c5670ac613a250ec641143a15945178a3908ee325a50ecaa1154611d464b464192e215944e8435f825a049c18b84e303d6027c14a80c70d1206d40cd8147033a089c0b9835f07360e74519801f019e0196129864100c90d7e0f584e3018e0c5c34481b50336089c0f18173024e28d404282d5025a0c8c0988547052a02d450e82531a5a0fe4320863d0c7e1bdc29e8e0f06be019477280691d06257463d8cb7195a400c5e24a4f81d2038c5d84a1d8a760e020f5c29504a218fc31d8f2d00fe3d2c7998f8b0a8e027c52781b505fa0be450e81d3154e07ac7b7853e83d72a6c0f58a9513ea2926162806883d729242ac8a2b12ee289c5258a4d0d560b140c585ed03d5292654c8acb149227e45408ac90d560b142f6818903d52a6e54d8068954f0a542a381bc943f287c5538ac30ad22b12553c5570aa62b1a50fcaab154e1544554455f8abe158c5664a1d852a151c0de8f2d00fe0bf414a82510c7e3d2c7998f8b0a8e28742a0853f078e0b641108f6e943b031c1108a1d143e01a2527c2951e5a01ec0418f331f16027c527818d1466031c110821b1a823cb414a8f8b1e66027c527814d0321287e530854b0aca287a530ca7b132e0b245304acf9402153c4be4a9b95360b1c16d896f0aca26fa54dca9b058a25fc2b28a0a95372a6c2a78a2c951733940654a519b8226464fd89b9058e2642519c1971465293e00e83a3149e085c0e84a4f803a005c527819f0436031a527c19b074600740e84a478aca15744474779912225042b08932818f291c5288ac7149e2b1204fc2f7013e3cb414a82510c7606d431e814d1d9201fc0638325024e340c1d087790321294e14a8235066a317c0c84a4588f211dc48840c785ee0a5404f82510c7606d40638f2c946706740c840c7816a020c0a681ef16b600b40634a318d8601a2064cdb30cae032250fc979143e0b6c529475b808228022e7c9790082287a274ca2308cf01044be42038a9e159c556411d823a080c2aa856d154d080e08e8a310aa6291208ec5490ac2157c51940c99a4a1a3a04fc29505ee080c192814903ba027c63381ef0eb5027e14a82f704060c940a485e3049a2b3c2338b61010a08d457b816f013e032438e85cf09d204722e7c2f704062d8404f84c5019116be5a58b51201e2c8a04fc29505ee080c19285e3049a2b3c2338235036a36340f7809f1bfa16bc54540c9810a0bdc1018295064a2b3c23380c90d0e1a1413b82350292178c1268af71d922d8456c862314e6169c38f811d0b9e35b47af839b006a064256cc08505ee080c14a8325159e119c0648ad91b4a3ab46b68dfd03e6047256cc1dd0bc609344f186dd15b12bde19281dd16c202541118217129e343c6fe86850d0e2bdc38f8ead0db92bde5b087170996278c56ccad915ed2b3e14a86bd80fe02e2233c467052a0bdc1018325029207740f785e30eb61af47644467852a0bdc101832516c206d4633863b1d92094c6958d711a0607741d284671a16086c0f989e3201a1c5c7da8acf15ed2b6657e900f15d52b3e56c8acf201f076c3618998a01b278c343868b18a7257457c49e395ee03a45754203816a080a35ec277049a08d468183a10d7a11a44f181910ca605d40ce8c5293c70e841d281910332342a4aec95d201a278c25289f2a01b127c24e89e692bb257c4ae849b12d1402e01681f700993dd635b8ec89b7300b40264203852a094c31d82f7040607740e1816b036a049c7ba819d1b713dd66848779805a2da2101c12d05ee0a54129863d0c7606d47648679024e1de410180131cd2063c6dcc04d16d1080e093812d052a094c33c82f70c7606d431e8ec90ef21904696813107f2021411a80cd073a0e5c1d284670bba342c101819b1b8e06643c58db91eea01a2801c6c301ce0f844ef4f7583b631226dcca1100d22e24074898f133211cc4c6478b88520da420d4779835207bc7348d0b074a03322f1c2950171027e17b8149024e047404f802d003e008405c420385ee0a4411a86871c9a06d40a682031b710aa63c68f8a8323020c7ba418d832206320f5c2ed03d60aa43c587788a27178c1ac45018b4e078440381490bb2176c28985010ebe1adc6c6865308d20e9a7fdcea708893dbe0fa8f6e9fe705ac50a418d831a007a7f7c6590aba1a4a7f6c24102c51dee0c7820e83d31dec0f44e2586ee009a5d5c4cf0daa12323fcc4c108b610543fc87e31c4a00c45d54ead87323ab27f4c5a703993e5635e8f949fcf13cc2758c768c9f193c324846c9fc718f432485209fbb341c1154a4f8aaa2922523cfdd1fc6) (ReplayFast.packedGroup 6 0x88410e80c7010a08d44ff8bc71d46122c75683a10d6a35ec36c84e10dcb28cc67f46bf886e05ca274c1871a7506a60c38db3051a196c68f4173852a06a404f81730442086c78c8250849b1c643fa41a9835201a20f5c03b12e906a60b9863b0cea19e427486e50106088403f8085069e093403d82230436027c14a8235035229240da81eb07d33d7406881270d7e04620f5c1730cea19e427486e5049a027c03f808501060d3c110821b044606a405a8bc68353173c1f481a91fd207aa372c21b0442027c78c8f2c8d4f31540728ba689d30a5451d80850cea05cc10d8221013e01fc0e684d387322d321f4c991067a154a0f5cc2518e106a601d896a82e7031c04f808503d6195433a866f0cf205cc7968067010601fc1a781a908de2fd426984e9140a273c4ed89f7067a0fa43df88030d1d13a603484e9043a175c2e789910aa60cf46148c7103aa3bda2a9c98d136a0b1c4ef44e9891a04c42c98c0689a712340988dd700d112de25286e4835305cc79680b5035107de65f8592835306a40b98f2d00fe01ec04181eb0cf219bc33a863d0c76031c04f8085046a07dc18c871f19ea12dc3d48f5d1516381c7558eb6896f07ac33c866f010a08d414a809f018e18ec33a81731e5a020c03f81a903ee0c6467a8cff069e134c21c8a53032e30bc25b81df19e5134e4098c90896f12dc21c8f0116b512de40989cb1fce32ba0fbcb6103ee08742c98c1483ef0be417e82e3069e175c524878700d2173c2a98990835307ac33c866f0c7e18ec04f8235026206a42c9858b042e087465f81ad05f60bf418c842509a607dc1e583c50a8907de25b83a5039906a60b980c7026207ac33c80851e5a020c1a78bff02e6031c617813103d619e40428f2d01060d3c03f807b0cde19d432a863b013e06a417c81b5032a07dc0cc8a531516064421c89ff10a106a60988085013e031c03d807f035229245e381b501a22a2c1ce8dbc8353109409881a916c21c2c27489c713aa27444e589c51366274c34183d30d4e1a3c27382311fad13a67e18b6716b506a618c8c1482e707ac14a824d145607ac31d86750cde19e41268235052a13a45108a3f010a12d406380b9062e0c8c4a781731cd2078c0d48aef000231dc0728bb283532ee40348a4b131505ce11a8295010a031c0f5863b0cea19bc1268a3f144202e418b81b5129e13a452681ef028e089c0b9801f035232444288a451219293614a809f03d618ec12680b9062e06d40cc8a22949732e48018cb0947f0a5451dc4e907f228ae09880b883d70a5412980b503d506a60d48e0f044e10e40ba834e944306c42c9859102ea286a0f5c1eb052a027c1288a2109962d84513c2f91447077478c4a21810a34ac0f58295013e09447568e809437119c11349ff979a03745fc49cd8d0a1a1c38f498b8f0e31fc0ba859292e3262c16389bf133a25c44b7498b92d6260c4cb8971830e03223c3c6db00d231e48078c8083d707ac3c34813938a274c23989c88f532fe45e680e1181d1e1e14a878716c2204c128478796c20be404f829504a2087478c4553867a267c4ed89e11f7226d20f5c29504a2031c11a831903d606c457d894e83d7031c0f5874115f507ae18c829504a601ec0418d2b04a2031c04f823519fe051c70781eb16b607dc016819107360ccc1d08d8d10ba2144424884500aa034421c811b17de1bac42f88630bd229b221ccfc318dd07ae14a823519fe0c64129807b1a56027c3ad40c7813e021414a82350a8e07ac06386850cde1fd421d843904a634ac18c832319fe1c64388848d00f6253c2a9875b978e034454586bf873a3eca2a9c553139e25c44288555146627322a9c55310ba25ec519855b13fd154e2b68553108a28cc4bc45cf93a626cc163898a86bf0d7c2e789790aa225ea2e7c56b1de50d7e4be8a050aaa280208cc2fb0231031e0f5809f0b9e031c1108f1885db0bb42ab856f12f10bb64b8855913990b261ec86bf0ca507f634382fd0369059609385e2818f173c0fe816506be07ac14a822702ce05d40b98a35018e1d6c0ce8a2103220bb416484e9825a02e2176c12701710b261af816503fa07ac2e7822702ea1ea414a80c702ce05cc51a875b033a28840c882530c7a195413784e91a5a027c0428d97019e1e1c2148461017210dc29d83230dee286c2b58a2b144e28ec51f8a4b149a0bb423a82c90bd23bea50dcab31576286c55e849d08ea32b2510c88b0ad624c23c3c5cf03d60594113816702e60d7c0ba8a35018e1d6c80581fd0f5206142a3809f010a0a5431f824d0a7a178405c8437064610a41fc8787147628fc23a8b8c8f0f19f4146856b14fe2a5c55d8a1b05da08c43c347a993ee15ac4bb475b8d1207ac2a38235036a33fc17d83170a86299403d814b03220cd42a0454386c600d46c985428b9f07f40b282130436119c06386791a56173c2b5855914ea01044ff45cf8eb615442e7475b92f6010451041fd82ca1ea410d8467018e19e469581fc88cf0be4344819b036907f63d4821b042605942a38295046a07f42338a771446155453c446788ce29842aa875a94c3010450241fd8d1207f467b47a983d6027c35e87a91e310466545811894930bec18b8f5d178d291e4e8897d0ab628023d4c16506be07ac2a38295046a059c0ba8221126627e451a80c70d12291c519819106c6))) (q (q (ReplayFast.packedGroup 6 0x163465a4223852a064405c41ef89be14741be854483530db42c68380833b012403d83931bfd01ee0248399013e3a0403d4197971e257437d832316b501ee14a82510c76065c31e8f2d016a3d2c0b9843b0852059c03286bf00920e641cb839302d2027c03d8221035209bc0ce802d16c2180408c871f095e1bf20d4c29504a218ec0cb817308521afc0248397072605a40b280c7046a07f467f84ad0c0a25740298d871969065e17c8199036901ee04f80151e560122032c29500f6019208cc127023101260b98437081e065c111821b04420a5402482510caa18ec1f480851f1634847a58f3300f6020c0b4816702ca05cc063809f046a07bc18c8cff0702317c0d4440f832e088c10d8221052a012412886551e963ccc7c583e902d2059c0b28173018e027c0428625086e07be2468605085202d45b082fd00d229442a982db081e07bc4db8469858e263a207ca0b133226a40ab84e883df12c44ae8473195906a60f7814d1e5207420cbc2950092094431d8235035233fc18c863d07d202147c58d211e963ccc0b9843708521c7c20781970dfa0e0401983c71fc1065e1f482950092094431d863f03520c6411a8cff081e3d2c7998173086e1c7c3768429032e02147c58d2108d2294c1c04469802a0e041e2836c832f065c529853c881f06a4024829504a218ec11a8cff06323e2c1f4809f197e29f4233819714660e8c0e841a987d205a40b281730c0a10dc21480b516c20bf44ae84b11825051e4ae84b1063a31ea024c04907d2051c0a8816902ca031c04f8085081e06a40a481908093027c024840f842e288a024c3e90106012462b43eb9d462d3a024c3e9016a05cc214843700f6020c0b48165013e0a5474383d30436066453381fd07d6012408c43eb9ffa314a1e9c09f144506a642288530352196c2338d3b0312216a0d4c849108a06a4429414787d205a40b28173018e027c0428437085202d421d89ef13ca27744df814703fa283424d83d30c66199433089f9141605bc4be8a2716c206d438a86891e3e281450088210bca06243ed852c87a7027c5138165013e05a40b9843b137e051c0fe8a0d0d5e10dc4f7842913ca126c118808513ba0f4c341885f016a01ec033829516c206d43448f1f1402207c41087bf0f9a1f1c1f584d51c7e11cc4fc896514163a1c154816f0232012438a8226828f059404f816902e610ec4df885f010a277421489e5086e27bc05a807b00ce09bc0a38b61032200b408c8965012e38fc24e87c9104a3c7c506870514161984239840e87d305a40b28173018e027c0428295046a3cb41298d2d09fa054431d86550cde19e421b80b9062e049c19184291d4e253c0c2900b07d211a424b8a0b12ca27944cb89f913de26fc2dd86ab1c7e0b1c2398f4f0d91125e69d896f12fe28bc4b5446993ba25cc06489de87d30544109822103c60fa44ee899f09d225ca1f4c3e9140a282c4fc89ef0b6a11cc5c543e987d213a406489a887d325ec4bb897f12ea16d42398cb282d3059c079c12d01e5059e0b28173018e027c0428295046a059c03d807f1eba2fd40688605024e0bec08c839d07420e5c1d2846908d610a421b843b02d20fa424b8cff197e00b451982a914f9125e312863b0d0e094438f880f0db90fa611a83811a4219e47c58e870a06145436e85ae82d308d45fb802f0dca0db20b3c29501720a5412986790c7a18ec796816502e60dbc04f8085046a04c418b8127025a0c8c7e2894f1b2e033c37c849708521f140e9895d195a2f147d58c7a82cb05cc063809f052a08d406a816702d2160c1f48f2d04a6059427e8b9f0c7619e418b894f092d0fa62c180d5013e3d745fa812707d1160e0b480c713fe04c405a83d581aa0fe42b1416981aa059c0b4809f0e3205cc2c086250c0a125c1ea821b010a1afc75681cc89fb10dc1fc44979eba032c7348f2c87ab0a5404f81690c4a18141ea821b02ce2f1c18b81b5029a07221eac0d50c76094c7ae83d5130a2c821eac0e901ba2ba20b4c71901aa05cc04f829507aa19e47c585830a12094c287816904e6191434386bf092e1b7438f860516c23d7427e8001179d13f658d80e91651125e14a871907aa3e2c33c825302d21afc322850f0a1203540b9836f013e02145fa848d0db20c8c24b802715d9122e1ca83a1091505a614a871907aa19e41298f8b09fa05a40b380d5010a08d439e8d7b044e0be40da819903220e546c6848b09221b344d6473d852a1c641ea867904a601ec0b380d5013e0a5411a822705f206d405a875a8e3303540b9809f010a0a5411a81b1142a3cb412884370c7612345248cbe87ab05cc1ea843b0b190f5650d816781aa059c09883d5016a0fe235ac0b51e590f5604f80c702e60dbc1098167024e0f54353c0b50ac7158c5c980e517590f5606a80851f8a033c7ae839d072e3cb4029817505aa0c7452786a682cf035404f82950d6a0e5c0b380d100f602e20b3cbc70d6a0e541c982210426087406a8173018e021414a89ff0d7e12341fc8f49010605d40b3819108760df42c68a3307aa00d417d80528d6b1ad438c8bc70d6a03540b980850e791c6606a80851f8e0fa614a80b901aa027c14a823500f629244f183e903691ad606a809f052a19d47a48d2d03c601ec35a8bf501a211ac36e46b581aa0a547a481670d7e078c0ba8d2d0cea) (ReplayFast.packedGroup 6 0xd60b280f303d602140248251033a12340b9854700ca046403d82fb04e6020c0fe809f052a3e2c74381ef06be0d8c0a5817700a600d41b0806908d20b6c2ac89bb14060b1c4c9417786ba0e04724862882970a5433c8f8b02ee021411a82a902960e841d1842905910d8e14a8f8b02ca019403d82fb04e6020c0fe808506c60f9c3c683e987363cba1f3cd9300690d8e33c8235066a0f1c30383a51b3a1e341b083d886bf347419a8363055107be02481730a8e0594079811900f60bec04181ef07d23472128c17302ca03cc032811900f609cc0418085052a0d7c33c82511f150d7e08c816501e605cc51a835f0a8e01ec17d808300920a541f382530c7e15041f4cd5916d10f9e0f581fd009210dc38f84d283d705cc02481eb05db151c68041eb810a020c03d82730232059403280f302e619d40f5854703fa027c11a835f05c7365429f87f70a8109462a381fd046a05bc1af8d1d09ae1fdc29f41eb809234b438a84d282e7012403d8273046a05cc6af8bf2832f17a47684173809205cc2698d2c82e70594079811900f60bec0fe809f010a0a541288e8707d2103c0cb81728373127c24b4173937225844fe89d913f227a424f83eb02e5065e042811902ca03cc20781970cb219944ee4197810a027c02481fd00f60b8c17d811902ca03cc12883e901060a5474383f9081e065c0f5832b0e3e0bb40b581b90c3e0792176c08505da0f9c212849712c91096042849d136a10944ef449d892e26fc5058f3b08e61f3a24bc68f02e620044e08d471e890f9e50689e1141e1a3c239833d90161f4425d42ed810a1234176895d08520c6c0c3833d093e28344f089c30cfa1a3c1468473046220043c180fd17950cf6042895b12ca2564239868f067a202440187d50f7e3c3c1f380670c6e3cb40a884f68637260424f895083d7012403d831b1899065e14a89d713de27c44f986650d1e065c400895d1a8e10a46a48ec5139227b42f689eb03d605ac2bd81b8884b27742748972881f0fa414a816501e6046403d82fb04e607f402482350cde094c2698d5f092d0fe64cf8955133a26ac4d489a51346199424f8f4502e620844d387c71c7e10ac4d043e9852a0944743816501e6046403d82fb05c6020c0fe8049013e0214098819d06561c6c1fc83e9133e25544d589a7134a1994207896d1eaa20046a38f45094a10944d043e9852a02141718e8707f212744fe89d913ee27e46a483eb07d1127614a82e31d0e0fe432f849d140a26f44b18a0909d2103c4bd44e98d5608c433e8187051a3d5440087891a8e1e0c7a284df81fa0ab224ec29505c63a1c1fc84df093a270a26fc65f05c608c424e8a0d12d219f42078981030e0a347aa88010f06025c21289e6881f05ac77a43f99382283c4d489fb140e282c35785e90dc6177c410425182ca03cc08c807b05f6020c0fe8049013e103c271806907f209440ce85d709be266450385b709d1137e26f85bb09d33c6461e44df9336265424ec5e91a9216d4411860c84a302142a98665091a094426f847309d2254c4cd8987093e05cc24e899689d316ec7f48c4e89bf270450782ed02e6127450544d5940e0b1c4de44d3816a0caa207c40f00d1127678c8f32881f05940798119013e0a544c8867904a602d414a8f8b02de04640b280f300f60bec0fe80490656103c38d84978d3610ac258895d1821103e0a88085013e04640b280f30aa6020c1f5840e88d326fc50582c7132d103e1fc8971141613a44bf43f9933a26a4163898287d7196c3308a0a87d3206c34743d3851a295a1a2c56b1ea90bb64f88967093e283a128c9b708d227c2111c977139615b44fb41ef85da291a0dac1b50ace1e720dac9f90ade25da0b2c07b05f6027c0b283a50d7a033a0b2c6bd02c906760988fe4832f27bc4db89f302e71a3c40d8f1e82d319044e5416793de27a42b2897482cb020c04f807b05f63d746b18f2c823301ec17d808303fa012404f829501aa0464098832b0e3a1c6c0b28f5d0196033c129842500260e741d284610c7e19e421b860306ce15142c58b9f0abe287a0b2c119009204c419587170e3a020c04f8085052a03545e384d302ca07346b181e482cb397c74383bb0bb5046606a807b05f6020c04f8085052a04640b28f5d178e12347568d631e9105962f18119809202d408c40e181c2039e0348ba501b22f52070c06901ce03845ca411981aa0fe408c414796ae038c5b741198942031e03480e3174901ee14a804900f5020e024829505f201ee1928a1d0369012604f8295018e05cc0b2816702d201241c98395072e1afc0328429087601ec154819d023212bc04182f90436085c233858d028e07f40da895d169d051e0b4808305f201241cb817308521afc1c9809f02ce01940ce8119095e01ec1ca816506de031c14a8277032a357411183450646345c0a3408380920e5c0b984290d7e0e4c04f816902ce01940ce8119095e0e5414a807b055210ec1cc8165018e07bc13783d31e5a09447a58083032202d4519863d031a2d8453e819704421c7c67186fc832f0e5c1c984af044e18740cb41ef8092027c1cc81ef044207320f7c09f00920e640f7821d039907be0fe804907320e4c301809f02d2059c032819d023205cc21486bf02ca25741cb84af072a0a5403d82a90876031c11a83eb19fe06d418b822303de)) (q (ReplayFast.packedGroup 6 0x14bc270801506d10b5630b8ebe859335ec1fb8d9d1d990b1e04c830919990aae1d1801d05530bdc17c81d0852b1b2c3688d8c84d705341008e7684a73bd46e842518cea094a126c05908a20f8472d879f0f4a33543aa8ce71dbd08e60c38db28317062c2f6868080ff01fc7964231813a1e2a111cff50206004c0264203842a01420fec94f045507c61ed8f6683df0abc0f881d1074a034a0f6c299031e06da0dec18f037a06fa0f5c50f06fe12d20e4c51d19ee39da0dec263041d06e6019853b06d106d61e7849883330ebc6b44195804226c20c8c65b096e1f0c348417b860a389a0bbc3051fa105ce33182cf0489059e23284ac814f19bc79a40a1814e028208cc373063900fe01f8119161d051e1b98358807f2bc401f8b0f00022c9a067c1031b3500fe5878ad3028e2cdc3dd823504762bc40b98ae5007e2ccc1038add1eca035c59e83b502ce011c3a18239046e07cc70081d11f262cb42ca8176807f05cc5728239046e0ecc06780df18ba00fc0f98e0103922cf45a18b2d03a63e3c70b41779f3e2cd20b9c1031c2605da0a5c37f1ba9051e5698547161e039c328864d0c8609b41358261028e052c1e781ff15e21ccc74a8e63001615043b286010bfe0e6437c83231c1608a40de816d069a0b5436e8431085a1ca20a5cb0f18ba151c0a58147167a0ed40b94177846e08ec0f64173966605cc067c0cf08962cd20b9cb2d07222d0a0a3cb0f15e215c411a823b040e2b7457280d7028e00fc5a1414798ba07cc59e8f1d19e22c12079c12b009d039e0a3817301ce074c0bd8b0101e605dc58440f3828e03cc58a80e703a608e411a850f1d6105ee0a38173162e039c0eb806882ef04cc6f941739e0a039a079c0e703a639d42a3814701ce074c0798628828f317459e814701ce059e0ec81db1605051e07381d3047208d40b386210f7606c459e817902f6002c2c0857503a608e411b8b27004e0dcc0e781471659059e62e80e703a619443218239046e08d40b3851902e605ea0b3c0e703a608e411b817681cf2c3c073811995a608e45398b3c81cf2c3c0738625168d039e2d980e70c4e04640b38b268297191c0a5411995a6039c3238b37076a0464596814b86f23c0208ccb0f0296165c30485050f821eb458287e11b5604620bbc0250d5205ce10c81c882d30ddc570416782962c3c3118b371bde2cf208cc0250232087c7dd414b81ce2d0a0a3c39f06d104660128fd281e73aa46f940e7807e2c3a067c237047611242288f0b15c9031e2538dc8817b0e642d882d0813f0ccc1ca85db0a41025e17e86f8810b04cc5b44083946e10e203dc127009d01960278b68809309dc7d94035852a027c024803504de0c94032818f016a3cb40b58f1880cb0a54024803504de0c940418295009200d4137832500f60a54024803504de0c940968131010a1234032809f017a025c0638a93153a28b423a80ce818f019423c8295009200d41378325025a049c04f80c7017602d407340cf823a0f4a04bc0651472025a065c0bb0555025e1188295009200d41378325024e04c40c280cb1582290c50c82ef016a0a3433e829504a619e455f8f5710021e0c04b8ab9007610a455240cb80ca02f40248295006a09bc19280b5013e012414a803504de0c94093812d0262021424683d508ea032c0678013073a013c0a340c797aa3d7406340bd80ca0a54024803504de0c940968127030a027c04280f3156e2a4450b8a3d017a0a3403482c514d23a1c55a85651eae20243b981a702a23cb47ae8bd281e70a54024803504de0c940968131010a1234032809f01e628e454740f380ca012423b8c4280cb0a54024803504de0c9c192812d024e04c404f808500ca03cc08c86c1029626d44ad89d713ba25cc32b8f55100220246a387ef1e76278438489db00d218442a985b51d0e27620a5c295009200d41378325025a04c404281190d8212340798065064e049c0c2809f07d6052c3848165030a27bc4f68975068a20243b98db302a21ad20b2c4731885052e36083eb0296255c4e189b7137e0bd40dc414b8d820fac11886ab0296257c4f789f312ea0bbc33e828d1eaa20043c48d470f06137c33f414b88e6052c4b28a0d093e1f3c79d414b88e61b041f5868f023b202c3e884be823303cc0328295009200d41378325025a04640418185010a21844d489df141625fc0cc819507d6064479681511a75046614a826f064a049c0f38db916d103ce14a8049006a09bc03d832480cb0a54024803504de0c94032807b8cde2842032c065052a012401a826f064a04b40938131064e02140a584671b7201ec041c0b51a5901ee0da816902ce12340f7817712ee25fc4b9855d08e625ec3848429063612c45c44065852a012401a826f064a19e450840358092027c0428295046a07f4041807b04e60bec08c816500ca03cc0b98547006a19bc3fa842b049a1c6c388843b00d212340df811d1d0e07ac16d856d09aa265208ec547037e0b8c111811d040625ea01ac17300920bb401a41eb8b9e01a20cec851003d00d60f581730a8e0594079811900f60bec13980830092021411a8251033a123401a81b502ce05a40a58543009a07bc0bb897f12e611cc5c68d5f16b905de2b289fb02ee27620f7c9dd141605de2398b6a8297052c56789f88297052c4bb854b12f1052e2ac856513e9) (ReplayFast.packedGroup 6 0x348c0538728842b06a401e824d06720ccc31182150cc219dc7c88203044e0b1612a8a3116e60ccc19a808315c10956199833518e2337c570422787420e546df42158352004462b41a9849a0ce41998335185e027c0c3861d0c4614f4196855b125d061e126809f07460e54199818703520cb40cd85010bb506a64988555125d066e19c83330a85061e12683a306720ccc1cd83350a8214f40cd86030456089c38382d503be0cb204fc3a306720e6c19a854f0ace158404f87791272150429e819b0c061c1c115409f86720ccc19a861d0a7a15ea01ec03d128e224c04f843b0c8d027e340889280ff0ccc00b839b066a079c2f3805118fa167c570403d912601fc126803d117e061c04f89430456089c2b5831f1d0e235c4d788090fde00ec486856f0aee24f42f3860e813f0ce419983350c3a188c3128da90a320cb449e865502a2156469d403d849a01fc199801d002200f431182150c4a19840bc832c807b0934346803d04261ca444980370076210421b890c807b224c4a1856b00fe0e8c1ca8339066622a42ed81a9007a027c1968655058900f6126822d11260e541d185db115206a44a1856b00fe1a347c886790cc2095438f803d1236196c162cf55101200ec3b9890d1b6615dc0c4893c84ab250c2b5828d06720cdc19a8cc71a2a24f4475818900d236cc162877510c220346918a57123506a60a8865080ff093444981a9117e061c49a856506660cd47ab88090ee636cc01d815102b200dc48688d7108201fc1158625070101fe12a83a1072a006c191803500fe026424880cd178e21820d4c893126a15943468339066a09347ab88090fde06a40c28189127a15142f18cc70bc2250c390860d042616dc45441a9926a224c3468565049a3d5c404877306720ccc00b839b066a36cc0ab803b1152243410a82130e421ca466384230351104622e8410858f36bc35a429d853a0b1a11cc56b04710b4e1698a1283730f1c0dc46bf85fa3442208c64b08211af61d58ed68d6b009474b46ab8e82373a354c3b319d5114e1e184528d070cc43c246818076243233fc037007620d2240c5d9111621f40ad887880e30ccc19b8089090201c2217c87f006e20c2216c037112103ce0798b68807b10b4217803c8cf70ce419a89071a7e220a038c67b081101b64668071122101ae03688c900d620da33ec91700e2234a337c05116d1198619c83331ef9194619c833302aa055c46b89350c9b19e42904647806e2102299c037111d07e60d681f90a65190e01b883c8c8318fc19544bb803a004433884ba8c7f13a45ad463b87460e6c17c87a68c6f005c319c73316b5189e2da88a281df03bc1948f3905ee3eda10dc21b0c0f01445ad45f5874600740e745bb926216ec4a142d58ef20b52079c017073603ca2f1c339066a17d466245df9f0a00dc41945d99a3205540ab88ce807b00f448645d1803a0044284817e8b9f0adc03445b1810623ba2d7c339066a23e469e88808b0715bc485457b8702241a27ec93b0aba24ba26ac4d509fa25022bac6870d6236322b7c333066a0e022b6c8fd0a9623da2afc8c702e709fc0b9455b8ab60e044824553837606fc1348f208a8719b428f452d8702220a280c473128224e427ec559111d13de1998335010513a600b839b04260142270c1df0bb5137e1d0801b02422f6a26dc0b5012100f601e884089af0e841cd8fa3096511ce2a383390666135c44685610ad624bc239893a89af0ce419985510aaa15244488473111513562a88555112111ce336847289a700dc21b883c897f064c2a244bb8cea05fa101c0170736080a126c24d181912de46282c311b50b56498888b0ad624ca159c2b9056e226214fc833057220aa0aec00302b909361998c75189a005c1cd8335053e09342a38dff063909361268bbf016a0cd4626829f000232a45a4803f0666005c1cd8381106a00dc5c38883009e3d6c0288109129e08641088a70849b31340008ca9049a00fc15986cf075e0cd464683a307420e54266848907b60a7c19f86df0f3e074c66c85db05aa1884655850519490ace5a483a1072a0ce46c68a59099a2fea126cc4d000232a419a803f192e0934159829f1f550ace0348b4907460e5400e8011066e0e6c0e981d5186a37f4740850105660864790817c849b325c19a8beb00d20a7c12644b58cb61a3a126c0d90499129e674847e849b0eac12644a59b8e015224ec3b707f60de41a4435d83ea0d7224cca85039d125e2448089091d0f661f0844b07b112365c08ea1180d0f661d587cb1bf50d9e005800d08260f641ce836688f31a1421e44778672136a239c51f03c61462111c1f304450c1614e830485e70bcc7d44469850a3fba233c7150522086c7f844658d6e1b72224c221065507b610b81ec887317446f0442585ce0c4a207c12d1b090fe614c821d06490fde173830c87d70a4419243e785f2084c19243d585160c4c6938fee8733179c7a68a6f0c1d015665d805480db01c4036882e867b0cf434840af815e00d21b4c5fd0336180a1b2c3b90a2a17621b1cae30a820ce400f43618b42184c2fe435f9d2207421aecd6f0fd2204218dceef0ff10c160c7817685f7205c6828d6b19f90bd622f86b30921052e05a840302950bbe37e872285db1a2c344836485c71d5c52f42db876e117422f8757069210141ce83a51af6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c19a836906c617f201cc03d007206b62d981b082e70ce4199864c8073083c1d18395035a17542ed803905263a1a01cc4e9072a083c1d181ad0bb600e40f681c302e601a20d6c30700d207b40d6803909d200f414981730386343444d82cf113105ce0b984b6860f13a40c7803d035a06da0f6c1ad03da13a20d6c395041e0e8c183816d0bb606b2183c20f07460e542ea81ad807a31220b5c16b128205ac49c854b126105ae27e85490aa224ca01cc039041e13a40c7803d07460ccc1cd833502d617f40d6830682d700f4199833502d60c1e4868c4106e630fa0b5c03d0666083c1d180390bc2250c1ca83070a8e161c2c485d5126a251c32c8c4909a629ac1968c1d050a05aa183c335067213a4663893d007a083c1cd83a300722ac44a1824d007e0ce419b86e90ca61a5c4a38551188d06b619c8335091d00e6107894309d200f41d1839506720ccc19a8cc5127a15342f2894b060e1dec01c85d5035900e61cd8017007a13a419c8335198a24f410789430a9a17944a583070ef6013c3438333007e0c144208039121a161c1c0454d807a312a0b5c16b11ad13a601e839b002e19ba25fc339066a12fa247c57d0a81083e274820f121a0cd424783330105150e1428a631e1914b619b8335014a106a280c3a10736041c25944f79292126c49544f58cc6195c46a420f891e0cd41998381091e00f410782690a01083e073848f09ea14b40d0803d002e0e6c27b867b11de150c2f085ed0c5222c42d9818f0a9a0c1466d804f041e0bfc403454d906a14046a582890526242c4638657059e1b122a1c4f50a5a00f424784f711de0bac762881f0efe06ec28081510526157a296c03d091e0a64280c017073606fc0c7866e89eb066c247803d002e0e6c02884e909ea17dc31481bb17e6201c7508e4c89eb0ccc19a8083121d13a6247856e87f30fe400b839b1eb62d6a269cc3f09e6312224bcd270625123e126861f085f00f40d8cb69066606b60998c3e833700f45b4407f859e01a201ec07f007a087c1d1801d1dc101fe01e8339066a01fc2a38d3d035a06c40cd8547085e08742a88582885f0cd47e1419b836206b419a8339007a01fc2a38d3d03363f0c2a3821d0a9215bc482421d8ade241a108c54706660cd42b78083120e152448241b1866a0ce401e807f0a8e34f449c821d1282066c498854d0421066e1d1839506720ccc0cd866d02da06c210ec335067200f403f85471a7a24e42ab82118ade24220d6c335067200f403f85471a7a0e8c1ca83330ade020c48489070aa215244858905035a19b410881b18bb614620d6c90712120e6c1d18333002e014430088b10bce2de203fc1b1035a0cb403f803d043a0e6c00b821100a210ba0d6c03d074600740d6821d1c6106b60d6807f0362123c162858a891f00f403f83a3072a06c42ea8589049a1ca42688c08835b00f403f81ad0672005c19a85450e6610be1268e5716b501fe1d1839503621754650803d085e06c403f8943126208441cd801700a20ccc5ba821d11f60cd4776816b11a60b3c62c831c80ff0e6c1d18335067200f469e842f042218040d883950baa123c497807f1171123e19a8339007a34f42da893d00fe22fa217c1b107460e542ea8ca1065b0cb4454862711490cb62dd85b90b6e24d20d8c42f128609341d1839506720ccc0d8848f0bb6229419685190cc2054434b88d312820b5c11741b1849a005c1cd81b0885f093400b839b085e125c0d8c4730c0e00f41d183950422176c0d8449787460e5424785db1941123e01e8017073605b410e821103361ca402884d116b510be217824c8847108c458442f8b6600f41998335085e08440d88381010624342dc889c836300f410b8333036216142398fe30e421ca45ad8307098a07fc37e442f8b6600f400b839b00a210bc5ad84738646395a217c39b002e0144199832d02da2f045ad4423859e0fda01ec03d057b09341918255802e0e6c6ff8b5a835305442d9852082e70b3c15e88c2807b09340b98625045606a419c833504aa1ca43908cc70b22134c12a8173007a09343128335067208ac3908cc70b221ca411681a9086e070c16ac037106620fc143879b101a1cdc21782e5057a0c3212ac24d0d3605ca0d4c03d049a05cc31281a904aa0b54162872885ab00f412681730c4a06a412a822b045a1a6c4408547049a0ce419a88910e42195c1458cc70d2616444068737086e0c4c0e182e5085d0b1634d824c84ab0934312824d0646223c12a88790b72302212ac24d064618fa0d4c395049a05cc31283a309c105ce0b9818786660cd4041852c82e709341d1839506720ccc19a817302a206a42d98623030e175428f819b0caa020c1c0890912163d54113c8090fde18420d4c17302a200f40d4818706660544196833501060e0448289090b6a32820d4c1a9066605cc0a8832d049a0cd410180830702241404f821586660cd41c0832d0106241412a8eed16e906a6199817302a20cb40abc333066a020c1c0890502ae22720b9c3a3072a007400881a9042a05cc0be81790bb619820b9c215035200f419c8333002e0e6c19a822700a207fc27480830702331448488ef120e11cc1438189034e1dbc3bf87b902e6231c0ba89050cbe16d427a422783c600f41268333058a0e841ca83390666007400884cb044e123c33b817f092e) (q (ReplayFast.packedGroup 6 0x1bc41e812d025f005c1cd812a81f303e400b839b025e086c195412f82460e6c00b804f035a068400880f9004e00e400e8b69044205e40aa8b6281f3009c0d68643053604b407c8328812300e401381ad00ce0244036c33906661c5438888d3128219a42a1815102aa056403689308123004400d83db012204b400b839b0c0a04ae0278b5a81f30bf417c826f004e0ce419a88bb0c7625142a2820f182d03be1ed80390742004400d8717025604bc24280f901ea3764077412b87b600e4008801b025634b40d3808d04e200d2095c011004e06b41ed80390036024c09881a90022006c04987170742085c09580cd099a34a42b1885c842f0cac1108642826300e438b813114c906a60d48037105106a601b8041105505560d0801d002205e419c8333090219c429085c911a6055445240f9807204bc24280f8834f34b438b8011003638f46768131011901b63388e04804f00e401387170499009e0d686090072009c2b5865b048a0d14404877300da07b40d38db30076062410e41a7807206b4199806d067205447a58ec7007615bc4828159118d01b60d680270cb600e41998227048a0d1440487ef0ad60ce403686110b66069c0a88fff0666089c01c8609035a009c2b582450cb60d1440487ef00da18442d981a1034e0544351836f1e960a3453585970bc21b0419c801707360cd42c685d9198a074c028901516e1069e2b5865b051a29ac2f0834510121dcc4008d130c12068419c83351b6600dc0c2825d03121514355893f10763be4214892080db06b4013865b00720ccc01f8227048a0d1440487ef0ee620046a3828d0ad6068419c892d00da08e410b8249124e06242f281a703521832124c339066e0cd43448cc50ca622dc35282f28473182419c8337066a3a8c2c686530d4a1adc0cb88e1116e0bc47a88cc480db06b4013865b00721824113834510061dfc4048773051a06841ed8339066a19c433a89250b1a23340ac8283049208e441c806d116e215c17c8cc5025a18dc20742458e0a0932013c227035a00fc0d08039002e009c35f85750ce219d425d893311aa056460e873316c5009e11381ad0c1200fc0d0803906720cdc4a4824d048a1a240f68547004e09dc670859283db0ce419a81ed0a79009e1b781ad066600fc1138949049a00e40d082450d120a5419c83370a8e15dc49982770ca619d425d88d502b230746188027185109de19c83350d4a1adc17988e9117a0bc47e0424592920ccc01f860900720e8c1cd85fd065a24ec2f28c4b168a328c63982950b22329c1b78026844f00e4388824c841f17a42f6893882eb05d424f8864835b00e412681ad041e1c444488547096a20243f78715111e1c1444a822705022232113c24d0e22224425a88090fde1c544478705112a0ce419a860f0bc217a4662887a842f1784307420f849a083c1ed821716d20e6c00b804f1d42049c2968ec0842f09341078b5b0532005c1cd8f5b0649083e00b839b0646085a0d6c039049a1c543888705002e0e6c0d68323041e085e10b8606841f0cd419c81ed0a7a223c44a832d111a179465141ad8072093438a87110e0a061c19a833903da14f412681ad02d6311a0d6c03906720ccc19b86710a32147c3658f13052a09dc2a9419b926615644974175892a126c296888682cb00ec477403d86660cd41c085b08073093401c842f007a059419c8333066a187c30a83810a7a241c0b9cc471882149c625416586660cd4041861f049901fe2968440807301fc126803902ca05cc394869b060d05ce01e81730499059603f824d007a05940b9c4d117e5059612683a1072a0ccc19a87290d3610ec21a8083120636fc4868165120103260ba817280ff01fc148842f07460e542ea8e870bb501fe01c803d00fe224c43e806905ae0b0c43c887f002e0e6c0e1866e80ff0b14064894711aa066c03f88fc83370b14064803d006e091441f40c9806e03240d6819b0a8e00f4162803b044e13d47aa880d0e6e0a3401c8245049a0ce419a8721086e164446388ef198e108a064c1ad0336151c162820f0076089c27a8f55101a1cdc40487ef049a0a340648039105e20f441a81550aee20ac247870b05aa20cc16783f7038620b2247c83b107a210c140c5e50c1d06b60cd8547007a0b1411384f51eaa20243f7824d06661ca414081ad10790a0601e8245802e0e6c5b4807b17e5089e01e819b0a8e0ccc4a188d7135e20243f781ad987e123c30840c9841e066c2a382c50072032444988d7128e00ec4868577127a06246d98775101a3a12064c20f03360b1401c84b7035a066c2a382c5007203244478891044e3a12064c2c509ea06b4107819b0076032414085471282242c2bb893b0312069c3b787750efe1fcc122860d05ae0b0c2f388a711d2070c45e40c98a8e3a140648809007606243f784d3127215dc48444d38a8e184225bc54710fa234c46b88d500761e6c46388090aee1dcc46881891b6506b601e81ac891f16cc04243638cba150a0cdc03d058a00e40cd832d188d066e19c83350a8214f4105819a865b135444689390ad624ea183c56f0cfe061a162c20f0cda1a1419c8333066e00fc32982c51f1214640a883950746176c107866d06720ccc7838039007a174460e420f807200f41d18395003a00442ea817f03ca0cb42408c2083db0e8c00880170736) (ReplayFast.packedGroup 6 0x3d2052c011003604840838dc481371254008801b0126026c5cc81070ac5026e42e885f10b22154145855d07aa096c6974091807200fc2ba86750ce21954126802701021ac429186ff11ea23ec47e88f111ee23142ae828508d229ac400880b0bc2344c3e88091092a12f2048c337066a1bf475b827110da106c71f88f28103009c01c8989052900d6013824d006a262401c81b1007e0a52035c8d31f0a3fcc077406591aa0b2c4534035849a2fcc035803907460ce400e83350e1a1c040968091006a34fc04d8065039d019e0408f0d0d22196c4644065804e00e41d08337002e0e6c775813b096601a4040823100ce0b2c46a88d9119221ac03288ca8137009c01c86751f0a28540b2813b02de3bac03f8069013623a447188e50516125c070409b85720a7c453889f0512125c147407f85d60b944764035812200e45f9806b004e0e8c00e80351f0a026c09d4067914e22ac44f8867114201961458190806b01ac5f9812d012200d4033824d00721c043868017073603dc280807f0d6e3b0c032407f80d603dc5f983a10036137c03f80d280cf2fcc008801b09b500d600e801102f2093401c87010e1a009c33980350102019c075813b17ae0294057848106c624cc45389490cce0b2c12340af86720ccc2e48520814b230c15980688123093401c870d01ce2fcc035802707460ce4199801d0b960794048867108723c1c064816d08ca19142c081d1015e04ec1518c61014a371c5b440af802e0e6c0908064812300e403585cb03ca04b412687010e1a0e8c00e8011012212ec0bf84651f0a07442f18165015e0a2c0ba8155026203e20bac28b126e222c489813107a50596044803482ab3d5c070888c82630bac24b40f38e6e0c4a048c0390b9607940a8812d049a1c043868339066a34fc7f98091125624b449288cd124e0a2c2a580e1045e200415b87d911c2062c0e188b6812300e47f98339066a34fc03585cb03ca0544096824d0e021c345f9802707420e6c04886b71d8611940e18523027612cc32a83e901e622f449d894910ea17b424f8c5081e7005c1cd8337074212cc118828b0d2220044068d470e6e04c40798425118103ce14582eb093603cc37389150bda22ca098c425116903ce24d81910dce21cc2f68868812303cc1458091119e238c49b82b7061e346c79e40f391aa2524474827f056e0c3c3ca8f3e8123024446885cf11c9024614580e1100620343bf873701e6230c76780670122137c46f8283106104b612680390e021c34035802706720cd447e88ff025a172c0f28151026223dc0aa8d3f1fe623e4462856d1d0a200440187d90f121dfc0c58ecf115e019c0e180f711b602ec17886af055905560138039003a00440bf85df110104c601c802706720ccc3388f0702da16040b28880825b009c126812d0c3e00f2096c24d025a00e41d1801d08ca073a096c027113600e400e80110ce219d436881811a1904ae2968922824f17842f28123998a23e2079c2e5062501ae013806b027a2fca070c6590a961a4a03dc1c3113d01ae1d0801b00d603345f9810316d101be01c885710be212c42a8f0d00de0932035c06b17e501be380880b10c61f4424d84bc80d71a9c035406d91e6126c47f406b8072009c09c8bd7109a009c427803900d20adc05a80b704a2212a013c3a3003a0aa415e8039004e1c5c079832a804f0af45f9806f004e00e400b839b00f62444429848b01c22474034806b024e135c027806c80d7004400d808d1a5a01ac0748bb681c301bc03d848b004e214c15e80390e0a3af41938db7020e04b4070407b802e0e6c095807b024604ac01c806f025a004400d808b026a1cfc0818f75100e0ffc08482350736005c02880390a4619146e3412d8022006c6ef412b857a2da2091c333066e00e43398409007219cc15e806f049a2c3c1d0833906660cdc3668b1f0ca602145854095822e2d6a037c09500de095204ac09500de00e4013832b0e2e1c44488892b1a4619cc01a8081119a019c41c865d0a86054401b82531111025609180950be9048e01c806f002e0e6c35b8ec30255026e77581ce812b01bc01c8027025a0fe404d829b1f0a0f9c04a87050e22020448b81231239020604080908247221446488b31f7a246204ac09b007201bc01383a10c0a2d8417b82fd1f6e121c04a891c813701bc320806f0c7e00e4037812d07f2048c19c833705560c941f5826904c20a540f284bb0ca61adc04d412d8e2a1122091c01700de00e407c87050d7e18cc19540f9908600dc44a409b813603be299883c813700e41268711013620843f680af01de21fc0ba8f1e81df15ac30785e917e600dc109882c8137201404d80af885a20fa04dcf0d1ea621f204ac6e109720e841cd886f0966127c60240918ce600d2037c123049a0e6c00b804f06462da2036c86f093e2dfa01ac333066e121c2044027807200740d681a1004e01b433a8d2d1e960a4401a8f8500de03c432187151a521b6c2e4809480df005c0368039073601bc233860680df06b40368039006a3e140138642806b00e40368d2d07b600441cd801b011a00d4057809b16b501b603680390e2a0932036c01107b6006c037809301de122c01381ad0072217433e892908ea01b45e1406f804e06b401c809101f21c5403688d300721c54013806f107a04b414d82b1004e))) (q (ReplayFast.packedGroup 6 0x1b2008c01b006a00e43818067010201c404a809900222364175801d07aa233a00ec87d0aee00ec46340118d12026400d803906720cdc742880d0e6e1fc400886710aee00fc32986b711ba00ec43f40119d0a200c3bf8099012a006c01a80390e1e1c4c0138333003a00440bf859306de01bc1168481045e3b3c60d82cb059a3eac4238485183d01be00d865d05160ce419a809b00de331204dc0110d1200d401c8713004e08ac01f82951721026604a801b097e15e42f0828b0132233c32c8a6a81330a2c32e8a6a812b00d401c870300361a2433a8339066e08d432986b700fe0a2c24b809380360246145869480e3019c00d828b006a00e438180708103019c00d828b006a00e4381871303da01c649f82eb00db125c34a406b8516125c7424067806a00e438187130a8e15a40f6821c803700d401c870f0e26009c47d88fd0036151c2a8856b0b5d006e0138039006a1c4c47d870311fe019c38788fd00da0ce419b80810ca61adc46d806b1042201436683a100363a1446284b511e201c442780d109a22f1a040c027006a00e438188ff0e1e23f438988fb0ce619c433a88f111ee2314234880110121f646a387d500d6236c04088f91e9a22bc0e1889b02b63322040c027006a00e438788fd0e2623ec33a88c50ce223dc23488030efe19cc47880670e0623fc0368295066607b404084bb11021a8c0ac8283086e20ca040c039006a1c4c01388fb0e1e23f433a88c50ce223dc142855d0caa12fc037c5e114d501b611a8237118a236c142865d00d6208440283450d26151c2a885ae80d71abc1788339066a065c3718127115d019e013803500721c0c47f871311f60e8c1cd8689156223e42f284d115fd00d6013803900ce093401a870d00d623f201ac039006a093436686d3004e0ce419b8989012101ae0138067049a0204462865d050a00e401a86cd0da623d42378339066e039c38086530d1601b419e4067806a00e419c8337049a1b4c3668081007e15d43298067090e01a41d0839b1ada1a14345846f00d6024c166806f07fe038c56f409390be212c43188550516197424d833c80df236424d88ca80d72334166885680cf00d4245824d00de020401c83a107361a2c13c82730d0a1a1c6b68067119a2444496891f125609fc7868191100221c43c48eeb0242238408d82b70195019e126806f010200d4237803900d60a2c08e806680d70e841cd8d6d0d0e1a14139868b00362524491806b09363bac7488ee715f101be049806f1e05024e01c80350d9a1b4c19c8337012300fc329406f804e020401a80390d9a0ce4008801b090e022c09e8af10fae1a2c342898915b62bac071806e810300e401a86cd0da60ce419b82350ca609a4128808107fe3c0a040c3a1072a3e14698407b812a234a035c8d511d209fc4a482b7061e1e4c6a38f1f1e76125427b812b10e900f61668258806b00d401c8339066a01ac03d81a1010219c4335824d0c3a1894380803c810301ec0358035049a039c01c857503420ce419983350c3a188c312870d0a3200f629e803d013e066a01ec33506721874312853d0666020401e81890702020c483408183420074008820302fa055c617403d8c4a188c0138333066a00f41c08083042a243c0a8901c80f701ac01a807b049a18940c3407b874600740358ee3006901ae01c8035007e0934013808100f6363c35b806b0736005c02787270d360244199833517fa30047d38b5e8123009c09c813b016a137a035c039007e09340138081067201ec6c786b70d4a1c9c335833500d623ec47f88db05e202442a382f31f2e3f3445785e10245024647f88fb06720ccc0f6851911f23f3c47b406b80f60ccc01f824d004e020401c83391b1e1a9435b87270cd601fc03588e711da1a6c0f6851911ca3f3c471406b80d200e415d82b70572024442e806b1149024601a807b007e09340138081007226246c786a50d6e01fc39380911096024c417828906261e4c6a3809591b20ce419a81970dc622b42f085e5198a2342049c03f002e0e6c150809902421d4c5ad4091806a01ec01f824d004e020401c89891b1e1adc03f8727052e3ccc0a880911f0a211c7f980c9108a08ac42c81770ac206143b84091866600fc126802700f61c9c0538081003a004400b801b066a024c04880890d3610c4041819c812700e401387270cd60ce419980170a5a1a6c0f6851904221232048c333066a10fc34d838080f7024401c803f0aea19d4338824d01021ac429186ff0126025448c89171192244c1ea806905ce0b9416588b300f6237a049c039007e15d4338824d01021ac429186ff002e0e6c02780930dda1bc45ad83a1073612bc01f80270672005c19a813b0852027467a853d02d61232049c093073600d401f824d004e2624097813b016a137c1818e4d03ea17ec11581931d4d024e0488039007e15d433a8671049a009c04086b10a461bfc1d080110036024c09c80cd173201a43f48bc910ba217c42c884d054e0f5204ac039006a00fc2ba86750ce2195412680810d62148c37f8011002e006c18480950dfa1784399809b012602945cc806916a6217442f8859109608fc7ef40a580721ac418486fd007e009c1cd813d03ea17ec14e822a813714b45ad8121088102560488039007e15d433a8671049a020435885230dfe12ac04d80a5012a) (q (ReplayFast.packedGroup 6 0x2da402381ed0e92312c6738f9902f20f6c06980b70046145c0e141ed8c1637c20e5c3751da9070e10487d30fd232f20dac72905fa1c7a09bc7271ca60c2409b40b39cfa02ca0d8c1031b71024e1e7809281c3099c05b80e08137006404d41ad87c61ce20d4c37d1c59039e2d185a501cd06361be818d032905d62d38174823b188c08e40cd8996033201ec3b10079019e7ea80668137003404d41a7875e2062093ce01024d01b61d2806c833b0eec5b6419b8c4a11ca024c26d009105de30e8f1a823f01043de40a586f60b6a024c2750091027e04f811e813b027409d40418082029204dc3d7013502960bb80a51881026e04d841a832f0bb40cacc5f1d1209ea0bbc04102ed061e0c3806883230da4633418d8d163e920c5c14903c206020c4c7eb00d1061e07480e3176d06160c2879905a62a2415f8a8c80833b2c020418586162a1c3cc40c7883e0db2032c1110dea12c2020c041014a3104052804116f6010405280c7165e2cb403240c7814a01046208041014a061c5bd4041830a3dcc5b48f73007e184c1e385a10a6234cc1b08ab10f22151c0208b71063a0dbc61d8b650d3a295462f80c7197e3eb45bb85d30b1d06160bb83c70c2e077c0fa85fb0a763e1a0bbc30116d101de12080e300ed02960528bf306a606140bb81878eca2b8c5394185814a2d6a0aec1d50309034e1e7820b18b639140698e511af104861f086bc814b04841e785a104123aec6bb8053002a040c05285cd02b904865b4817706a604820c2c4ed02f70ebc58e417782ee0614020cb5b03fe184c01f804100cd05de2d081850c2600fc0bb85471c5e05ea0c2cbf3030a2da40818e22830b184c5b4815d84121f4c6bb87e91b0501de0ae807682ff3b2c5b4417b82322dc20bcc3b31ec505de1e78ab1175105d60a481e10ebe175a0b7c699088505ae08887fa82cf0f7c1f287cc82cb1b04253405d80ba007a0b0ce7b00fd017e62381a51839004607880b5004a0edc203805f099a3c0c6d280110a05056e1bf857282b316943eb413d82720c1409e415787e60d2a0aac4010de6059a098c5ad079e3b6a097c4930f5904b61bf8cca825739e41a44127879e1ccc6cd8015005a040c086835c8247134474f41218c2e07d40ef8de31ede08a45718317064617ec2ff83cb0d761be208ec6eb0d963de2085c1f303be169c70c40a98162042c054411b86fe111a07cc1df01f1045e0f780f6820f0c6429440f58c3603d207ccd7d14e607cc00a8051009a3e0c0818bd680f30904071807881eb07fc0208ba881e70cc43968cd90a2503be05b80b10949039e2008a5a80d71d9c0ae806a81c3106c63040d389a20f3c1058c5b1d4e3c5a068c263049d03262d681f51ac902ce0308df480370eec064801b0165033636a89cd1c95032e22d83cd00fd032636b83fc8167104440a401b89821b5431a861f0d36273438f83f10036392a057c3190de235d2001c00302c1029e0ff8040814b08240e540a38f6e0fb2050c09108d9004600882f4813f0044051409d802205ea04dc01101410266008818c812f00440ca4095802213e2049c0111b15024600886b2810300446a9407f80220e9a00fc011003d01ee70d8dca80e318742fd406f800e0e343b6815e80db3e540e7406b8ea21d9c70f406783fe0f3c0298733002a3bf42d681d10056186c65f82d904fa08ac35d81171d56025a032c1df036901063448f6a807b03a423e403b8d96398201cc5a703a100d61da8dba804f072c68580b2803b1a2c23c401b8dd634e200bc373191100461268039006a1c4c3878011003a19d401e801b002e0a2c01382eb00760c4a01ec52506720ccc2a384d502d605bc28f403b8f2e201400d8091002d009e00d80170516009c24b8017002200d401c87030e2625142a88092804f00e400d80350e060ba4173807f10ee230477581c310c60104455401d802e004400d803500721c0c389801d128a23642a88e85101a1cdc3f888ed00d60ba443b8eeb007a218a00ec01b05d6007400d82eb002e0a2c7a18312803b006c00b828b002200d401c87030e26234c2a8801d00f618c424b8692803b0a2c0798826802f004400d803500721c0c3878713128225242f282eb003a235400b88e90d5e3d043f84017803600d401c870f003a1c0c4a480110e2625042f2839b074614942fe8339066e005c11b86b7004e070c02888bd0076194c338816b073224ca01dc333066a1a2c58c8b2b1662248c1aa81df15c1009e35b823711aa09fc1758339066e0194453830d0f2e1e0466089330ce22c94329401d806a00e4381870f1292004438989410bca006c1cd83a30a4a17f40138339066e0cd411a8675003a23a435b86530d1609a458c8b3112463d241aa81dd121620742b7401d85d61abc37188270e6e0c4c14388911fe6229c15c8258802300d401c87030e1e1c4c0088941129224ec0f6854704ee00d401c870f002224ec3448339066e007446a82350cea194a00ec03500721c3c008893b0d12006c38989410e06252419c8337047a007447482370ca600ec0e1806500d100ee008803500721c3c33889330e26250449d87031292009c1d1839b0c0622f425f85e9097608ac4488159184500761758339066a1fc435787931a8e3d1c3718fbf1179004601a80390e26004449c8039006a1c4c38181ed0a8e006c4a282eb0516) (ReplayFast.packedGroup 6 0x9b40d38fab0e860f6c5d18cd9016a3fe46ed404b8082312c237802907660e7c1ce85470a0a04bc14c87ad174607840a48d0f0eb21e8c010804b17a6062412c40e1987e09e460e80e1188e14143d68745020f09b403440e18c3e1a6c1bf8a5b0a0e03842c940b1989a00ce01383c9008235f41528033032203e410786230c4203ec6468ca502062fac28280df1ce63832019c02707920104655862301f20642013c04101520e7c1ce839307a22e1c5ad8b6900d203a43118b7f15a62b5c69b81df039a0864271867117021b0436580af16e2009c7ac837702ba0f640e38e3916c600cc5aa40af86f213fc0ab8e7880db0904036807681530f345c380af16d20f341e58b8507660f145bd802915a62b5c1c9862300d203a45ad811d01522dc408c812f04e62d545b183f503c63c843b440a9823a188c5698ad7058e2d8c792874319b214145c0869b020e0b441bf8507015207da057c3cd16b60f345c183cb170a2e1c5698ad7078a0e4c25c828d16e20ac4304860b16d22e04057837f0d3608b425486eb18c210f416880b1068e07da158c3cd07963acc5c2428d851a2da2156c5050f5a1d1412e42ab96fe326c0008132855331146d38c2c854f01045c242a3876200147f5427d84fa0edc2d48284849b2fdc5974049879e07cc0248e011bfe019c0298015049907f630e81ff079e1ccc0298eab005604540fe42a1827e39ac6cf429f8b2e3b2c5c2427983c239d43ee8b1302d630fa138ce010321048e28481228117004c005808a84d3075c7f64193864609d43128388817309e413480b91e0500c6133827100620632070c58b07e6064c07081b68493188c26880f7049109d6268869b0c4a0c8c13a41cd8c460c8c268869b045a09d40e6422d864608b2083c4c5020d0a7636d8d910d3618947ec8470820f1a6c3128106853701a407b82411b6a04d214ccc4b188e35a460e429789e60a561d9859703b63372148cca3034a30ca096cc49025a307200ec37f076e133452f83fb09c613ec285801d1d261712147c0591b96385439742838b4e078471d4251818a04ea0d6c38f0b32166c23f83dd035904be7c08371025d091e074803c848b07642758283008d0646600814f181500f601e825a82fb369c07c81df1afa29cc1078621002a040c123416b9c92145401281e1029205f4091c021048a00ac128411b8806131c05a8f0300461ddc1bf811b0b5610fc20b8403004602d43bb84c71e060fd41e5837f1d1e1cc422383970eae15fc0b586f3032104162688123020a3a9a146c001002e2b82145cc071c4a2fca059c69f088d01761da81b280670084059803300b90a1e2b882868513341c6f54287876e3abc14285a904f900f6674803c850b118403f40a1814201fa141ccd30069070e1d881c280ef075403b426b98ba09aa037c38300dd0a060f08e0280cf3aa4033427f829a309a110c3b704410126132804884fb1014164416187720582059c0eb016505f60be8e59030109de2e3813884eb1c9c188872884e70eac6b4426d87663d82135c5a703be39dc6138e4284c318e4156425d830e01e67928068800701e40f8800300e508c61da823084b7076c7984259839e393c00f42578c463a720acc3bb02b10926191824884ab186402b406d83e2058a030c5a700da07841ce8f8d1ed203b47fa8061001a0942129c0211c6909460f088071a1e38d40c5826b05fe0c52126cefd06b905be1be836b0a5e1f5c0b7865284933a74091898904520c1409c424797ae0ad46ff8f891f1909160108d0f0316092c04b41598c461b5423184cb0bb63ed44e6848909b2056211cc3bb047108fe1cf80528473188c36a821880370eec1e2845b06fa006c7af831a839b169c0ef8e4d039908de0e98d7280db05240f08807010201b41578e6482371a8408d423183b633ba117c3fb076e0b4454f82e2803713046b6801a845b18948044227873e0d7c24440d980b20364120873a8443101c2fc421d816e360210dc62900ad04ae1dc85a51c8e04aa0dec0251a1e14540f08149037a05f2088c7b31c11019603281108433169c27042179da60f043278de684270ee42888212832b19247104111832a04420dcc1df0b4e009428a8d0f03720d920abc40106ce0de40ab41b98432315a088c379078a3a6c20a84c71c3a0bb400580331c6614fc1a68649072e1f8c25681110dee14347538d60832b0dec1e28e9b082a131c1768033037204447fd8194842b013402980131b59084e40a816084230de45b3420f83e629cc104c0150099049e07a812683730f142638e9b082a1f8c0058d4d0f5d055605b844480cb0f2c032837905d901961bc81b9078e131c20a8e1d00ca14dc7538155186d080e31080f883df03ec7e541c38b7e170c271838f1afe0d3a0c2c7231c9a0612071c2571e66093c148863d05dd01ce12080e300e5034e31780410c59015e6248c4d188a02140698c3f17e608341db8b1300d200fc2678b690e6a2f4c22a80dd03863cc46208743199e00bc66a80fb1a8a37745d180570046370c40b8407200e0bec23b851a838708341da806908aa037479887431d763e3c62540d397e601a401f8c3f18862c4c1da86c301d208340e18b69008e1d0c3a48ce702f20f6c0f5837f0296079460e8dd51746034c1208f2d1896225c7f541c3841a01a462180e90d860ed4589803f188e)))) (q (q (ReplayFast.packedGroup 6 0x1c5aa80f1025209dc5cb4007800e08c2038c04104aa2e0c0368b7d15a62b5c5ad84cf00022dc41db822d0d360dfc1fd86ef088e0d2c753800b001e07e2036cb5b00d201cc5b18b6900da2e1c30e801916fe112c0208b830d862b4c56b824704da03a400084b900061d0c3a48b7119b2339c0bc83db00e20b6429286ef013a2dec1df802906b20d6c1b7837508161df45c0409d86f214ec0cb8ea7016501ce0bf806d81522e1403680730942096c0344073813a2da422583b30e861d1c3a48f8f0546368c6738b7b16e20de45c3806901d21b0c0f6847f17022d6c1ed815b029637545b18b55015601ca04ec1c116d101b65c380b717022e0c5c28069013a2dc403680c916c501b61dc81a504da07543a587430e8e1dac66c8da30a0a2dec631837900da2d52064c1b90379027603480e915a62b5c1bb815d16c6169c0f081491a16201c17f8b6904fe03245ad825709a23a9c19181af02e20272064c06901d20ddc0ae8b6303c2169c6858b6904fe188c40382ff15a62b5c0ba8b5b09a23a9c1918251020903161d9846f0c3e17540b2825c816f2da45c180a9170e12540e68b5a81532dfc051c01916b50246014812e811711546a187b514b9021600a808b018a1ae2032c5a90a8100de06880e280670244670401980d202a401b83b315a603a400c8b83054e00cc0328b7b014638bc0dc8b8116c614140e28f24806700dc00c8b83015203a41d98b7100662d8c792874719f239045b480371702169c2638ad315ae077c13f8119063a2dec1b783c5082a39fc0188155002a09aa019c03716e200645c180a3016e0a0408e8b86803300dc2d9801916e200040424019803200dc0ed80a90d8603a40198b68803300dc05484c700323a945ac80f7054a03a412d874919ce1b0c1d9845108fe0f6c3a5876b0fca076c5b180c9170a07b414b8b81170e052c5b840f781d2096c36180b50e8633543a5878f03b60b7472a8e0c819300dc5b18b690b5a02d401b800103ea2dc40e8811b054206945c04019806e02a4074825b0e8633543a5878f0fca1d1c0ed86c315a62b4456a8b5516d200045b8806516f60cc4014803316c6090417082df054a0b940648b850b5a07d414781d116b2006475c40c987663e3c14a844f08a2113427284f104c100ce7658df7053e2e140198b80816f00dc0008b83054e02a47528e6f16aa2dec014812f023102a6054803716d202dc0648b84816f00dc0848b83016e2da407b816916e201a42618b5504621d0c66c85051c522dea084c03716d202dc11c80a881ef02dc054803701ee2e0c11c8b6881ef00fc05b80a9006e2b5c5b48b81000208b45b886eb045d02de01b8b7c815300dc5c340a396d200de80b8c4d007e02a408784c91ffa0f3405180a9021e13247fe83cd006e02a407b84c9088e02dc20b810f1ffa371c7c940f78152043c2648ffd079a10ac78b40a9821e13247fe83cd1e2e043c26484b10de20f347fe80ee8147108478b403788523c5a013cc4117a62e8c198872a80270ecc1da8c92800f3344134400380062d6c1e78003079206445f94003804e02a41cf83930972000c1e783c9000e11bc1d98037002630c46d38c48806f112c15440138026404c099821b187e143c0128224802700fc6198c2b186a2c1c60e8391064600046178c290d3618947478e5304c6004a003c46f00060f3c1e4802701520e7c1ce8393077a12e400383b1006e1e8c7cd802d0266086c7478c3e805b02d401f80690312075c04f8323005a04ec07d810d0212064c051804d048a321a051c15117d2328c148804709d61d2c3a1876b19aa109c0af409f99563234026c5970662335a01bc3cf07920e741cf800707620ef42378037009a32ac64f8c8d177e165c225833103b20442026c03f005a004c6bc8e51198500b6343824d168a08b43e08b3880270c8c0f980a31c9a08b40168d51009a04e409d8013002a045c753402d83e6028c191826f005a402c0d8814d04fe06545eb853d0e4a087c0cf4037879e0f240a8839d073e001c02b8b13161e18ac04f810300d2079460c86c309320abc01b8201036100de0708151036e3a9c09d8715144a00dc4a640e184ce099410e409f879e027c31540a395e607446a88208813f11bc034818701ee079460c86c31af22664127871505822f5c09c400799523224653846f076631240f98323000e012c650869b045a18947268e5303a200547d7404b876611bc15640078646329c5a08b3d016a1e8c09d8069031204340848f2503261d0c2f78ca08007009c05484b91706027c0588393170612845b18b7f08962b54568833b000e2e041bf8e8f00062d52003c4a103b23cc43a48ce70e8633643a5876b0762112c56a8ad1077a091427581a5170a058c0af83c7000e050c5bd80690e5a072c36182410486166c20680a308fd000e0ec8f310e92339c3a38da30e961e3c3b587e5076201a436182410006012c16f82e1015a06b41728e66813f12845c1839f01c2027c0ee8b6881c30094058cb7100022da204fc149039e342c5698ad700d20bfc152814904b6076c361874b0f1e0b7c16e823d0616362409e818f1d4e04ec062809e809711fc0f885c48067182c6ad402780662fcc01980a9188a00cc01383c91882112c0588033004e0f2402080a9072600a462580e11f92012c623861f050601a460e80e903aa) (q (ReplayFast.packedGroup 6 0x5c07c8035000a0004007803c802f00d40028001007a1884007cda7186100160008049000a18946544005800a00040248b41002e00d40f9837f007a00fc003800e802f00d4002803d000201240f9837f195208b4191819b0d6208a421c829c800b00d4000803d000a080c6534005806a000401e8007000a080c5f34005806a00f400c8d9900020014198804f08aa01a40ea80dd00922cec59f8c71075e005c0d381f31e4a05ec3a1866509ce33647cf845301e6051c76a85eb081a1f344018ca90a8e189434d868f1505001601a8001007a080c6444001807a00fc1da800100ca0e341988c6900da30ac0ec80050b7a00745da84570fcd0016032833100da30ac0ec803d000231a40038bdf000a0e341da80191b32320c06f80470e861d1c6e68da301f632340a584d105362ed2036c03d000237dc6344065806a00f402780191b32001c032806d0106369c5e84083806a00f400080831b4e30a2041c3b506fe020c6f285bd18662e842cb820d0945020e01e80830806052c0f58c34810700d422a8029076a001c2b181f31bee30cc5d08597094601643b081d301f608fc70c406d806a00f46d38c2a80cb00f400083b5009e001c0ec806517be322c634859709460dfc1d68bb51aaa1d0c0368c8280cb076401e8001076a013c01f800700ca06cc3a587430fca01c42cb84a31fd62f7400e8be080e300d400381b30e8e1d0c0148be900b240147cf872f054a165409f8de880cb00f4000804f00ca31cc5de814b195501960ec8151007a00041da80070b2e01945d78bdd04663e7c635874300db037c02340658b2e00f40038065172a052c5f54065876a00f401f80071f3e1f7c3a1801d0312011a027c035007a00646cc803f000e2f8c64e8c85066201241558c9b18da0ed42cb8da7185a076402780559aae01a2027c0190e961d0c3f2872d003a11446474049806a080c01ec04f006a001c0248190801f13341db83fb14be0d2c27d850b0016003c6bd80511f5e089a003c03d00aa001c0208065019e00d2003c03500d20154003806d044601c401a803d02fa01b61388034807b00d401e8103041e01b2039cc910a0a320a036c035007a040c6cd806900aa001c03680719952325c65281ed195501b639a803c80cf333c01a4055806a0154036803d030e01a4033803f01ea3c4400c8d990206001c64b8c9f186a0ecc22581d5013e083c654406d806a39b401e4067806a1ffc01e4055806a088c01e4033890600ca027ce010069012e7318034807b3034003c035000e132c01e810301da359a01ec007099600f45fe83fb044202e401a803d17fa001c02586d30d9a00fc0278379034612747458f00809f00d40c88035000e118401e8bfd076e024a01ec00700961b4c366803d007e2bd460480551bda300401a81a31bf23192025c03d000e11840258bfd009e189402a404f807a001c230804b17fa00fc265807100ce015401a83c90d3631947bb8f710a6a00c40da804e80cf001c230804b17fa00f46048ded1801012e1fd83b71b7d00f600384cb08c200fc31183bb02b20fbc36a80cd033a3dfc0e983db07f6138c06a834317f9001e01a800700ce00d40038271006a00fc00c8103045a03d413a8e4d0429001e01a800700961874311806d0032040c788832309a204e406a80eb00d200f46388c931942329c6448091177501b60258623000e01965fe805585163022025c00700aa2ff40258c030942301c5f8837702ba01a2025c04b00aa30243ee803480ab00d40258007007e040c788832309a204e4032900b0106262409d80eb1d4e07ec11481d303c6324c6388fab1775012e01a800700961ffc1458bfc8097001c03280550095019601a803f02060c8c268900b00da262478a40559c4a2ff2025cc6f00020a2a003c04b013a01cc0518055000e00d202ac035009602747938072800f082c01a806503fe0f3c038803f00aa0c7c115803503fe01041e781a105263ba43998053010a30245cd8c07000e2fc202ac03508b20152051c035009602740398071007e07f2032c03504de1ff40328176813b00d401f810306461344805898902763a9c0fd806d045208ac029802502da0e4c1a88433069901ce0398c09180e3ad46054073806a012c038803f00e6064401a83b907920de41088413083a084c1a44073806a012c03883b900e600fc04e83c906f208447808419082604ac1098de70692333c2358401022a14e4027409d832200d2039c0730069012e01a861d009601ce00c8f6d0321012e311861d0c1201a40258f9d00e63022025c0690c3a18240c3804b007a01ce6018df1181500f601a861d0c12040c788832309a204ec01e8bb71922325464186ad046100f601e844b1be2327201ec035020600d4805803f1be200f45a280031f623a9a025c0350c4618746498ca7194230247888c8900961ffc6184071806a09340a780a7168901b601a81fb06323f72027c27b19fe1a7c729402b806a00ac089804e806b028c5b4806d16fa00d411c8b86806b2d6c5c180b1170601a40398b8700e22e140ed806d16fa0edc1da859716b62dfc56984cf1d5e2d6406e825b0e961d0c3f28f9f16f6007424e8b8109c600d2039c06d07f62df2038c071170d001e275800700d101c65b48ecb00da2df40388b8100822e0c7128b7116b60c8c30e84cf16c60694275828900d2) (ReplayFast.packedGroup 6 0x1c40248019009a1154006806f076a00740ec8013003e00b41c88e8d0079007e26e8070803b0ed4038800d00de165c2d98049003201341e1801100a6128c6a1805d066203ec3a5802d0e9a028c0f3810300ae0dec30485f101810036038804900320134008805300aa00fc0208083003a01b400f83b5001a022c022400d876e021405880ed08c20a1c13e8285001a018c1a884910b5200ca00ec041010600440298049003201341d8801d008a022c00fc041010603bc07c401d809202140058078802b14140164011803e012400a80a9002200d400a802106fa02dc20c8413015614bc29a803f0192187c00e4021802a006401081a9009e015a010c0b3080601c200ecd5f0076395a00ac015016601c400e80f3003f0044016401d802200b42018023000e00141bc80c1069e33dc02840158092004400a8c6300590056008802d002a01a4003800500a2027c07580d500e200640208011006a00fc01e80c906ee05740098097100e0784017824b0d3e0c847488184802b0074038801509de02d40088035011e08d411e801f0042092c046805b013a343a00fc03d06ee017c0098c3917b10076020801f003a032200fc011010e01f4016800500e6147400f4073800a001c06380c0803b004401a803f005a019c0258d790086024200ac04901e2026400887ab00590046024801d00e20054363808300220054363801900e6015c304814b020601a47ce81890042076c12d80890e961d0c3a486c30fca33646738d5b03860e2c1b783590a4a034a039c01d002a006403986c718e901ce63a8057080607ac0394089802201b200ec0c9016a004419d80b309de00641a980411b320dcc00a80210052134404480a70702111c21f869f0816026c00e83570f5a1e841a084e304a5029e00a8021016a1344781877702090226059801500220cec277801906a601046cc837300420f6c19f879f19b2051c0538089019614240c540cb816601041a980ce814f02cc29280b50082008469a80cf09a2010400c85090c3e1a6c09b858d064206ac02a80910269004600a80f10022026603880b301920ffc5d540118132004200ac2330029026611d8235040d00560148015013201b403883ab016601040834099802a01b400980710166010403780b501920dcc0348c3901d209b40d3874307b6336472e8ec080f33c24007401580320d4c04c803d00da004c026837507660efc00a80830082033c7ce8359008a1eb406f874500f1005601e80130b661f040378f090b5a029c00a80cc8133052c064401d8132007201ac24d0069022e0458034804f032c01a40018002009a084c2110069041e0008298820b048c01a41038002086a07cc001183103de000812c81eb05ac01a40f3860200d2030c061006903be11b803480af000402b40e39fb600d202fc00100bd0376077803481a704c401a40d180023f22067c00102e503360008ff68193000462640c19e0200d204bc097006902e65ce8034816f2d9c01a40b3806a000409940b19fea00d2055cc65006902a67b98034814f35dc01a40a39ab200d204fc125006902766e380348127000408f40919aa200d2028c051006902161e780348107000462440738002034a038c001187d01be0008c4a80db0004621406b80022c42032c001161901560008b1280a700045d1404f800218aa026c001188901260008bf2808b00045e94043840200d201ec001188d00be1028034805b0004620401d800206fa00bc0010375004e0008c1c801f014c01a400b820600d2003c3c9006900160178034800300d401e803f024e00d47008069000e00045f4800f192a037c01e8019193a1154002800b04da1d0c66a8012801f00d40008c8b00520cc40038be9007a006464e8455001600140a88233177a060c00b400180160014000803f000e003c00e8ae717be00a40cc8bdd005a38dc5f5402d800e007400280010016003c5ef802d172a14143d68745007a00fc5f08e0903a609245f5402d8a0a1eb43a2800702a200f4119810717c1007600e80dd00d1007601a8005001600fc00e824d005a0ecc1d78c8318d238dc646402d807a0064642845500261d743a48054803b0014000800b001e14143d6874500aa0004002800b001e14143d68759070a004e01a8d7d041e0a94060400f807e2ce464383310052003c6a78eff1c6e3292007c03502a2003c0038be5007a006464c845500262ee400bc0590215004e0a8800f007a001c5f282331922004c3a18054802700d40038be519aa35f40f7820e801f001c5f2803d0306037c5dc82331921002e0028151000200f400c8d99000e003c0058ca117ca326464383b50b2e076422a83310d06013425187ad01be2ee41198072801700d4007800502a200f400c8d99000e069400b8c9b17ce322422a80290332141463887ad0eb200741d48013008601141198bbb00d209046a2806b01f6002c76c401d8a0a1eb43a2800700aa2f9a00bc1a5000e0ed43e0860b0b2e07642758c8517be170403784550ec5003e01a800502a200f400c8d99000e2fa464e8c8b194e115419883b503b201c45de8233195613440164005806a00f40028da7186500160078005000200f400c8007002e30c45e88c2d185630bc22a8390802f00d46d3803c801f00d4002803d076a003a002c0350fba00d401e80f90c4630d2000c035007a))) (q (q (ReplayFast.packedGroup 5 0x1640c1804100de0194035832f0e861d1c66a8cd91f3e114c0008cf9017e3e84791859d1c220d0407e80ff081a14ac3328167028a097c0348153015a0362002c04b001a011400a804d001202cc020806f0786001c008805303060eec1d7832f000a06cc03380fb0ec2165403f845f050230e40094005801202cc0088053001a011400a804d0092133422a8005000e01640c183bb075e01040378055065e00fc3a1874719aa0eb467c80bf0186165407d82a500fe117c22e8807005e010c00980dd1c8200f401880ab031a05bc29786a10fae3bc200ac007001202cc1dd8041007e0064013801b00960f04071400d801202cc230800d000e0202006c0090166010400880530092006400580b9016203b40268e4d013613340c1895c801301c40248009008a003439a806c801b01c40248009008a004402980e50766007c023874919ce1d1c6d1874319b21d2c3b58069001a03242688019009a112c00e8083077201bc02a803f01ea169c0098241002e000c0b0802107b6296c1a4803d06f20052010c0e50022031402f8076802f03941d980110d5211ec36083db006e296c02f80171451007e038801d0106015401f8c3901ea004a00ec049003a01b400685b300de006402b86091d650076038804900121cd40224009801a012400c800902060024041801d00e2003400f837f00da002404183b100de165c0248019009a0f0c008805300aa00fc0e980f9004a3dec28783db017a036c0a48181039e08f41528f371ba61d3a004c0710022014c00f806d01b6012400c804d08aa015401f85b30772002428380f714b6039c1ed80c50191002600f806d0022014c02c800d00de00f401081d3004600b419880290a0a1eb43ac80090b4e01ea011c02103a601c41dc800d003e02ec024801900aa00fc003837902120304209812b014207242ee402180e200f400f806d0766003405d806f00920064026801100a638246a1874301f63364282802d000e0de405182170181007e0388055007e0edc00f80830042001c01184ff0a22025432580ae8047008424e8070804301c40248019009a115400f8083004200f4011801100a6035c02c800d00de00b419880290a0a1eb43a28759001206cc05f80c3070e03f407f82a51d3204fc006806f007a012401685050f621d340678019009a0f0c008805300ca01ac009805f002e04040a080ad03d200e42f984cd2002127c520402380e2007c0418055007e074c011802d000e020405285a7010233ec049402383a6007c041801100a6012406b8019009a115402c800d00de0cc40148021007a14143d687590012030c09f82a51db900867b28070803f) (ReplayFast.packedGroup 2 0x3ec005804500b238ac03a8da0800b002405983af0022014c02a800d000a034401680290092006402680070366074c000879f0682138c61c8061002500060228455005a004402980590012060c1d78cd51f3e000406185951c35001e0068045001202cc0088053075e0014068802d0092006402684550052)) (q (ReplayFast.packedGroup 1 0x3940248019009a112c00380d1005a3eac72d8121005203240e9879f00060004005802b01c202740074007809200240088053000a01b407283e100ce) (ReplayFast.packedGroup 0 0x4803f00220154029800500da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24517 : (runProg 6 (evenMask 217) (s24517,get4 s24517 0) p24517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h64 h68 h70 h85 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24517 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1186 85),Z5184,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2157 108),(R (R (R Z7453 u16 16) u40 40) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2855⟩,⟨⟨Z498,Z4272,Z498,Z498⟩,⟨(R u27 Z1396 27),Z5574,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,(R Z7767 u64 64),Z2368,Z2368⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z751,Z4556,Z751,Z751⟩,⟨(R u91 Z1591 91),(R Z6354 u24 24),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2574,Z3292⟩,⟨⟨Z934,Z5087,Z934,Z934⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R (R Z7148 u7 7) u40 40) u104 104),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2685,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1242,Z5323,Z1242,Z1242⟩,⟨(R u108 Z2253 108),(R Z7509 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z2898⟩,⟨⟨(R u91 Z554 91),Z4340,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z5758,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2395,(R (R Z7812 u40 40) u104 104),Z2395,Z2395⟩,(R u108 Z3098 108)⟩,⟨⟨Z804,Z4632,Z804,Z804⟩,⟨Z1651,(R Z6512 u94 94),Z1651,Z1651⟩,Z2592,Z3312⟩,⟨⟨Z989,Z5107,Z989,Z989⟩,⟨(R u101 Z1898 101),(R (R Z7207 u40 40) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u101 Z2729 101),Z3633⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z4116,(R u8 (R u6 Z261 6) 8),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1324,Z5398,Z1324,Z1324⟩,⟨(R u108 Z2272 108),(R (R (R Z7652 u24 24) u40 40) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z642 u5 5),Z4420,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1506,Z5850,Z1506,Z1506⟩,(R u108 Z2462 108),Z3158⟩,⟨⟨(R u1 Z833 1),Z4712,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R Z1735 u2 2),(R (R Z6620 u40 40) u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2644,Z3359⟩,⟨⟨(R Z1041 u68 68),Z5136,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1970 37),Z7280,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2776,Z3713⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4184,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1378 91),Z5451,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z7709 u40 40) u94 94) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z681,Z4488,Z681,Z681⟩,⟨Z1526,Z6228,Z1526,Z1526⟩,Z2537,Z3211⟩,⟨⟨(R Z908 u2 2),Z5067,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1800,(R Z7085 u7 7),Z1800,Z1800⟩,Z2660,Z3449⟩,⟨⟨(R u85 Z1128 85),Z5164,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2135,(R (R Z7371 u40 40) u104 104),Z2135,Z2135⟩,Z2806,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3862,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u85 Z1190 85),Z5189,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2168,(R (R (R Z7465 u16 16) u40 40) u104 104),Z2168,Z2168⟩,Z2859⟩,⟨⟨Z504,Z4288,Z504,Z504⟩,⟨(R u27 Z1400 27),Z5606,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R (R Z7773 u40 40) u104 104),Z2376,Z2376⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z755,Z4576,Z755,Z755⟩,⟨(R u91 Z1598 91),(R Z6454 u24 24),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2580,Z3299⟩,⟨⟨(R u27 Z945 27),Z5091,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z7158 u7 7),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2693,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4052,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1251 u72 72),Z5345,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2258 108),(R (R Z7523 u40 40) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z2908 u104 104)⟩,⟨⟨Z560,Z4364,Z560,Z560⟩,⟨(R Z1469 u21 21),Z5775,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2425,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2425,Z2425⟩,(R u57 Z3111 57)⟩,⟨⟨Z810,Z4660,Z810,Z810⟩,⟨(R Z1655 u94 94),Z6548,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2606,Z3316⟩,⟨⟨Z1016,Z5113,Z1016,Z1016⟩,⟨Z1905,(R (R (R Z7240 u40 40) u94 94) u104 104),Z1905,Z1905⟩,(R u101 Z2738 101),Z3641⟩⟩,⟨⟨⟨Z343,Z4136,Z343,Z343⟩,⟨Z1331,Z5405,Z1331,Z1331⟩,⟨Z2276,(R (R (R Z7664 u24 24) u40 40) u104 104),Z2276,Z2276⟩,(R u121 Z2939 121)⟩,⟨⟨Z660,Z4436,Z660,Z660⟩,⟨Z1510,Z5860,Z1510,Z1510⟩,Z2471,Z3183⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4728,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1759,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1759,Z1759⟩,Z2648,Z3376⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5150,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1997 101),(R (R (R Z7299 u16 16) u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2790,Z3722⟩⟩,⟨⟨⟨Z462,Z4200,Z462,Z462⟩,⟨(R u91 Z1382 91),Z5479,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),(R (R Z7733 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u6 Z691 6),Z4504,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1559 27),Z6272,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2553,Z3239⟩,⟨⟨Z918,Z5072,Z918,Z918⟩,⟨Z1814,(R (R (R (R Z7110 u7 7) u24 24) u40 40) u104 104),Z1814,Z1814⟩,Z2664,Z3491⟩,⟨⟨(R (R (R Z1169 u7 7) u21 21) u24 24),Z5172,(R (R (R Z1169 u7 7) u21 21) u24 24),(R (R (R Z1169 u7 7) u21 21) u24 24)⟩,⟨(R Z2139 u44 44),(R (R Z7375 u40 40) u104 104),(R Z2139 u44 44),(R Z2139 u44 44)⟩,Z2815,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1228,Z5214,Z1228,Z1228⟩,⟨(R u108 Z2197 108),(R Z7479 u16 16),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R (R (R Z2885 u24 24) u40 40) u64 64)⟩,⟨⟨Z509,Z4304,Z509,Z509⟩,⟨(R u91 Z1421 91),Z5678,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,(R (R Z7804 u40 40) u104 104),Z2380,Z2380⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z760,Z4596,Z760,Z760⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z6463 u24 24) u40 40) u104 104),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2584,Z3303⟩,⟨⟨(R u91 Z970 91),Z5096,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z7167 u7 7),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2698,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5376,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z7543 u40 40) u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u108 Z598 108),Z4384,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u85 Z1488 85),Z5783,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2431,(R Z7839 u64 64),Z2431,Z2431⟩,(R u121 Z3132 121)⟩,⟨⟨Z822,Z4680,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6596,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2626,Z3326⟩,⟨⟨Z1028,Z5127,Z1028,Z1028⟩,⟨(R u37 Z1913 37),Z7251,(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u101 (R u85 Z2746 85) 101),Z3649⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4152,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1355 u94 94),Z5409,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2285 37),(R Z7680 u24 24),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z669 u69 69),Z4452,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1514,(R (R (R Z6137 u7 7) u40 40) u104 104),Z1514,Z1514⟩,(R u108 Z2480 108),Z3195⟩,⟨⟨Z883,Z5057,Z883,Z883⟩,⟨Z1763,Z6692,Z1763,Z1763⟩,Z2652,Z3413⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5154,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z2009 u104 104),(R (R Z7312 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2797,Z3762⟩⟩,⟨⟨⟨Z478,Z4228,Z478,Z478⟩,⟨(R u91 Z1388 91),Z5494,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z7745 u40 40) u104 104),Z2339,Z2339⟩,(R u121 Z2977 121)⟩,⟨⟨Z710,Z4520,Z710,Z710⟩,⟨(R u27 Z1566 27),(R (R (R Z6318 u16 16) u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2559,Z3247⟩,⟨⟨Z925,Z5078,Z925,Z925⟩,⟨Z1821,(R (R (R Z7129 u7 7) u40 40) u104 104),Z1821,Z1821⟩,Z2668,Z3510⟩,⟨⟨(R u85 Z1176 85),Z5176,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2144 108),(R (R (R Z7403 u16 16) u40 40) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z2829,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1234,Z5296,Z1234,Z1234⟩,⟨(R u108 Z2205 108),(R (R Z7501 u24 24) u94 94),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z2890⟩,⟨⟨(R u91 Z544 91),Z4320,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1425 91),Z5695,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2385,(R (R Z7808 u40 40) u104 104),Z2385,Z2385⟩,(R u108 Z3092 108)⟩,⟨⟨Z771,Z4612,Z771,Z771⟩,⟨Z1641,(R Z6488 u24 24),Z1641,Z1641⟩,Z2588,Z3308⟩,⟨⟨(R u91 Z979 91),Z5100,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),(R (R Z7191 u16 16) u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u37 Z2706 37),Z3617⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z4096,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5380,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2268 108),(R Z7563 u64 64),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z612 u68 68),Z4400,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1502,Z5821,Z1502,Z1502⟩,⟨Z2435,(R Z7850 u64 64),Z2435,Z2435⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z827 u72 72),Z4696,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6616 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2636,Z3341⟩,⟨⟨Z1037,Z5132,Z1037,Z1037⟩,⟨(R u101 Z1937 101),(R (R Z7268 u40 40) u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2768,Z3665⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z5432,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2296 37),(R Z7701 u94 94),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z677,Z4468,Z677,Z677⟩,⟨Z1519,(R Z6160 u7 7),Z1519,Z1519⟩,(R u121 Z2519 121),(R Z3206 u94 94)⟩,⟨⟨Z898,Z5063,Z898,Z898⟩,⟨Z1788,(R (R (R Z7060 u7 7) u40 40) u104 104),Z1788,Z1788⟩,Z2656,Z3443⟩,⟨⟨(R u6 Z1114 6),Z5159,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2112,(R Z7347 u94 94),Z2112,Z2112⟩,Z2802,Z3784⟩⟩,⟨⟨⟨(R Z485 u2 2),Z4256,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u91 Z1392 91),Z5503,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z7758 u64 64),Z2348,Z2348⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4536,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1584 91),(R Z6332 u16 16),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2568,Z3260⟩,⟨⟨Z930,Z5083,Z930,Z930⟩,⟨(R u108 Z1846 108),(R Z7135 u7 7),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2677,Z3538⟩,⟨⟨Z1181,Z5180,Z1181,Z1181⟩,⟨Z2150,(R (R Z7440 u16 16) u94 94),Z2150,Z2150⟩,Z2845,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1187 85),Z5185,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2158 108),(R (R (R Z7462 u16 16) u40 40) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z2856⟩,⟨⟨Z499,Z4276,Z499,Z499⟩,⟨(R u27 Z1397 27),Z5581,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2369,(R (R Z7770 u40 40) u104 104),Z2369,Z2369⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z752,Z4564,Z752,Z752⟩,⟨(R u91 Z1592 91),(R Z6358 u94 94),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2577,Z3293⟩,⟨⟨Z935,Z5088,Z935,Z935⟩,⟨(R u37 Z1874 37),(R (R (R Z7149 u7 7) u40 40) u104 104),(R u37 Z1874 37),(R u37 Z1874 37)⟩,Z2687,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1245,Z5324,Z1245,Z1245⟩,⟨(R u108 Z2254 108),(R Z7510 u24 24),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z2900⟩,⟨⟨(R u91 Z555 91),Z4348,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1446,Z5771,Z1446,Z1446⟩,⟨Z2398,(R (R Z7813 u40 40) u104 104),Z2398,Z2398⟩,Z3100⟩,⟨⟨Z806,Z4640,Z806,Z806⟩,⟨Z1652,(R Z6520 u94 94),Z1652,Z1652⟩,Z2593,Z3313⟩,⟨⟨(R u4 Z999 4),Z5108,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u101 Z1899 101),(R (R (R Z7230 u24 24) u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u101 Z2732 101),Z3635⟩⟩,⟨⟨⟨(R u8 (R u6 Z262 6) 8),Z4120,(R u8 (R u6 Z262 6) 8),(R u8 (R u6 Z262 6) 8)⟩,⟨Z1325,Z5401,Z1325,Z1325⟩,⟨(R u108 Z2273 108),(R (R (R Z7661 u24 24) u40 40) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z643 u5 5),Z4424,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1507,Z5853,Z1507,Z1507⟩,Z2465,Z3178⟩,⟨⟨(R u1 Z840 1),Z4716,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1737 u2 2),(R (R Z6622 u40 40) u104 104),(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z2645,Z3372⟩,⟨⟨(R u85 Z1070 85),Z5137,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1972 37),(R Z7282 u64 64),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2777,Z3716⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4188,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z5452,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z7710 u40 40) u94 94) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u6 Z688 6),Z4492,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1553,(R Z6252 u94 94),Z1553,Z1553⟩,Z2541,(R Z3233 u64 64)⟩,⟨⟨(R Z909 u2 2),Z5069,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1801,(R (R (R Z7087 u7 7) u40 40) u104 104),Z1801,Z1801⟩,Z2661,Z3483⟩,⟨⟨Z1134,Z5165,Z1134,Z1134⟩,⟨Z2136,(R (R Z7372 u40 40) u104 104),Z2136,Z2136⟩,Z2807,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1193,Z5190,Z1193,Z1193⟩,⟨Z2170,(R (R (R Z7466 u16 16) u40 40) u104 104),Z2170,Z2170⟩,Z2860⟩,⟨⟨Z506,Z4292,Z506,Z506⟩,⟨(R u27 Z1401 27),Z5611,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R (R Z7774 u40 40) u104 104),Z2377,Z2377⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z757,Z4580,Z757,Z757⟩,⟨Z1606,(R Z6456 u24 24),Z1606,Z1606⟩,Z2581,Z3300⟩,⟨⟨(R u27 Z954 27),Z5092,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),(R Z7160 u7 7),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2694,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1252 u72 72),Z5357,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2259 108),(R (R Z7531 u40 40) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R Z2909 u104 104)⟩,⟨⟨Z565,Z4368,Z565,Z565⟩,⟨Z1470,Z5776,Z1470,Z1470⟩,⟨Z2427,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2427,Z2427⟩,(R u57 Z3112 57)⟩,⟨⟨Z813,Z4664,Z813,Z813⟩,⟨(R Z1656 u94 94),Z6564,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2613,Z3317⟩,⟨⟨Z1019,Z5114,Z1019,Z1019⟩,⟨(R u37 Z1910 37),(R Z7242 u94 94),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u101 Z2740 101),Z3642⟩⟩,⟨⟨⟨Z345,Z4140,Z345,Z345⟩,⟨Z1347,Z5406,Z1347,Z1347⟩,⟨(R u37 Z2278 37),(R (R (R Z7665 u24 24) u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z665 u69 69),Z4440,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1511,Z5861,Z1511,Z1511⟩,(R u108 Z2473 108),Z3186⟩,⟨⟨(R u65 Z866 65),Z4732,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1760,Z6660,Z1760,Z1760⟩,Z2649,Z3378⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5151,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z7301 u16 16),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2794,Z3746⟩⟩,⟨⟨⟨Z471,Z4204,Z471,Z471⟩,⟨(R u91 Z1383 91),Z5481,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),(R (R Z7742 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z698,Z4508,Z698,Z698⟩,⟨(R u27 Z1560 27),(R (R Z6308 u16 16) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2554,Z3240⟩,⟨⟨Z920,Z5073,Z920,Z920⟩,⟨Z1815,(R (R Z7112 u7 7) u24 24),Z1815,Z1815⟩,Z2665,Z3495⟩,⟨⟨(R (R Z1170 u21 21) u24 24),Z5173,(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R Z2140 u44 44),(R (R (R Z7376 u40 40) u64 64) u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2819,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,Z5215,Z1229,Z1229⟩,⟨(R u108 Z2198 108),(R (R Z7482 u16 16) u64 64),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2886⟩,⟨⟨Z510,Z4308,Z510,Z510⟩,⟨(R u91 Z1422 91),Z5691,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,(R (R Z7805 u40 40) u104 104),Z2381,Z2381⟩,(R Z3076 u44 44)⟩,⟨⟨Z761,Z4600,Z761,Z761⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z6464 u24 24) u40 40) u104 104),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,Z2585,Z3304⟩,⟨⟨(R u91 Z971 91),Z5097,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),(R Z7177 u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2699,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5377,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2264 108),(R (R Z7544 u40 40) u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z603,Z4388,Z603,Z603⟩,⟨(R u85 Z1493 85),Z5803,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,(R Z7841 u64 64),Z2432,Z2432⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z824 u72 72),Z4684,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6606 u40 40) u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2627,Z3327⟩,⟨⟨Z1030,Z5128,Z1030,Z1030⟩,⟨(R u37 (R u6 Z1914 6) 37),Z7253,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,Z2753,Z3651⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4156,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1356 u94 94),Z5410,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u37 Z2290 37),(R (R (R Z7689 u40 40) u94 94) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z670 u69 69),Z4456,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1515,(R (R (R Z6138 u7 7) u40 40) u104 104),Z1515,Z1515⟩,(R Z2485 u104 104),Z3196⟩,⟨⟨Z887,Z5058,Z887,Z887⟩,⟨Z1765,(R (R Z7038 u7 7) u16 16),Z1765,Z1765⟩,Z2653,Z3415⟩,⟨⟨Z1095,Z5155,Z1095,Z1095⟩,⟨(R u57 Z2067 57),(R (R (R Z7335 u24 24) u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2798,Z3763⟩⟩,⟨⟨⟨(R Z480 u2 2),Z4236,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u91 Z1389 91),Z5496,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,(R (R Z7746 u40 40) u104 104),Z2341,Z2341⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4524,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1571 27),(R (R (R Z6319 u16 16) u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2560,Z3251⟩,⟨⟨Z926,Z5079,Z926,Z926⟩,⟨(R u4 Z1822 4),(R Z7131 u7 7),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2670,Z3512⟩,⟨⟨(R u85 Z1177 85),Z5177,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2145 108),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z2832,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z5299,Z1236,Z1236⟩,⟨Z2222,(R Z7502 u24 24),Z2222,Z2222⟩,Z2892⟩,⟨⟨(R u91 Z546 91),Z4328,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1426 91),Z5700,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R (R Z7809 u40 40) u104 104),Z2388,Z2388⟩,(R u108 Z3095 108)⟩,⟨⟨Z773,Z4616,Z773,Z773⟩,⟨Z1642,(R Z6496 u94 94),Z1642,Z1642⟩,Z2589,Z3309⟩,⟨⟨(R u91 Z980 91),Z5101,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R (R (R Z7194 u16 16) u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u37 Z2708 37),Z3619⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z4104,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5384,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2269 108),(R (R (R (R Z7635 u24 24) u40 40) u94 94) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2930 121)⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨Z1503,Z5824,Z1503,Z1503⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),(R u121 Z3144 121)⟩,⟨⟨(R Z828 u72 72),Z4700,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1712,(R (R Z6617 u40 40) u104 104),Z1712,Z1712⟩,Z2639,Z3351⟩,⟨⟨(R Z1038 u68 68),Z5133,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1939 101),(R (R Z7269 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2771,Z3668⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1372 27),Z5438,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),(R (R (R Z7706 u40 40) u94 94) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z678,Z4472,Z678,Z678⟩,⟨Z1520,(R Z6176 u16 16),Z1520,Z1520⟩,(R u121 Z2523 121),(R Z3208 u94 94)⟩,⟨⟨Z901,Z5064,Z901,Z901⟩,⟨Z1791,(R (R (R (R Z7074 u7 7) u16 16) u40 40) u104 104),Z1791,Z1791⟩,Z2657,Z3445⟩,⟨⟨(R u6 Z1115 6),Z5161,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z2117,(R Z7350 u94 94),Z2117,Z2117⟩,Z2803,Z3787⟩⟩,⟨⟨⟨Z488,Z4260,Z488,Z488⟩,⟨(R u91 Z1393 91),Z5506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2351,(R Z7762 u64 64),Z2351,Z2351⟩,(R u121 Z2982 121)⟩,⟨⟨Z724,Z4540,Z724,Z724⟩,⟨(R u91 Z1585 91),(R Z6336 u16 16),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2570,Z3262⟩,⟨⟨Z931,Z5084,Z931,Z931⟩,⟨Z1847,(R (R (R Z7137 u7 7) u40 40) u104 104),Z1847,Z1847⟩,Z2680,Z3539⟩,⟨⟨Z1182,Z5181,Z1182,Z1182⟩,⟨(R u108 Z2154 108),(R (R Z7441 u16 16) u94 94),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2850,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1188 85),Z5187,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2160,(R (R (R Z7463 u16 16) u40 40) u104 104),Z2160,Z2160⟩,Z2857⟩,⟨⟨Z501,Z4280,Z501,Z501⟩,⟨(R u27 Z1398 27),Z5587,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,(R (R Z7771 u40 40) u104 104),Z2371,Z2371⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z753,Z4568,Z753,Z753⟩,⟨(R u91 Z1596 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2578,Z3294⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨(R u37 Z1875 37),(R (R (R Z7150 u7 7) u40 40) u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z2688,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1248 u72 72),Z5325,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2256 108),(R Z7512 u94 94),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z2903⟩,⟨⟨(R u91 Z557 91),Z4356,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1447,Z5772,Z1447,Z1447⟩,⟨Z2401,(R (R (R Z7814 u40 40) u64 64) u104 104),Z2401,Z2401⟩,Z3105⟩,⟨⟨Z807,Z4652,Z807,Z807⟩,⟨(R Z1653 u94 94),(R Z6528 u94 94),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2594,Z3314⟩,⟨⟨(R u4 Z1005 4),Z5109,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1901 101),(R Z7232 u24 24),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2734 101),Z3637⟩⟩,⟨⟨⟨(R u8 (R u6 Z263 6) 8),Z4128,(R u8 (R u6 Z263 6) 8),(R u8 (R u6 Z263 6) 8)⟩,⟨Z1329,Z5403,Z1329,Z1329⟩,⟨(R u108 Z2274 108),(R (R (R Z7662 u24 24) u40 40) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨Z1508,Z5854,Z1508,Z1508⟩,(R u108 Z2467 108),(R Z3180 u64 64)⟩,⟨⟨(R Z852 u21 21),Z4720,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1751,(R (R Z6624 u40 40) u104 104),Z1751,Z1751⟩,Z2646,Z3373⟩,⟨⟨(R u85 Z1073 85),Z5148,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1995 101),(R Z7286 u64 64),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2778,Z3718⟩⟩,⟨⟨⟨Z455,Z4192,Z455,Z455⟩,⟨(R u91 Z1380 91),Z5462,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),(R (R (R (R Z7711 u40 40) u64 64) u94 94) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u6 Z689 6),Z4496,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u27 Z1554 27),(R (R Z6262 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2548,(R Z3234 u64 64)⟩,⟨⟨Z911,Z5070,Z911,Z911⟩,⟨Z1812,(R Z7091 u7 7),Z1812,Z1812⟩,Z2662,Z3488⟩,⟨⟨(R (R Z1147 u70 70) u94 94),Z5169,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2137,(R (R Z7373 u40 40) u104 104),Z2137,Z2137⟩,Z2811,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1194,Z5191,Z1194,Z1194⟩,⟨Z2181,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u104 104),Z2181,Z2181⟩,(R (R Z2881 u24 24) u64 64)⟩,⟨⟨Z507,Z4296,Z507,Z507⟩,⟨(R u27 Z1403 27),Z5661,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2378,Z2378⟩,Z3052⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z6461 u24 24) u40 40) u104 104),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,Z2582,Z3301⟩,⟨⟨(R u91 Z964 91),Z5093,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1883 37),(R (R Z7162 u7 7) u64 64),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2695,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1253 u72 72),Z5361,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2260 108),(R (R Z7541 u40 40) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u4 Z579 4),Z4372,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R Z1473 u21 21),Z5779,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2429,(R Z7836 u64 64),Z2429,Z2429⟩,(R u57 Z3117 57)⟩,⟨⟨Z815,Z4672,Z815,Z815⟩,⟨(R Z1658 u94 94),(R (R Z6570 u40 40) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2616,Z3319⟩,⟨⟨Z1022,Z5115,Z1022,Z1022⟩,⟨(R u37 Z1911 37),(R Z7245 u94 94),(R u37 Z1911 37),(R u37 Z1911 37)⟩,(R u101 (R u85 Z2742 85) 101),Z3644⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4144,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1353,Z5407,Z1353,Z1353⟩,⟨(R u37 Z2281 37),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z666 u69 69),Z4444,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1512,Z5863,Z1512,Z1512⟩,(R u108 Z2474 108),Z3187⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4964,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1761,Z6668,Z1761,Z1761⟩,Z2650,Z3380⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5152,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z7303 u16 16),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2795,Z3756⟩⟩,⟨⟨⟨Z472,Z4212,Z472,Z472⟩,⟨(R u91 Z1384 91),Z5487,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R (R Z7743 u40 40) u104 104),Z2325,Z2325⟩,(R u121 Z2974 121)⟩,⟨⟨Z701,Z4512,Z701,Z701⟩,⟨(R u27 Z1564 27),(R Z6312 u16 16),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2557,Z3245⟩,⟨⟨Z922,Z5074,Z922,Z922⟩,⟨Z1817,(R (R (R (R Z7120 u7 7) u40 40) u94 94) u104 104),Z1817,Z1817⟩,Z2666,Z3496⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z5174,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R Z2141 u44 44),Z7383,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z2824,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1231,Z5221,Z1231,Z1231⟩,⟨(R u108 Z2201 108),(R (R Z7485 u16 16) u64 64),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2887⟩,⟨⟨Z511,Z4312,Z511,Z511⟩,⟨(R u91 Z1423 91),Z5693,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R (R Z7806 u40 40) u104 104),Z2382,Z2382⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6478 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,Z2586,Z3305⟩,⟨⟨(R u91 Z973 91),Z5098,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),(R (R Z7180 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2700,Z3615⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4084,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5378,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2265 108),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u108 Z604 108),Z4392,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1496 u94 94),Z5805,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2433,(R Z7845 u64 64),Z2433,Z2433⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z825 u72 72),Z4688,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6610 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2630,Z3328⟩,⟨⟨Z1033,Z5129,Z1033,Z1033⟩,⟨(R u37 (R u6 Z1915 6) 37),(R (R Z7257 u40 40) u104 104),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,Z2764,Z3661⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4160,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1357,Z5412,Z1357,Z1357⟩,⟨(R u37 Z2291 37),(R Z7691 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2946⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨Z1517,(R (R (R Z6139 u7 7) u40 40) u104 104),Z1517,Z1517⟩,(R u57 Z2490 57),Z3198⟩,⟨⟨Z894,Z5059,Z894,Z894⟩,⟨Z1773,(R (R (R Z7045 u7 7) u40 40) u104 104),Z1773,Z1773⟩,Z2654,Z3417⟩,⟨⟨(R u6 Z1112 6),Z5156,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u57 Z2076 57),(R Z7337 u24 24),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2800,Z3776⟩⟩,⟨⟨⟨(R Z481 u2 2),Z4244,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u91 Z1390 91),Z5499,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,(R (R (R Z7747 u40 40) u64 64) u104 104),Z2342,Z2342⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4528,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u27 Z1572 27),(R (R (R Z6320 u16 16) u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2563,Z3257⟩,⟨⟨Z927,Z5081,Z927,Z927⟩,⟨(R u4 Z1828 4),(R Z7133 u7 7),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2674,Z3515⟩,⟨⟨(R u85 Z1178 85),Z5178,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2147 108),(R (R (R (R Z7436 u16 16) u40 40) u94 94) u104 104),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z2839,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1238,Z5321,Z1238,Z1238⟩,⟨(R u108 Z2250 108),(R (R (R Z7504 u24 24) u40 40) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z2894⟩,⟨⟨(R u91 Z548 91),Z4332,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z5705,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R (R Z7810 u40 40) u104 104),Z2389,Z2389⟩,Z3096⟩,⟨⟨Z775,Z4620,Z775,Z775⟩,⟨Z1649,(R (R (R Z6502 u40 40) u94 94) u104 104),Z1649,Z1649⟩,Z2590,Z3310⟩,⟨⟨(R u91 Z982 91),Z5103,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R Z7196 u16 16),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u37 Z2712 37),Z3620⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4108,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨(R u108 Z2270 108),(R (R Z7640 u24 24) u94 94),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z621,Z4412,Z621,Z621⟩,⟨Z1504,Z5839,Z1504,Z1504⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R u121 Z3150 121)⟩,⟨⟨(R Z829 u72 72),Z4704,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1726,(R (R Z6618 u40 40) u104 104),Z1726,Z1726⟩,Z2641,Z3352⟩,⟨⟨(R Z1039 u68 68),Z5134,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1958,(R (R Z7270 u40 40) u104 104),Z1958,Z1958⟩,Z2774,Z3670⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4176,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1374 27),Z5441,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2307 101),(R (R (R Z7707 u40 40) u94 94) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u6 Z679 6),Z4476,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1524,(R (R Z6202 u40 40) u104 104),Z1524,Z1524⟩,(R u121 Z2525 121),(R Z3209 u94 94)⟩,⟨⟨(R Z904 u2 2),Z5065,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1798,(R (R Z7076 u7 7) u16 16),Z1798,Z1798⟩,Z2658,Z3446⟩,⟨⟨(R u85 Z1122 85),Z5162,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2124,(R (R Z7354 u40 40) u104 104),Z2124,Z2124⟩,Z2804,Z3799⟩⟩,⟨⟨⟨Z492,Z4264,Z492,Z492⟩,⟨Z1394,Z5545,Z1394,Z1394⟩,⟨Z2353,Z7764,Z2353,Z2353⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z737,Z4544,Z737,Z737⟩,⟨(R u91 Z1586 91),(R Z6340 u16 16),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2571,Z3263⟩,⟨⟨Z932,Z5085,Z932,Z932⟩,⟨(R u108 Z1852 108),(R (R (R Z7146 u7 7) u40 40) u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2683,Z3540⟩,⟨⟨Z1183,Z5182,Z1183,Z1183⟩,⟨(R u108 Z2155 108),(R (R (R Z7445 u16 16) u40 40) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2853,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u85 Z1189 85),Z5188,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2161,(R (R (R Z7464 u16 16) u40 40) u104 104),Z2161,Z2161⟩,Z2858⟩,⟨⟨Z503,Z4284,Z503,Z503⟩,⟨(R u27 Z1399 27),Z5596,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R (R Z7772 u40 40) u104 104),Z2374,Z2374⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z754,Z4572,Z754,Z754⟩,⟨(R u91 Z1597 91),(R (R Z6372 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2579,Z3297⟩,⟨⟨(R u27 Z941 27),Z5090,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1876 37),(R (R (R (R Z7151 u7 7) u40 40) u64 64) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2689,Z3575⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R Z1250 u72 72),Z5334,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2257 108),(R (R (R Z7514 u40 40) u94 94) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u91 Z558 91),Z4360,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1450,Z5774,Z1450,Z1450⟩,⟨Z2420,(R (R Z7815 u40 40) u104 104),Z2420,Z2420⟩,(R u57 Z3106 57)⟩,⟨⟨Z809,Z4656,Z809,Z809⟩,⟨(R Z1654 u94 94),(R (R Z6538 u40 40) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2600,Z3315⟩,⟨⟨(R Z1011 u24 24),Z5112,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z7238 u94 94),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u101 (R u85 Z2736 85) 101),Z3639⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z4132,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1330,Z5404,Z1330,Z1330⟩,⟨(R u108 Z2275 108),(R (R (R Z7663 u24 24) u40 40) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z656,Z4432,Z656,Z656⟩,⟨Z1509,Z5857,Z1509,Z1509⟩,(R u108 Z2468 108),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1758,(R (R (R Z6626 u40 40) u64 64) u104 104),Z1758,Z1758⟩,Z2647,Z3375⟩,⟨⟨(R u85 Z1079 85),Z5149,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1996 101),(R (R Z7296 u16 16) u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2779,Z3719⟩⟩,⟨⟨⟨Z459,Z4196,Z459,Z459⟩,⟨(R u91 Z1381 91),Z5467,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),(R Z7720 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z690,Z4500,Z690,Z690⟩,⟨(R u27 Z1558 27),(R (R Z6264 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2551,(R Z3236 u64 64)⟩,⟨⟨Z914,Z5071,Z914,Z914⟩,⟨Z1813,(R Z7092 u7 7),Z1813,Z1813⟩,Z2663,Z3489⟩,⟨⟨Z1148,Z5171,Z1148,Z1148⟩,⟨(R Z2138 u44 44),(R (R Z7374 u40 40) u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2813,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R Z2193 u44 44),(R Z7475 u16 16),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R (R (R Z2884 u24 24) u40 40) u64 64)⟩,⟨⟨Z508,Z4300,Z508,Z508⟩,⟨(R u27 Z1404 27),Z5673,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,(R (R Z7803 u40 40) u104 104),Z2379,Z2379⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z759,Z4588,Z759,Z759⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6462 u24 24) u40 40) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2583,Z3302⟩,⟨⟨(R u91 Z967 91),Z5095,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R Z7163 u7 7),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2696,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5375,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z7542 u40 40) u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R Z2911 u104 104)⟩,⟨⟨Z592,Z4380,Z592,Z592⟩,⟨(R u85 Z1487 85),Z5780,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2430,Z7837,Z2430,Z2430⟩,(R u57 Z3118 57)⟩,⟨⟨Z819,Z4676,Z819,Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6572 u40 40) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2623,Z3321⟩,⟨⟨Z1026,Z5116,Z1026,Z1026⟩,⟨(R u37 (R u6 Z1912 6) 37),(R (R Z7249 u40 40) u104 104),(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,(R u101 (R u85 Z2745 85) 101),Z3645⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4148,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1354 u94 94),Z5408,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2284 37),(R Z7675 u24 24),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z668 u69 69),Z4448,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1513,(R (R Z6128 u7 7) u94 94),Z1513,Z1513⟩,Z2477,Z3192⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5015,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1762,Z6676,Z1762,Z1762⟩,Z2651,Z3412⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5153,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z7304 u16 16),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2796,Z3758⟩⟩,⟨⟨⟨Z475,Z4220,Z475,Z475⟩,⟨(R u91 Z1387 91),Z5493,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R (R Z7744 u40 40) u104 104),Z2329,Z2329⟩,(R u121 Z2976 121)⟩,⟨⟨Z704,Z4516,Z704,Z704⟩,⟨(R u27 Z1565 27),(R (R (R Z6317 u16 16) u40 40) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2558,Z3246⟩,⟨⟨Z924,Z5076,Z924,Z924⟩,⟨Z1818,(R (R Z7122 u7 7) u94 94),Z1818,Z1818⟩,Z2667,Z3509⟩,⟨⟨(R u85 Z1175 85),Z5175,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2143 u44 44),Z7385,(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z2827,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,Z5283,Z1232,Z1232⟩,⟨(R u108 Z2203 108),(R (R Z7488 u16 16) u64 64),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z2889⟩,⟨⟨(R u27 Z531 27),Z4319,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z5694,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2383,(R (R (R Z7807 u40 40) u64 64) u104 104),Z2383,Z2383⟩,(R u108 Z3090 108)⟩,⟨⟨Z765,Z4608,Z765,Z765⟩,⟨Z1640,(R Z6482 u24 24),Z1640,Z1640⟩,Z2587,Z3306⟩,⟨⟨(R u91 Z977 91),Z5099,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z7182,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u37 Z2703 37),Z3616⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4088,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5379,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2267 108),Z7562,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u108 Z610 108),Z4396,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1501,Z5814,Z1501,Z1501⟩,⟨Z2434,(R Z7847 u64 64),Z2434,Z2434⟩,(R u121 Z3138 121)⟩,⟨⟨Z826,Z4692,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6614 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2632,Z3339⟩,⟨⟨(R Z1036 u68 68),Z5131,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1936 101),(R (R Z7266 u40 40) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2766,Z3663⟩⟩,⟨⟨⟨Z406,Z4164,Z406,Z406⟩,⟨(R Z1358 u94 94),Z5431,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u37 Z2294 37),(R (R (R Z7697 u40 40) u94 94) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u6 Z676 6),Z4464,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1518,(R (R (R Z6140 u7 7) u40 40) u104 104),Z1518,Z1518⟩,(R u121 Z2516 121),Z3201⟩,⟨⟨Z896,Z5061,Z896,Z896⟩,⟨Z1787,(R Z7047 u7 7),Z1787,Z1787⟩,Z2655,Z3441⟩,⟨⟨Z1113,Z5158,Z1113,Z1113⟩,⟨(R u121 Z2106 121),(R (R (R Z7345 u40 40) u94 94) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2801,Z3780⟩⟩,⟨⟨⟨(R Z484 u2 2),Z4252,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u91 Z1391 91),Z5500,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z7755,Z2345,Z2345⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4532,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u91 Z1580 91),(R Z6328 u16 16),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2565,Z3259⟩,⟨⟨Z929,Z5082,Z929,Z929⟩,⟨(R u4 Z1834 4),(R Z7134 u7 7),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2676,Z3536⟩,⟨⟨Z1180,Z5179,Z1180,Z1180⟩,⟨Z2148,(R (R Z7438 u16 16) u94 94),Z2148,Z2148⟩,Z2841,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1240,Z5322,Z1240,Z1240⟩,⟨(R u108 Z2251 108),(R Z7506 u24 24),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z2896⟩,⟨⟨(R u91 Z550 91),Z4336,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z5711,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R (R (R Z7811 u40 40) u64 64) u104 104),Z2392,Z2392⟩,(R u108 Z3097 108)⟩,⟨⟨Z776,Z4624,Z776,Z776⟩,⟨Z1650,(R (R (R Z6504 u40 40) u94 94) u104 104),Z1650,Z1650⟩,Z2591,Z3311⟩,⟨⟨Z985,Z5106,Z985,Z985⟩,⟨(R u101 Z1896 101),(R Z7198 u16 16),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u37 Z2714 37),Z3632⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z4112,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨Z1319,Z5397,Z1319,Z1319⟩,⟨(R u108 Z2271 108),(R (R (R Z7644 u24 24) u40 40) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z640 u5 5),Z4416,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1505,Z5841,Z1505,Z1505⟩,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z3155⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨(R Z1734 u2 2),(R (R Z6619 u40 40) u104 104),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2642,Z3353⟩,⟨⟨(R Z1040 u68 68),Z5135,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1969 37),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2775,Z3708⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1377 27),Z5443,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),(R (R (R Z7708 u40 40) u94 94) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u6 Z680 6),Z4480,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1525,Z6216,Z1525,Z1525⟩,(R u121 Z2529 121),(R Z3210 u94 94)⟩,⟨⟨(R Z906 u2 2),Z5066,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1799,(R (R Z7078 u7 7) u16 16),Z1799,Z1799⟩,Z2659,Z3447⟩,⟨⟨(R u85 Z1125 85),Z5163,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2126,(R (R Z7362 u40 40) u104 104),Z2126,Z2126⟩,Z2805,Z3810⟩⟩,⟨⟨⟨Z497,Z4268,Z497,Z497⟩,⟨(R u27 Z1395 27),Z5573,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2354,(R Z7765 u64 64),Z2354,Z2354⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z740,Z4552,Z740,Z740⟩,⟨(R u91 Z1590 91),(R Z6344 u16 16),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2573,Z3291⟩,⟨⟨Z933,Z5086,Z933,Z933⟩,⟨(R u108 Z1858 108),(R (R (R Z7147 u7 7) u40 40) u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2684,Z3564⟩,⟨⟨Z1184,Z5183,Z1184,Z1184⟩,⟨(R u108 Z2156 108),(R Z7449 u16 16),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2854,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24517 ok24517)
