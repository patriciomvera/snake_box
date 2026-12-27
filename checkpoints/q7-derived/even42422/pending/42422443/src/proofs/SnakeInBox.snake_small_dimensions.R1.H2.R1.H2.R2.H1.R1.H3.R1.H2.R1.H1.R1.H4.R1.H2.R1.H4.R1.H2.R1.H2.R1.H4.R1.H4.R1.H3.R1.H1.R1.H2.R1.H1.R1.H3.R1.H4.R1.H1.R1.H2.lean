import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s16231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144037459983581280) (lf 57349) (lf 57349)) (node (lf 134702591025301) (lf 1802266) (lf 134702591025301) (lf 134702591025301)) (lf 70925010329689) (lf 13087473688)) (node (node (lf 148437157003279) (lf 9150539907251877609496) (lf 148437157003279) (lf 148437157003279)) (lf 35738221977645) (lf 2007157) (lf 756690508633669660)) (node (node (lf 121508719730837) (lf 12617932860) (lf 121508719730837) (lf 121508719730837)) (lf 1459221260487163908) (lf 17114816735) (lf 878297596391964716)) (node (node (lf 1384489) (lf 1802380) (lf 1384489) (lf 1384489)) (lf 53332287332377) (lf 3375413) (lf 1144021520219095098))) (node (node (node (lf 1597603) (lf 1144050654123114616) (lf 1597603) (lf 1597603)) (node (lf 2023609) (lf 1048608) (lf 2023609) (lf 2023609)) (lf 13134604255219359170596) (lf 13087801408)) (node (node (lf 99516339658901) (lf 7084387480700872769566) (lf 99516339658901) (lf 99516339658901)) (lf 139101174472885) (lf 16980549845) (lf 1035913685531148316)) (node (node (lf 104464276177038) (lf 74768938385416) (lf 104464276177038) (lf 104464276177038)) (lf 14497161414) (lf 3449251) (lf 810743599766863918)) (node (node (lf 1342104577880981547) (lf 93468018163726) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 123709622493337) (lf 3440961) (lf 1144021520621748288))) (node (node (node (lf 2617368583) (lf 109961766567966) (lf 2617368583) (lf 2617368583)) (node (lf 8120705081) (lf 108863060230186) (lf 8120705081) (lf 8120705081)) (lf 57731273269289) (lf 17046790270)) (node (node (lf 14429659287) (lf 8264979113515059462196) (lf 14429659287) (lf 14429659287)) (lf 8523341883) (lf 113643491687329514818043960) (lf 1008913529518686238)) (node (node (lf 10625756967207516225564) (lf 9127657480) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12544308436063486623764) (lf 3227925) (lf 1144021519413788718)) (node (node (lf 11611185293) (lf 738671705970737172) (lf 11611185293) (lf 11611185293)) (lf 1126021967399051474) (lf 3211615) (lf 1144024269602144328))) (node (node (node (lf 9740205152083657170948) (lf 138550948364346) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 67623924883483) (lf 14765490236) (lf 67623924883483) (lf 67623924883483)) (lf 958563) (lf 900827138058944536)) (node (node (lf 119307280490633) (lf 9150593984532266614870) (lf 119307280490633) (lf 119307280490633)) (lf 70922862567473) (lf 1144052860663316666) (lf 864783496760524840)) (node (node (lf 125905692598437) (lf 9395634208) (lf 125905692598437) (lf 125905692598437)) (lf 122610110881991) (lf 3195173) (lf 1135014320561684532)) (node (node (lf 1369121227842879528) (lf 93461307195418) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825498701855) (lf 3375481) (lf 1026938372113596502)))) (node (node (node (node (lf 1106053) (lf 1117018065000661092) (lf 1106053) (lf 1106053)) (node (lf 9002839869819446395028) (lf 8590786586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 123710025212121) (lf 13087522846)) (node (node (lf 1812111379) (lf 7379409283991684235292) (lf 1812111379) (lf 1812111379)) (lf 68723839311901) (lf 8121131061) (lf 878297595318222876)) (node (node (lf 120958896808084) (lf 1466472) (lf 120958896808084) (lf 120958896808084)) (lf 963880284776317062) (lf 70927023841377) (lf 900814492802809900)) (node (node (lf 57727112224777) (lf 666610811921399822) (lf 57727112224777) (lf 57727112224777)) (lf 66526426767385) (lf 3522869) (lf 954870336271843392))) (node (node (node (lf 303109) (lf 86871619387416) (lf 303109) (lf 303109)) (node (lf 1564839) (lf 11006246948) (lf 1564839) (lf 1564839)) (lf 1892455) (lf 14228676692)) (node (node (lf 7822122132367603810436) (lf 8412499016312405999656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100905971885) (lf 16443416757) (lf 1135014318951071772)) (node (node (lf 999903581552427150) (lf 90169080578056) (lf 999903581552427150) (lf 999903581552427150)) (lf 1794187) (lf 3383707) (lf 900815592314437678)) (node (node (lf 837764100167843978) (lf 999877188910448654) (lf 837764100167843978) (lf 837764100167843978)) (lf 123709622395033) (lf 3293509) (lf 963880284506996808))) (node (node (node (lf 11208302727) (lf 125354929586206) (lf 11208302727) (lf 11208302727)) (node (lf 12416622761) (lf 11409358890) (lf 12416622761) (lf 12416622761)) (lf 66527500509225) (lf 756688309610414104)) (node (node (lf 14429708439) (lf 8265006135112823734324) (lf 14429708439) (lf 14429708439)) (lf 12953575583) (lf 1121531563521802424) (lf 1116999920575774750)) (node (node (lf 15235063971) (lf 78074721075214) (lf 15235063971) (lf 15235063971)) (lf 134704738771093) (lf 3490073) (lf 900827139937992756)) (node (node (lf 26941189349391) (lf 738671709728833556) (lf 26941189349391) (lf 26941189349391)) (lf 139103322218709) (lf 3359079) (lf 1008922877850550356))) (node (node (node (lf 900812293645844612) (lf 139651399532616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1126004373065261234) (lf 13288407110) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 811059) (lf 1008889888743620632)) (node (node (lf 32437673631771) (lf 806234502379896840) (lf 32437673631771) (lf 32437673631771)) (lf 96718788228421268288241696) (lf 1711438235534573628) (lf 954855489308098600)) (node (node (lf 8412526040113757855906) (lf 11007000612) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9076798002144061571222) (lf 3375401) (lf 900822189384204346)) (node (node (lf 434227) (lf 118753161642010) (lf 434227) (lf 434227)) (lf 123710025195679) (lf 3473785) (lf 1135024763170685014)))) (node (node (node (node (lf 1597573) (lf 1144039662764933220) (lf 1597573) (lf 1597573)) (node (lf 516119) (lf 999892582073188384) (lf 516119) (lf 516119)) (lf 1859683) (lf 13087637548)) (node (node (lf 29138736029715) (lf 9297969746852769595420) (lf 29138736029715) (lf 29138736029715)) (lf 106115557187757) (lf 7852564565) (lf 900805696709787676)) (node (node (lf 18144022454287) (lf 5460875831733246869512) (lf 18144022454287) (lf 18144022454287)) (lf 5973286983) (lf 70927023611969) (lf 963877534184423468)) (node (node (lf 101716168319113) (lf 78068547010574) (lf 101716168319113) (lf 101716168319113)) (lf 119311441764505) (lf 3473719) (lf 1026926277485690944))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361316282518) (lf 108862657576996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504007367) (lf 15033983072)) (node (node (lf 7822230220957885309060) (lf 9150449844055423057960) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 9298010295745849426076) (lf 974951) (lf 783713205909569566)) (node (node (lf 35736342749209) (lf 9127198728) (lf 35736342749209) (lf 35736342749209)) (lf 14295916691) (lf 3293449) (lf 1008901983371526190)) (node (node (lf 33538393350187) (lf 9530310670) (lf 33538393350187) (lf 33538393350187)) (lf 9150593986187843240088) (lf 3490133) (lf 1026930679290298440))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (node (lf 16711688377) (lf 14496235568) (lf 16711688377) (lf 16711688377)) (lf 2072749) (lf 783709907374686232)) (node (node (lf 31338296188949) (lf 8265006138411358617658) (lf 31338296188949) (lf 31338296188949)) (lf 17114325179) (lf 8523849851) (lf 774711504212951080)) (node (node (lf 1351717) (lf 9933258772) (lf 1351717) (lf 1351717)) (lf 1098997070630109332) (lf 3277083) (lf 1008905281906409524)) (node (node (lf 11745419407) (lf 9932505108) (lf 11745419407) (lf 11745419407)) (lf 1135030266232520916) (lf 3539303) (lf 1035944475614822484))) (node (node (node (lf 1400971) (lf 138555109113976) (lf 1400971) (lf 1400971)) (node (lf 35738222026805) (lf 14765719640) (lf 35738222026805) (lf 35738222026805)) (lf 2007219) (lf 1035911486507892760)) (node (node (lf 1286173) (lf 1466508) (lf 1286173) (lf 1286173)) (lf 12953567420) (lf 139105067049149) (lf 1008913530189774888)) (node (node (lf 8412526040113757855876) (lf 1146928) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 53332287348821) (lf 3195179) (lf 963872584167505978)) (node (node (lf 1466531) (lf 999892582073188378) (lf 1466531) (lf 1466531)) (lf 140202699612375) (lf 3219847) (lf 1026943869671735392)))) (node (node (node (node (lf 1204363) (lf 1144040758518464614) (lf 1204363) (lf 1204363)) (node (lf 1515699) (lf 13288128544) (lf 1515699) (lf 1515699)) (lf 1035953273856082082) (lf 13087703092)) (node (node (lf 46732801187861) (lf 8265042150715703230492) (lf 46732801187861) (lf 46732801187861)) (lf 103916399599773) (lf 16712114405) (lf 963856091493089308)) (node (node (lf 52228882915343) (lf 7305577260705321746440) (lf 52228882915343) (lf 52228882915343)) (lf 7047159881) (lf 70926620958785) (lf 1035935128222482476)) (node (node (lf 101166412497032) (lf 846754799298019342) (lf 101166412497032) (lf 101166412497032)) (lf 136903762043081) (lf 3391803) (lf 1116998270033264704))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (node (lf 3825639449) (lf 11006902308) (lf 3825639449) (lf 3825639449)) (lf 57731273498697) (lf 16644137080)) (node (node (lf 5838725143) (lf 9371846801737359360040) (lf 5838725143) (lf 5838725143)) (lf 4362592287) (lf 2023655) (lf 900806796221415454)) (node (node (lf 53328528777241) (lf 891787499989942280) (lf 53328528777241) (lf 53328528777241)) (lf 8043744303020015894674) (lf 3260687) (lf 1035935128356700206)) (node (node (lf 12684992683) (lf 81370839990292) (lf 12684992683) (lf 12684992683)) (lf 14832853203) (lf 3473751) (lf 1117002671837872200))) (node (node (node (lf 9740061028098481635332) (lf 102266661453876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9150449853405299277976) (lf 1048624) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1892527) (lf 837753102903230488)) (node (node (lf 84628054252200188107210760) (lf 9298167925027583557696) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1581121) (lf 16980598971) (lf 810740301231980584)) (node (node (lf 55528894341157) (lf 1146906) (lf 55528894341157) (lf 55528894341157)) (lf 103367511432038939215151174) (lf 3178785) (lf 1035926879670681652)) (node (node (lf 35737416622125) (lf 9932963860) (lf 35737416622125) (lf 35737416622125)) (lf 1135030266232471708) (lf 3359091) (lf 1144030862913814612))) (node (node (node (lf 94568470126730) (lf 7084387477402337886232) (lf 94568470126730) (lf 94568470126730)) (node (lf 33539064504349) (lf 14899019870) (lf 33539064504349) (lf 33539064504349)) (lf 2056371) (lf 1135014318682636312)) (node (node (lf 10478020867438799962132) (lf 12013830180) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1728707) (lf 16980353213) (lf 1116999921246863400)) (node (node (lf 11745435815) (lf 12617613372) (lf 11745435815) (lf 11745435815)) (lf 53332287348761) (lf 3178801) (lf 1035930178205564986)) (node (node (lf 93091568025198314593337364) (lf 122052099309594) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1144037465621479638) (lf 3383707) (lf 1117015862219309152))))) (node (node (node (node (node (lf 155655) (lf 1144037463741677664) (lf 155655) (lf 155655)) (node (lf 134702322458773) (lf 14898937882) (lf 134702322458773) (lf 134702322458773)) (lf 53332690018337) (lf 10470121500)) (node (node (lf 86871016292486) (lf 8265105198911463276568) (lf 86871016292486) (lf 86871016292486)) (lf 35738221977629) (lf 8389599349) (lf 774704907143184412)) (node (node (lf 121508719730829) (lf 12617441340) (lf 121508719730829) (lf 121508719730829)) (lf 1630279) (lf 17114587327) (lf 810742500255236140)) (node (node (lf 57727112241161) (lf 14899314782) (lf 57727112241161) (lf 57727112241161)) (lf 48933972287513) (lf 3391797) (lf 900825487919087680))) (node (node (node (lf 7158066364012550996100) (lf 1144050657881211000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564851) (lf 999917870841004064) (lf 1564851) (lf 1564851)) (lf 15369789605) (lf 13422911560)) (node (node (lf 117108525703317) (lf 8412553054010376405022) (lf 117108525703317) (lf 117108525703317)) (lf 106115557073053) (lf 16980549813) (lf 1116978478823964700)) (node (node (lf 122056462221454) (lf 120955406073864) (lf 122056462221454) (lf 122056462221454)) (lf 13490503816) (lf 3482023) (lf 878300895061114926)) (node (node (lf 1342104577746755618) (lf 9529851918) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 136903762026697) (lf 3522881) (lf 954873081494143048))) (node (node (node (lf 4764852231) (lf 116558836432926) (lf 4764852231) (lf 4764852231)) (node (lf 8120639529) (lf 118758665027626) (lf 8120639529) (lf 8120639529)) (lf 66527500738633) (lf 17047249022)) (node (node (lf 10671546515) (lf 9297996781644673400884) (lf 10671546515) (lf 10671546515)) (lf 4228243487) (lf 136905641107641) (lf 1026907585788018718)) (node (node (lf 1335331) (lf 9127854088) (lf 1335331) (lf 1335331)) (lf 121510599237843) (lf 3375385) (lf 837768496066019380)) (node (node (lf 12684992653) (lf 6936714443421567451156) (lf 12684992653) (lf 12684992653)) (lf 123709890978005) (lf 3318163) (lf 963886877818667092))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (node (lf 94905178124558541550665770) (lf 122058407919676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 958547) (lf 954846693215076376)) (node (node (lf 119309428007061) (lf 9372063005305799114848) (lf 119309428007061) (lf 119309428007061)) (lf 70922862567457) (lf 2072701) (lf 878307491728326696)) (node (node (lf 125906229469349) (lf 1146912) (lf 125906229469349) (lf 125906229469349)) (lf 122610110881943) (lf 3227941) (lf 1144013270727770164)) (node (node (lf 1369129474381430828) (lf 3221487642) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825364418591) (lf 3408249) (lf 1026938375871692886)))) (node (node (node (node (lf 1138821) (lf 1135032459752079460) (lf 1138821) (lf 1138821)) (node (lf 9002857884217955877012) (lf 11006148640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101313244) (lf 11275427880)) (node (node (lf 10134659219) (lf 8412426952121298173980) (lf 10134659219) (lf 10134659219)) (lf 33538661785629) (lf 8389566565) (lf 810733704162213916)) (node (node (lf 120958896808076) (lf 2023552) (lf 120958896808076) (lf 120958896808076)) (lf 1035937878814244998) (lf 70927023841345) (lf 954857688331354156)) (node (node (lf 57727649128457) (lf 666610812324053006) (lf 57727649128457) (lf 57727649128457)) (lf 123709622509781) (lf 3359031) (lf 963875882702389312))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 1564823) (lf 120957285302308) (lf 1564823) (lf 1564823)) (lf 57731273482311) (lf 14362435670)) (node (node (lf 7822230220957885309074) (lf 9150368779262130241576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 139100905971869) (lf 9298276040562678857908) (lf 1144000076588236828)) (node (node (lf 18144022470681) (lf 7969732104954111623176) (lf 18144022470681) (lf 18144022470681)) (lf 14631321738) (lf 3178761) (lf 954858787842981934)) (node (node (lf 837765199679471754) (lf 103363622961166) (lf 837765199679471754) (lf 837765199679471754)) (lf 136904298930329) (lf 3162439) (lf 1008916277022687304))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (node (lf 16711622837) (lf 93467079147562) (lf 16711622837) (lf 16711622837)) (lf 108807751456828358694338600) (lf 878294296514854936)) (node (node (lf 7895918115861830975622) (lf 9298167918430513791028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 17114341567) (lf 1121531563521802424) (lf 1134993976845107230)) (node (node (lf 11476983971) (lf 9530605582) (lf 11476983971) (lf 11476983971)) (lf 134705007206549) (lf 3162395) (lf 954862086377865268)) (node (node (lf 34637904994319) (lf 765693303735009300) (lf 34637904994319) (lf 34637904994319)) (lf 123709890928797) (lf 3408231) (lf 1026937272601968724))) (node (node (node (lf 7379454317793297612932) (lf 123159664394326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1126003273486450858) (lf 13288603718) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 111830139851395718072385586) (lf 1008913529116033048)) (node (node (lf 1270031589472165906) (lf 12013600776) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115624304824) (lf 1711438235534524476) (lf 954870334661230632)) (node (node (lf 8412490009117514285188) (lf 90169349570596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9076770979996205891734) (lf 3424553) (lf 900827140340645946)) (node (node (lf 483379) (lf 122052099178522) (lf 483379) (lf 483379)) (lf 140202833862871) (lf 3506553) (lf 1135024766928781398)))) (node (node (node (node (lf 1138823) (lf 1117019164512288870) (lf 1138823) (lf 1138823)) (node (lf 319511) (lf 393248) (lf 319511) (lf 319511)) (lf 6913040483) (lf 11678081070)) (node (node (lf 29139004497941) (lf 7084387479601361141788) (lf 29139004497941) (lf 29139004497941)) (lf 106115557187741) (lf 7852564533) (lf 900827138327379996)) (node (node (lf 52229017165851) (lf 639585920856735752) (lf 52229017165851) (lf 52229017165851)) (lf 7047028807) (lf 70926889590881) (lf 1008900883859898412)) (node (node (lf 101166412513444) (lf 9529671694) (lf 101166412513444) (lf 101166412513444)) (lf 123709622509769) (lf 3506487) (lf 1026927930309902400))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 14765293604) (lf 1515577) (lf 1515577)) (lf 15503777959) (lf 15301959780)) (node (node (lf 1237015) (lf 9371810772940340330536) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 974935) (lf 810734803673841694)) (node (node (lf 53328528793625) (lf 120955406254088) (lf 53328528793625) (lf 53328528793625)) (lf 14698602707) (lf 3162383) (lf 1008913530592428078)) (node (node (lf 33538124898341) (lf 8191327224318187470862) (lf 33538124898341) (lf 33538124898341)) (lf 9150562459341049888920) (lf 3539285) (lf 1035937874786959432))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (node (lf 12416524441) (lf 1802288) (lf 12416524441) (lf 12416524441)) (lf 16980418733) (lf 878297595049787416)) (node (node (lf 48930482233365) (lf 9298167921729048674362) (lf 48930482233365) (lf 48930482233365)) (lf 12819226783) (lf 8389615675) (lf 878296496611885096)) (node (node (lf 29140078370853) (lf 120956212314132) (lf 29140078370853) (lf 29140078370853)) (lf 1098999269653364884) (lf 3293467) (lf 1008913530995081268)) (node (node (lf 12819226767) (lf 103364025614356) (lf 12819226767) (lf 12819226767)) (lf 1008927827197329564) (lf 3211625) (lf 1117009268907638868))) (node (node (node (lf 774704907278172292) (lf 139654620758136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35738222026781) (lf 14496366680) (lf 35738222026781) (lf 35738222026781)) (lf 2056439) (lf 1035935126880305176)) (node (node (lf 18143888236565) (lf 2023564) (lf 18143888236565) (lf 18143888236565)) (lf 12953567416) (lf 16980549853) (lf 1026913083346157608)) (node (node (lf 3154452519) (lf 118756651761712) (lf 3154452519) (lf 3154452519)) (lf 66526426882133) (lf 3309867) (lf 1008908580441292858)) (node (node (lf 1466515) (lf 393242) (lf 1466515) (lf 1466515)) (lf 122610245099679) (lf 3391869) (lf 1026943873429831776)))) (node (node (node (node (lf 1335435) (lf 1144040762276560998) (lf 1335435) (lf 1335435)) (node (lf 1564857) (lf 1802272) (lf 1564857) (lf 1564857)) (lf 1876069) (lf 12483387450)) (node (node (lf 83417800140907063963435012) (lf 9150593952646429409308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100906021021) (lf 16712114389) (lf 1008892087766876188)) (node (node (lf 86441664369572614550798358) (lf 990873291008933896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5973286921) (lf 3227907) (lf 1116999921515298860)) (node (node (lf 32438747504683) (lf 9529720846) (lf 32438747504683) (lf 32438747504683)) (lf 136903762043033) (lf 3506491) (lf 1135012668542779456))) (node (node (node (lf 2617319431) (lf 92369580261406) (lf 2617319431) (lf 2617319431)) (node (lf 8120639541) (lf 120957285761060) (lf 8120639541) (lf 8120639541)) (lf 57731273498665) (lf 16644595832)) (node (node (lf 10268893331) (lf 9298167911833444024360) (lf 10268893331) (lf 10268893331)) (lf 8523358271) (lf 2023639) (lf 954849991749959710)) (node (node (lf 53330676293657) (lf 118756383326216) (lf 53330676293657) (lf 53330676293657)) (lf 1744981) (lf 3293455) (lf 1116999921649516590)) (node (node (lf 11611234445) (lf 81367081943060) (lf 11611234445) (lf 11611234445)) (lf 16846135515) (lf 3490135) (lf 1135017066589290568))) (node (node (node (lf 9740205143286557491204) (lf 105565196386356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1531963) (lf 14764802096) (lf 1531963) (lf 1531963)) (lf 2089135) (lf 864774700667502616)) (node (node (lf 84122774184073) (lf 8265105231896812109908) (lf 84122774184073) (lf 84122774184073)) (lf 35738356162593) (lf 17114816731) (lf 878300894658461736)) (node (node (lf 88253503491431971867082756) (lf 14765096986) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103367511432038939215151126) (lf 3211553) (lf 1035935128759353396)) (node (node (lf 35737416622121) (lf 999920073488187412) (lf 35737416622121) (lf 35737416622121)) (lf 1826911) (lf 3391859) (lf 1144030866671910996))) (node (node (node (lf 1171471) (lf 9298023787849274884120) (lf 1171471) (lf 1171471)) (node (lf 68723570860085) (lf 1048680) (lf 68723570860085) (lf 68723570860085)) (lf 1859795) (lf 1143997877564981272)) (node (node (lf 1279055281669775380) (lf 12013879338) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 1859779) (lf 1139548161054572732) (lf 1134999474403246120)) (node (node (lf 15503532199) (lf 13288702022) (lf 15503532199) (lf 15503532199)) (lf 66526426882121) (lf 3211569) (lf 1116999922454822970)) (node (node (lf 93091568007182266614972436) (lf 12616957978) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1008928926708973726) (lf 3408255) (lf 1117015865977405536))))) (node (node (node (node (node (lf 286739) (lf 1035953267949748324) (lf 286739) (lf 286739)) (node (lf 9002857885867424759972) (lf 851994) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70925010329633) (lf 13087506460)) (node (node (lf 95667109314694) (lf 9150548914451132366872) (lf 95667109314694) (lf 95667109314694)) (lf 68723839311925) (lf 8121131109) (lf 878296495806578716)) (node (node (lf 103364630315148) (lf 13289021510) (lf 103364630315148) (lf 103364630315148)) (lf 56630687899719) (lf 1148555360443547838) (lf 837764098019508268)) (node (node (lf 26940786647049) (lf 1146984) (lf 26940786647049) (lf 26940786647049)) (lf 66526426865689) (lf 3473717) (lf 900827140743299136))) (node (node (node (lf 2483101701) (lf 1144052853146370172) (lf 2483101701) (lf 2483101701)) (node (lf 1466535) (lf 765702099828031524) (lf 1466535) (lf 1466535)) (lf 16443547813) (lf 13423370312)) (node (node (lf 117110136316053) (lf 9298059819944828796958) (lf 117110136316053) (lf 117110136316053)) (lf 139101174472877) (lf 16443547861) (lf 1116999920441557020)) (node (node (lf 122058542669974) (lf 74773770223624) (lf 122058542669974) (lf 122058542669974)) (lf 14497161352) (lf 3514795) (lf 837765197531136046)) (node (node (lf 783720904639398026) (lf 972855590743572494) (lf 783720904639398026) (lf 783720904639398026)) (lf 136903762026649) (lf 3547567) (lf 954873085252239432))) (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (node (lf 8120639513) (lf 14765342762) (lf 8120639513) (lf 8120639513)) (lf 66527500738601) (lf 702645114081869848)) (node (node (lf 14429642899) (lf 7822284277342989189172) (lf 14429642899) (lf 14429642899)) (lf 12953575611) (lf 136905708437720) (lf 1035914785042776094)) (node (node (lf 2885984291) (lf 120955406712840) (lf 2885984291) (lf 2885984291)) (lf 134705007239381) (lf 3408153) (lf 864790093830291508)) (node (node (lf 846771849111306380) (lf 990882087907393556) (lf 846771849111306380) (lf 846771849111306380)) (lf 123709890977949) (lf 3514795) (lf 963886881576763476))) (node (node (node (lf 756688309476966532) (lf 138551351017536) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 94905178124558541550665754) (lf 12617318460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1007699) (lf 954870333587488792)) (node (node (lf 828746454143238280) (lf 666607519627640840) (lf 828746454143238280) (lf 828746454143238280)) (lf 70922862469153) (lf 14020102025499227619388) (lf 900812293779554344)) (node (node (lf 125906229502117) (lf 14765096992) (lf 125906229502117) (lf 125906229502117)) (lf 122609976631495) (lf 3260709) (lf 1144021519816441908)) (node (node (lf 1369129474381414440) (lf 103358119804954) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 1576312652513853470) (lf 3424633) (lf 1035945571368353878)))) (node (node (node (node (lf 1204357) (lf 1135032463510175844) (lf 1204357) (lf 1204357)) (node (lf 466967) (lf 11408850976) (lf 466967) (lf 466967)) (lf 15101313240) (lf 13087604776)) (node (node (lf 945853788350218387) (lf 6862999529118679597084) (lf 945853788350218387) (lf 945853788350218387)) (lf 68723570810909) (lf 8389566549) (lf 837755301926486044)) (node (node (lf 990895282651824268) (lf 666609719791747080) (lf 990895282651824268) (lf 990895282651824268)) (lf 1035945575395639430) (lf 70927023808609) (lf 954870334929666092)) (node (node (lf 89464347826477860678582308) (lf 666610817155891214) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 119311441764553) (lf 3408183) (lf 1008911878976176192))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (node (lf 2023615) (lf 103365099356196) (lf 2023615) (lf 2023615)) (lf 13208400238713586335782) (lf 14362894422)) (node (node (lf 7822230218758660702340) (lf 7379562412976084877352) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139100905906333) (lf 991351) (lf 756691608145297438)) (node (node (lf 35736342749213) (lf 990882087102087176) (lf 35736342749213) (lf 35736342749213)) (lf 5839167571) (lf 3211529) (lf 954870335063883822)) (node (node (lf 1417261) (lf 14765113358) (lf 1417261) (lf 1417261)) (lf 136903761928345) (lf 3375445) (lf 1008916280780783688))) (node (node (node (lf 10134610055) (lf 139648580960286) (lf 10134610055) (lf 10134610055)) (node (lf 12953526441) (lf 12616958000) (lf 12953526441) (lf 12953526441)) (lf 2072805) (lf 774702708119928856)) (node (node (lf 1253401) (lf 7822284280641524072506) (lf 1253401) (lf 1253401)) (lf 12819325103) (lf 136905708208312) (lf 1144001176099864606)) (node (node (lf 15235113123) (lf 81373255958548) (lf 15235113123) (lf 15235113123)) (lf 1098999269854716114) (lf 3195163) (lf 954870335466537012)) (node (node (lf 11142112670088899674150) (lf 990885386442326036) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 139103322218653) (lf 3424615) (lf 1026937276360065108))) (node (node (node (lf 1155211) (lf 139652339056726) (lf 1155211) (lf 1155211)) (node (lf 1126004372998078634) (lf 990910678565584966) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2056437) (lf 1026904287253135384)) (node (node (lf 1270046982769180699) (lf 98415418343432) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 106115624304824) (lf 16980599005) (lf 963862688562855976)) (node (node (lf 8412526037914533249156) (lf 11409653802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9076798001593970114710) (lf 3457321) (lf 954865384912748602)) (node (node (lf 1482931) (lf 11006148634) (lf 1482931) (lf 1482931)) (lf 123710025162911) (lf 3539321) (lf 1144031962425442390)))) (node (node (node (node (lf 1335431) (lf 1135033559263707238) (lf 1335431) (lf 1335431)) (node (lf 974871) (lf 12616957984) (lf 974871) (lf 974871)) (lf 15504023779) (lf 13087653934)) (node (node (lf 46731190542357) (lf 9297996768450533867548) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472891) (lf 7852433461) (lf 954848892238331932)) (node (node (lf 52229017165839) (lf 666607513386516488) (lf 52229017165839) (lf 52229017165839)) (lf 4899528713) (lf 70926889590849) (lf 1026915282369413164)) (node (node (lf 92919873962120) (lf 972855590743392270) (lf 92919873962120) (lf 92919873962120)) (lf 136904298930391) (lf 3522871) (lf 1035933476740448320))) (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (node (lf 4362543157) (lf 122056797306916) (lf 4362543157) (lf 4362543157)) (lf 1108012517094375590) (lf 15302418532)) (node (node (lf 2080579607) (lf 9150485872852442087464) (lf 2080579607) (lf 2080579607)) (lf 4362592315) (lf 2040055) (lf 837756401438113822)) (node (node (lf 53330676293663) (lf 103363220307976) (lf 53330676293663) (lf 53330676293663)) (lf 14430134419) (lf 3211535) (lf 1026927929101942830)) (node (node (lf 33538393350181) (lf 81366008152084) (lf 33538393350181) (lf 33538393350181)) (lf 9150593986187708924056) (lf 3359063) (lf 1035937878545055816))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 14898937904) (lf 16711622825) (lf 16711622825)) (lf 16913301676) (lf 810731505138958360)) (node (node (lf 84628054252200188107210772) (lf 9298113881832055013440) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 17114325167) (lf 17114833147) (lf 783718703467708456)) (node (node (lf 55528357437477) (lf 999880490532716564) (lf 55528357437477) (lf 55528357437477)) (lf 1098999269854716052) (lf 3490077) (lf 1026919680415924276)) (node (node (lf 855780147877691534) (lf 891794097059708948) (lf 855780147877691534) (lf 855780147877691534)) (lf 1135030266232520860) (lf 3285391) (lf 1135023663659057236))) (node (node (node (lf 85771370446980) (lf 139654889193596) (lf 85771370446980) (lf 85771370446980)) (node (lf 68723839311931) (lf 1802344) (lf 68723839311931) (lf 68723839311931)) (lf 2056419) (lf 1116999920173121560)) (node (node (lf 33537319477275) (lf 12013649934) (lf 33537319477275) (lf 33537319477275)) (lf 12953551032) (lf 16980549821) (lf 1026927928699289640)) (node (node (lf 6912548903) (lf 14765097008) (lf 6912548903) (lf 6912548903)) (lf 48934106603545) (lf 3359023) (lf 1026922978950807610)) (node (node (lf 1482805) (lf 118753161773082) (lf 1482805) (lf 1482805)) (lf 140202699612319) (lf 3416479) (lf 1035951068926492768)))) (node (node (node (node (lf 1597579) (lf 1135043454868357240) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 14898937888) (lf 1515687) (lf 1515687)) (lf 7047258211) (lf 13087752250)) (node (node (lf 83418980732527781374738436) (lf 6862945487022662680606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115557138605) (lf 16712114357) (lf 1026906486276390940)) (node (node (lf 122606218043535) (lf 8191020976244990836744) (lf 122606218043535) (lf 122606218043535)) (lf 7047028745) (lf 3318163) (lf 1135001673426501676)) (node (node (lf 10994520702001000833058) (lf 972855590743441422) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 123709622493385) (lf 3375425) (lf 1135014321366990912))) (node (node (node (lf 4764803079) (lf 94568603549726) (lf 4764803079) (lf 4764803079)) (node (lf 4362543145) (lf 11408900138) (lf 4362543145) (lf 4362543145)) (lf 66527500755017) (lf 16912572540)) (node (node (lf 10671562903) (lf 9298275998224501112872) (lf 10671562903) (lf 10671562903)) (lf 4228341807) (lf 2039929) (lf 963857191004717086)) (node (node (lf 10625612834976808796184) (lf 14765064200) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 5973385237) (lf 3178773) (lf 1135002772938129454)) (node (node (lf 103915460010125) (lf 120956211429396) (lf 103915460010125) (lf 103915460010125)) (lf 14967070931) (lf 3539287) (lf 1135017070347386952))) (node (node (node (lf 9740205152082650513412) (lf 138550545711156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33539064422427) (lf 108864268189756) (lf 33539064422427) (lf 33539064422427)) (lf 17047535790) (lf 878307490654584856)) (node (node (lf 119307280507029) (lf 9150548947436481200212) (lf 119307280507029) (lf 119307280507029)) (lf 70922862583841) (lf 17114816699) (lf 837761898996252712)) (node (node (lf 88255274378863047984037892) (lf 9396289562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103367511405016791359471638) (lf 3277089) (lf 1116999922052169780)) (node (node (lf 35737416605737) (lf 120956212019220) (lf 35737416605737) (lf 35737416605737)) (lf 69825498701911) (lf 3539315) (lf 1008923973604081750))) (node (node (node (lf 148436083138566) (lf 7896161310237346398232) (lf 148436083138566) (lf 148436083138566)) (node (lf 33539064438813) (lf 120960775422040) (lf 33539064438813) (lf 33539064438813)) (lf 1859763) (lf 1144021517937393688)) (node (node (lf 103914386137229) (lf 1466416) (lf 103914386137229) (lf 103914386137229)) (lf 696393) (lf 2089087) (lf 1135014319756378152)) (node (node (lf 15503515811) (lf 120959567757382) (lf 15503515811) (lf 15503515811)) (lf 66526426882073) (lf 3244337) (lf 1135009370007896122)) (node (node (lf 103916265447589) (lf 13288128538) (lf 103916265447589) (lf 103916265447589)) (lf 1144037465621479582) (lf 3539327) (lf 1135030260728823904))))) (node (node (node (node (node (lf 1161947396767268868) (lf 1035953271707844708) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 9002857885867424759956) (lf 999917870841004058) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 70925010280481) (lf 10604339230)) (node (node (lf 783713206178758790) (lf 9150593950447406153752) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723839311917) (lf 8121131093) (lf 783712106397941788)) (node (node (lf 120956816359564) (lf 1802419) (lf 120956816359564) (lf 120956816359564)) (lf 1468220762355195910) (lf 70927023841401) (lf 864785695783780396)) (node (node (lf 57727649128485) (lf 1147008) (lf 57727649128485) (lf 57727649128485)) (lf 66526963769369) (lf 3506485) (lf 954868683447631936))) (node (node (node (lf 172037) (lf 1144052856904466556) (lf 172037) (lf 172037)) (node (lf 1466519) (lf 93469494558756) (lf 1466519) (lf 1466519)) (lf 134155788370084) (lf 14228217940)) (node (node (lf 6641530511650192507012) (lf 7379472340983537303592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139101174472861) (lf 16443547829) (lf 1134992877333479452)) (node (node (lf 122058542669966) (lf 7305649318299359805448) (lf 122058542669966) (lf 122058542669966)) (lf 1794243) (lf 3547567) (lf 878307492130979886)) (node (node (lf 837765199746654346) (lf 120955808907278) (lf 837765199746654346) (lf 837765199746654346)) (lf 136904298930377) (lf 3227973) (lf 963880280748900424))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (node (lf 12953526453) (lf 122057199960106) (lf 12953526453) (lf 12953526453)) (lf 57731139051561) (lf 711652313336627224)) (node (node (lf 10671546503) (lf 7896071253637961613364) (lf 10671546503) (lf 10671546503)) (lf 12953575599) (lf 136905708437688) (lf 1116979578335592478)) (node (node (lf 11476967587) (lf 999873891047030792) (lf 11476967587) (lf 11476967587)) (lf 121510599237781) (lf 3424537) (lf 900818890849321012)) (node (node (lf 1433647) (lf 8191093040436098662420) (lf 1433647) (lf 1433647)) (lf 139103053766813) (lf 3391845) (lf 1008922874092453972))) (node (node (node (lf 900803497552822404) (lf 139650862661696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855787295844221098) (lf 14765572166) (lf 855787295844221098) (lf 855787295844221098)) (lf 811091) (lf 963853892469833752)) (node (node (lf 972878684850667668) (lf 74770213502984) (lf 972878684850667668) (lf 972878684850667668)) (lf 96716463925156082222497824) (lf 14020102025499227619388) (lf 900827139132686376)) (node (node (lf 6641602578041397330052) (lf 122055186694176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9076798002144061571270) (lf 3309861) (lf 864793392365174842)) (node (node (lf 1466419) (lf 262170) (lf 1466419) (lf 1466419)) (lf 1576329145188270110) (lf 3449251) (lf 1117010368419266646)))) (node (node (node (node (lf 1335429) (lf 1144039659006836836) (lf 1335429) (lf 1335429)) (node (lf 417815) (lf 120957687906336) (lf 417815) (lf 417815)) (lf 15101296856) (lf 11543863340)) (node (node (lf 1220629) (lf 7084360458003596869660) (lf 1220629) (lf 1220629)) (lf 106115557187765) (lf 8389566517) (lf 864776899690758172)) (node (node (lf 1302559) (lf 9396355080) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 70927023808577) (lf 963864887586111532)) (node (node (lf 89464347826477860678582280) (lf 78067473268750) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 136903762043093) (lf 3424567) (lf 1008913531800387648))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 2023591) (lf 990895283120865316) (lf 2023591) (lf 2023591)) (lf 13208400238713586106406) (lf 15033524320)) (node (node (lf 7822230220957683957892) (lf 8265006128515753967656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9298023808194401632412) (lf 1040503) (lf 774706006654812190)) (node (node (lf 53328528793629) (lf 738665112659066888) (lf 53328528793629) (lf 53328528793629)) (lf 14430150867) (lf 3227913) (lf 963865987097739310)) (node (node (lf 26941055131685) (lf 122055320911886) (lf 26941055131685) (lf 26941055131685)) (lf 8265118743802991411352) (lf 3391829) (lf 1026930675532202056))) (node (node (node (lf 11208351879) (lf 105564391079976) (lf 11208351879) (lf 11208351879)) (node (lf 12953526425) (lf 13288128560) (lf 12953526425) (lf 12953526425)) (lf 1876141) (lf 878296495538143256)) (node (node (lf 18143619751945) (lf 7896071256936496496698) (lf 18143619751945) (lf 18143619751945)) (lf 12819325087) (lf 2056315) (lf 1144021518340046878)) (node (node (lf 8338730055520019054755) (lf 846758103201841172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 990910679573217428) (lf 3244315) (lf 963869285632622644)) (node (node (lf 11745452175) (lf 765693307493105684) (lf 11745452175) (lf 11745452175)) (lf 139103053717661) (lf 3457383) (lf 1035944471856726100))) (node (node (node (lf 1171595) (lf 139653010145376) (lf 1171595) (lf 1171595)) (node (lf 1548349) (lf 120959567462470) (lf 1548349) (lf 1548349)) (lf 2007251) (lf 1026927927625547800)) (node (node (lf 1270046982769172498) (lf 135798813687816) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 106115624304824) (lf 16980598973) (lf 1008898684836642856)) (node (node (lf 8412526040113556504708) (lf 93467884650538) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1777753) (lf 3162411) (lf 954870335869190202)) (node (node (lf 1532083) (lf 11408850970) (lf 1532083) (lf 1532083)) (lf 140202833862815) (lf 3187075) (lf 1144031966183538774)))) (node (node (node (node (lf 1597575) (lf 1135033563021803622) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123072213014) (lf 999902477677985824) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15504007331) (lf 12080734260)) (node (node (lf 46732801155093) (lf 9298023790048298139676) (lf 46732801155093) (lf 46732801155093)) (lf 139100906021045) (lf 16980582645) (lf 954870333855924252)) (node (node (lf 52231030448159) (lf 6051198663690790535176) (lf 52231030448159) (lf 52231030448159)) (lf 57729259986953) (lf 70926889394241) (lf 1035922481624170540)) (node (node (lf 101166412513416) (lf 765690004797390862) (lf 101166412513416) (lf 101166412513416)) (lf 123709622509721) (lf 3359035) (lf 1035935129564659776))) (node (node (node (lf 1006706695) (lf 138548935098396) (lf 1006706695) (lf 1006706695)) (node (lf 3825639465) (lf 11006705700) (lf 3825639465) (lf 3825639465)) (lf 66527500755045) (lf 15436636262)) (node (node (lf 5838675991) (lf 9298059825442386935848) (lf 5838675991) (lf 5838675991)) (lf 4362592303) (lf 2089207) (lf 864777999202385950)) (node (node (lf 35736342732825) (lf 108860778528776) (lf 35736342732825) (lf 35736342732825)) (lf 14698569875) (lf 3244303) (lf 1035923581135798318)) (node (node (lf 11611234469) (lf 120956211380244) (lf 11611234469) (lf 11611234469)) (lf 14967087323) (lf 3408215) (lf 1117002668079775816))) (node (node (node (lf 40134926082057) (lf 136350717116456) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 852016) (lf 16711622809) (lf 16711622809)) (lf 2089191) (lf 878300893584719896)) (node (node (lf 84628054252196339615170568) (lf 9298122889031309770816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 17114325151) (lf 16980599003) (lf 878297596123529256)) (node (node (lf 55528894308389) (lf 9395503130) (lf 55528894308389) (lf 55528894308389)) (lf 1761367) (lf 3440927) (lf 1026927929504596020)) (node (node (lf 26941189365801) (lf 14765162516) (lf 26941189365801) (lf 26941189365801)) (lf 1135028616763703452) (lf 3482023) (lf 1135023667417153620))) (node (node (node (lf 94567463469188) (lf 7084360455804573614104) (lf 94567463469188) (lf 94567463469188)) (node (lf 33539064504365) (lf 1802368) (lf 33539064504365) (lf 33539064504365)) (lf 2056403) (lf 1134990678310223896)) (node (node (lf 33537051025429) (lf 3422945312) (lf 33537051025429) (lf 33537051025429)) (lf 1630403) (lf 139104664395965) (lf 1035920282600914984)) (node (node (lf 6912598055) (lf 9396289584) (lf 6912598055) (lf 6912598055)) (lf 66526963769431) (lf 3440943) (lf 1026927929907249210)) (node (node (lf 93091568025198314593337380) (lf 14764343322) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 140202699579551) (lf 3539325) (lf 1035951072684589152)))) (node (node (node (node (lf 1597587) (lf 1135043458626453624) (lf 1597587) (lf 1597587)) (node (lf 1515671) (lf 852000) (lf 1515671) (lf 1515671)) (lf 7047258149) (lf 12886040640)) (node (node (lf 117108525670547) (lf 6862963501421172195358) (lf 117108525670547) (lf 117108525670547)) (lf 106115557138589) (lf 16980549861) (lf 1026927927893983260)) (node (node (lf 122608365592719) (lf 666607518621007880) (lf 122608365592719) (lf 122608365592719)) (lf 119310502125705) (lf 3416479) (lf 1144008872681259052)) (node (node (lf 1342097980676988962) (lf 90169483231246) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 136904298930389) (lf 3408193) (lf 1144019867797536832))) (node (node (node (lf 1543626759) (lf 105563719991326) (lf 1543626759) (lf 1543626759)) (node (lf 4362543129) (lf 103365502009386) (lf 4362543129) (lf 4362543129)) (lf 66527500754985) (lf 16913031292)) (node (node (lf 10268893319) (lf 9372080988917983051816) (lf 10268893319) (lf 10268893319)) (lf 4228341791) (lf 70926621024345) (lf 1008893187278503966)) (node (node (lf 10625756950164884652056) (lf 122054918258696) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 7852433429) (lf 3195157) (lf 1135014320159031342)) (node (node (lf 12684992677) (lf 999880487445200916) (lf 12684992677) (lf 12684992677)) (lf 16846151899) (lf 3162463) (lf 1144024265844047944))) (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34638576050203) (lf 118759872987196) (lf 34638576050203) (lf 34638576050203)) (lf 1007733) (lf 900803497686532120)) (node (node (lf 101715094446217) (lf 9150593983432754987092) (lf 101715094446217) (lf 101715094446217)) (lf 35738221944865) (lf 16846119099) (lf 878304193193394216)) (node (node (lf 99517413531813) (lf 90169349013536) (lf 99517413531813) (lf 99517413531813)) (lf 122610110882003) (lf 3178789) (lf 1135006071473012788)) (node (node (lf 11215908654132681343016) (lf 999880488116797460) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 53332690001951) (lf 3252619) (lf 1008923977362178134))) (node (node (node (lf 148437156880390) (lf 8265096191712208519192) (lf 148437156880390) (lf 148437156880390)) (lf 68723570860077) (lf 9224480056518695862450) (lf 711654512359882780)) (node (node (lf 121506572181645) (lf 12616958003) (lf 121506572181645) (lf 121506572181645)) (lf 6778691657) (lf 14093889002893577470014) (lf 1144006673658003496)) (node (node (lf 8486285992611741450374) (lf 14496661592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526963769429) (lf 3309873) (lf 1144016569262653498)) (node (node (lf 134702591025317) (lf 120959567183898) (lf 134702591025317) (lf 134702591025317)) (lf 1144036915530088606) (lf 10201686040) (lf 1135030264486920288))))))
set_option maxRecDepth 524288 in
private def p16231 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x86c03782150f0e196c3c18097016a015c57986b68b3b246409442158016006425a84c70496095c05682150426084410f821b00de14442ce80b515b61aec56387d88b3b144412b82330436086425a807115d6197c33d844109aa09b4282865908b60d7c1fb865108fe191c13881db082204d4173842d0b3a17e42e44adb80de02d404b8adb0f7e1b3402b8af38252247c48cc36112312b6e26a850507ee1ae456d84570d89246e00c800b015a0ca40378abd07a202d456e8af1012e246c3cd86cb0a2204a41fb88249237145c48d878295e31f5428b878695bb1d7c28b87448e63182c19480130016126424b849b093a1cc43a7875507320e541cd806b0e8e0f4432a8057088e2512398c01b093a002c24c816d0936125c30583290032004c3988399072a0e6c03583d1015a2b74577c6630f961e8c0ab805715c3111c4974add95ba055c33687af012e246e02b891a95bb2b64336865f088e28ea56cc09713892b2e33d85090ced239600d80130a0a116c22b836315951cc600d849d001612640b6849b092e182c19487e10fd2055c39887dd07a214243f68a3b0876115c3f2473189321f840ab849b0f86006c24e800b02da006400983ab074e02b4333806b0f4e025c02b89168a8f182c1b7823304a2095c472873107460e3c1cf87a70f16199c57487dd00ae0ad4138851102761fb406c85470a42116c2d08ab995721cba398c60b11ca095c128823304360864038836f0e62198c3e1878707320e543d187c700ae145c288813b0faa1f6406c84d50a8e09b4290876d08b6168415a82710e562ae60ed82e691cb092c12b82510466086c10c807106de19543a2874f07320e543a3875100ae145c288813b0ebe1d8c06c84d50a8609b4294874308b6115c2c581eb056a1c843ac81730962085a398c0190016092c12b80ad04a2182c009836f092a1cc42588aeb012e2b641cc806b1572239256cc1e90466087c10d806f0f162ba413881f90b06147c2a280d50262048435e473184a2182c57087310f162ba456c817308b21cba398c60b15c22b7457580970032002c1258257015a130c128801b00260e6403587310f06015c48f84470f222b9620a8427089e059a398c00b0026095c1cc806b072a182c5708add15d6025c24a8019049602b4119821f043a086c25a806f003a0dbc3988475086a2ac40948ae508ae2b9a572c7ab15ca1afa573c5170a222bb426c882495c32b7400c800b0496095c056821f043601bc570812915cd1cc610d821900e209b41ca860b15ba2bac04b849504660dbc22b8aed0ee62b640b984590e612bb60f4851102761dfc06a82710a9207e4292858695d7095c128865b0ce2199c1ca8adf8cd2144422b867a95bb0064005824b04ae02b4128821b043201c40ba8add15b22b7c574c21b043201c43b8826d09ba13643f6850b0fd12b9e009800b0ce21f943628097073201ac3d98ae580ae2442570c0190016092c12b80ad00262b8433887e5012e0e641b0806b0f662b8e02b891f12330c4c48c4ae18032002c1258257015a094410d821900e205d456e8ad915c22b7e1ca8adf0cb22af426c826c95bf025c56f4ae1843e086c10c832900e201bc3b8826d09ba04841ff4adf84ae086c10c80710026002c1cc839500d62b6c3d587690a2209b426e87be95bb095c128801300161e2c32d8399012e01ac3c18adb80ae110448f4ad9892a07a412b825104660ad413882170b1614a42c081f903ee025c0a981570cce1934336839508a62af256bcacf0a092b56153810a95a729fc29385d095a30c543114acf865201bc00e801b0026002c1fd80bb024124762538abe922b01b400c800b053e02b4083491180de244448e81191229270e04989c2959b032c1184acb82fe08c2486c06d12192b26182842e958f0fdc0944ac583de12dc26e847e8e2b1c540aa81530ea91c5638a81570e052b0e3c881550e0d2b060f68204957f07b41044abd8cd219dc28b865a9043015c2ff481d81c201aa3ccc81d1042142c3cc4abb89a6098e0f582629573015c3114ab78bf216d2549c2ff0c4d22ce0388147034922c60f784d904d5132e25a849909950bd6549859c85e30bd410d82f0915f22cc457850d11612ad61658504956701b4018807495630d84184407780da070401980768b4f177c2d34887849a065c11482ec910b00c407f807491070944266430b85ee0c2a440c4b50ff3095426643f190421fe4288879886ab12ec195833307e2136c1b4822b0a090d3e1a7846f06a906662368477069906560ca821d0331132e12a84ca817702f405d83fb0652008a43ec87d110222141b8888690ff095c266487d86fe220c1b9887e86ff0ddc1bf887c955f01bc0424aad887a112437b4aab89321312554c6e5087e1eca38bc717087e1b42553c06f01060214034806701920b4c1298a8495430c5c5504aa580da01da2b7c5ef0add2a8e0888573808601f228ec51d0ae5159e2e185668ae317c42b84aa1807a017254fc49709912a7600d800f037601da54dc029030e107c0ae4a9984a6064a54bc24f05e516ae2f785aa952b085c2c08a938bf2162a548c04300fd2a3e16b84d5150d2a362f785328a9717bc2a54a8b8a9a17c429a45638bbe158a544c32d06b52a1e25b83ef0a092a1625c817b04612a0e12780e6950308d40f48159050207da53fc4130859) (q (ReplayFast.packedGroup 6 0x1ca43ac821305fe1d52109c4b50932105410e84c6830712d424e824b098d04a61088357096a182c00e801b0032004c00581f50252131c24c849b02da060c1d583a7015a01ac1848aef04be19b410987ae84bf055c17f865f012e272448b818b1381060e00d81f5001612d409484c7093205b424d8497090211c4236860b046e07a410884b300e2060c12f82f50faa1f2c28481570fb20b2c136876d08ae09ec3e781f702ea10ec569858885eb182c10884b50252131c2408499092e126c00d81f5001605b412f818308da0bd44058509101e0e3e16582f285eb0ca41e88357096a0bfc17a83ad0f7614243df82cb15ad0bd60ab81f50032002c0568ad9159628ec21d82dd88ae19c212fc32907a2002c0fa80190f8e1fc40ab82ff0f560eb40568ad90cd1060e005823703ea07a4259801906de097c17a87c70fe21ff40ab828503ee160c28f854505fe1eac1d680ad157a02dc04b89c901aa035c16e818285eb097c11b836f0a2e2bc4405815705ea2af41d682ff0f750bd60f480b7012e04ec0fd82618ed2035212fc32907a2002c0fa80190f0e1e440ab82ff0f060eb40568ad9157904a630581f5042212cc1ab84b5065201bc00c800b06de086410d821f04a2130c12b82f5074e0e8c056838f02521e1c3c6865b092a025c05b82610ece10443cf825f09aa141409083fa84bf1e1c24a832900e20f444ee89b7139a097c0c1441189660d5c19484fd07ba0b041fc818313bd0986038826d09b213743cd85090f3d04a61ab801d00320ca419c800b03ea02b410f821b043212cc2a380b70ad61f1c1968495012e098423a81290ee6136456287fd0a162002094c495046e07a4259806f056a09c40c181f9131a26e42c085290b6a2a241ed811902521afa130c23703d201c4136847f0ee6104415a8271030607e44e789b90b02098429485d908d515ae05b821d0436086411b84b306ae01c409d85110ad61f74136881908ae1f6240cc13b016e12cc24a809701aa2bb42a185050a520f6c2da8a888fbb02dc25984750fba10d41968097060603541ae87c3956e150a2b5c511003a00641948339046e15ac23a87dd092a025c3e18ac515cd1f7657884d50fb11f0e28b813b046e07a424a809701aa2bb42a184d50a5220543be858b02ea20622b5c01d00320ca419c801b08fe106428b844d0c79151e00e801906520ce400d8abd0cd22b7c2b5438f84220d5c00e801906520bd41d18339074e095c26182510432182c11b84b500360dbc1c787dd0a8e2af4334856b8a2219ec26a847f089a10622a3c21b043208dc0f484b300e202dc3e187c70a8e15ac578851101b21f642a184d50a5209b42c5876d10330ad410b47dd8f0e196c3e1c32d092a025c05b80d70a8a147c398c5af06810e3e17a83a3074e095c2618251043e087410d82190c1608dc0fa81e9042212d4038801b00160dbc1d7816d071e0c7c21a847504da1cc43c3865b0f22125404b80b702ae035c0fd87698e5e1512398c019001607d4056823706ae0ca40378adf016e115c1fc81290e6214443ec8495012e2bb2398c32906ae0fe43e387f110021afc04b815707c6271a1d7c01b00162b921c7c3570032002c0fa80ad043e086c00d816d071e2b7c22b832900de0fe409487310a221f1c1d786be8e631f6436683af812e24421c7c019001607d405687870cb61e4404b8157122d0bd612b8251043a086c10c81f5042212cc1ab84b50c16007400d801300160dbc0358309071e0e7c1d780b705ea015c39487310f2a10540b687690f211cc602b8013003a0c2410f821d04360ca4037873107f204a43e184150fea144440c4415882a10d23e1c1f50036002c0b687c3088e203c28887f08f8701bc4898925128e24bc08c81570d851da60ab8ae08e63086c10c823703d201c422b87f50276145c06c88150a861354294826d0b161de422d82b50e6e05cc10b472988820c1449c42f5846e07a403887830f56145c288813b0f761efc26a826d0ed2115c22d82b504e21ecc394817503b6085c17a82e6875f0d5c009801d0612196c334865f0a2219ec22b867108820c144108938871f08441ab80130016095c03582510c1607d425a8019015a0ebc1c785fe8e5f17d42c1459f843e086c0378120871f086c11b81e909660dbc05b838f0f461e1c02b85470ad603642a185290b16085c15d82b505721f643b686bb07de167626e85048ad7087c10d806f0262048435d454782ea05cc3e784590e550e3e1ab8013003a0c2404b8ae30c45060e11b81e90312060c54a81fa842b14a42c58216842312d4305801d0032004c0058731098e095c1258211073e0e541d380ad0f861d3c33383090f4e01ac109c09715c5084625a8731098e151c108820f0496095c12882330c16084c1d183990f861d3c3c586670fba125404b8ae90a2204ec13887ed03f2160c28f845b0b3e2ae2109c4b50e62131c2a382130422092c12b82510466182c009800b00d608541c7874f0f16199c3ee87a715d2144409d805704e21fb422d84570e5e1f940ed844105ce063c2d085e70ad5085625a84c70496095c10f821b00de006400580ad075e08543a887c70cd21eac04b80b500ae247c2ce86be842b12d42638257075e092c128821f043601bc48d82150e8a195428880b50ec62b1c35942158016006425a84c70496095c0568251043e) (ReplayFast.packedGroup 6 0x5d423044bd848612b4394442182520f4e31e85150c3d09fe2eb856c839b0734307827f08b6184a10ec2f3043a075213fc1290bfe09fc08642e7812a099a13fc2cb04fa0914256836f0c1618f430d8173090607ac13f84d303360af413185970b3214a428f85e10b1a130410b8449016e188c1c9862a855b01bc1f78122853b12dc00c80130a0a23940bf83ef159909f6038826d83de137413641cd8bfe073408681290016006414e82a3014e0a4413782cb08b6182c179859f04fa1acc345812b04bd09f612284ad06de07a424481590d0e1a3433f8173057a02d410b858b0a5216042f081f90982025c108c4490d2a0e7434841cd859604e412382ec838b02dc05a86bc827301c4036801b00160712086c62f027204a4289850d039a04342a3827c839b1bec22886d0821b04a4289810d0c79049e05b80b50fd20844365410d839a135409c8127025212f400d80190016115c08683b10942081427d82ad054a113405386830c9a1c5c0b387030e2a024c4e4410d839a135422b8139024e04a410882e7021a128427d82a50c1d0b9e16584b703da091c472410d80da006c00c800b015a0b9c0868451089a1c2c341871702ce1c0c38a809913910b9e1568295054a1c2c34187050d5e1c0c04c80e9136d0736094851902721c1c2b54139825204e43a281cd05031e7c28c8800839b04a409c856b024e0dbc26a81cd0dde19a43c68281088a11343f8428183ba090c25682810ea2128c27d826f052e0aac22687730d361fc415a8137090a0b9c26085a10bce1792140c2810bb10736094856b035a14640e686e082ab10fc0aa41cd848612b41b7844d15861e4422284850982178c28f85c70842104c0aac4570f2904e6093812906de05540e6828b07a6144c2ba829f051e04e435345758516197c0aa826f0caa176421f846188ae20521e9c129039a0a2c32f836f024e055413784610caa0f4c2ec446185160a7c14781390d350f4e21f84570fe90a2e13e88010a0e1ff213ec5130a1a209209cc0710c5e144c33b877d0272116c39e819b141d05fe00d801308ae116c0bf41cd86de04a4093815504de06b400d801900160a9c150829502ce029c13e83d3039a1a34145874287a7002c00c80a707a615d4286866908c21d422bac67b0ec61186049815313890f4e34d850d0d5507360058019014e07342ec828b087e115c35041cd848612b422b845b0eb21c8421f817503ae066c15e81cd0aea15dc29485210bc2173416ec4c108c210b2145c1530bb210fc4e2809305b909f600580190252049c0aa82a70542029c32486810db20566049826682ab06b4036801b0016084c31785130a1a055437d86dd0dfe1354145844d09f604340b586f309461a0436c827d02b228ba0aac62f0a26143410981550efa1c4c3bf41558c5e144c28683d302aa18f4389c1ad00da006c00584d5089a13ec0b584a308ae1c544b5843f088a20120aac1ad0036002c355882504fa11340b5880f02aa28ba1e9c64100da043431e828b8032002c26a84fb0942128c0564127825212f419480190016049c1e983d107621da408080ad05161c4c12382ef059618bc28686408e2706b400d800b0e8a1c4c28c86e10cb61e7c10886b7089a04cc0b58ac30ebd1c4e3a281ad0036002c37786690f1a200410886bf089a04c40b587f102aa1d7a145c32907a20bc414584510e250ab615382ad0e391da6093832907a20f4c03684f90209082e0f6820a824f04a41b78347068a049a3a2c50d0a1e1e32109c07103de084a394c18f098215b42eb85e88a8f114438f428b8e8a151a0e2c1c504f3113c0b64127865201c40368127020a0f54458828b0e5209e4178874484f301b408287510cd21a6c3b9809304f2253a394c071116201b4082806f03da081c10d821f048e04843a286690d361dcc3c686bf026e09cc39447458a321c1e228870685170ca4036810507aa006c00581ad051607b4105844d02d51ca607489e4851706b4038832900da04141ea88b10036002c0b3828b0dde1d44334869b02a609dc4e1428b80da041428c82f10e8a196c347813901261ca213bc28b04ee1a323afc06d12bd1ca6036894c824f13e4093471d8e0e146438943af83362782093c26f06520f542b582a3075e197c14f81268cbf1bbc28986fa824f195409385d88cab1d44289875e8bb3090c25681e90912054c26081f70b731cbc2f1456b8a8e1ff428a878c8a8f144c28c879a875f1c4c289871c824f10fc22281270a261fc41d787f4824f202c1d788148247048c115812684230b5c108441593d609745084411894613ea133c06d12a5097e036896484270b14133421180de03245634205848e12a40f6801b00160812094c1290c7108161508205089a11440b541298c160074009800b096a08441ab81290306084c1d183a509360e7c18487470caa01ac263875100ae094439487450eb2144422b87628427060c0948211096a182c109875104be12642638251089a2b7212fc1830ea21d2c1ab801d00320ca419c84b500360dbc3aa825f075a195405b8411098e0864128874515ba14443b184d508fe115c20c4411896612d4236849715ba1d7c28487630596141422b83db0eb22a240ba843b14fe16e417ac5d70b9d097e0c187550e960bfc3a3421383061d2c1ab801d0026002c1d583a700d60c2432a874700ae))) (q (ReplayFast.packedGroup 6 0x4360e280d907420ca41eb862702520364133860b048603841cb83a9095a0dbc243810d02fe14543c182110f1505fe2438243095a1eec3f4879b08920cb428784c10426178415684610a521b2c2c585b5017204b415c835d042e0c54473410d82520364133860b072e0ea41b7817f021a084e2438243095a1efc3f6821188920cb426083410bc608262fa85ae82ff0364070801d07520e5c0098309059609f415686070c3603a40bf8922838b071430141cd865a12b40e683050d42082433f80b915120f8c22b86aa841301bc09180bd07de048435582c90a1e1a3a102c0b902322a220e6c06f06ba0d6405c83db024619fa0e2c06d038a03cc4b141c580da25620bfcad113fd056612f806d0539046e036829f0209036608d80d90c8104e62ec871e81b304a406c810d8a0e18f206cc5ff084204e4215810d085a01bc30180d90812048c30b80930426181a06cc10d084210b43018139085603640ac817e81b3108409c842b01b20434216833b073a073402b874702b21a4209cc10d084210b400c800b014e10840868019001610b410280a881b304a41228421021a0064005836f027210b406c808f014e02a406b82a1048e0e2c17782c903890366086842106de04a412281390856036406b806f0026002c133890d081201ac091839303890366086842106de04a41228139085a01bc03682770b3e048c164840902420bbc059826f054a082406c8211053b03cc4ad421186de1a2c34180970422176213bc24506de180c04986b3016a04ac06c41398252108408685450a3e160c17384870676091400c800b085a02a4215833b0032002c054806f08c6102409181390d160a7435942138256079a09cc1e9012e07e41378213027209dc3074463867605fc0f4809703f210be13782f085cf108408682e7085e10b61e6842c885f0064009800b01521a54215874b01260194486442b83da0a8412384a3040d0b9e0e681290842046c08683c9085a091421586ab05ce08140ac876288570f24215842d80da2b52215c205073a152429285eb048a12b41b7842b0d161a442448449098110ae1c5839d0792152429285eb0a8614a42da8245095a01bc00c800b06de081405381590e9e1d1c05b84490982118c215835b07b6048a0e6c421021a01b400c800b0dd20f24104820502160732215c36f071608140e286b30e9e0f8c1ad42b3888a0aca210c61f023604a41d7c50f0c810b9e04784ad06de0e741c587bf0fda112402b80b701ae152429285eb09821214159c44d101d0aa60368019001602a405682ab0215049e03681070a1e19ec355813704bd046e08681290236049a14ec12b052f02540f342098c92006400582a70542073634086d9014e05620bfc74b05ce1a2a08dc4d50026002c15681cd023612042428487091205fc27d844d0f221bcc361866d0f961d54098839d05560a5c03587af0d3a1dd402b80e9124105fe15684d5096e01c400c800b08120f341e4850501521f2c3c386630d761a543a5821b04460b4416a813104121db4395816501d20ebc385411b839a0ab426a84b70032002c1b7811b08120f341e4850501520acc16882d508ae05fc14e865b0c8e194432c864503b603a409689e2853b0a7435b86b10d7619fc0ed8137012a26ea14ec29d026204ac347429d816a079c21081eb05520a7404a878688431a3404a876c855302d403881eb053a09cc0748095012627944f0872b0e960aa40cd870a853b090c25686870d4205cc21f842083cf01bc4c589bf023226d20bfc019001602a432486e10dba1ab434086e9026203a404a89b48237046c281840a8237073415684d5096e12b41b7827d0a0a115c22d83db07d605fc12281c5023610b40f587670e4a1ad40ed813111ed046e03686e10dba1b5435686f703d60ad40988177042e162c2c785290a42150c2ab80d50236023c07481070c05073615684d5096e2ad420481cd0c1612dc55a83eb06de116c165827d07b6115c0bf81c5048a10b40f381e9053a091c215442d895a0dbc21687370ef21f940b982bd042e162c2c985290a4a17842dd84c1151211243e7839d155110b6256843f02ea13042f085290b1616d42e48217085a119c1ad8771057e1af2215c4ad0e421d643a18173057a10fc0f58421842e13042c582dd8bf217820e6c481090a122427d82a1089a1d520bfc4ad0c92191c32886710cb2199c1218173057a10fc0f580b9042e162c2c985290a4a17842dd84c108c60d6a093c4b7021a04a4256836f08420b2c0e6827d08120ab455a847708f2133c22d845702fe049c24182dd0c92191c32886710cb2090c0b982bd087e07ac26085e10a52162c2e48217085e02cc05c830306da199a16ec4ad08561ab435886c50d6a0b740b982bd087e07ac29484dd0b9202cc0e2842f06060db2215c4ad016a10ac36e87250ef20b740b982c3087e14a426e85c908d210b2215c0b5048a12b41b781eb057e137436a86f702ee085c2c5858d0b2614a428f85250bc2176c2dd84c1155a1b941ce83930dd21bb4196846b08560d7226ec245095a0b74294858b042e05d40b9873685bb0914256801900260dbc2d685e10982112421f8aa9073a0e4c3e780cb0fca0cb41a08231012e091c3ac4127895a1bec33b812708c21df43658815048607ac15f843f042e162c2c885290a4617842e782dc88c3) (q (ReplayFast.packedGroup 6 0x294a12fc2110c5e187c28b81388423084412f861e843b01bc4d2811113e9084615d827d0552097c194827705e60b2c16283ff05860b5410882f1081e180c1c589148423087417880710422184c30d860305460a7c08083cb0c1e185c313819b012e272a16ac12b0bfd0b0e1548329057609f413b82f305960ffc116822b0272138c1cb80e7058603c414583d70696132431c85070c810b0e15d827d019a0bc412f8211058604444fb42118422180a161c06f134d09de09c824d0142091c128824f0466087415d827d04ee103c31c860b0c2617fc30b84ad0a0e05cc161812b016a07a432082170c060fac2c983cb0c561714313837d0b762a2215dc2a90c0d0876038806f058e0872132c1eb01d20992159c1eb04c90aa612f817f0c3d0a7610f821b024105fe037817e852f168c2d285f709c9071615a82bb0d6a0714366425f84be0a2e036897484bf097c1458409027204c428585150c8218e425b887e8517097c140c60704fb01bc13b89f9022226a213bc06f022604544c8425f855a04e42858640848b046407542118202102430f85ff049e2a0c0f3c22b05e505fe16482f3043e048209dc07d000603aa09cc06d12ed04d600e801b0016004c037813502460fdc16b8121017618bc09d85fe826b181c09a862e8263181c09885fe825b03840334129812e0732093c5f90b2d041e122817f014204e409481e7024e04b408383a90c4504b60378123081604361e6812c820f01b4204810d0552043c083812c83cf0ca4216824d05e6099c16582c90816079c1ff83930d21049e050824502fe04e4094836f04ee0f6c08681270f061edc3d1844d0a1e09043d787bf07d6115c3d387b3017210dc0aa4127881201b41d482a9020e097a086c40900da049c1d482a9020e0432093c7830f6e1ae42878a8f0f7d043620482a904220434347867f151e049a13bc06f0246181c094840b079a09140bf80190016180c3138623075202a414b85fe848b05fc122412d825a180a133c4f905e104b60968606848b2a4c122426380de01b44b3895702322522122c44d0c65079e00c800b05e2043415080ae83b30764309417f82520f24205812907160e741e483a10942028409c836f07b61134228817f09aa116c0e28a8f09f609bc31c86330c4618ac30786070bfe184c30d84ad0886121405b82bf048a066c26085e10a52165c2da81e704c505fe0508129071604e419483ff0b3e05fa130c61f075e18e20bfc6390c82143c0bf861e82f705ec21a425f821a180a108c06d08120aa40868210842712dc1f5850504560db2108c1070d45083e13081cc82b312d426341298252056415082a50142093400d800b089a05bc102c19304520bca0fcc34308fd079e232835a82ff0b241794159814204e40ac4129814204a409cc4b504aa125c26341298252028409c81598c7207e43174139849a0b2c176412985e2079c1f840d9896a095426340a1825202840fc820481430284094820502b203641b7811b02fe143437f82f10ec609bc152813882ab12b42438a8909820b742da40a18252081428c850d02b2028406c815502360acc37f415583ce05543704205814218ba0fcc5190c3d079e3a2828082b3036409480a10ad60a2c08dc2cb152d04360ac826681430364094806d075204340508107079a079c08d83d283cf0dbc30b806d020a09bc305862307a6112415185d90c1d0716168827c814301bc0e28123072e0ea41d0836f011e02840f3848709121d2a0f3c205095a079c37486e50dda1ab419680b90e62147c2db85e306ba0c4c26041e7840a185c0f381e9095a07e40fd85830b0e147c29285e30b6213041a08449065a1e9a0fcc4ad02a6055c0fc832d068216bc28f85e309821124384844f0f5d07e6387844f0fc1079e0f484ad0f46112426085e30a3e160c0fd815302ae1c2c22787ca838b0e5c1d483a1095a01b41b784090216041c137808f0142037410281c50dd21e8c3a5844903d2122426085b903f1071610284ad090e083c10881e7089213042f085290b6a07140e6874e8423083c2438205095a16042c185290a3e16d42f181c5098211243d3420f890e081437686d9038a07a42de81f9041b149c2c44205848608ec36c41e78dca1d1c12181cd83d207e20e2c3db095a01bc544820d041e02e40e286b907de04843df82c904ed071624384ad00de181c09082c9053a112426085e30a3e160c0fc8616821b0dbc06c83a1021a1a541cb86990252121c3408243095a0ea434884490982178429485b5039904360e280d9072e0e84094836f021a08440f3812d0c56189c256806f090e0cb41a085ad0a5216d44cd820513cd04b6096861e83cf036409483a107520e5c0f380e106de084c14e860707de0b5412f878b0a1e1fb216ac7d90a1e1e1a14ec6ad0dc20fbc28786fe84bf0f6c30383ef04be1efc13bc50f0f05097e121832d090e12b403684490982178429485b506b20c544874213895a01bc09186ad0d761ae435e86b70486121c224850f09821b342f084b709aa14a428285c905aa115c35886c502e62b220f3c4ad00de0dbc0f34211838a03641cb83a9074204a4256806f06de08440f3c2670812048c305824303ce1aec35c8487089213042f185f50d7a0cb439841e780da079c4aa806f022a044c4c44211821a006400580d9074202bc0bfc2a105e1) (ReplayFast.packedGroup 6 0x2aba069c4d109010346246823f050a04a2066c04b06120e5c033409d88da11bc1f582b9045604e204dc4d5027102061db832a80fb09fc2c2405f89ba14aa02dc14502b900ee5468578800300ec50a800113a603cc4fd4027894e009a01fc4d905b900ee4bc817114c10006530897902e20002013c16515810006013897900022404015803b061e010452e831314c900d613e82d30559009e4d5803b05fa298401f8a63142a04544bc80010056293401d830f13a6009c03689fb011203ac2a78277057614e404e85030a4203340e381c9035600d4021806b147e29740dd81a502960cf40d381930776086c16e403f93f600044e98027142a022408880eb0a9e09dc15d853901a601f452f8043007a297201dc979000200ac4e98a15120200ec52e803f098e043c020831f14be00e44fd404180960c2c2628308807f28544d5897900022934530803b14ba012c4e9802700da23fc48189fb0112044407580390a9e152c13b83af14be0aec2ac85390b820c7c01e80d100fa02041848a630246010401f81cb06ae22241f883e507ce17f419e840509020f1c26888a4807b012c17b831f156100ee4bc80010056274c4fd8089007626ac55281ad04fa0ab408781c701d6154c0e081bb0a3a28b40cf8a3e8077274c4fd8a150222010c04484da8073022401380d30a7a152c075400193f600f4530893513a62854044803914c60b6c2a7854b020e0aec2ac8237000100e64bc806d076e0cf2000c9d3004e285449a80cf013a0cfc47f890300b6000401c803b00be026c0c28a4c80bf062c526403d94ba00f402f8a62807b285449a831513a600f4013851b0a5a0ebc4fd82db8112149202fc935007a0c5450a89d3004e146c29585ab060e0d5c29683af00be27ec53083b7142a274c013808901a6297c20483fb021e03aa11bc31d14c904fe20483d081bf08c406f82e6827b0dd409f411786ca0ce204dc0cf0136000411b81f70b02161410a827f022e063416d813c8a4b044c07544db89b603aa0c7c2150ad2063a19ec2f70655034e19e80d28a4700b440e40d181a204f411a809a8a43045403e40d381a602721afc35f0671147e0c48aa08a37033c02d415b839201fa048c02b00e9001e0a281af02b602440034505893a092c21045038232020227fc14d084d02c6024832a81570654428400d8162003405541ab838e07240d5435989e613b4024835908fd13ee08c807c89cb0e2c1a744e383922a420a3c147035106ae0d58a3e859b0b3416e433186620232134c4df04d1031e06180c700451376546807c89b709dc29c807c833f05140cf44cd8096008a023c04700c91326028808680070464122800300f9131e0288082898b0114553415586e60552260c07106550876258821c86ff0e1c1bf4493896229fa242c4ad09810d76259835c890312bc27f41f783d207da0fdc1e903f511e62f8856088d717142aa42c38bea0b0a234c5f50be5001e2ef800688cf17bc2df44658bba11aa10bc593042d001e28d800688c701bc091417f896a05fa0bdc4b902f5118625b8ab4886b12d443f442d896a2aaa0d4c07103510c3617b830c810f01bc043426b83de09aa0d3c071034d069603881a486730be419c407980da01e2039c06d00e510ae25a84c4811b07cc0464421896a1322103c1ed040d106625c8434881f124c540430985ee0c221b6c2fb0831053e0f8814e810701bc041407580da01d21b3c4bb06cd0da625d836c857312ec1b441c5857207120d5c1b7116505c6036888480930eec2074047808e0124118416980e206aa042c171001e05a2027c06f009e0744042440f877211fa030c06112c5102e28e855287e3085c2d28594875f17c42a6436b943603d4500435b831600021acc2f906550d0e26d813885db22f445d850d117d0b9e022802d00c909a60f782cf04d10b760f7826885ab12ec1b542d18a020fe2161c5db08d5018607a895880bf17c429f400180c2000402f42bb8bbe1502156c045155d0aa616f814085170bec23f42818baa157213ec06d008a020a13bc5d50aa1097e0f981f10045093e2e1857e843b05d453f4211896e0b442ce4139896e141209ac255032d04c63cc81310f36141c3cf41318a1e1454412412f8a6617bc2954121896a0e9c3fc410d875a02ea083c5df0a5d02ee25a8882814712d4266401d80da258400e80a30175007605d801d0016006413e81070c0604bc095828b0c7a18bc2ff84090792093c17882f3054208ac05780e6820f02ec00e863d054e0bc205dc01d0c7a04342cf80bb020e04e413084b5153d041e0838138821b02ec086861f02720074194812104fa0ffc320850f097604c431c863d072e05fa090c6cd0d96143c08386c7096a05fc098410d827202ec19483fd04fa1afc35b85110d9902ee08680bb055a04c430f410d8272007431e810702420ab400e863d021a103a090c13909fa00741088407026a1e6c0908107043a1ada108c1350f1905fe12b8a9e824301bc05e817f02420b5c3cf413382a6289205dc1350c3d0076108862f04be00742ff8133014705fc303401d8146097c10884e30652007405d839104ed02ee1948acf05960fe200ec0a30176097c108801d0551028e037812305010076127801d0146039a05dc21109c60ca41ea828a803b007400d800b0026030405d42a98422138c194827787a2)))) (q (q (ReplayFast.packedGroup 6 0x5a2113c49d0a4d089624e824b157d07c624d839f0841035e05b832d012e0d743e180d6807f0a6c01f405d80621532019c05d006606b42c288fd035e23ea0f7c43b08c907b645782ed0a16145428b88e282d30eac2104159920a1334478405d91f201dc478403388fa11c4112821911e207b42be88eb00ee065c47e815911f624240f788f90066106448284db0a5a11e4274841b044d00ce47881ed043208940cb803311e207b403b88f911fa07bc484821908e20564112819711d615f402e805103e22aba02ec02511f623f4112822311ea05a40ea805c83e31164113405d80ba22a422188aa83db23f447884cd03e201ec484890502d207b4021803a83e307c447842798c86097e287863a83e300ac0368225043223d4484804504be01dc0f681930c1907b60f881ed0302061c47c802f04f2059a113c85710aa10dc42941ef83e608941118219044e0dc40c388e8806711f42388033084d05a60f881ef038e05a447a81c911f504e642e827110c103261fb82d7019204e423b83688aeb0be41ea83528aa7138414545418452064a294c1e510a1147e16382f28a3b256c4a980f312c90f8e194832700450e6e015839a857f0ca41eb4265857e09921f0c69f0c66008a1efc3e307be21341ee884487bf0f7c1f0886c8993014c264406180c200021f1c86f10d60f8c42342c184860552069c4d30582034a28dc06f065513ae28f89e90a522652166c4df0599062e2758a2b031624b2275c4eb14b606144a244eb830e062449941a38972154c28e81a288f7232c13888d888eb11ec23a83c089d300942ba43138042053c23d8475062502f605e84c187de049224ac5411331105e0008a0904ba292a0bec17d082e053a223c44708cb055c51b445f8232017a205c0ed081606721f6c4e908be13aa0f9c1850317062c51b404183e601021a2c4c306890a5e15a82968293108c0a4436d84a205620fdc49503f50cbe064832e805b0c7c0164149829210c41b6435b863a0d6a197c3ed065d00ee01d807e849f070c1cd41e3849e078a03cc10300f1104e0158550866b02d41c484c108c90cc61d5850483f708e404b81fa858712c420982c2817f02f405f80828187141c432409f8186027c19840c5955e0b4c041408d866a0314046434780a20c2a006c347001901760c2803700b900ce0f881ed006607040b341f380de07c40f982f70a3516260c980648b0b07c40f781a88b070b7c310457f90b6217c13d88648afb07c40f781bb03511336036802b03e207cc17b84cc8a47225c13d889281fb03f45594073838601ca27bc0c9057104fe09f821d09e1037e2be855e81b7036c06f44f189e213da203c04b0a4505061718407028115f62b7819e834705140d1457989f211522bbc505084212640b645758312016a2b6c31d12850c4e1e0832a86230c4418c831314d90c4653e831114dd0ed64958311124d0dc647788ed04610d160718349076907e61a281f8827b0dc409e4041863e01022b5c1cf010d15a608283d886370c6c18c831d127514be1708a20899310cc18644b981ea09742b44361864a0d8418642f585ea17a2161c2c30b9606aa1b1c1cf155d0c1e05e8230855306c418341d381ea0aa208fc11f03a6132219fc1cf05590c56172840502810c1e16f825d03c614bc2bc41e5867e29a418a8940823b0c1c4c240dd85ca0792065c3d507b20d14024408b897212ec028830c809b013408e836301160374065448989720c32197c32f091115a608980ec859b06a416681a4894f129c560456188da11d4213453d861a12ec064823081b7036c17342978a2a0a5a13fc04b04fd033618f80cc807303cc01c435f885a14f20a5c2470295057611d815c843b0ef41af41ab88760872060c0c10355157624c80d88aaf21cc433851510e9155617b8ab08a470c7c291413f876e04fa2a8c1c3154915360dd807285170be414542db81e60b6a2a4c1c108a910ae24d842a8a8f158c2be4545830a00dc012805d80ba14ae2958a8d02b5105603884148a83279408c8a1685d3049c2c0418d82e606320e6c48f03990a5e120848304ea134c14b82e88a7f01c40378997133209744c742b389a60aca29ec01b00161414440816c8a671d9c3a182850ef914be2b781a08a53045450342ef85920bba293c24b040d147e28f899d022626ca28fc1190222288a096c6310c5e008a016c02d025907f615182f0832300bc0fe819102cd13de27b847e8a370144011403b807607820dec033037a01ca0d1c25d0345139e0188aa489bb0eac21a44db804a147a26cc04b0615135e0158aa4898b1094211847e898307ac15f83f0828f06dc0a34079838601e2244c38b0571120654a80d088d30edc26044658bda12121a0c32d06810f9e06082d4878f15bc0ce417f875605fa1cdc10300e5017e01b805f00b90c6e4a0831b14e5000e2a58a8d00050e462b1854e870310c4186437f897212dc22e437d89a2034e06984e708d217ea1bcc20d08c90cfe18e8313126d0ce610685f6860f0c4c4bd42fd806e0172122ca8b04890aee43e82bb05fa0de41ba88de85fb23741c088e085770e141bf837d11b501a6033806902f22a6214fc39d064109fe18f806b07360c2213bc18302cd08de02b8449071212f20e5c4d507d611820d5c32f07220b520b8c4d706550576244848482970a7c177412980a2) (q (ReplayFast.packedGroup 6 0x1e1204cc3ed05b2026427e850b0b32149c2c880a5014e1ef43eb82ff101902be17c82f707d60e4c1b34099813218fa052c01105f2007c12b849b03e20e7c052824b0b1902760c1880d0042004418782ff0fae126c06c816d0b0502661f68099013a116c2be40998132148c05e80c1015e03540598591014e0322059c4d307de02cc23684cf02d2164405380b70dce1e943d887a90ed6115c246832d03d60b0c3da40b788ae034417f87350dea201c33787e30eee076c2588441016d034639686eb0fa2199423e87c50ede076c25880b780ae02dc06840d58aba048406480b308da0362064c7c110220bfc3ed40c187da145c17d82f70afa1ccc06482b70fbe12cc060855d0306220406c817b0fe61d4c24d87f703d208d43e4817705fe1eb41d6866b016e1202060c3ed018215f205ec52307da145c04e857d0e661b0405e80c181821fcc053c44f014d03460f5818e8183106c37880210022060c22b816d0ea607bc3fb40bd856e0fb428b82fb05ee15740c1888101b205ec3f9875309361fdc0f482350f9212c40bb82ff0f5a0eb405e866a813b148c04e81ad014e115205ec0d1016a2a52057c2f909360e7c05285050699029e2ae8276813b0264291802100220be400b801f0b22029c28286850d26113c1f082ff013a1a5a053c5230b22189405286110c520bfc2278634814b0be41e5809d89360e7c1a64099813203c4008801f015e02740c18596813b02bc047828907da145416c82fb05f213dc293845707ce12c4052809d06de0d241d0838b158a19d43f3877b047e04dc05b81eb056a03542a1821502ee116c0c640a589620fb427b852705b2023c144851505f60be41a58ac50ef607ac15a80a7014a19d411f813701f203a4364832f08b61f9c0c680b702ee085c23580fa814f023c14480f10022007c3ae80a7046a07342c0812704ca1b2416b80bc813b12c41f6852709ee0b6428a82f9069a0664254809d08b61d743f3818d03d208d40e682b702ee160410a80b90d9202ce16b8a86815f03c41f6851505b20c9c008801f05ee0f5c05780a9030613dc293845707ce02cc1888321070d02ce078801105ee0ea41cb83870fce0c1403a897c813303c41938099044a06f41f684f70a2a083c05980e70eb902ce1f684f70a4e0b64144851505f60be417b81e9046a07342c0834f09ea03041d087e706a212cc252845b1012063415b83fd087605ec12983e7016605dc10a434f851208d40e6858708d604dc07d420f86e20d3c272875d06de0e843f38675026e02dc10741bd87ae06f2112c09901e208940dec01100ea254a04cc0f10132148c11281bd0a390dc617c84a906a5039e07883ed09ee0c9c00882f907ae12a41a883a10cea04dc03a8962813303c41f6851505b20c9c17d82f905ee02641ea83d7044a149c3ae81e9046a024c27a80c107421f9c1a884b3094a116c404818d056e0ff421d817b04a60f9c0bb80b3042a0fc42c085d106e2107c24940b38166039a1fec2b7096608d40f4815702e60dc42c08215016602e436482d70981026607883ed0a2e0ff42ba859b0ea602643e4459b89ba08f21fec51505b213dc3ae8093013213d41fe87d2847b08f43a680930cc915d62ba839f069d16662be87a10f3a14243c7459784ae029a112c32705f20f541eb849b073e0d420dec225037a089a2cac4a30999149e29385150a1e209a2c9c4b709aa00cc145459185ee0e9c19045238a460fb2269c2f905ee134a2c7c01708b62aba282c3ed064e004417c801f07aa1aa41eb85150d4a0e7c12b85050936163605383508aeb0c9c24d8574825703a409589e687df0fbc108458b8022007c05383a1015d161621086368b071bf43de880d088e1d822bec57d104e14443ff457d8a2e142c40144f789ee207c28c87fe8a9b12841a645279046142c40f45238a2a18ea27bc5150a2e1fea27ac6750a2a1972277c2fb05ee201c0bd86f489a70e541f58366899b12dc26a828a86e308d41b84437886e18ea22ec1f7049a147c22e447d8f4a10e43e644778a0e18ea238c7b90f7a141c3e0418d831a1c9a21dc43b0df91086210860c88cb0c8419183a900c909de17d8021002209dc24c842687cf0f9c40b44438e361c6421f86d288771b8c28a86f887cf204c28a8796870f1e143dc85150f790dde1b782f905ee18ec1c383770c020f9c3164421887e18ea1f6c987144200442a883ff07da29621ffc011154a07f403a43fd87420d3a1f6c58300010ba655d82e90831079e10f81e685ab0ffc1fe838b05a90ce6291827184e20a1444a421d83f20872177c29d05dd05e61298178851b025c20c41f7849a0e3a0c6c73f0a2a1cea03ec48f02a607dc03e818c841f08e4049848f051a083a167c3ed067207da01fc2cf007d0bae12682ea831b075c0c642b389320db207cc2b301f211ac2cd44198472073211ec099012a195a0c7c2b702e608f40c742d380520eaa0bcc17905a5104618f843109b109a61b98340845313bc27a828a843706ec03681cf034a069c00a8021010e09a419542078946081a0cbc2290436065a1d5c41f00b50e961f984f685330a6422a426589a6099203fc07f05f90e8e062812480a7014c219830a825f06ec0d2407f825e01fa183c1bb09ad0b4e169830686e3123c14281f686bb0e8c21542578936095c1d2842085db0aac208416984ae) (ReplayFast.packedGroup 6 0x5c2040c0110101029e0088354814b004419540238022008a04ec0e105cd026612284fa812f072412e81190a0614d41d7857101de00140ce4095859a06a2047c25d028a102a043c011006a0114015827d009e01b403b8081024a087c05f858880fb137c135406b8a16143c43840658022020410840578492058c2534021834a22cc27f401f86d6000200bc24d05d605842a04011803e00440538011002e0082008c011003e01ac02b401780fa004600f80a5002218a4019805709421334054827907d9004619d801100ae007c00b817f0043008405e40178022007c00b839500ca008419d80a907da18d406482ff0a1e1ee2032c01f00ae0be417b84d50425008605483ed04be015c24f8098802f004419d801f014e0eca008c36f0152007c1d383930752004411f82410ce9004602b8011002e127c31a401781520fb402b80170a1e113440440178066015c266809d1021004617d8011002e0bdc010832300ca05ec21b8636804312440548057010e008404b867508a2121432785e30e5e103a010c087011e106c02b8021002202b43ae86750946025435284510556081c105824902d502b605483ed0a1e02bc1f680a90a1e02b2057c03300ae195c2ca867c815b007c02b80950c86181430c84d5079a0bb2043c03300ae021c31d80af015a1332057c3ed0152143c32140878c7612440548057090a178c3978209081e021c2288710813b113402b406b879201aa00fc01f07da0274318401f80ae125c31d863107da007c28c8620815b128c30c40a9803e188204ec01f0c42015c28880998b26190a035c2f90a99007e02b801f0c5212840358605064e0bec01082f905ee0bc41508295054a187430881a9013213340f3809d05e608b416382c908fe13c430a82d50c1206641a9819b06d203a42c583df13e1027611082288133086411182f280d7015c03582a707fe0f3c085406b8c52007e04c80210022005c00f806b013a04b402b84d5096e060417d82f90066115c23f8637093e125c25184210c6a18ec1bb861903560bd40ae409d80ae01ac165809b07b602640c0833b151e072c304862d0172029c22b863b0b0a0b02035c64300ae113419d806b0c6202640c08011002e0bdc23280bc80d70fb402b850d00d618ea04cc60d05f60bdc0bd845c81270a0c1384087890e09a2035c49706d9019e19983a4800f158c00340578c7e0fb405d80570042004400b801f0c76144c096405780ae01ac17b83a90641015e02b864301260264178806703fa0a44300861d02561812033c099017601ac22d838f048e07dc01081a5010e01f41b780670ef61c6c39d819b013901f617b832080cf026405d806b05e2008422d81a5010e0e3c123801103ee059c1378233015e024c17b806708ae0c8c22a80550ac211841ed80a9016e02d403e87390e4610fc2ec407d8022007c056848303ae01f425e843f0eb502d632784430e221c3405a815480fb01f40eb8153087e270433980970fa102a632586df0da61b5c36d86eb057a066c04b82e88127015c3218099071e163c14e8608810f0b2c136406b8176026402b83ed064e0bec17c801705ee00cc049824d03ee05ec28f81e705e6208c238881b0e820b24162806b095a120c21e81770d9e021c3c080a9019212a416a876506d208ec3f7833506f619f41d084ea815309342128204812702ec04c80a90c1a189408d863b0906090c22480c102e60e3c17882470c020e2411b848503ae178c397826f0c32184420c82a301261812060c4490486120c1c782f1048e09bc22d87230ca60e2424285d90bc61c0439782a30832024c34440bb8176029605280a7814e164405ec6350c4a0bfc31440bb8132015c1f683270022007c05e80c103ea03444018869021a02ec1ae867d07320f443ed80ad012e0fe44de840513b50346128838e8183026412880c100ae060c3b240c1871e026205ec09900ae0db418780a704a2126c1c780c8816f05cc0ba8738816704644f340a980ae190a04cc0990c41027638d875d0042004437c816703ae04ca02bc0570c7e11dc1f6406b864e08b4162855280cf0bdc14f4057816613f41938011003e015c033810d017616441ae867907321ffc0c187d707a21fac1fc8761015a0f7404b89da80cf029c02b809d0f79015e0538033016613f41f6850900ae1fcc05280a909ba029c3ab8591014a004400f80ad014a1f34337809704721ec41c182f701760e543f1806709de0c1406b831d13a9019e008801705ee06040358ae280af13441f68509016612bc1938011003e122c02b810d017616441ae866b0732060c3e483d10fbe1d4c056832d012e02dc4ee405787da142405980bd0182015c3e4849b06d9015e01980b309fa029405484dd014a1d34008801700ae05440ab86eb00ce065202bc0a504a21d3402b83950f8a004400f80ad014e0bec01082f701a21bac0bd87d108720c1451b89d502de08f40fe869681a31d340108011030205b422340578cca0084008801705ee22042bb86eb00d6055c02b83b481831eb405287a4817b0fb428480b305fe02f43d640a9896a0c9c008801f0662127414584e1058a0a3c0a580a9044d02f617f848b017613740c1836f072a19843a487a9012e02f42d98340817b0834217828c816f07a420f841d06f207ea059c4fd01320fb42cc80a50f12029c2c8879305fe))) (q (q (ReplayFast.packedGroup 6 0x14c057819304920d141e2800c800b044c20f80290632100c02a80eb000a2a6c2af85650ace119c14085a900850156201854f0a960ebc2d385590b82010e02a8300807301140278043003d009e4ac806f010201a200fc3a30105005e1a583d88007007c013806d0056093c04080010006267c51a8a29060e01d2001c0270056007c1278001013200e400b80f50005005e03680810056093c00089b114f2295c0da8307012e2922001c01f0132009c0368081007200a4015824f0002107c00189af134606d418381871342016c1c884b88007107c02e801f0132009c03680810072048c19e83bb0056093c025811100060c7c26c8309002e02341f1830702f9005e07f80e1080e222c02b800c800700ac127806d01020c1c088841f000209ac0018a55148e06d416f818704ba228444e88a3002e227a001c1110052000c044855f0156290c52881af030e0eaa055c40303a602ac51e4039805200ac1278001132627cc50281b505be107c0c3830713de072402d854703bd009e04c805d003e009c078806109f225a401c803d01020afc215863900c726144bf84bf130d00e60918985129625644c18971083e044407981871092181c4a8883b067a00b4265897f1096100c18c884710820f0c0318843070a20a2013c09900ba007c059803d015a25a40408985129625644bf896d083e044431980390ac2254401381010c05009e040800104d609740d987050d6a114c2cf802705de14ca059c94b013225644c189710222022408a40ab8366068a04cc01f143e266c50589e712c600ac1278a130002061c0da8029083e0c1c506814500b6072412e83c70abd007e02e8a1b130200ac4d68a3314ea107c00f8a010222026401e8a710072275c07e80010112050453b409980da0cf409180fb1091007e0788073003d02262ad8559075e2a3409d407b80da070c039833d01f61154054829b07820ccc264830d021211640d3402d809600b202ec05d060e011a02ec03b1462293c5208a691432061c0d7805d01ba29aa02ec145035e15ec23c8a9a80ab04f41f24047807625ea021c045018a087c05f8193008d00ee021807712b20174478897111e6010c181803b010202b4037896d1296138c0e485350ae2015400080d5023a188a02ac0550362068202ec03b00f6258c4c188f111e6010c181811d00ba13e406881010846109402480b107aa0f5c08d839d081901764c1804312b2258c08989710002018402a805d01d901ee4ac895112c601a64c1897102260b6c079805d8a96156408a405584b609740a3896c8087010c01d401586c606e400a80b48087010c181805d12e2268c043805480bb039c021805d00da00ac040824f060e021c4cf89af000203a44cd89931342051425c89b107222a6a02ec94b12d226140148187008a0cfc557896d038e06bc06f83aa808701a44b8806d01022954514804313e613ec29a8537075e041c086802b1426093c16d800113a212e407f805d147901d6074809880d301a40ca809d00ea182c040407580d202740ca807b024620ec05980bb14f101a60348081015a01b44b68969130a06bc064406980d2280c4c18a1d005602ac127853500020ebc05e8307148d01a603d8123016615cc29c828100ea06b40448001073625a44b18985130e061c172883b00d220fa044c1b513da282c51c80f5062901d6059807b024601d405c8969130a20f406481b912d901d605985730a6a11e41d78001024a0c1c01580b3013201d407880ff0111026609089ec811302244f780c9140902262b9853508f20ebc04c80ed000a022412e8a9b139d04964b4895900c2258c4c28a9b000a1492090c097144d045618a898681670454059411b82462104089811513250166178884e800f06140ad852b0a6e001c02c403b8076294a086ca5709b624c205dc93f140628d450e8025062e02ea055c0430a422a8c501403b8076260202ac32303ca02aa01dca7500ee039c01d80548157065404e88508077010c209800109ae06b40e081bb0156061c01d81c9148902ae51c8a2705c202aa07dc56101f502ae0d880aa821707b453b410987820c4c19b802281f711d41e0846f084d03260c38043039200ea055c0430192056a02ac055135901a6126820480ab015403480aa81f303ec000406981ae260403480e7813a065418183230a51027607380f9128101a607e821b016200c4156806904fa00d404881c703a20114000806f06060c84070809d0302064c10f8255024a0fa41f983b1013e008c0a1810914ae292450282a9143d042652981e10af611e454d8a3281f702dc2978a1281570154055898081f3039c4988187125102ae07c830300ee03ec19181e5031602aa07dc109012103e618181c309ae0c8c0f28077032a062c45340ef837202d2074c1b1036a289a073c1f314ae062451440d9948a06c4529405581ae036402a819506060c8c0f28a5303e6214206cc981035a135c49e40d780ee260206ac08100320edc0688423064204fc204838d05a207e2068c1bf0af1032629d81c903c5031e14d8298818300ac2a8810900e902660218098817b044412e80f501d902ee088818900bd02961df80a4817300ac12740b7816e29641718000816f0b7c00040698056011403482ac816b073c0d240118022031a058c0110a3502be00880b0815b004423440a98022) (ReplayFast.packedGroup 6 0x6000832900120132000c009000e012c0108003008605241ac833d006e0eec02580210772131422a81b700fa1524024802f001600040af800e80030eec0258021077213142a48455036e01f4000801f0406003a005c04b004203340168105019500061dd804b00420ee42628455036e01f42a489870772028c10f82b9086a10ac0c1800b00020b8400a897e80170ee4051821f057210d42158183000225cc00a800b00220f14018809304e60a24461400b88022952004c00700960084001802f0086052413781bf01a213e4212804100920cf405881230c3e183c31c863d038a0f4c2418a5906fa076422d8640800f00cc00680430012000c04080130042002c003400d801a010c004808101f2187a006c003008600240408033002e004c0108019029209bc0df80d1084a00fc00685010069005e02180090102004c01080190006052427984ed0019002601980030086002400580070442147c1bf400785e2034421281bf02920124003833d0a3e0072005c1e7032e0934542845c801300cc0218003029200e4027800906b201bc03884631162181c30f861b016e14fc4f3849502321052004c003008600e40278149008a002c2a481b7009a012403e8017081a00040048203095215a200bc003008600e40278149008a013402483bb03f200940138051002d009e00180430072011402781490a92013402483bb03f2009400581b700fa048c0138203044e057c082801f068608ac0728001005202dc41f885f106204ac415402993ce00a407b894c803f0414015801f0002257407b80f51299009e001804300720114026800b036e009a026c33d08c6187c30380b704c50116001804f02921094024833d0162118c303863d0c3e02dc24a8285050e185c0b2860e8073010c001814904de06fc06884f9084a00e4024833d002600fc192803508ae0c2a01fc151009a18f430f803f02c6185c2478235059d00d6192835f026201143114025898607fc255400b8006010c068804f0292115401a803306b2002c00d806d02d6065c04d8024809f08b40274007829208641238049067a002c003404f845e11cc045837f05ba051c0ea404d8c1e187c305803f03ba2962002c365077a0fec19e83f90026001201ac183006a021201fc0a107a600fa022c56d14f5010e06b80028083157413f842c803b183c00e860b03ae184a01fc55d0c7100e625a84b70056242a00bc083018a005a01bc04b08ae1364186831f014d00d609a888109920e640294031867222344488275111d009603888870c1e0984012402b8aae01ac0618862803f20b4419882f106a20dc41c8445003d00a64178835106e0a5c418402594b20094000402780fa003a002c457000900960d8896e804312ec2444017806604a402784590a79005600a801704f6235443d837511ad005e43b88c506ea231a00ac8cd10f20dd44674011802211ec469401180220a1413d88d08023230413a88c8801f0004004c57f027209d41428858800f006c0b340038076000c00a806d000e004400480fd0386040c27c857914d6003c0ca809d03ca0c8c03288b71172142c28388ad056622d2008c03b14ce001e00a800700f20022007c2b1055e091c48e4009800602740ca8016800f000c49e8a33002a001c001809d002215440078009004a008409781c70061002600a80070006154400481c300da0cf41878309066600a407d83c101521152008c01100a2005400381c3000602740ca806d067a02d40e7856b001e05340d3807300f600fc063829307ea0fa421384990215004600a800701fa291452981af004d001e519801500da0cf400381bb153a0252003c02b00220004001809d000d00ae00a801109ce06ec0158021935a294c2a28a44802f03e402c401180a2000c0108011002e0c3c014c5550635008600a821b0052000200bc015120e022c001809d032a01b419e8011014a047c1de801701f20bc42198431115a11fc01083248023005410d8010806326b401b807e800f00c4012831d1362292452b800713b100c601289ad05fa14b423c8a75148a0364169402b863a29d2014ca450366294c013c14514ea2a6c2b38a1b13ae14c4067835a8047141c0694021809a08c4261820101c60bc412c401f8a0e105a008c06d0062004200bc05106c20d1a008c051009e131c00f83130021001e01b8006802b25a401d897b000626040ca890f130a25644b8831d031200a400b81af036a25b400080ad1306005422f894a802f243c4ac831d031200a400b894b00be182c08c80811305005e4878051002e0d8c4b64017883e13a42af856f033e071c094400d88fe08741b28325061100161fb830c800700ec0018005010e024426b8307016203040d681c3000228cc01a82ad03a2071c13e810f01e20564015804500de0034045804101b600e40338179032609541f48381029e008c04f82bb14e100364fe808f148100164c08047000601bc0408963011601144788969130a25c44ac89830226009c4a8800d12fe100c00280f100c213e402181ad035e15e44b6840d039e005c0104043883e061c01480551536016c02140558632157c2b3847908ce16a42e983e506020d5c1b9830d0852112a021c14301de25b2002c98312fe100c4c28319000a06d40008063081a040427c889b11320d741ec400d867a0c7c208840701c2)) (q (ReplayFast.packedGroup 2 0x12004c0070076056402180010102000c31e8007007a00241af861f0c721454241824114b203e40a8826f037e0344167860f0c2e07740b1860a800300cc021800104ce0004004c00700960084001802f00860524178826f037e0344212804100920cf400d81910c7a18e4179838f09060b1432080230c35) (ReplayFast.packedGroup 1 0x300ee011c01d800702b2010c0008081000e000c00484ed09e600641db804b0042052423f81170792)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16231 : (runProg 6 (evenMask 217) (s16231,get4 s16231 0) p16231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h77 h80 h98 h103 h118 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u117 := (R u119 (R u118 (R u101 Z2729 101) 118) 119)
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u116 := (R u120 (R u119 (R u118 Z2886 118) 119) 120)
  have u128 := (R u120 (R u119 (R u118 Z2887 118) 119) 120)
  have u104 := (R u120 (R u119 (R u118 Z2888 118) 119) 120)
  have u88 := (R u120 (R u119 (R u118 Z2889 118) 119) 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1349,(R (R (R (R Z7371 u40 40) u46 46) u77 77) u104 104),Z1349,Z1349⟩,Z2441,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z5026,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,Z1511,Z2946,Z4126⟩,⟨⟨Z716,(R (R Z6502 u40 40) u104 104),Z716,Z716⟩,(R u34 (R Z1736 u33 33) 34),(R u119 Z3251 119),Z4316⟩,⟨⟨Z989,(R (R (R (R Z7010 u6 6) u40 40) u46 46) u104 104),Z989,Z989⟩,Z2236,Z3563,Z4512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1382 91),(R (R (R (R Z7467 u40 40) u80 80) u104 104) u128 128),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2563 u54 54),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z497,Z5247,Z497,Z497⟩,Z1539,(R u121 Z2978 121),Z4170⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z6764 u77 77) u80 80),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R (R (R Z1865 u98 98) u104 104) u116 116),Z3333,Z4370⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R Z7099 u40 40) u104 104),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,Z2262,Z3616,Z4552⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4774 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1401 27),(R (R Z7597 u40 40) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2657,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),Z5591,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1566 27),Z3076,Z4228⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6859 u40 40) u104 104) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z2140 u46 46),Z3415,Z4420⟩,⟨⟨(R u118 Z1140 118),(R Z7203 u88 88),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2325 u77 77),Z3752,Z4588⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4847 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1467,(R (R (R Z7706 u40 40) u46 46) u104 104),Z1467,Z1467⟩,(R u57 Z2916 57),Z4084⟩,⟨⟨Z606,Z5820,Z606,Z606⟩,Z1621,(R Z3155 u117 117),Z4270⟩,⟨⟨Z922,(R (R (R Z6934 u6 6) u80 80) u88 88),Z922,Z922⟩,Z2201,Z3489,Z4464⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z7294 u77 77) u80 80),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2392,Z3858,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1357,(R (R (R Z7394 u77 77) u116 116) u128 128),Z1357,Z1357⟩,Z2462,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u1 Z411 1),Z5063,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1516,(R u57 Z2950 57),Z4136⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R (R Z6614 u40 40) u104 104) u116 116),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R Z1813 u103 103),Z3267,Z4330⟩,⟨⟨Z1005,(R Z7037 u77 77),Z1005,Z1005⟩,Z2243,Z3570,Z4520⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4734 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z1387 91),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2594,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z507,Z5334,Z507,Z507⟩,Z1544,(R u121 Z2982 121),Z4184⟩,⟨⟨(R Z776 u77 77),(R (R Z6798 u40 40) u104 104),(R Z776 u77 77),(R Z776 u77 77)⟩,(R u101 Z1902 101),Z3341,Z4382⟩,⟨⟨(R Z1093 u117 117),(R Z7113 u88 88),(R Z1093 u117 117),(R Z1093 u117 117)⟩,Z2267,Z3639,Z4560⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4778 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1422 91),(R (R (R Z7608 u40 40) u104 104) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2667,Z4058⟩,⟨⟨(R u91 Z557 91),Z5601,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1585 91),(R Z3101 u128 128),Z4244⟩,⟨⟨(R u65 Z866 65),(R (R Z6886 u6 6) u80 80),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2159,Z3437,Z4432⟩,⟨⟨Z1151,(R Z7211 u116 116),Z1151,Z1151⟩,Z2367,Z3784,Z4596⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4867 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1496 u77 77),(R (R (R Z7772 u40 40) u104 104) u116 116),(R Z1496 u77 77),(R Z1496 u77 77)⟩,(R u57 Z2927 57),Z4094⟩,⟨⟨Z621,Z5974,Z621,Z621⟩,Z1629,(R (R Z3182 u46 46) u54 54),Z4278⟩,⟨⟨Z931,(R (R (R Z6951 u6 6) u40 40) u104 104),Z931,Z931⟩,Z2219,Z3508,Z4474⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7300 u77 77) u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2412,Z3862,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1372 27),(R Z7418 u80 80),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2488,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z462,Z5125,Z462,Z462⟩,Z1528,(R u57 Z2954 57),Z4150⟩,⟨⟨Z726,Z6731,Z726,Z726⟩,(R u34 Z1820 34),Z3274,Z4340⟩,⟨⟨Z1029,(R (R Z7056 u77 77) u88 88),Z1029,Z1029⟩,Z2253,Z3577,Z4530⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4757 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1393 91),(R (R Z7531 u40 40) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u119 Z2632 119),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z511,Z5370,Z511,Z511⟩,Z1551,(R u57 (R u27 Z3014 27) 57),Z4198⟩,⟨⟨Z783,(R (R (R Z6821 u40 40) u88 88) u104 104),Z783,Z783⟩,(R u121 Z2100 121),Z3357,Z4394⟩,⟨⟨Z1097,(R (R (R Z7148 u40 40) u104 104) u116 116),Z1097,Z1097⟩,Z2272,Z3713,Z4568⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4789 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1427 91),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u120 (R u118 Z2794 118) 120),Z4066⟩,⟨⟨Z577,Z5656,Z577,Z577⟩,(R u91 Z1592 91),(R u57 Z3106 57),Z4254⟩,⟨⟨Z883,(R (R (R Z6909 u6 6) u40 40) u104 104),Z883,Z883⟩,(R Z2167 u98 98),Z3446,Z4442⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R Z2376 u102 102),Z3792,Z4604⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),(R (R Z4901 u8 8) u72 72),(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1501,(R (R (R Z7797 u40 40) u46 46) u104 104),Z1501,Z1501⟩,(R u121 Z2934 121),Z4102⟩,⟨⟨Z671,(R (R (R Z6070 u6 6) u40 40) u104 104),Z671,Z671⟩,(R (R (R Z1656 u80 80) u88 88) u128 128),Z3194,Z4288⟩,⟨⟨Z935,(R (R (R (R Z6974 u6 6) u40 40) u88 88) u104 104),Z935,Z935⟩,Z2224,Z3519,Z4482⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7327 u77 77),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2420,Z3868,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1378 91),(R (R (R Z7453 u40 40) u80 80) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2537 u117 117),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z478,Z5150,Z478,Z478⟩,Z1534,(R u121 Z2974 121),Z4158⟩,⟨⟨Z739,Z6755,Z739,Z739⟩,(R u34 Z1832 34),Z3283,Z4352⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z7071 u80 80),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z2257,Z3591,Z4542⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4767 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1397 27),(R (R (R Z7545 u40 40) u104 104) u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2650,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u27 Z531 27),Z5381,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1559 27),(R u121 (R u91 Z3040 91) 121),Z4214⟩,⟨⟨Z790,(R Z6852 u116 116),Z790,Z790⟩,Z2112,Z3386,Z4404⟩,⟨⟨(R u118 Z1130 118),(R (R Z7184 u77 77) u116 116),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R u101 Z2307 101),Z3721,Z4580⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4826 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1446,(R (R (R (R Z7666 u40 40) u88 88) u104 104) u128 128),Z1446,Z1446⟩,(R u120 (R u119 Z2839 119) 120),Z4074⟩,⟨⟨Z590,Z5736,Z590,Z590⟩,Z1606,(R u121 Z3138 121),Z4262⟩,⟨⟨Z901,(R (R (R (R Z6924 u6 6) u40 40) u77 77) u104 104),Z901,Z901⟩,Z2191,Z3469,Z4450⟩,⟨⟨Z1203,(R (R (R Z7268 u40 40) u104 104) u116 116),Z1203,Z1203⟩,(R Z2381 u102 102),Z3833,Z4618⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z4991,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1506,(R (R (R Z7808 u40 40) u104 104) u116 116),Z1506,Z1506⟩,(R u121 Z2941 121),Z4116⟩,⟨⟨(R Z694 u46 46),(R (R Z6370 u40 40) u104 104),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u101 (R u65 Z1703 65) 101),(R u118 Z3204 118),Z4304⟩,⟨⟨(R u91 Z967 91),(R (R (R Z6984 u6 6) u40 40) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2230,Z3545,Z4494⟩,⟨⟨Z1330,(R (R Z7338 u77 77) u88 88),Z1330,Z1330⟩,(R Z2429 u103 103),Z3881,Z4662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4672,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1353,(R (R (R Z7372 u40 40) u77 77) u104 104),Z1353,Z1353⟩,Z2442,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5029,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,Z1512,(R u57 Z2947 57),Z4130⟩,⟨⟨Z717,(R (R Z6503 u40 40) u104 104),Z717,Z717⟩,Z1765,(R u119 Z3257 119),Z4318⟩,⟨⟨Z999,(R (R (R Z7011 u6 6) u40 40) u104 104),Z999,Z999⟩,Z2238,Z3564,Z4514⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4728,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1383 91),(R Z7469 u80 80),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u118 Z2574 118),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨Z498,Z5252,Z498,Z498⟩,Z1540,(R u121 Z2979 121),Z4178⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z6773 u46 46) u77 77),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),Z3335,Z4372⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R (R Z7110 u40 40) u88 88) u104 104),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z2263,Z3619,Z4554⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4775 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z1403 27),(R (R Z7605 u40 40) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2661,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),Z5596,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1570 27),Z3094,Z4230⟩,⟨⟨Z830,(R (R (R Z6862 u40 40) u104 104) u128 128),Z830,Z830⟩,Z2144,Z3432,Z4422⟩,⟨⟨(R u118 Z1141 118),Z7204,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2356,Z3756,Z4590⟩⟩,⟨⟨⟨Z187,(R (R Z4856 u8 8) u72 72),Z187,Z187⟩,⟨Z1469,(R (R Z7707 u40 40) u104 104),Z1469,Z1469⟩,(R u57 Z2917 57),Z4086⟩,⟨⟨Z607,Z5851,Z607,Z607⟩,Z1622,Z3158,Z4272⟩,⟨⟨Z924,(R (R (R (R Z6938 u6 6) u40 40) u80 80) u104 104),Z924,Z924⟩,Z2203,Z3491,Z4466⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R (R Z7295 u77 77) u80 80) u88 88),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2401,Z3859,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1358,(R (R (R Z7403 u40 40) u80 80) u104 104),Z1358,Z1358⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R u65 Z434 65),Z5067,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1517,(R u57 Z2951 57),Z4138⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R (R Z6628 u40 40) u104 104) u128 128),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R Z1814 u103 103),Z3268,Z4334⟩,⟨⟨Z1008,(R Z7038 u80 80),Z1008,Z1008⟩,Z2250,Z3572,Z4522⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4740 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1388 91),(R (R Z7506 u46 46) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2597,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z508,Z5337,Z508,Z508⟩,Z1545,Z2998,Z4186⟩,⟨⟨Z778,Z6799,Z778,Z778⟩,(R (R (R (R u101 Z1904 101) u102 102) u103 103) u117 117),Z3351,Z4386⟩,⟨⟨(R Z1094 u117 117),(R (R Z7120 u40 40) u104 104),(R Z1094 u117 117),(R Z1094 u117 117)⟩,Z2268,Z3642,Z4562⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4781 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1424 91),(R (R Z7629 u116 116) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2671,Z4060⟩,⟨⟨Z560,Z5636,Z560,Z560⟩,(R u91 Z1586 91),(R Z3102 u116 116),Z4246⟩,⟨⟨(R u65 Z868 65),(R (R (R Z6893 u6 6) u40 40) u104 104),(R u65 Z868 65),(R u65 Z868 65)⟩,Z2162,Z3441,Z4434⟩,⟨⟨Z1156,(R Z7215 u88 88),Z1156,Z1156⟩,Z2368,Z3786,Z4598⟩⟩,⟨⟨⟨Z191,(R (R Z4876 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1498 u77 77),(R (R (R Z7775 u40 40) u104 104) u128 128),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u57 Z2929 57),Z4096⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z5998 u40 40) u104 104),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,(R (R Z1653 u80 80) u88 88),(R (R Z3184 u46 46) u54 54),Z4280⟩,⟨⟨Z932,(R (R Z6955 u6 6) u116 116),Z932,Z932⟩,Z2220,Z3510,Z4476⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7302 u77 77) u80 80),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2414,Z3863,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4700,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1374 27),(R (R (R (R Z7426 u40 40) u80 80) u88 88) u104 104),(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u57 Z2490 57),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z471,Z5127,Z471,Z471⟩,Z1529,(R u57 Z2955 57),Z4152⟩,⟨⟨Z728,(R Z6744 u116 116),Z728,Z728⟩,(R u34 Z1821 34),Z3276,Z4342⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R (R Z7060 u40 40) u77 77) u104 104),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,Z2254,Z3578,Z4532⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4762 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1394,(R (R (R Z7540 u40 40) u46 46) u104 104),Z1394,Z1394⟩,(R u119 Z2639 119),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z512,Z5372,Z512,Z512⟩,Z1553,(R u57 (R u27 Z3015 27) 57),Z4202⟩,⟨⟨Z784,(R (R Z6823 u46 46) u88 88),Z784,Z784⟩,(R u121 Z2102 121),Z3382,Z4396⟩,⟨⟨Z1100,Z7153,Z1100,Z1100⟩,Z2273,Z3715,Z4570⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4793 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7661 u40 40) u46 46) u88 88) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u118 Z2797 118),Z4068⟩,⟨⟨Z578,Z5691,Z578,Z578⟩,(R u91 Z1596 91),(R u57 Z3112 57),Z4256⟩,⟨⟨Z894,(R (R Z6911 u6 6) u46 46),Z894,Z894⟩,(R Z2168 u98 98),Z3447,Z4444⟩,⟨⟨(R u119 Z1194 119),(R (R Z7240 u40 40) u104 104),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R Z2377 u102 102),Z3794,Z4612⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z4902 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1503,(R (R (R Z7799 u40 40) u104 104) u116 116),Z1503,Z1503⟩,(R u121 Z2935 121),Z4104⟩,⟨⟨Z672,(R (R (R Z6072 u6 6) u40 40) u104 104),Z672,Z672⟩,(R (R (R Z1657 u80 80) u88 88) u128 128),(R u118 Z3201 118),Z4290⟩,⟨⟨(R u27 Z941 27),(R (R Z6975 u6 6) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2226,Z3524,Z4486⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R (R Z7335 u40 40) u77 77) u88 88) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2421,Z3874,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7462 u40 40) u46 46) u80 80) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2541,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z480,Z5175,Z480,Z480⟩,Z1536,(R u121 Z2975 121),Z4162⟩,⟨⟨Z747,(R Z6758 u46 46),Z747,Z747⟩,(R u34 Z1833 34),Z3321,Z4360⟩,⟨⟨Z1044,(R (R (R Z7074 u40 40) u80 80) u104 104),Z1044,Z1044⟩,Z2259,Z3595,Z4546⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4768 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z1398 27),(R (R Z7553 u46 46) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2651,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),Z5401,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u27 Z1560 27),(R u121 (R u91 Z3041 91) 121),Z4218⟩,⟨⟨Z796,(R (R Z6856 u40 40) u104 104),Z796,Z796⟩,Z2117,Z3388,Z4412⟩,⟨⟨(R u118 Z1131 118),(R (R Z7190 u80 80) u88 88),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u101 Z2310 101),Z3722,Z4582⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4827 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1447,(R (R (R Z7674 u46 46) u88 88) u116 116),Z1447,Z1447⟩,(R u120 (R u119 Z2841 119) 120),Z4078⟩,⟨⟨Z593,Z5789,Z593,Z593⟩,Z1614,(R u121 Z3143 121),Z4264⟩,⟨⟨Z904,(R (R (R Z6926 u6 6) u46 46) u77 77),Z904,Z904⟩,Z2193,Z3470,Z4452⟩,⟨⟨Z1206,(R Z7278 u46 46),Z1206,Z1206⟩,Z2382,Z3835,Z4620⟩⟩,⟨⟨⟨Z300,Z5010,Z300,Z300⟩,⟨Z1507,(R (R (R (R Z7814 u40 40) u104 104) u116 116) u128 128),Z1507,Z1507⟩,(R u121 Z2942 121),Z4118⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R (R Z6418 u40 40) u104 104),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,(R u101 (R u65 Z1704 65) 101),(R Z3207 u128 128),Z4306⟩,⟨⟨(R u91 Z971 91),(R (R (R Z7001 u6 6) u40 40) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2231,Z3546,Z4504⟩,⟨⟨Z1331,(R (R (R Z7345 u40 40) u77 77) u104 104),Z1331,Z1331⟩,(R Z2430 u103 103),Z3882,Z4664⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1355,(R (R (R (R Z7373 u40 40) u77 77) u104 104) u116 116),Z1355,Z1355⟩,Z2445,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5033,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1513,(R u57 Z2948 57),Z4132⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z6570 u40 40) u104 104),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,Z1773,(R Z3260 u128 128),Z4322⟩,⟨⟨Z1001,(R (R (R (R Z7012 u6 6) u40 40) u104 104) u116 116),Z1001,Z1001⟩,Z2239,Z3568,Z4516⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4730,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1384 91),(R Z7489 u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u118 Z2585 118),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z501,Z5275,Z501,Z501⟩,Z1541,(R u121 Z2980 121),Z4180⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z6775 u77 77) u116 116),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R (R (R Z1870 u98 98) u104 104) u116 116),Z3337,Z4374⟩,⟨⟨(R Z1091 u117 117),(R Z7111 u88 88),(R Z1091 u117 117),(R Z1091 u117 117)⟩,Z2265,Z3620,Z4556⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4776 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1404 27),(R (R (R Z7606 u40 40) u46 46) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2662,Z4050⟩,⟨⟨(R u91 Z554 91),Z5599,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1580 91),(R (R Z3099 u116 116) u128 128),Z4234⟩,⟨⟨(R u1 Z836 1),(R (R Z6870 u46 46) u116 116),(R u1 Z836 1),(R u1 Z836 1)⟩,Z2155,Z3433,Z4426⟩,⟨⟨(R Z1142 u88 88),(R Z7209 u46 46),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2359,Z3763,Z4592⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4857 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1470,(R (R (R Z7708 u40 40) u104 104) u116 116),Z1470,Z1470⟩,(R u57 Z2924 57),Z4088⟩,⟨⟨(R Z612 u80 80),Z5963,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1626,(R Z3180 u54 54),Z4274⟩,⟨⟨Z927,(R (R (R Z6940 u6 6) u46 46) u80 80),Z927,Z927⟩,Z2207,Z3493,Z4468⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z7296 u77 77) u80 80),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R (R Z2404 u39 39) u45 45),Z3860,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1365 27),(R (R (R Z7415 u40 40) u80 80) u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R Z455 u77 77),Z5115,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1519,(R u57 Z2952 57),Z4142⟩,⟨⟨(R Z722 u77 77),(R Z6714 u6 6),(R Z722 u77 77),(R Z722 u77 77)⟩,(R Z1817 u103 103),Z3270,Z4336⟩,⟨⟨Z1011,(R Z7049 u116 116),Z1011,Z1011⟩,Z2251,Z3574,Z4526⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4752 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1389 91),(R (R Z7514 u40 40) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2616 u55 55),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z509,Z5363,Z509,Z509⟩,Z1546,(R u57 (R u27 Z3003 27) 57),Z4190⟩,⟨⟨Z780,(R Z6800 u46 46),Z780,Z780⟩,(R u57 Z2067 57),Z3352,Z4388⟩,⟨⟨Z1095,(R (R (R Z7146 u40 40) u46 46) u104 104),Z1095,Z1095⟩,Z2269,Z3707,Z4564⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4783 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1425 91),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u120 (R u118 Z2790 118) 120),Z4062⟩,⟨⟨Z565,Z5654,Z565,Z565⟩,(R u91 Z1590 91),(R (R Z3103 u116 116) u128 128),Z4250⟩,⟨⟨(R u65 Z875 65),(R (R Z6902 u6 6) u80 80),(R u65 Z875 65),(R u65 Z875 65)⟩,(R Z2164 u98 98),Z3443,Z4436⟩,⟨⟨(R Z1170 u55 55),(R Z7221 u46 46),(R Z1170 u55 55),(R Z1170 u55 55)⟩,Z2371,Z3787,Z4600⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4882 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1499 u77 77),(R Z7776 u46 46),(R Z1499 u77 77),(R Z1499 u77 77)⟩,(R u121 Z2931 121),Z4098⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R Z6014 u116 116),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,(R (R Z1654 u88 88) u128 128),(R u118 Z3192 118),Z4282⟩,⟨⟨Z933,(R (R (R Z6963 u6 6) u40 40) u104 104),Z933,Z933⟩,Z2222,Z3512,Z4478⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7312 u40 40) u77 77) u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2415,Z3864,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4702,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1376 27),(R (R (R Z7436 u40 40) u80 80) u104 104),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u121 Z2516 121),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z472,Z5136,Z472,Z472⟩,Z1530,(R u57 Z2956 57),Z4154⟩,⟨⟨Z733,(R Z6748 u77 77),Z733,Z733⟩,(R u34 Z1822 34),Z3277,Z4346⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z7061 u77 77),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,Z2255,Z3579,Z4534⟩⟩,⟨⟨⟨Z88,(R (R Z4765 u8 8) u72 72),Z88,Z88⟩,⟨(R u27 Z1395 27),(R (R Z7541 u40 40) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2644 u116 116),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u27 Z518 27),Z5379,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1554 27),(R u121 (R u91 Z3029 91) 121),Z4206⟩,⟨⟨Z787,(R (R Z6831 u40 40) u104 104),Z787,Z787⟩,(R u121 Z2106 121),Z3384,Z4400⟩,⟨⟨Z1106,(R (R Z7173 u77 77) u80 80),Z1106,Z1106⟩,Z2275,Z3716,Z4572⟩⟩,⟨⟨⟨Z141,(R (R Z4794 u8 8) u72 72),Z141,Z141⟩,⟨(R u91 Z1429 91),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u118 (R (R Z2804 u102 102) u117 117) 118),Z4070⟩,⟨⟨Z588,Z5723,Z588,Z588⟩,(R u91 Z1597 91),(R u121 Z3132 121),Z4258⟩,⟨⟨Z896,(R Z6912 u6 6),Z896,Z896⟩,(R Z2169 u98 98),Z3456,Z4446⟩,⟨⟨(R Z1195 u88 88),(R Z7261 u116 116),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R Z2379 u102 102),Z3823,Z4614⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4903 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1504,(R (R (R (R Z7804 u40 40) u46 46) u104 104) u116 116),Z1504,Z1504⟩,(R u121 Z2939 121),Z4112⟩,⟨⟨Z674,(R (R Z6138 u40 40) u104 104),Z674,Z674⟩,(R (R (R Z1658 u80 80) u88 88) u128 128),(R u118 Z3202 118),Z4292⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6976 u6 6) u46 46) u88 88),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2227,Z3536,Z4490⟩,⟨⟨Z1307,(R (R Z7336 u77 77) u88 88),Z1307,Z1307⟩,Z2424,Z3875,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1380 91),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u34 Z2544 34),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z481,Z5196,Z481,Z481⟩,Z1537,(R u121 Z2976 121),Z4166⟩,⟨⟨Z768,Z6759,Z768,Z768⟩,(R u34 Z1834 34),Z3326,Z4362⟩,⟨⟨(R Z1063 u5 5),(R Z7075 u80 80),(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z2260,Z3614,Z4548⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4769 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1399 27),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2655,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),Z5415,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1564 27),Z3052,Z4222⟩,⟨⟨(R Z798 u8 8),(R (R (R Z6857 u40 40) u46 46) u104 104),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u34 Z2132 34),Z3412,Z4414⟩,⟨⟨Z1138,(R (R Z7196 u46 46) u80 80),Z1138,Z1138⟩,(R u101 Z2313 101),Z3724,Z4584⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4836 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1455,(R (R Z7697 u40 40) u104 104),Z1455,Z1455⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119),Z4080⟩,⟨⟨Z595,Z5793,Z595,Z595⟩,Z1616,(R u121 Z3144 121),Z4266⟩,⟨⟨Z906,(R (R (R Z6931 u6 6) u77 77) u128 128),Z906,Z906⟩,Z2194,Z3472,Z4460⟩,⟨⟨Z1212,(R (R Z7279 u46 46) u116 116),Z1212,Z1212⟩,Z2388,Z3841,Z4622⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z5021,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1508,(R (R Z7819 u46 46) u116 116),Z1508,Z1508⟩,(R u121 Z2943 121),Z4120⟩,⟨⟨Z714,(R (R (R Z6462 u40 40) u88 88) u104 104),Z714,Z714⟩,(R u38 (R u34 Z1723 34) 38),Z3211,Z4308⟩,⟨⟨(R u91 Z977 91),(R (R Z7003 u6 6) u46 46),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2233,Z3547,Z4506⟩,⟨⟨Z1344,(R (R (R Z7362 u40 40) u77 77) u104 104),Z1344,Z1344⟩,(R Z2432 u103 103),Z3886,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4676,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1356,(R Z7378 u77 77),Z1356,Z1356⟩,Z2454,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z352 u103 103),Z5039,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1515,(R u57 Z2949 57),Z4134⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R (R Z6606 u40 40) u46 46) u104 104),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R (R Z1787 u33 33) u39 39),Z3265,Z4326⟩,⟨⟨Z1002,(R (R (R (R Z7015 u6 6) u40 40) u104 104) u128 128),Z1002,Z1002⟩,Z2242,Z3569,Z4518⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4732,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z1385 91),(R (R Z7493 u40 40) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2591 u98 98) u116 116),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z506,Z5317,Z506,Z506⟩,Z1542,(R u121 Z2981 121),Z4182⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z6797,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u101 Z1898 101),Z3339,Z4380⟩,⟨⟨(R Z1092 u117 117),(R (R Z7112 u46 46) u88 88),(R Z1092 u117 117),(R Z1092 u117 117)⟩,Z2266,Z3635,Z4558⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4777 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1421 91),(R (R Z7607 u40 40) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2663,Z4054⟩,⟨⟨(R u91 Z555 91),Z5600,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1584 91),(R (R Z3100 u116 116) u128 128),Z4242⟩,⟨⟨(R u65 Z862 65),(R Z6874 u116 116),(R u65 Z862 65),(R u65 Z862 65)⟩,Z2156,Z3434,Z4430⟩,⟨⟨Z1148,Z7210,Z1148,Z1148⟩,Z2365,Z3776,Z4594⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4858 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1494 u77 77),(R (R (R Z7770 u40 40) u46 46) u104 104),(R Z1494 u77 77),(R Z1494 u77 77)⟩,(R u57 Z2926 57),Z4090⟩,⟨⟨(R Z614 u80 80),(R Z5969 u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1627,(R Z3181 u46 46),Z4276⟩,⟨⟨Z930,(R (R Z6941 u6 6) u80 80),Z930,Z930⟩,Z2217,Z3495,Z4470⟩,⟨⟨Z1254,(R (R (R (R Z7299 u40 40) u77 77) u80 80) u104 104),Z1254,Z1254⟩,(R (R Z2408 u39 39) u45 45),Z3861,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1369 27),(R (R Z7417 u46 46) u80 80),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z459,Z5116,Z459,Z459⟩,Z1527,(R u57 Z2953 57),Z4146⟩,⟨⟨Z724,(R (R (R Z6723 u6 6) u40 40) u104 104),Z724,Z724⟩,Z1818,Z3271,Z4338⟩,⟨⟨Z1014,(R (R Z7053 u77 77) u80 80),Z1014,Z1014⟩,Z2252,Z3575,Z4528⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4756 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1391 91),(R Z7516 u46 46),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2619 u55 55),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z510,Z5366,Z510,Z510⟩,Z1550,(R u57 (R u27 Z3012 27) 57),Z4194⟩,⟨⟨Z781,(R Z6802 u116 116),Z781,Z781⟩,(R u121 Z2093 121),Z3353,Z4390⟩,⟨⟨Z1096,(R (R Z7147 u40 40) u104 104),Z1096,Z1096⟩,Z2271,Z3708,Z4566⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4788 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1426 91),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u120 (R u118 Z2792 118) 120),Z4064⟩,⟨⟨Z576,Z5655,Z576,Z576⟩,(R u91 Z1591 91),Z3105,Z4252⟩,⟨⟨Z878,(R Z6906 u6 6),Z878,Z878⟩,(R Z2165 u98 98),Z3445,Z4438⟩,⟨⟨(R u119 Z1190 119),(R Z7223 u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2374,Z3789,Z4602⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4888 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1500,(R (R Z7783 u46 46) u116 116),Z1500,Z1500⟩,(R u121 Z2933 121),Z4100⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R Z6016 u116 116),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,(R (R Z1655 u80 80) u128 128),(R u118 Z3193 118),Z4286⟩,⟨⟨Z934,(R (R Z6970 u6 6) u128 128),Z934,Z934⟩,Z2223,Z3517,Z4480⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7324 u40 40) u77 77) u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2418,Z3866,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4704,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1377 27),(R Z7439 u80 80),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2529 121),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z475,Z5146,Z475,Z475⟩,Z1533,(R u121 Z2973 121),Z4156⟩,⟨⟨Z734,Z6750,Z734,Z734⟩,Z1828,Z3280,Z4350⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z7069 u80 80),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,Z2256,Z3589,Z4536⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4766 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1396 27),(R (R (R Z7542 u40 40) u104 104) u116 116),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2649,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u27 Z522 27),Z5380,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1558 27),(R u121 (R u91 Z3038 91) 121),Z4210⟩,⟨⟨Z789,(R (R Z6848 u40 40) u104 104),Z789,Z789⟩,(R u121 Z2109 121),Z3385,Z4402⟩,⟨⟨(R u118 Z1128 118),(R (R Z7182 u46 46) u77 77),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u101 Z2304 101),Z3718,Z4578⟩⟩,⟨⟨⟨Z161,(R (R Z4796 u8 8) u72 72),Z161,Z161⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7663 u40 40) u88 88) u104 104) u116 116),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u120 (R u119 Z2837 119) 120),Z4072⟩,⟨⟨Z589,Z5730,Z589,Z589⟩,(R u91 Z1598 91),(R u121 Z3137 121),Z4260⟩,⟨⟨Z898,(R (R (R Z6917 u6 6) u77 77) u80 80),Z898,Z898⟩,Z2170,Z3463,Z4448⟩,⟨⟨Z1202,(R (R (R Z7266 u40 40) u46 46) u104 104),Z1202,Z1202⟩,(R Z2380 u102 102),Z3830,Z4616⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z4980,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1505,(R (R (R (R Z7807 u40 40) u46 46) u104 104) u128 128),Z1505,Z1505⟩,(R u121 Z2940 121),Z4114⟩,⟨⟨Z677,(R (R Z6301 u80 80) u88 88),Z677,Z677⟩,(R u101 (R u65 Z1698 65) 101),Z3203,Z4294⟩,⟨⟨(R u27 Z954 27),(R (R (R Z6981 u6 6) u88 88) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2229,Z3539,Z4492⟩,⟨⟨Z1329,(R (R (R Z7337 u46 46) u77 77) u88 88),Z1329,Z1329⟩,Z2427,Z3879,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1381 91),(R (R (R (R Z7464 u40 40) u80 80) u104 104) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u34 Z2557 34),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z492,Z5210,Z492,Z492⟩,Z1538,(R u121 Z2977 121),Z4168⟩,⟨⟨Z770,(R Z6760 u116 116),Z770,Z770⟩,Z1853,Z3331,Z4366⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z7087 u40 40) u104 104),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,Z2261,Z3615,Z4550⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4773 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1400 27),(R (R Z7580 u40 40) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2656,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),Z5417,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u27 Z1565 27),Z3069,Z4226⟩,⟨⟨(R Z799 u8 8),(R (R Z6858 u40 40) u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u34 Z2137 34),Z3413,Z4416⟩,⟨⟨(R u118 Z1139 118),(R Z7197 u80 80),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u101 Z2316 101),Z3750,Z4586⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4838 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1461,(R (R Z7705 u40 40) u104 104),Z1461,Z1461⟩,(R u57 Z2915 57),Z4082⟩,⟨⟨Z605,Z5799,Z605,Z605⟩,Z1620,(R u121 Z3150 121),Z4268⟩,⟨⟨Z920,(R (R Z6932 u6 6) u80 80),Z920,Z920⟩,Z2197,Z3488,Z4462⟩,⟨⟨(R Z1222 u8 8),(R Z7283 u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2389,Z3854,Z4624⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5022,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1509,(R u121 Z2945 121),Z4122⟩,⟨⟨Z715,(R (R Z6501 u40 40) u104 104),Z715,Z715⟩,(R u34 Z1726 34),(R Z3233 u55 55),Z4310⟩,⟨⟨Z985,(R (R (R Z7009 u6 6) u40 40) u104 104),Z985,Z985⟩,Z2235,Z3550,Z4510⟩,⟨⟨Z1348,(R (R Z7364 u46 46) u77 77),Z1348,Z1348⟩,(R Z2434 u103 103),(R (R Z3974 u8 8) u72 72),Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16231 ok16231)
