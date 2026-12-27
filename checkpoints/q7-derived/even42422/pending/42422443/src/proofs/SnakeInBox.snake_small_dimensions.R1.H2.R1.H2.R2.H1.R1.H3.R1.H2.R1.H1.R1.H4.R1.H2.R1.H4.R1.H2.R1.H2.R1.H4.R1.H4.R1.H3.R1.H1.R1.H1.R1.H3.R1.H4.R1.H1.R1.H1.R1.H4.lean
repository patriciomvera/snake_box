import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s16302 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445399573259522048008) (lf 57349) (lf 57349)) (lf 11879686285) (lf 8121032805) (lf 123155503644696)) (node (node (lf 10403111059) (lf 1152998479011299340) (lf 10403111059) (lf 10403111059)) (lf 2023575) (lf 2056371) (lf 136355548954736)) (node (node (lf 18143888187405) (lf 127553684439066) (lf 18143888187405) (lf 18143888187405)) (lf 1153027620231119008) (lf 70927023841401) (lf 7822176178857304195102)) (node (node (lf 99517145063587) (lf 15838576710) (lf 99517145063587) (lf 99517145063587)) (lf 123160135106716) (lf 3359031) (lf 16577036300))) (node (node (node (lf 872488965) (lf 120955406614536) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 13429734148749317144620) (lf 105563719991326)) (node (node (lf 7822230220957885309074) (lf 573454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 94905178124558541550665754) (lf 16980549813) (lf 8412670144302153367576)) (node (node (lf 121506572230797) (lf 1044923081459990560) (lf 121506572230797) (lf 121506572230797)) (lf 6241820693) (lf 9482770506746634698944) (lf 9150666016837537234984)) (node (node (lf 11745435815) (lf 140753327095916) (lf 11745435815) (lf 11745435815)) (lf 53332690051105) (lf 3260747) (lf 11006828580))) (node (node (node (lf 4764852231) (lf 8117234002149041668108) (lf 4764852231) (lf 4764852231)) (lf 1080969475564863656) (lf 13503584177088541573166) (lf 125355869110316)) (node (node (lf 84122774184073) (lf 720657311621971988) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 1121531563521933496) (lf 8486276978811053899804)) (node (node (lf 88521357615255) (lf 11006345252) (lf 88521357615255) (lf 88521357615255)) (lf 794711) (lf 3244303) (lf 8486529196882861523002)) (node (lf 128104447402121) (lf 59930430971941) (lf 3260781) (lf 770099))) (node (node (node (lf 1206988890263601156) (lf 9395732492) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 9002839869819446395028) (lf 17248952553) (lf 136352327729216)) (node (node (lf 837756402579759250) (lf 81371243200532) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221944865) (lf 139104664527069) (lf 7896161312436369653788)) (node (node (lf 123705863938201) (lf 8560280138883256778800) (lf 123705863938201) (lf 123705863938201)) (lf 6376104027) (lf 3211553) (lf 9298194966416557129828)) (node (lf 11678351522) (lf 135255501365414) (lf 3391869) (lf 5903588682303826657288)))) (node (node (node (node (lf 155655) (lf 6493974564656153624584) (lf 155655) (lf 155655)) (lf 15906218125) (lf 66528037642281) (lf 92369446043676)) (node (node (lf 83418980732527781374738436) (lf 76973196689420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362543145) (lf 2007157) (lf 139654620758136)) (node (node (lf 51129505521677) (lf 1062934181703106586) (lf 51129505521677) (lf 51129505521677)) (lf 12027736550504384708614) (lf 116061638510497148659695712) (lf 8412490009113151242280)) (node (node (lf 125906229469349) (lf 127558113624156) (lf 125906229469349) (lf 125906229469349)) (lf 69825498701911) (lf 3391803) (lf 2023438))) (node (node (node (lf 2483134469) (lf 9127706632) (lf 2483134469) (lf 2483134469)) (lf 11216124826914795126824) (lf 139104396091565) (lf 131951999451166)) (node (node (lf 10671562903) (lf 15838576654) (lf 10671562903) (lf 10671562903)) (lf 35738222026805) (lf 991351) (lf 9150593950447406153752)) (node (node (lf 121506572181645) (lf 120957017227296) (lf 121506572181645) (lf 121506572181645)) (lf 134154714497172) (lf 3383707) (lf 9150422824656682041388)) (node (node (lf 11745419399) (lf 1062970465721352284) (lf 11745419399) (lf 11745419399)) (lf 6510321697) (lf 3244381) (lf 1466428))) (node (node (node (lf 9740061028098481635332) (lf 8117261023746805940236) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1532083) (lf 70926084202605) (lf 116559910174766)) (node (node (lf 101715094446217) (lf 990873288056471572) (lf 101715094446217) (lf 101715094446217)) (lf 8523341871) (lf 8389615675) (lf 8264925057125391384604)) (node (node (lf 104464343359638) (lf 127554355527716) (lf 104464343359638) (lf 104464343359638)) (lf 712729) (lf 3178773) (lf 9150548936441364922432)) (node (lf 128104447385737) (lf 134706081079461) (lf 3285391) (lf 15570722920))) (node (node (node (lf 10470137988) (lf 76973196410892) (lf 10470137988) (lf 10470137988)) (lf 1515699) (lf 1153054011597586608) (lf 139652204838996)) (node (node (lf 102265185853586) (lf 8560009910810986151962) (lf 102265185853586) (lf 102265185853586)) (lf 96718788228421268288241696) (lf 1139548161054703836) (lf 9371900838335818137628)) (node (node (lf 1008911880453062808) (lf 770108) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1810525) (lf 3260709) (lf 9150666050922397696102)) (node (lf 1417261) (lf 66527500755045) (lf 3359103) (lf 8559919828922833928200)))) (node (node (node (node (lf 548899) (lf 90169080578056) (lf 548899) (lf 548899)) (lf 130303739076749) (lf 9150666052579048063144) (lf 123155772080156)) (node (node (lf 99516071190675) (lf 10334978062) (lf 99516071190675) (lf 99516071190675)) (lf 12416622745) (lf 8389566549) (lf 7084252369413516525592)) (node (node (lf 51131384569877) (lf 84669778083866) (lf 51131384569877) (lf 51131384569877)) (lf 860169) (lf 141304224751841) (lf 8265105207707556298792)) (node (node (lf 6641602578041397330052) (lf 15570108510) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69825364418591) (lf 3326269) (lf 135800021286938))) (node (node (node (lf 11074084997) (lf 1152996279988240392) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 138554573168812) (lf 102265856147496)) (node (node (lf 14429642899) (lf 693635710502256660) (lf 14429642899) (lf 14429642899)) (lf 68723570860077) (lf 2089207) (lf 9150296715071022415900)) (node (node (lf 990879889489035404) (lf 10738319392) (lf 990879889489035404) (lf 990879889489035404)) (lf 16510542034) (lf 3178765) (lf 9371972904725949218860)) (node (lf 26940786647049) (lf 141302345474209) (lf 3162463) (lf 127555362160700))) (node (node (node (lf 756688309476966532) (lf 720652910220017676) (lf 756688309476966532) (lf 756688309476966532)) (lf 33538661720085) (lf 70926084202545) (lf 116560715481146)) (node (node (lf 828750302635278484) (lf 9932881940) (lf 828750302635278484) (lf 828750302635278484)) (lf 12953575583) (lf 17114816699) (lf 7896017197248293535772)) (node (node (lf 10625612834976808796184) (lf 11811651632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 6510256153) (lf 3326229) (lf 8412679184486756958292)) (node (lf 128105521160329) (lf 1099005867797004452) (lf 3252619) (lf 1466478))) (node (node (node (lf 1215988393071165446) (lf 127552744914956) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1564851) (lf 2007251) (lf 126458870415456)) (node (node (lf 33537319477275) (lf 96767358402586) (lf 33537319477275) (lf 33537319477275)) (lf 141300197744817) (lf 115457138711704186634747966) (lf 9150593952646429409308)) (node (node (lf 1368227) (lf 17180917820) (lf 1368227) (lf 1368227)) (lf 68725718556701) (lf 3457321) (lf 12013600776)) (node (lf 33538393350157) (lf 7584161895) (lf 3309953) (lf 5682263782215928414216)))) (node (node (node (node (lf 1204359) (lf 74771488800776) (lf 1204359) (lf 1204359)) (lf 61027123585039) (lf 1117024664621449384) (lf 138548935098396)) (node (node (lf 117110136316053) (lf 1044923081459761166) (lf 117110136316053) (lf 117110136316053)) (lf 16711622825) (lf 16712114389) (lf 6346391613663047041048)) (node (node (lf 88521223397517) (lf 792721500045443104) (lf 88521223397517) (lf 88521223397517)) (lf 1966304) (lf 141303956250817) (lf 8855473075661373751336)) (node (node (lf 8412526040113757855876) (lf 129757942218856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12913288357932668993566) (lf 3547567) (lf 10738393120))) (node (node (node (lf 1105927) (lf 5682263784414951669772) (lf 1105927) (lf 1105927)) (lf 8855301943827497320616) (lf 69826572574767) (lf 138549740404776)) (node (node (lf 18143619751945) (lf 87970862596116) (lf 18143619751945) (lf 18143619751945)) (lf 68723570745373) (lf 113643749955258445950943288) (lf 8264898035527627112476)) (node (node (lf 18144022421519) (lf 8707854082677108604960) (lf 18144022421519) (lf 18144022421519)) (lf 6510272597) (lf 3293453) (lf 9298185932829023305780)) (node (lf 89464347826474012186542088) (lf 15504023779) (lf 3342687) (lf 2023494))) (node (node (node (lf 122891) (lf 738667308729532428) (lf 122891) (lf 122891)) (lf 134702322458773) (lf 132507057856689) (lf 138550948364346)) (node (node (lf 32437673631771) (lf 140747421515796) (lf 32437673631771) (lf 32437673631771)) (lf 17114325179) (lf 70926889361469) (lf 8264979100320919928860)) (node (node (lf 10625756967207516209176) (lf 127555160834096) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 991329) (lf 3277083) (lf 9150666041026793046100)) (node (lf 8560118009301034107016) (lf 61029942616135) (lf 3449251) (lf 135804450750556))) (node (node (node (lf 1812111379) (lf 990868890010042380) (lf 1812111379) (lf 1812111379)) (lf 1564823) (lf 2023635) (lf 131956697071716)) (node (node (lf 51129237069845) (lf 1044919782925107226) (lf 51129237069845) (lf 51129237069845)) (lf 141300197695649) (lf 1153061709118619838) (lf 9150611967044938924060)) (node (node (lf 88253503491431971867082756) (lf 120953661784124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12839492372788973043740) (lf 3309873) (lf 806229005090111500)) (node (lf 59927477723173) (lf 7047274537) (lf 1080987063388209219) (lf 81372987424776))))) (node (node (node (node (node (lf 155653) (lf 6051225685288554807304) (lf 155653) (lf 155653)) (lf 15906250925) (lf 66527500738601) (lf 125354526933016)) (node (node (lf 14161240211) (lf 990868890144440332) (lf 14161240211) (lf 14161240211)) (lf 9076653869361316282518) (lf 1859795) (lf 138554572243056)) (node (node (lf 33537319477269) (lf 129752707727386) (lf 33537319477269) (lf 33537319477269)) (lf 1153027620231053472) (lf 70927023841345) (lf 8264898036627138740254)) (node (node (lf 99517413499043) (lf 901190) (lf 99517413499043) (lf 99517413499043)) (lf 1135030266232471708) (lf 3408183) (lf 1112510063635562508))) (node (node (node (lf 1409359877) (lf 9127575560) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 13429788193594314407980) (lf 116558836432926)) (node (node (lf 7822230218758660702340) (lf 14764703758) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11585104751532957909018) (lf 16443547861) (lf 9150539907251877609496)) (node (node (lf 88521223348365) (lf 1062937480237908000) (lf 88521223348365) (lf 88521223348365)) (lf 121510330785941) (lf 9482770504547611443392) (lf 9372026945722454507560)) (node (node (lf 11342766215) (lf 17180917870) (lf 11342766215) (lf 11342766215)) (lf 8657838175) (lf 3342667) (lf 16577232932))) (node (node (node (lf 10134560903) (lf 5903651734897633214476) (lf 10134560903) (lf 10134560903)) (lf 434227) (lf 13503584177088541540398) (lf 131952938975276)) (node (node (lf 88520954929289) (lf 90169885884436) (lf 88520954929289) (lf 88520954929289)) (lf 8523358271) (lf 1153058410315186360) (lf 9150359765465805717532)) (node (node (lf 105014166282395) (lf 11006427172) (lf 105014166282395) (lf 105014166282395)) (lf 8120967255) (lf 3260687) (lf 9298185936127558189114)) (node (lf 97318121808009) (lf 64328745918501) (lf 3309933) (lf 1466462))) (node (node (node (lf 1206988891270258698) (lf 76970512056332) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1098977826827436180) (lf 141303419314353) (lf 123159530176596)) (node (node (lf 86871888846994) (lf 720660606801412122) (lf 86871888846994) (lf 86871888846994)) (lf 70922862567473) (lf 1153060609606975724) (lf 8265096193911231774748)) (node (node (lf 123708011454617) (lf 990888682427482160) (lf 123708011454617) (lf 123708011454617)) (lf 6241869851) (lf 3277089) (lf 9371981942711529554020)) (node (lf 12483674284) (lf 135255434215590) (lf 3416479) (lf 630578718649188360)))) (node (node (node (node (lf 286727) (lf 87970057289736) (lf 286727) (lf 286727)) (lf 97318390243469) (lf 7584161833) (lf 95667980976156)) (node (node (lf 83418980840616371656237074) (lf 1152998479011495948) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 8120639529) (lf 8389599349) (lf 6346382606463792283672)) (node (node (lf 51131384602653) (lf 990876586725834778) (lf 51131384602653) (lf 51131384602653)) (lf 860231) (lf 116061638510497148122693696) (lf 8486276985408123666472)) (node (node (lf 99517413499013) (lf 129757136912476) (lf 99517413499013) (lf 99517413499013)) (lf 53332690001951) (lf 3522875) (lf 9932529684))) (node (node (node (lf 2483200005) (lf 140746616209416) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333678124) (lf 138554573168868) (lf 136350046027806)) (node (node (lf 10268893319) (lf 901134) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 1040503) (lf 7822131141761518780444)) (node (node (lf 720662262378037388) (lf 10738188320) (lf 720662262378037388) (lf 720662262378037388)) (lf 1098999269653364884) (lf 3178761) (lf 8412580083304722071596)) (node (node (lf 15503581351) (lf 127550731649118) (lf 15503581351) (lf 15503581351)) (lf 8657838113) (lf 3277149) (lf 974908))) (node (node (node (lf 756688309476966532) (lf 693631314737446924) (lf 756688309476966532) (lf 756688309476966532)) (lf 1466531) (lf 62129856946225) (lf 123156980039726)) (node (node (lf 101715631349897) (lf 81371242922004) (lf 101715631349897) (lf 101715631349897)) (lf 8523341855) (lf 8523833403) (lf 9150368772665060474908)) (node (node (lf 104464276209814) (lf 129753378816036) (lf 104464276209814) (lf 104464276209814)) (lf 8120885273) (lf 3195157) (lf 9150593972437638709312)) (node (lf 101716705222793) (lf 1099008067021611234) (lf 3309935) (lf 15570231400))) (node (node (node (lf 11543879812) (lf 9395814412) (lf 11543879812) (lf 11543879812)) (lf 1564857) (lf 2023669) (lf 123159664394326)) (node (node (lf 1286173) (lf 738675005310926874) (lf 1286173) (lf 1286173)) (lf 96718788228421268288176160) (lf 1153060609204256988) (lf 8265105201110486532124)) (node (node (lf 1335331) (lf 15570108476) (lf 1335331) (lf 1335331)) (lf 68725987057749) (lf 3309861) (lf 9372026979807314968678)) (node (lf 33538393350181) (lf 7047274597) (lf 3383707) (lf 630578722004631560)))) (node (node (node (node (lf 1106053) (lf 738665111987978248) (lf 1106053) (lf 1106053)) (lf 1062946280693858444) (lf 1080992019110461608) (lf 125354795368476)) (node (node (lf 117110136283283) (lf 1062934181702746126) (lf 117110136283283) (lf 117110136283283)) (lf 16711622837) (lf 7852564533) (lf 7895909108658213191704)) (node (node (lf 51131384569869) (lf 738678303845810208) (lf 51131384569869) (lf 51131384569869)) (lf 876635) (lf 141304224751809) (lf 8486529186987256873000)) (node (node (lf 8412526040113757855906) (lf 15838576734) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12913288357932669026390) (lf 3350935) (lf 1112510064575086618))) (node (node (node (lf 10000375941) (lf 8707908112678497615880) (lf 10000375941) (lf 10000375941)) (lf 132503030833321) (lf 138554371768492) (lf 126455112319016)) (node (node (lf 10671546503) (lf 84672327663636) (lf 10671546503) (lf 10671546503)) (lf 68723570860061) (lf 2023655) (lf 9371657643955939688476)) (node (node (lf 1302559) (lf 140748226822176) (lf 1302559) (lf 1302559)) (lf 135254360342678) (lf 3195149) (lf 9150620983040286703660)) (node (lf 57727649128485) (lf 17248821409) (lf 3277151) (lf 573491))) (node (node (node (lf 92369178402950) (lf 87970325725196) (lf 92369178402950) (lf 92369178402950)) (lf 93091568025198314593337364) (lf 62129722695729) (lf 123157785346106)) (node (node (lf 828746454143238280) (lf 127553281785876) (lf 828746454143238280) (lf 828746454143238280)) (lf 17114341567) (lf 2072701) (lf 9297969746852769595420)) (node (node (lf 10625756950164884652056) (lf 11811733552) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 991317) (lf 3162395) (lf 9150548947436481200212)) (node (lf 8560118009301034123428) (lf 1099008066820260004) (lf 3375481) (lf 2023534))) (node (node (node (lf 1215997189164187654) (lf 129751768203276) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1466535) (lf 2007219) (lf 138553498501216)) (node (node (lf 51129505521691) (lf 8117360110635189665818) (lf 51129505521691) (lf 51129505521691)) (lf 141300197744801) (lf 115457138711704186634616894) (lf 9298167905236374257692)) (node (node (lf 1351717) (lf 120952453644348) (lf 1351717) (lf 1351717)) (lf 12839492374438441861204) (lf 3178801) (lf 9127780360)) (node (lf 59927477755949) (lf 62129454243881) (lf 12885450816) (lf 5903624711100845686792)))) (node (node (node (node (lf 1335431) (lf 990866690986704904) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 7449976939) (lf 139648446742556)) (node (node (lf 117110136348821) (lf 11006148622) (lf 117110136348821) (lf 117110136348821)) (lf 16711622809) (lf 16712114357) (lf 7822230218754297856024)) (node (node (lf 121506840682651) (lf 10737909792) (lf 121506840682651) (lf 121506840682651)) (lf 14430150867) (lf 141303956119745) (lf 9150620980841263448104)) (node (node (lf 3154452519) (lf 15570157672) (lf 3154452519) (lf 3154452519)) (lf 1843297) (lf 3227975) (lf 16577200160))) (node (node (node (lf 1006706695) (lf 666609714691473420) (lf 1006706695) (lf 1006706695)) (lf 1080961229026328744) (lf 69826438324271) (lf 98967589650476)) (node (node (lf 2214797333) (lf 720657308937617428) (lf 2214797333) (lf 2214797333)) (lf 95507501207548606221221916) (lf 1153058410315284712) (lf 8486258964412544385052)) (node (node (lf 52229017165839) (lf 990879886334459936) (lf 52229017165839) (lf 52229017165839)) (lf 712789) (lf 3326221) (lf 8412670162993851039802)) (node (lf 92919941079177) (lf 15369789603) (lf 3457383) (lf 14764703795))) (node (node (node (lf 221195) (lf 90169349013516) (lf 221195) (lf 221195)) (lf 828761849185206420) (lf 17248952557) (lf 139650460008506)) (node (node (lf 85231410240267290920763402) (lf 8560280123490093989908) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12819226783) (lf 68726792364093) (lf 9150422815860589019164)) (node (node (lf 106113677910169) (lf 129754184122416) (lf 106113677910169) (lf 106113677910169)) (lf 794649) (lf 3326235) (lf 9150593984532266614870)) (node (lf 12550791341) (lf 108203214755541699262988326) (lf 3187075) (lf 1062970465587003443))) (node (node (node (lf 10134659219) (lf 76972122750988) (lf 10134659219) (lf 10134659219)) (lf 2023615) (lf 2023603) (lf 136354743648356)) (node (node (lf 33537051025421) (lf 10335338522) (lf 33537051025421) (lf 33537051025421)) (lf 141300197630113) (lf 140754603131070) (lf 9298239962830412316700)) (node (node (lf 88255274414894044227608610) (lf 14764703814) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 12839492374438441811996) (lf 3326257) (lf 1112473779751305228)) (node (lf 59926403915789) (lf 66528037642341) (lf 86871619387416) (lf 8117233999950018412552))))) (node (node (node (node (node (lf 286725) (lf 84671522357256) (lf 286725) (lf 286725)) (lf 11611185293) (lf 7047258153) (lf 131951596797976)) (node (node (lf 1220629) (lf 990868891218182156) (lf 1220629) (lf 1220629)) (lf 4362543157) (lf 1859763) (lf 139654083887216)) (node (node (lf 51129505521685) (lf 10335666202) (lf 51129505521685) (lf 51129505521685)) (lf 1153027619828400288) (lf 70927023808625) (lf 9150539910550412492830)) (node (node (lf 125906229436579) (lf 17180917830) (lf 125906229436579) (lf 125906229436579)) (lf 138553499295900) (lf 3473719) (lf 135799082041356))) (node (node (node (lf 2483101701) (lf 127552476479496) (lf 2483101701) (lf 2483101701)) (lf 62126769446953) (lf 13429788191944845590572) (lf 117658348077086)) (node (node (lf 7822230220957885309060) (lf 770062) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819325083) (lf 16443547829) (lf 8265105198911463276568)) (node (node (lf 121506840682645) (lf 87968312688672) (lf 121506840682645) (lf 121506840682645)) (lf 134155184283858) (lf 9482761497348356702400) (lf 8412499018511429255212)) (node (node (lf 15503532199) (lf 1044956066809102428) (lf 15503532199) (lf 15503532199)) (lf 6510338081) (lf 3178845) (lf 12013928496))) (node (node (node (lf 11208302727) (lf 693631312455745548) (lf 11208302727) (lf 11208302727)) (lf 483379) (lf 1974385) (lf 139649520484396)) (node (node (lf 88520954912905) (lf 96766955749396) (lf 88520954912905) (lf 88520954912905)) (lf 4228341791) (lf 2056315) (lf 9297933718055750565916)) (node (node (lf 87971601793174) (lf 120957285662756) (lf 87971601793174) (lf 87971601793174)) (lf 6510272537) (lf 3293455) (lf 9298194943326812946490)) (node (lf 128104984289445) (lf 130307766132963) (lf 3342701) (lf 974942))) (node (node (node (lf 9887652997285959254020) (lf 990868890009960460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 516153) (lf 16175145137) (lf 131955623329876)) (node (node (lf 102265185861787) (lf 87971265249306) (lf 102265185861787) (lf 102265185861787)) (lf 70922862567457) (lf 1153060609606975708) (lf 8855392004271011168284)) (node (node (lf 1008894837821505688) (lf 573500) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6376087579) (lf 3195173) (lf 9150666049822886068324)) (node (lf 12483657890) (lf 1908841) (lf 3441021) (lf 76974940848136)))) (node (node (node (node (lf 548871) (lf 6493992579054663139336) (lf 548871) (lf 548871)) (lf 130304007577765) (lf 8121032745) (lf 116558702215196)) (node (node (lf 83418980840616371454885892) (lf 1062926485256241164) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12953526453) (lf 8121131109) (lf 6420169582758764707864)) (node (node (lf 33537050976269) (lf 8560280126788628873242) (lf 33537050976269) (lf 33537050976269)) (lf 581641) (lf 141304358969537) (lf 7822257249148155150376)) (node (node (lf 125906229502117) (lf 14764851292) (lf 125906229502117) (lf 125906229502117)) (lf 69825498701855) (lf 3277117) (lf 12013699092))) (node (node (node (lf 9463472261) (lf 1062924286098653192) (lf 9463472261) (lf 9463472261)) (lf 106114751783081) (lf 1135039063399366828) (lf 138549069316126)) (node (node (lf 14429659287) (lf 17180917774) (lf 14429659287) (lf 14429659287)) (lf 68723570860085) (lf 974951) (lf 7895918118056491204636)) (node (node (lf 8117288054694580748428) (lf 127554087092256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 134155184283796) (lf 3227913) (lf 8486529189186280128556)) (node (node (lf 15503515783) (lf 129749754937438) (lf 15503515783) (lf 15503515783)) (lf 17248821469) (lf 3293533) (lf 16576462908))) (node (node (node (lf 83572078723204) (lf 8559982881516640485388) (lf 83572078723204) (lf 83572078723204)) (lf 1466515) (lf 70926084202601) (lf 131953073193006)) (node (node (lf 6789122479188201341064) (lf 9932685332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953575611) (lf 17114833147) (lf 6862999529118679597084)) (node (node (lf 1318945) (lf 11006754852) (lf 1318945) (lf 1318945)) (lf 794709) (lf 3227925) (lf 9298185939426093072448)) (node (lf 128105521225897) (lf 9003074085041039229092) (lf 3342703) (lf 16577790056))) (node (node (node (lf 11544002701) (lf 120955675049996) (lf 11544002701) (lf 11544002701)) (lf 1515687) (lf 2056437) (lf 131955757547606)) (node (node (lf 18143888236565) (lf 90170288537626) (lf 18143888236565) (lf 18143888236565)) (lf 96718788228420168508112928) (lf 2089087) (lf 9371909845535072895004)) (node (node (lf 11208532131) (lf 15838576700) (lf 11208532131) (lf 11208532131)) (lf 53332555767837) (lf 3326245) (lf 9372063014101892137072)) (node (lf 26941055082509) (lf 57731273498665) (lf 3441023) (lf 9445363544462503018504)))) (node (node (node (node (lf 1204357) (lf 96766150443016) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 1117020816129425576) (lf 131951865233436)) (node (node (lf 99516339658901) (lf 10737680398) (lf 99516339658901) (lf 99516339658901)) (lf 12953526425) (lf 16980582645) (lf 8264843990133075312664)) (node (node (lf 85837127663781805736280084) (lf 90170691190816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1486246157188874250) (lf 141304224686273) (lf 8855464068462118993960)) (node (node (lf 8412490009117514285188) (lf 901214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12913153249393756520478) (lf 3375425) (lf 10737836064))) (node (node (node (lf 11074117765) (lf 9395355660) (lf 11074117765) (lf 11074117765)) (lf 132504104607917) (lf 1135039063399366828) (lf 131952670539816)) (node (node (lf 14429708439) (lf 8117261028144852451348) (lf 14429708439) (lf 14429708439)) (lf 68723839311925) (lf 2023639) (lf 6862945485923151052828)) (node (node (lf 18144022454287) (lf 87967239028768) (lf 18144022454287) (lf 18144022454287)) (lf 135254360342678) (lf 3244301) (lf 9298276000423524368428)) (node (lf 57727649128457) (lf 140752589652128) (lf 3293535) (lf 1466438))) (node (node (node (lf 92369178402948) (lf 8117288045344570212364) (lf 92369178402948) (lf 92369178402948)) (lf 93091568007182266614972436) (lf 141303419347177) (lf 131953878499386)) (node (node (lf 828750302635278472) (lf 129752305074196) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819325103) (lf 70926889492573) (lf 7084387479601361141788)) (node (node (lf 10625756967207516225564) (lf 120958090969136) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 696345) (lf 3195163) (lf 9150593983432754987092)) (node (lf 8560081976655523119240) (lf 1099008067021611172) (lf 3408249) (lf 17181335680))) (node (node (node (lf 1215997190170861578) (lf 9396142092) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 1466519) (lf 2056439) (lf 139653010145376)) (node (node (lf 15944730714125) (lf 10335256602) (lf 15944730714125) (lf 15944730714125)) (lf 106115288670369) (lf 115457138711701987074490430) (lf 9371954881531346681884)) (node (node (lf 55528357437477) (lf 1044956066809086012) (lf 55528357437477) (lf 55528357437477)) (lf 12839366271999406669852) (lf 3211569) (lf 1044909887320383496)) (node (lf 59926672416781) (lf 8121032807) (lf 16107044931) (lf 6051198663690790535176)))) (node (node (node (node (lf 1335443) (lf 74774173155336) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1941613) (lf 92369580261406)) (node (node (lf 6641530511650192507012) (lf 11811553294) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 16980549861) (lf 7896161310237346398232)) (node (node (lf 86322065875085) (lf 87965628334112) (lf 86322065875085) (lf 86322065875085)) (lf 14295916691) (lf 141303419248833) (lf 9298194933431208296488)) (node (node (lf 6912548903) (lf 140753058660456) (lf 6912548903) (lf 6912548903)) (lf 6510338141) (lf 3162443) (lf 11006271524))) (node (node (node (lf 1543626759) (lf 81373255860236) (lf 1543626759) (lf 1543626759)) (lf 1080969475564880044) (lf 69826438291503) (lf 105564659515436)) (node (node (lf 1677893641) (lf 8560009907512451268628) (lf 1677893641) (lf 1677893641)) (lf 95509714830349899919622172) (lf 9445854497302812360888) (lf 9297915703657241051164)) (node (node (lf 52228882915351) (lf 1044923081460269088) (lf 52228882915351) (lf 52228882915351)) (lf 8120885333) (lf 3162383) (lf 8486457139288823463994)) (node (lf 97318121824393) (lf 15504007331) (lf 3178861) (lf 14765416540))) (node (node (node (lf 1155085) (lf 738667309400621068) (lf 1155085) (lf 1155085)) (lf 1098979476296319140) (lf 141303419347121) (lf 117660629778496)) (node (node (lf 85232590831888008332066826) (lf 8707854076080038838292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 17114325167) (lf 114852675792889672658288700) (lf 9297996768450533867548)) (node (node (lf 123705863954585) (lf 11812061232) (lf 123705863954585) (lf 123705863954585)) (lf 8120967193) (lf 3522845) (lf 8855473108646722584676)) (node (lf 12550774947) (lf 135255501365474) (lf 3219847) (lf 1062970466325332060))) (node (node (node (lf 10403094675) (lf 1044912086343794700) (lf 10403094675) (lf 10403094675)) (lf 1368215) (lf 2056419) (lf 131956831289446)) (node (node (lf 51129237069837) (lf 120956614574106) (lf 51129237069837) (lf 51129237069837)) (lf 869299194036617376) (lf 140204511772862) (lf 9298275991627431346204)) (node (node (lf 88255274378863047984037892) (lf 770118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139103322218653) (lf 3391797) (lf 135799081762828)) (node (lf 59927477723149) (lf 7584161893) (lf 94568200896536) (lf 8707529810309797806088))))) (node (node (node (node (node (lf 548869) (lf 8117261021547782684680) (lf 548869) (lf 548869)) (lf 15906218149) (lf 8121098345) (lf 86871887822876)) (node (node (lf 83417800140907063963435012) (lf 1062926485121908748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3825639465) (lf 1728691) (lf 138555109113976)) (node (node (lf 33537319477261) (lf 990876586591436826) (lf 33537319477261) (lf 33537319477261)) (lf 581699) (lf 70927023808577) (lf 8412724190796216795166)) (node (node (lf 99517413531813) (lf 14764720220) (lf 99517413531813) (lf 99517413531813)) (lf 138553297895580) (lf 3359035) (lf 1466382))) (node (node (node (lf 1409392645) (lf 129751499767816) (lf 1409392645) (lf 1409392645)) (lf 11215908654132681343016) (lf 13429788193594314358828) (lf 123155906297886)) (node (node (lf 10268893331) (lf 15570108430) (lf 10268893331) (lf 10268893331)) (lf 1126004372998078618) (lf 16443416757) (lf 9150548914451132366872)) (node (node (lf 121506840682637) (lf 10737991712) (lf 121506840682637) (lf 121506840682637)) (lf 120960574963860) (lf 3416479) (lf 7084360466799689891884)) (node (node (lf 15503515811) (lf 120953661800540) (lf 15503515811) (lf 15503515811)) (lf 8657838173) (lf 3195229) (lf 491571))) (node (node (node (lf 1122313) (lf 84671790792716) (lf 1122313) (lf 1122313)) (lf 1482931) (lf 62129856946281) (lf 102266258800686)) (node (node (lf 101715631349909) (lf 9932603412) (lf 101715631349909) (lf 101715631349909)) (lf 8523341883) (lf 8523849851) (lf 7822203199355556839452)) (node (node (lf 104464343359642) (lf 11006623780) (lf 104464343359642) (lf 104464343359642)) (lf 991319) (lf 3326223) (lf 8265105220901695832128)) (node (lf 101716168319113) (lf 130307766132901) (lf 3211631) (lf 15570108467))) (node (node (node (lf 94568470126724) (lf 1044912086343712780) (lf 94568470126724) (lf 94568470126724)) (lf 93696104730989123072213014) (lf 17248952497) (lf 138552693194836)) (node (node (lf 102265051635858) (lf 8117288053041151606810) (lf 102265051635858) (lf 102265051635858)) (lf 70922862469153) (lf 1153060609606910172) (lf 9150539909450900865052)) (node (node (lf 1008911880453079192) (lf 14764703804) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8255135771) (lf 3227941) (lf 9298240002412830916708)) (node (lf 12483674274) (lf 62129454243941) (lf 3539325) (lf 630578720930889736)))) (node (node (node (node (lf 548883) (lf 738665109706276872) (lf 548883) (lf 548883)) (lf 130304007577741) (lf 136904835899561) (lf 117658213859356)) (node (node (lf 83418980840616371656237060) (lf 9932275726) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 12416622761) (lf 8121131093) (lf 6641530511643681980440)) (node (node (lf 51129237020685) (lf 1062934181703303194) (lf 51129237020685) (lf 51129237020685)) (lf 7047012361) (lf 141304224751857) (lf 9297996775047603634216)) (node (node (lf 125906229436549) (lf 140752253354076) (lf 125906229436549) (lf 125906229436549)) (lf 69825364451359) (lf 3309885) (lf 9933086740))) (node (node (node (lf 10000343173) (lf 74774173433864) (lf 10000343173) (lf 10000343173)) (lf 132504104607919) (lf 131957302001836) (lf 139648580960286)) (node (node (lf 10671546515) (lf 1044956066809085966) (lf 10671546515) (lf 10671546515)) (lf 33539064438813) (lf 2040055) (lf 8264852999531353325596)) (node (node (lf 990879889489084564) (lf 129753110380576) (lf 990879889489084564) (lf 990879889489084564)) (lf 6376054855) (lf 3293449) (lf 9150611975841031946284)) (node (node (lf 1384489) (lf 140746079191134) (lf 1384489) (lf 1384489)) (lf 15101304993) (lf 3342685) (lf 135804450734140))) (node (node (node (lf 92368171745412) (lf 8707556834106585333772) (lf 92368171745412) (lf 92368171745412)) (lf 1482805) (lf 62129856913457) (lf 138550143057966)) (node (node (lf 720660063086346376) (lf 120956211920916) (lf 720660063086346376) (lf 720660063086346376)) (lf 12953575599) (lf 16980598971) (lf 7084360458003596869660)) (node (node (lf 35736342749213) (lf 140748495257636) (lf 35736342749213) (lf 35736342749213)) (lf 8120967253) (lf 3277077) (lf 8265105231896812109908)) (node (lf 128104984289417) (lf 1062977070778040484) (lf 3482023) (lf 15839158380))) (node (node (node (lf 94568470126724) (lf 9396011020) (lf 94568470126724) (lf 94568470126724)) (lf 1515671) (lf 2007267) (lf 139652339056726)) (node (node (lf 18143888236557) (lf 738675007592628250) (lf 18143888236557) (lf 18143888236557)) (lf 106115691323553) (lf 70927023726687) (lf 8855446047466539712540)) (node (node (lf 1351843) (lf 901180) (lf 1351843) (lf 1351843)) (lf 68725987057693) (lf 3424553) (lf 9127223304)) (node (lf 59926672416805) (lf 66528037642343) (lf 3277185) (lf 9126920200)))) (node (node (node (node (lf 1335429) (lf 9127297032) (lf 1335429) (lf 1335429)) (lf 61026184060943) (lf 1117024664621465768) (lf 136349911810076)) (node (node (lf 99516071190661) (lf 87965628104718) (lf 99516071190661) (lf 99516071190661)) (lf 16711688377) (lf 16712114405) (lf 9150287705672744402968)) (node (node (lf 88521223397525) (lf 96767761055776) (lf 88521223397525) (lf 88521223397525)) (lf 1974497) (lf 141304224555201) (lf 9150611973642008690728)) (node (node (lf 8412526037914533249156) (lf 17180917854) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12913288357932669026334) (lf 3408193) (lf 12013797408))) (node (node (node (lf 11074183301) (lf 990868890009583628) (lf 11074183301) (lf 11074183301)) (lf 132504104607913) (lf 69826572574827) (lf 136350717116456)) (node (node (lf 1253401) (lf 720657308266528788) (lf 1253401) (lf 1253401)) (lf 68723839311901) (lf 8658034793) (lf 7822176177757792567324)) (node (node (lf 52229017165851) (lf 1044923081460072480) (lf 52229017165851) (lf 52229017165851)) (lf 16510541974) (lf 3260685) (lf 9298113875234985246772)) (node (lf 89464347826477860678582308) (lf 6913040483) (lf 3318163) (lf 974918))) (node (node (node (lf 106507) (lf 8560009903114404757516) (lf 106507) (lf 106507)) (lf 101716973625493) (lf 16175177961) (lf 136351925076026)) (node (node (lf 828750302635262088) (lf 9933013012) (lf 828750302635262088) (lf 828750302635262088)) (lf 12819325087) (lf 70926889492541) (lf 7822257242551085383708)) (node (node (lf 10625756967207516225560) (lf 11811930160) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 8120868889) (lf 3244315) (lf 9150611997831264501844)) (node (lf 8560118005452542083208) (lf 1892455) (lf 3424633) (lf 17181892736))) (node (node (node (lf 9961448981879698046982) (lf 140746884644876) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1564839) (lf 2023651) (lf 126459138850916)) (node (node (lf 33537051025429) (lf 990876586591354906) (lf 33537051025429) (lf 33537051025429)) (lf 141300197695665) (lf 140754603163894) (lf 8486529180390187106332)) (node (node (lf 55528894308389) (lf 1062970465587003452) (lf 55528894308389) (lf 55528894308389)) (lf 12839492374438441861148) (lf 3244337) (lf 1044909888327450632)) (node (lf 33538124849165) (lf 66527500754985) (lf 1080980466318344259) (lf 6493920521460625080328)))) (node (node (node (node (lf 89070240841860) (lf 9127378952) (lf 89070240841860) (lf 89070240841860)) (lf 104465417232550) (lf 13429788193594314408036) (lf 95668115193886)) (node (node (lf 7822122132367603810436) (lf 491534) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11585104751533025091634) (lf 16980549845) (lf 8265096191712208519192)) (node (node (lf 121506572230805) (lf 990879885126238240) (lf 121506572230805) (lf 121506572230805)) (lf 14430134419) (lf 9482770506747171700960) (lf 9371981909726180720680)) (node (node (lf 11342766243) (lf 15838593132) (lf 11342766243) (lf 11342766243)) (lf 70925010329693) (lf 3195211) (lf 12013830180))) (node (node (node (lf 2617368583) (lf 666609715362562060) (lf 2617368583) (lf 2617368583)) (lf 1080969475564880040) (lf 13503521126143666995246) (lf 116559775957036)) (node (node (lf 2214797321) (lf 8707583860102396117012) (lf 2214797321) (lf 2214797321)) (lf 95509714830349899516968988) (lf 1153058410315284664) (lf 7822194192156302082076)) (node (node (lf 52228882915343) (lf 96768029491236) (lf 52228882915343) (lf 52228882915343)) (lf 5839167513) (lf 3211535) (lf 9150539925943575281722)) (node (lf 128104984289447) (lf 1876069) (lf 3195245) (lf 14764925020))) (node (node (node (lf 1206980094170578948) (lf 96766418878476) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1098979476296319124) (lf 16175177905) (lf 131954281152576)) (node (node (lf 102815008792731) (lf 990873289264693268) (lf 102815008792731) (lf 102815008792731)) (lf 1581121) (lf 141304224653533) (lf 9298023790048298139676)) (node (node (lf 106113677893785) (lf 140749300564016) (lf 106113677893785) (lf 106113677893785)) (lf 991257) (lf 3178785) (lf 9150621013826612281444)) (node (lf 102266259734690) (lf 1108013067185963174) (lf 3375485) (lf 1153049059969204328))) (node (node (node (lf 14161191059) (lf 1062926485121712140) (lf 14161191059) (lf 14161191059)) (lf 2023591) (lf 2056403) (lf 136354877866086)) (node (node (lf 51131384569883) (lf 10335535130) (lf 51131384569883) (lf 51131384569883)) (lf 1153027620231119024) (lf 2105473) (lf 9372080982320913285148)) (node (node (lf 88255274414894044227608580) (lf 15570108486) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 138553499295956) (lf 3473717) (lf 12013633548)) (node (lf 11879686309) (lf 62129454227497) (lf 116558433779736) (lf 666607519023661064))))))
set_option maxRecDepth 524288 in
private def p16302 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26f403845598ab2150c0384a5b80f2037252cc39d06e9295e51f804a94ab08040334a5380762742528c11713dd293e0e780c50025291610e82829443043c013806494230c4c1bb45dd822e1772061c0c3037927de4dc836313ee0372502c3610b3927de007858493e700c40e1804a93cb0bbc522469d8042017a2f8c0c5144117be01d80708bc707d450445e1807601ca2eec07d013d176e09f84b90bb3002403845d18836085c22041cb802606f60de81cb0505172601d8531137a01ca2e1c0ad1421166602b85c28b27009c2ec44b980b627ca1aec35d0d390f6e25683da8547091415144a9895212e2279c4ab09e513d625584f489e312ac2784309860e0c2206dc05b01b5037602d80dc80eb016403a42558486095203bc05900ed01c602c807080bf015c02f406380ae018a032c05700c9162e2cc858a8abb16642ae45918b2616422b6c5930ad9156e2c9855a8aa3164c2a845478b26151a2cec5dd0b3915962ee85648b6f178c2f045b18b6e17c22c7c5b70b1d16862e485ee8b3717442cd45858bb616122cfc5db0b610c562d083148b3b167c18a45858b3a0c52133c58504cd160e2c18266938701644e1431f895e27da058c31f01610f8625983e093bf12cc4ef49e1895e27924eec4af13b90cb6257832c8ea312cc4f041a58966069227bc4b109ed13f625884fc89f312c427c44c1895e130225ec4af097912ee25784ba89f712c427d44bf895e12fa12fc24704bd0ffe25983fe87c712cc1f143dd89660f72275c4b30ea10f7e25983de839b12d40e64331896a0cc219bc4b5066d11ee23d8a04881f081c27543cf881e0f3a2d9c5c90b65176602b80f500f2176403241dd803a07740734a4d83fe13aa525c1ff0329051e0c884a5028d2926277876c948f0314017804c8b9716dc2e54a4585ea28fa521c4cf03c928fe0218a3e948308040364a3f808a0a0a02ac1271435014e0e7801380a6004c02a4a1d89b60dda0ccc0bf075205620c9c199002e064a48fc1d1050522c62908a1d0a4515562ee85548b4f22c42d348e38832105c1dc83e290a3238c428884501e62192471c8e301de042447b48e3923e03f447145338bba14ca51ec96709aa25c2485c2e712e1212e485888301fe212a485c0fb0226242a51dc4db084528de1d9831891cf0a5451680d490ab0b4451b8148854f092416b82a69087210c08380f102162122421c855022603fc421485590aa03ec4734a3984920a9a51bc26f05f90cd625a8334946b158c0a84a3385c208aa518c205145f05bc0f2457b8b2615ea2a5c5dd0a9528b613c82fc945714dc2b18158945302ec044454d8ba21532513c16f032d154e2a985db0abd289600d81de94470b840aa4a21805e014250fc0310196071c02a4a1d892a13a2507c035141d286e0168068943305bc0ef4a1782de064250ac11900d1284e1cf83769423031c14184870669279e10289e68b1b17242c6453b8b2614ea507c20500dd158e2e485629407079c50181e2941b17742d34a0b893e138a504c02100c1281e0b7801e940b09cc24283de8ab317242ac4a0382de084a500c16f03cd276e0d989da93ff05bc0ca49fd93f201824fdc4db03fa044c21189b500c516b619985ac85f30bcc17c828293f326d421145798b6e15e24e6c057004e040402f45c3804e01944da8420866716dc2e140b181620cca29ec247012a0a4412f452b8a7a176c29545a38b460c522f4c2d305fd14b62e8852c8a4f149c2f445bf8bba16fa2bec4af1399094e2be825293ef0a6c4e642a1848a036415049f5848a0a822cac5950bd717ac2f44299895e0a6425e49f386ca04fc06e45d981ba26e429845878bd6161a2e7c1111091094e1218252899b12c426684f68b13091c14684a104bd149e2f585d2853f149c2c4829e8ae3173c2b845d78bb2175a4f8c49d09c9098e1238262828f091c146825e828b051413c814693c7054c464c533116317742b045bb916203f446445978b9e16ea2c0c4af09360a4c25e457d8b2e178c2be45298a521604133456f8bb215ba1f0c1ab07c11a8e240828284bb091c12e4261848e098214fc245053d153e092816889d705bc0f044e78b92153a12dc24704b50f56275846d09cd0f3e25784970d450ef625789e2860b12cc0d383bd07bd035e1e7846f07a9033e06b826f019d0c0e182826b060527be03e80e293db128c1e54123824627ae019806885ef0bdc178828293d308444f3c03500d5130e019812900d10cb614b84c2864f12bc14c84c284170c9c238832c83b3082c03541a5834a0f820eac1d504da0762351c29909811a7e34f86a30d4e0ce435449e58536130a4f1c29b09811a7e34e86a5067a1a7a34ec343069e1a724f0c1ab13bf0ee41ef49dd892e12ea4edc02903da01844ecc2290a6617742ba49d78a6e16ae2e485aa93ab031404e456b8b6e15aa4e9c04113a3085c03949b3805226cc030c05700c1273e22b842e939b125425f407380b201ca4e5c20100d5272600d8017138f073c02749c5889610824e1c04100e527060e4804e937f14c44dec5db0a7926ee06182829373176c2a949b78aaa177429f49b58b8616dc29c49b382fa14d42b3c5d10acd26c625981a505050ffe0d583e287cf0f9c3b483ff0e350f9e1f383ed0e411d460d283de8d430d3c1ae83430d421d440e6c0ad066506fe0e681bf0505) (ReplayFast.packedGroup 6 0x5bc1e38194968f12fc237849707c70f8c209435d842e0d725a2c091003d2d0e01d8a9896830d841bb4a65841a2992553c0ed154d12ee24c84ba967f0c1c58f4b1b82760e841b08b1a9647119418c431b86360cc258fc3610b092c760f6806495e3085c578485180fa038226ec4c909b9210e42188508133129c04c8aac891b123420184cb851612a2163c2c709952976146869d89420972338c513052e15f2325c0950255125624a84ba8a07058c12042dd85ba13ea279c503098f131c27945e994ba1a722cdc0f3161d132e265838d09e5130624d8293098115be149849b04b915062c685368a1b085411f41b78ade06da1f0c2970a1a17a2184cb1d12b6111418b899f1152264c4c0821713a601042a285410b96166c591846113322c7c22183090712192c1f08670964722a44c08041163a256c4cf89d3042e264c22289a109de110418983a316450ef624c83bc93c32784193801296470cbc2a185b307260c2c4cc84611646267a58dcb1b07292cf62a385b895e304fc25c89b715e12cee03a8acb0455142e17184d90a152ce60848062966f0c8446a428984520a241154b3592da07c44394b3383d628ca546c02915192cc6077890293d704744f54b2f94a6085c596cacb04510666170819896570fa431b425b8522096a594c0bb02a511062208072964f0a940ef4b25865e19aa591c4ef134104e601e813900e111062a285cb08812c860188a4a963f0f644c04b1d88ca2c621dcc3b907b92c6e2dc854700e12c664cc8b178616260258ac1f712d92c4e016806a9623048450d4b0f826a05542af89bd00e90506040814101c52c36147825a9617042c5114b0993ae018a583c1c304810f6e26d841b13f10ede0ce83b707b528be1038a2e960b042c1d0836114392c0e0fa806096030f1c2164a6786ee299c2d745718bb614c2051c0fb0bb5007600e8017014509562b882548d1f0944347460f84f209ac06a417582ea05dc15f433d8c2e183419e860e95ff185c1a7861095fb02ec2ff4afb827e17ba57cc1f700c92bde093806c868b0cd41a240ab861a25fa053c0ab014e007a57aca3f003d19961e088708bb726e44de85da8c0b255c09f889c86af181433283570d012bce128888e8eb72a241ae853f000606f23a7c74f11aa01e448146a9861621aa353c30b11411a96198835f8d520d7c35283590d4d0d7e1af835b0eb51aa61a0834706921aa2578c04100ed102e0fa81ef03e62162203c5870bbd0fc61f8840708161c6a577c0fb00c52bb601b809c8e9f240c46a896d13261d3c454475587821e7a3a9c0790e9f03dc1ae469f84562b2c4e1435d95120d464db84b8868b1a7c1a5833f86a20d1419f875486a31d4c1a8875a86970d5c1ae834b0e9d2bae5758aed08160ff438b4aed95d61c84202876495d7101c20684010e29297601d8a5d0a612ba60fa844b084517662ec80dc86eb043c57189d706e915ce11585750ae614cc4de8061000201da573c02d15710e5e277839693f327e40324a5f947e013a52cc36314bd0bd61908a58818f031c17a81688097031401782ef05ea2a0c51f807b00952b9629c854500c200040384ae3804e043c02f4549817203b403c80890a9226f455944f789f613dc135846d097d108601483c108412b861668a3885d312842678a3904d60b54207825c854f140c16182e881bf037c1534a1386c2284a56fc02903f601822bfc5850b7a108a0ecc03503b115c62b8857e85af0b5c4f74add82360e0256dc033025201ba56cc02115af042402f4ad5824e2a3a18ac31506e716ac1b94ad3895e104255bca5906c22ada542c4df15092b4617d82408adb15b42e24421884226d40304acf804e01820a7c14f04552b361148075159726f42b94ac9937a2b0a563c5470b452b062528ac0958b133c51c4ac3808201c2560c18d04b92ac605f8ab0957f085c03a4abd805a272a034c12100d12a9e03c8aa695770b7c11f42d785ae039a55cc20f00d52a8609d83a115412ade2d58314956b26ec54c85470b5d2ace09a85ee956300ec5514aaf865e0e5205ac0b5066d271620d89c4923f070448f4aad8522097a2a8c5510b5d29de0b78a7695570cfc0a949bb874226ea554c11f00fa039a0c2c185003d2a9e09b836501b9154e1b1813501ba154c0a9455986c604d42ac80dc954b032451f4a29864228a2551c13b074a2a8654c8a9f82a62a762b18542953704d40384a99827601c254bc041026a03bc54ac071137e017a525c16f14952a4e14880d4952307840f281a105aa087a1cfc39f06e50846108803500dd2a3e107806c951b07b403040a5893602922c9c13f0b252a2e10d81e0951304fc03a4a8780fa02740c0801e950b0ec41c24a49896e2922541c09d013e2a06253825c879306440ca83c904bd29fe22e8a7d89be10c253dc203085d29e6529852b8a56012221ac3c708b208340e284350832064c27084df014b0a4c25f40a1814a00540504a77840e065253ac13f00e129ce103842e94e300b4537c20900d529b64ec806494d726fc4e141bd8a660192025c1bd0095165e26f842a89a314fc299806285b30b6426884fc84cf165c1334a698862116453449bb86c20dd2065c0cb137529661b08a5894d30f442194a678a76017a532c459078e10ba531c215081d298616a8a3894bf01e407c80dc815f02bc059801e94bb)) (q (ReplayFast.packedGroup 6 0x40018558945304145144bf1948610ca5f7c1ef02f92fb61028b1295d3106c57449db889e085c4ed4a6b842e29aa5e8c1fb0892106c5e84a35946a150a5f5c3ad06312fa62308a3697cf0c2c43846a98d5221c25f2c8c506422552302c60511e11996332885a8033005400c804e97c7006c00b804e97c3043c2cc4bdf90da0c8441e4167859e0b6c0b34bdd85aa0792596c86b008220d2594c72d07ea1cba57ccb2d00e52a861d28b2894b3041455049b7827e29644db8ac2956b2b8c0878af88b5f26ec0848ab50b5e000429d8ad697b70b8459d4bd98232286a5ebc41b089628ea5eac44b14652986035801714c12f4e0108064942304d45614a0780c614e429b83330b562844212486590ca07c40f6894090cb25440fb893e864b082c03e825708f20c940188a3f041601f4503447988d611e2192c48708e60c923c8c0fd0f2120ee432883b01f221125e8c4d513f92f3e0188195051e06ec51f808081bb155406e4bb5805e091c12680c51769275601789d48a83046c2a0463387de10243194bcd83d2092e125824903c92b2e5658a3297970c4c1bc4bc992721e925e3c20d0da92b2656485309273092c124820303c91b7e0ff86d5838624e2156c6df055a1b525e2c1fd102d2f0e0858bc296f307f45bc4b7d820a21b20d2c1a507720c140ca4abb835e2aea2d0c5a10b8116461488b7c857f040c12881f909ae0afa213cba5132d107e26a841e857f0afc2c884269787136c1bd4bc1864217fa5dfc30d10152a9e055830b10490e561ca8aa6975b043c5108af993ae0bd22dcc4ef07460e6619783988ab700a457c437d86fa10c2214c42907090e561ca855b0b712c9e4fb85a496030c2c4664a0b88fe138a2ccc3c10b3127b6015810304a2021a056c0ad066d25de2c882be8ef700a401388c28ef31dec3bc8282927300c45d649238262038a433c25b0025215e43380f110ad1c26396870907ee1cba45ac0f511ed1d5e0548a828d471d5c1c0847f08da0ca21d8c2fb076205a22ddc5bb01f6044c45a40db80f2036a00ec3d1094a128c00e459983f6106c223859888eb11d435147578702282c1c24323852a034204fc32300fe027a22cc9ed09060ca20a3c1c3006205bc0a38b20885f12dc3ab4417843a2c9a1ffc3ff020e044c49c43ff924604244bb43c584fa09b406841cb88b208ec2178431078a072c1ff84168cf3083422c81c5078e19e45804bbd81fa176a521ca4314c12eee101843097730ebc18c4bb788be29ea4f9c4d91425012e06289f300952d1e18c8baf075a2d1c4714bb5822e02725d9c0c114ad11e623c8324885f1164217439786ca04fc1cb4bb182762b0a57ac1ff038600c45d68b2102de06445b484a5079611dc23e8a6103c201f410e8af4954b00bc0278aa50025125e14d80d0832f029425f8497032d2ebe25984af082d2eb6123824b03212eae0998ac28ff7042408087fa9753041c084881a893315f425f8499070d270612389c0857f135c17282be974f092412581e696f3135c5bc4ba589aa2de25d1c01b002e0132556c4a515592e862d58378973f13bc2204b2183862c824f9c9e513e5107e20d8449083d2e761d783849737112426a8682973311243414b9788920f6a5cac1ff03c92e4e224841b09ae04344fc4b7988922de25c8c10d00c92e3e03289bf00ed2e362338a3695db118c51b454f818a153a1edc11307b508e62f0821503fe08e2555c3a515d90ce619c8aaa971703bc0a94b4187422d025c4c12507052e1e08784d513f110de21b839289e3149c27849d993b22c0a4e0c28d050515fe01889c080b707cc02d83630afd2e160f984db084d2e0e48f80cb00252e0626d80ff06ed2dfe10981e096fb026412f84a107052dd616782fe8b07136c5ba429f853e160a5bdc41b0b092dae05d8b6a8cbf07cc2bfc4db0afd13ee32f868505a613ea5bcc41b084527fe01a820513fd2abe1b08aae84af032412b40818102007a03dc02f018201ec04f41bb838e06ec1414aed865e0e5212bc25715d928ce0f98a3296d300c40e38b6896ef03c45114a3b83e628ea52dc0ed14b52dd60ac85a706f515fe20d844b0afd16462c885c496e704a45074b718242283a5b7c0a90102038a582c5a516092db6090838696d7040c0ac4b6984ae06421cac13706ca0e525b2c05b16c919ee08583a1160a169c511418f820e05520c2c18f030919e60c98589048119de33b867907de19ea49dc113021e22da492c925022624ea5b3c2fb12e126ee08489ba96cb0d942c24b0188b22c022a0c24d0492039a15dc0650a820aea530c1e514c207825b1c4a504b92d86236847d07a12b4e2598ad281b703d406d4b5f87b21134277876a96bb11342778684969302a406843db83fa0f6a2acc0f30ab12a1e01b8a868aa703cc2a949f780b627da2c9c3650b2510860fd84208ba3112c2e845c3896a170a4fdc05713f502ae18880aa8a93008c2a44aef83fa2bba1a5c0b7069513ce1038b4885870b0c27943b787da0eda5adc4a10a7902c625a80b096b302a40a44b5782360e125aac2cf043d2d4e225843e96a307240094b4f86c20e525a6c4a50795177601780c50bb9140e0298465039e140c18c431f823e27ba0e5c511063d030e0e5804d0186013a0e5c0450086032c0e5454b801215842a58088955f0e945574b4b818a27ca5a4c0310392) (ReplayFast.packedGroup 6 0x34c04c8291059e0bf44e0816302b6057c235825f012e08c400d82cf138211ac12f885104ba12bc5ba81ab09320cf4116838314861454560818708220f9c1b5423185220b3c4e0846b04be08c412e42af859e06a44e042598dae1b6c1a786d8846305bc5a240cd8522033207dc10701f62392116c22d04621e443d74231822603ec3c9422d84fe09ec3c1877901fe1df20dfc2af037e16ec08788b4837f0abc41d418d821e231a070c0e1045e08d406981e281c30384069809905220fa4250849b094a096412d8095031a2aa426184f50706058c1b68419039e03520c6c31907d2129412c825b012e025424d84a108d6034c12383eb083208c40df842d00ce0b4c178822d03190fae12c825b012a025c52a825901c225240b1839b05be02dc4c4896b10e224b40898a2b0ab509661f484a50522096418c816308e90fa6148825d01a62e521c8c6750cd60e44313436d86da215c426436d86da23e408388e886db03ec077892086d724044b580fb10e108de1e38418831b0f540c6823705ef0bdc51e896c85ef136426b898a846f1bec37e85050dfd06361ea8971131e26841b5887681c30f9426080e0831308dc1f883f5081a1c62070c0e101a606240c641ad89620b4c4e04189835a062411781ab05ee10241fb867c85ef18cc31a41ad831206b411781ab05ee0f9a0d5c2cf096606ac4e042f7835a08bc0c483e50ea208de1f8876907f21c82116c2d105de214442141ad81a603840c6ca19031203840c6823515d503360af80950199062607081c3152603840c48237035a0a4412382ef136219da0d6c0e101a606b411682310302077a158c29101a104ae074812a855f0abc158883901fe2102158c0f70b9d0abe08685ba835b1014200863682e3043446740e185220974237846b04b6025452e856f16c60f94069824702e2270417b82d301c20ac41ef81ad06da1d0437b875f0ec21d8c157850112e106b60d6897107d20fb459543e98cfe100c38e85010e3d0ae615c83eb080a100438d42b985720db61fa83f90e2d0ae6389840d0ebd0ac6148825d08de15bc5b183e5046e13ac33b83eb07fa10043b440e185220974237856f16c60f94070823109d62ca41f584010e65038612d809501220b44070829104ba11bc04b8a5d0ade2d8c1f283df05de0f941f3823500ce1c2415882b908be25b41e0891310b203bc47542b98d860fa436041718522096c04880970ade2d8c06984a9034e0f9c11a822f144a096c0b88b4485630ac41f4840306d90ac639a86c305661ca20d6c1ad05620ae435a84030db506b60d682af0d7a100c37e41ad8e8a0fb438741a7834e06b21f3c3ef07ce1d941f9875e81a70b3414880d304ba11ac2368ae104b627040b880950b86056c4f745c38522091c06a8a3f168906b60d68b44896b0dc41b7866286db1aec38582b90e390b2614582c8867b12bc25a833c81a70b34069814906d911d659080cc86db0db414882cd01a60bf40b781ff15150db614882cd138211d42358ae104be14f44f7436b83fa136c36242bb83fa136c50340d3859a05bc0b1815b02be034c15d86b305b20db4356836b1382283c3c2436b92d202640b1815b14be057c4f78ae1099e283c44185c306d6062a2e1c6f3168a136c0d4840f110d0db60ad80d302be0a44166836d08ea2fda1b6c6b3057602640b1815b01a6297c062815f02de27bc57084cf0fb2283c103836d106e21e44418849027e0cbc312436d8b86213c1b688448b8703fc3f1830d10c50aee04c816302b6034c52f815f00ba170c37582bb13de212a15dc0d3018a170c375829d05be093c37682bb0042208a376c09902c6056c0af80d314be170c37586ed02de07a43ecc1e10f5b06a45a246ed859a270425a84af0fb2044c19e46eb8b8602640b1815b01a6297c062815f0d660b6435680fb022627bc403830d120d1ace069815f02b62fe2356c6ad0d661bac1c886f48d670e341c586ec8d5b1abc35683890d65170e04c816302b6034c52f80c502be25a42e1881b073a2fe459288188b87058c0ad80d30132297c2e1830d12e5170e4b4839d0132058c0ad80d314be09640af816f0b862d140d486110cc60dc40c584cf081e13a22e1c163059a27042e187ad164a25a252fc31f1712133c570436b86d618321b6c4db03171864333836d0ce5034e148825f08d6091c1668bcf0316061c52f80d2979f0b34148825f08da11ac57084a502de091c5e780d2966b2cd40f981f510c12fe619a847f17ef27bc5704185830a2d8a5a2c097168912a60d184a894271354509454b82762a8c2a58aa0953326fc54c49cb95b20424515452782762afa147c187051d13d630b83530c1912a60cf801e816b02d405880e8859310e428282c90952149c27a4499840a01aa14bc1a1043d05fe14b849882f70094024400582fe00140bd490f8066272a449c90f0276224a489c9210782244a5facba10b811c5628d83b487e70fcc38b43ef87de2fd438a83e90e312fd620183f70eb90fbe20483ef07f61c4a5b2c0ab10492c161048ada93ef0474507440786c227dc582431d85a20bfa176c13b1541039e18e80e685d7101c4fa428f851e1a72132c2ed04ca0baa1a5c30716c90cfe1a5833e85af01f416b4b9582de2e525f9c53f0a662a325bdc059137a16140068a9893ef0c1c5bd455981fa04d44fb853115ae))) (q (q (ReplayFast.packedGroup 6 0x12141e68467046609a425e8273012a0db43d84095819a117c2328473090a03841e68233046a11ec1348467097a0ae412482470fbe135c069809481ff0854072c5c9141103860ff80cc81b3033422f830901c21f4420d80cd08ce11143b8877f0faa008406c40e1819a1194066848508e609cc134847b0f92117c23381d9079612f40eb82b881b327f426b87a881ab0e845a740d38eaa1f22066c27304e2087c5d34099848e09344ea4097842e2be204ac74d0e720aa43a1409191aa21cc080892e80d701ac4298b7d107901ae03588cf020224a2035c1091275019e1d3839d1115006e069801b00ce0684035818104b501ae0cf81a31689019e148801b01a6019c34e8589012e02440b681e70352007a033c0670522038400d827705fa057c0ad816305fe034c04c838300d6126c2b783e10a32097c4288095019a036416980d481b305b43d640d581aa0acc47b80d90c3e1874111862881ab18c432a82230c8d033614880e1003609dc17e816d02be058c04c838304fe034c4a882b3168a0abc169865b0caa191c21c8962812b0a44070801b04ee0bf4069815b02be058c04c838300ce196404a818b0199025614880e1003609dc035849b04be15bc0b682ff0a32025431c40cd819a036431640958122025c00d827f0d06007c11182af0c9d01ae035809501a6195c14880e1003609dc17e816301a60d3c329409580d60a44070801b04ee0bf40b1806705fe13fc0ad80d506e2124415984c9012a17942ef85e70bae161c2ae80e504be129407f8115069e1c0c2468706822b0384148801b04ee0bf40ad862a81ff0b1415040e5829a021408a80d906d6189a06ac29101c2006c13b82fd02c619cc19e806a819b0394479406b8132199c14880e1003609dc17e815f02c602641c1866300ce0a44070801b04ee0bfc27f82fd02be056c069809906de01ac382873f058a036415984c913ea23dc2c588510bce097c244809480d7019c1b7829101c2006c13b82ff09fe0bf40ad827f01a60264245806b019a100c1fb80d5056625440da881b018a097c23884a50d41035604c82910e761cf425281a704bd033627f836f0916132c2ea85b70ca2025615984dc80d71c0438682c501b20acc26482eb09b9019e03380e100360a4413b82fd02be058c04c80950c21019e14880e1003609dc17f82fd0a3228da00dc291003612840338513097d019e070801b01aa03340df806700d603fc04c8611069e183206ac1630a2e0c0a066c0ff037e019c03586f101fe06fc033806b0132025609e860c803704bc06981ad0036019c04a80cd01c203540c18173018a084c181845b0a3d060e0df806700d6026406680ff03560a440c180d081ab06fc033806b013203fc0d5829101aa060e179818682e7060c0f3412f819a0a4424d84bf0a320c62066c1bf00ce01ac07f80e102c60c0c28d809909e90256069801b03c501ae0af864a80cf019c29e8095019a129412d803100d5019e033812f02c6130c2c8412f80ce130c158406781fe06ac16882c1003606b40698099052204bc2508b5b0d3a05cc10883d509d213fc28b85130a2a131403381d304b2073435586c70dd21b9c37286b7058e066c1458223081206dc2f641d38dea1b2437186f10dde1ae4247843909e2074a033c2910d3a00d45ad828f00cd074e20484ca839b04bc5ad82910d3a08441ea85150a26145c0d580ff05a2006c0d682910d3a2d6c01a806715820a3c30b848f0c16186c11886150c12184c1fd82c8825f03fc0708099025e0c0c0b1815f030f18340528afe827b0d3c30b412f837e03fc0d582d104f6091c17c812f027a02643558353069a1ac428d86ae827b06fc12381ab04f60be4097801b013203fc09e86c706a60d34365851b0d9104f60d680ff037e091c0d5827b05f204bc0e681d301a60b040ef80970132019c09e81870ade13d209ec245025e13fc148820504ba15bc24486190c12186c30b84c9033612ac14584cb0ba6161c2f58529054604f426341df81321b5c04b8067040a15bc1a986da830306040c381de83a70f9414881bf048e06ac13d82f9025e03fc07084c107122d8c0e9838a87130f940e684c1037e091c0d5827b05f204bc14880ff07122b040c3838b8c12103420286f8871306fc097809700cd073612381ab04f60be4158412f812a04ba035c06b13fd06fe00d80d3039a02540df406b830e01aa1b6c3e507be0ae2118c6110c0e0e3430d41cd8036034c0d582d110a206fe500825a81ff06ac16880d301d6039414880d301c2006c07f81630606147428b81bf035603ac50d860e837f210c5018597158210c207fc0eb03560b4400d80d301320a440df81cd10a203fc118884281ff034c0d582d101d6073442881bf01320db41c1838901fe24a407888fc8713259c47a80f312350db6148869d01a628c207fc10b01fe23920e6c2b1037f03ac0d582d101a6073407280eb0b22096c4f381be85a703ac25a818a839b034c0d6801b03560b4417982d3014a02640e6433d869e1a1a0e6c0eb10a20734091833c839b08b40e6847108fe13941b686530cc6189c33980d906e20acc47b436d86da0e34344834f0cd10db6311836b869e18aa116c391045a18bc1c48624867b212c4b442d381d6026414882318706280434e422d87160e3433741ab8036034c14889c108d6280412e401b81c2) (ReplayFast.packedGroup 6 0x99e0f9825103660f041334327864e2a221efc53907be14c21f8c4b707821d921f7c10f09aa288413a853706262e821c1c4db060e0d8c2c285a507050ade10b844b03e214fc2a285bf0af22ba415b822a825f0c1c09743eb80522c720c6c8ab132a235c2c9890482e306340b88966831b044c0c64297852e29da1aec07901ee0d721f4cac900c50e56197839480f7047c03d43e783f62eb21f1c10712c90f864b2810d11990f7e2bc85cb137a00f21ecc1f5159d0f3603183bb01f703bc07d88f4879722844b280a311f50eee42980fb123502be057831e8147028c2988aee815f00dc08f82d7015d0ede1b280f106b22dda03dc9ef05ae01ec0a4412f825e274a1d3c0bd117d097e010825e874309b410f439f83660f045f741bd8582009c0de8560872f044c5848298872304ec33d438d82061a3a1c5c1c116910bce179853e87132cf45a742cb826a2dda133cb850ada001201ec1f50896106c10b81b5048e27442e889d3157e0a2421f819d076e00f4165826687070e0c17c408d811a15441bc4387957e04be2a3812e87070d341bc42dd8d0a0b74326437382660c7c09b4371899e27c21b7c4d9038d04fe11789d705d501de09f8397167a01da193cb3d072d0c8e1038430852f103c0bbc177052d0b3610382cc85270f9414942ff85fe24920c9c9dd0325003602c800c84630a14118412f80b204ba155c1610025071e0898a66809f00c402781c7147d04de09b88a5125604d447f413784d2225409b8890832716041938192850f0a1c191425b84b61b3436982ab0d9d0c760b2831d02d10db6019811d00dd0dae08681bc84bf00ec12f40d58a6e16ac2b185310b3e042409d80d513750d662b0855f0aaa26f42ec434f80122a52141c34f05050d4e09d8a2286a30b840c742fd84da0bf206ac33901a9078e10a81e284af07dc0f6895083770494062803100fa050416b825703750c962ee811714a2050c192434f805e2eca163c209058e04640364347868e0cdc368434784c6129c270838686830c0c3104269827609a219ec02717210cd603e81171505007e03e801e865707f40fa8950862b04cc09a831f12050c06083810111950bfe084810712f10be61b18b80815f02bc0a442a380f20a8a17bc32f0cd90bce2df8a0d09b628ec0888bca85d7044c4f942e5808a087a169c3210c190aa60048a28853b2ae400b820f055229820f1c29d03c50b462318ad0859b05bc0d342a380820a8a164c20904f62fc2163c20904f6069a162c2f7131d0666085819884ef09dc13942c185c22daa15ac2af12be0b944a842b386c22b1c5d842b193a6085c56542af85c2242a156cb0d10cd0aa6521846d08fa29a20ddc1bb14ad0a8e1a88a74854311542cb40038b5215340014299822628720eec12915b6023e03e803301c60b5c0a481dd015d022e045874b06821d22045c359068e1d1a001c08f0006022a14ac1c10eae0522149c1890ea22baa148c0ef09a2284212fc10904bd0a2e197828a851f0c34410428b80822c6a143c26f145905de16a8a2e81330a1c0bb404b8132012a0d0c205034109c6013827082b70a540ad427b802e29ba13ac027170d09ce5d788e2803b0eec00e414783fe051a138c1fd172509a609f88e484cb0a34166830084c32194430885f03d6216a12fc13b15290976021833484b70ab415482b50db90966086855a84ab11c45054253878e21c2126c041027601c454e8a228493083422f843081370dfc04d8384839b07342dd4247889607d404b821700022762122ca99139908d60b187968467128c22c41c7838e00c40098be305220642040c043010108c61298264845f00a40fb8060845b01e4578422388be0c6207ac0f5021a23d2006c9bd0836161400689d083cf23ec0efc30b1201075e22b831883a72c0c4df89d0839b03d408788fc838309bc1358148837f0d8426a839e83730d8418a41b7824229020c1c41b030506d60fa89c50b7a17144de853b13a2000458141ad823e0c7c16b8148835725440c5c1ef0362062a0d3ca430861037657d813f06ca01e406e853e834707c448d41a1945e103c1e382d5158a10ca0cfc45514f9066e1b985c08317112c59740a7814e03420c3c1fb1411060e223842082b7056c5a4418189360a4c130401b814e006a0bbc49302ee09540dc4173899a10c200ac01501c505b61f284ff089a13bc266876b07ea0fe43b682990e45032e065804500862e0a065c04d009e0704065416397921f3c3d2848108e6121c12381630efe243c0ec878d0f3e1ea4128816d0f7a0cac27484db06421cda0b6c7a502c61dfc4878473090e0ebc09383290701058e2408271090e09d40b183af0a820cd427e814b045a1f0a0b1c7c30f7a1ea408980d30ee200845e487cf03fa019429b85ab09b61e9404a848104e20d844f983770faa0e6c17d84fd116104f6128869a825f106c2d140d38f4a1b7c3d280d312721f3a069c7d1012a1214239841d07a604bc06987c908f6111c3ae83d90f6904be242847307a61e9404a848504e6073c1f14115811a0d5404340e18bf2167206cc57100c1033622489fc812b2f343e880cd090a1204239827104d20364232845f08ce11ec27c84bd012a1b541e683090faa034c39687310e5e10f42838725045e1caa04ac0cd08be1f3c066847308ce117c24084e3019a1194070845f08e6)) (q (ReplayFast.packedGroup 6 0x15220cfc817033e02ec40a821b1009067e3fb87f1042e07ac17080f107322c3c1d58209033e20021e4c38d077324fc4a0821b11d90e561d28394853b05340a28201053a01b407583b9079202fc55885fb0bfa25a409a81f911250f260a687f90176205c0a28827026e07e434c43b9871a204455884030bf50e8e13184a1094e2db21a6c34d08190e661708217026a086c59d80bf0176112c3fe438d817e02ec3fa438581760e32119c02d029a2c4c5888233098607a410482a305df085c0a68145026e1d3c2258b3b0c52118415742a392a20326478893f118a03dc4ab402d805a032445380c917da0a8a064cbed03b20324412895912d602fc10d8b711201086e170813501e2086a064cbed16e20764064821101d604a41778311100a205c3fc813505c202ec10d40c983b20bbc10b844f0622201440b80c9104d086e51a8abe819307cc09a8bda805b00b435388a6805b0324016837f1292256410d882486ff0c2c188881e85df0c4440a402d805a29bc0648b13162207a41778959133225fc158896a85df0cb41a482170016113c0d9830b05dd0d261858952865b0c2c4a142ef87922422173c13b0a4e2a7455040c985de0322151c3110fdd032655e814d121e033c06480d704020a8c4cc8825017e17f40fc896a85470a8c188882685470f0432081f9102e02fc30140c992920c44408409790da01dc04b80c8852705cc23541938fce1fa40b9819308c61fb211dc85f10e621bc1518876812f025c0e8422d89820f3c50b4097906a1aa42798097045a217a0cac16f142e2d340ca422d83860afc116845f041a090411d8a7f065a0a4c1298bb6845b08b415fc1c3006211944e38b51008a0a0a116c22101a6070c01881ff044b101423b8b95149a0b5402741ef8842004a0aac22101a6070c01881ff02de101450b8241047611dc146801b059e295a064c1d100ee032441a86a903de217c116845110ee115c1d684df05420dfc1c2831b01d621bc09d8527074a150c2b1815502a60b7c1128525079e0d24388422d90b6085c22b822d057e21ec44082e709de13ea15fc217138615142a185790b662ccc4b4813b0b7221da116c457075a137c0cf81e9045a21ec09d8b3b05c2218a116c9c30d3e150c16f85b30a4213b4437813b074a0e620f7c85f012f21cc43582b110c1002e0d9844f03de002c0008096801706cc10b844f03de002a064c22d005e1aa423281cf138e004c02280c9168d08b603b814d045a11940e78013078a0a0e139829b168d08b603b8be7045a21f443d845f08122edc5dd8881077213840b6422d90fa21fc42e883f10c6111c1e082bf1102119c5f5421b8076294c05f8025036214aa0eac16f03fe2da4526821d04360a0a03bc08b12520754045822d07ba228c4f3894500ee0e8c4aa88210316262a1d1c457058d01de5ec8be9130e25ec020895511fa263c10b83a300ed0f760ea808b045a0d741bec37d10410e0608c8a4086fb0c344bd435d88ca286c0e782ab063108b6436808b83aa022c429835d112a0c742618a1b162203ac4728927122e22e4116892a86bb214c119831d977e249a177c20f06fa01b2119c465121e00b40e789c70026049e0228043092e09ca045c1d50116049c1d781230632118422b86a2811707541d7883503ae075404581d18fca057e186886a81170ebc18c846517d2057c42d81c900622d4450f8be3018a02b40cb808a82bf21bc1d7831908ca2fa40af8125018a004c0e8831c82bf1a8c08d843c81171a8c0af823301150ae6171845104550a8e10b841b173d08ce43b846f10bd07560ea892903aa262411981d508b908ce0ea886d02462f6411982a3115e236c48689a506ba25d2151c30b12f508ce22c81d583aa214c22d8a1b1622130c07588e5046624dc44c88bd054624f2119c4c31622239455e823305720c2c44b42b9842e0c2c45d89350ea62472119c30b123107561d786a9024601540938a0f05de075418c8381070a10a45b28233093e11a4194850f09060f7415c42ef82462b54177446f85c62182236c871073f0c443f2422987460c9a005c0970452002c1cf857488d7064c231c44d14911176188882088b7202c188892c80970494025442995ee049c1d7842906310df622f837d063111664bd8abd06162582177c127075e2e34351404b8096153a0a5c125018a153c0b282ef02951156083896688871174568443f826604d418f88ec887b218441e80f7108d030e23b80c28873259c5098970873f15941cf43d388d611dc1e98ad2886f04841c2443393060104455442d91362bcc44f4421838600c459081ff155a285a20cc1351715000e19082510176000a1e4c13515990d661ac8b0a860b0c1454589de874302fc05e88c080d30e841e44015824200540344411895612b4221433d8b3e0d8421b8b1e847b01d40aa821505be08f208ac1fd067903de03c802b04a203dc25c85570a9a0452206c135153e2aca011c0250046230a204c4df08ba2eea202ca4b169a285a201c13511dd02c605880e2874f02fc1d3431383fa0c4a1cbc1fd072d000e08280031785100609980e281f30d845bd40dd81f203721fec943030625fa1fdc44b17ae085c2e2857b14650ac622582b0816b076c05a43f9856e018a189c9fb06260e5a1fbc3df07b10fd60f881f512d9066e26d819b14750fce0fa83df00c1) (ReplayFast.packedGroup 6 0x8fc00885f3035e26cc0bc83c3046105761ce882703f62c8c1d98175105501264c98823083607ec0728215009225a2087c94b128e0d841ce83971281038e029820b0ef606cc0718ab511aa2c8c5e883b311b1038e41188d1021e0c8405e860d0bfe0584591405388ca293c2818be9039e014c00c877b063207a4155815d0736038c0e680650a7214dc19985ab02d20d845d6837711aa135446c4169884e264a06bc01d130e25ec197828f128a119452781cf00a6233c0b882ad0632259c15580ad04a21b4200ec0d7030608bc0df801d13222e340e8411782e62d7200ec255037e0dfc00e830b130a04fc4b2401d818a117c1d982fb02d2045c5db8203003a069a0dfc94908be251c5c681bf129d08be117825d133226441b0839d072e25aa12ec255073a2e341858981130a0f0422384b709de135420f85a10a110956185897c845f25244a3894b073a111c1898940837f113425b84ef0d0213dc34240d78416060c06b81b3171a06fc4c881d1933a04fc4b541bf837e2364468813f118d06fe190830b08be261422684b7176e27743ac41b3928e2ad446140d783061dec06b8b8d04aa074411781b303a2082c22684b704ba2cdc46a8759062227840df425d89aa0fc41e084950ecd08be222822e84ab253c4a588c304e225020d9c8d313320f9c4c8418383062e3422f8989130e06cc4c74183928a262c0c1898883a307444d0422f8612106c0fd83db04ea231a0e8c99d17c223620dfc321037e2eb40fd8b14837f20b441881fb08920fba0d9c4b7089a13bc5db820313ba05cc3b6417589de06cc5d240b5816a05d40e841b386c216f42e0859f0b560e4c19d81be82eb293c35440b583a202d435481498406140a05ac03d012e02d4438846516462e34439839b04162f7c02c841b10de21dc22484d50bee06e2045c307011502d61cf83e517be082c5c689e107ca035c4398665085e21da045c4d5037101260c385370b5614d429685390b1e0ccc0fd80290226136c0248425157605d2024c03b00920d541ad837a8097080c0f08a8b148900f601e804b036608bc0a483690116008448b80b504a9052601e804b045e06cc1b4808b122a202c48b802f03da052429f8373157d052648a80290a66019407583bb00fa0c7c16b81c102922dbc541422f83660da4045825d122a0a04298822f12350a064de83730bdd097611181b31015088e232802f138e073c0228283002506ce1b4808b024a05040d98223053a0c9c0f681b1165e0c342288a851309088e1b4808b028206cc1118369011609740c5830d130109764ad81870a6226f42f78133063e1812111c021044506ce0268811102a207c0bfcbf313a5052e01480c7902a1dbc3b983f3104d01361d78125005e03142a78be9009a027c0bf825d06bd012e17e803d06d2022c02580ab0296031c1d78125005e0314050c09f150a0284352414b859e00a40a5881503661ddc3ba83f3106506ce005882682cb0c2c40f414b875e0494062854f02ca0b7c09980c9042e07b42b9844b089e2662064c34912b1012e055804b018f2a9c40f404b875e0494063802f018a012c19a8281029502862c084bb014100f601e80c90ff20c3446640c9819206cc05e829d079e0c9e186895283670da404580c9007a204440a881f13a614fc2998259102d032601e80c902820c7201ec0c906d2022c0d9803d11720ebc18c84570ef623143c5878f07e60c2201ec369011603240d9803d122a245c49389d30a7e14cc12c891a816b0da404581a3042e115c18c839b075a24ac4938933064e0cbc22888e50c8619b405a864c84af009c12ac917125e1e643ca83f2807b0ebc5f48319088a115c12a802704ae084c15686a301d6046c151821700ca18ec29c8531048609442bc85cb137a25b4208803c84ab0ebc18c8457004e088e3d0879d127e0fcc4a541b3819204360e7810c82830ebc591410d88ca004c18c8283075e0f12073c3af044503261b4808b01ce0b3c17e80c912b207b4014897f13a625ac46980f786d614fa07ac7c707e62662064c02904ae032410b844f061606cc1f08a6c8193254407a895312a2231408682510192255c08d8141065e0d1a07ac8c501ee256a073c0f5059e039c12a82fd925a0b66185892684ab046c1d7845f173a2b7427082fd0651039e1b4808b01ce24b448d892f01ee22e2073c11b075e2e7456e849f0652039c12a82d905f6119c1d883bd0a4503de086859881eb0b3c1b4808b01ea239448d88b901ee24aa07ac3af044603d44cc896b03f2234c4808593132103d658080f50b322c5a17ec48307a229ea167c32d1291067e0fe806481e301dc04b814d046603c40ee81b7029a033c0cf82fd017e0f3c16788c485fb06dc0a680cf033e0534067812107461fe41c28816859f04841d1838512a1067e0cf829d861a250a0cfc38d024220343fa8217101a053440782e102061a443468b55059e0bf2078c02d0466067c487829d069a02fc1e783c901e225421e4c90f11e103c607883b995620e66186897c869b00b4119819f069a085c56d81e9100a205c09a82e116762c142258826869b243c40a429d921e0a7405f83b8853b243c4068803026a2afc2a18563101e2ddc1d2881281db03b41a6419f829a033c14e83c9033e02fc1e7839912a10f3e012803b036229e21ccc8c5020623c41a6c0bf069a)))) (q (q (q (ReplayFast.packedGroup 6 0xc341f0896503e22f4a05ac7f9103e205c01389d303e203da051c3271029022e106845f0cf2039c5c689890526263a039c14d00ee0174008800f00ce01cc0458207145e103c0b78a9105aa0b942f8404f849628bc207816f15220b5410f827f009d02365f48457078e072450f82370afa10aa045c00f029a01dc02e801100ce01cc0188069840e28bc207816f15220b5403440738062083422f8bc70386030c22181a5160e05cc0a38b4b13ca1ee43e68b5f0fad019e0078987075e25f418581d71321003e0a6806700e601740918077001e209c4c988d5017a03744818a15023200d4036894b079e08044ad400f80e6019c007814d00ba01dc091808b01460d844f3841b00b2008c05a8089011902d6461818b1189028e4b4895711a2112c529832105e5022e20d8823102e20543fc8361073a112c045400f83b2053402e80770836048c02c800f0046028c1b0830d12ca022446640a38836053402e8077024625a44688111070202d2046c1ab1281022e190819a801f106c41188170ff2204426d800e80e7019c0398873104e022c4ad82170255022e0a6807310e6019c41380210612264c00880a313160d841ce808b038a038c4b6836f1341022e58c807381160234033832b00e6039410b832680e70cac3b9876f102e205406383df042e000403182b700e5022e046808b08360534033805900ee21bc3f2885f06c20e7401d8a53089608ec29f83b308c20382046c08b029a004403381c508ca03240658369011a008407183d5019a0d841ce8397173625c2066c969172e265a046c82315da0232065c0c9029a004404581c508ca106c03380cb0042038c0a08967131e0b140fe80cc81c70bec168823f03d203fa065c46517722082064c14d0116119403b886106d2136c5c6887707aa2e62046c82b102e0bac2d68b788117019c55380ab103d019e045806717b2053402e80770246264c46a8903136e2602045c067143603ac5ec814d00ba01dc02a812300b2106c0468be906ba02d41b0839d011603244b288cd06420582064c361083601641838b3f0cbe169421c40b580b225f447f838312d102360a6806700ba01dc50d80eb17b2048c55e89e7021e0a8a033c14d00220234033887313262ad446a80c516a22c62033c0cb011a0534008803100b2106c06481c917d22d442bf8be3143e0314022819704e6111403380e306c20e74045812f0169022e20d836912a62f94045895e81c7255c4cb88d103ea09d2033c41b06d221bc4358bdf10ee019c04540c9811a032c35480e90191032e0a680110186032c06bc30902a9030e0e180310185032e04680cb0836053400880590056038c57a839d06c207f414c8bad0b4a2cfc466402b805625f2065c14d0022070c018886b061621c4061cbe9138e27242328a1f008a065c139408d818602340a6801100ee00c419580d7019607245f48b510afe2f8c50f80c5007201140cb8273088a058c3d387ab12a20fdc46341638836058c10b80b5025e270c22082b7071e0fa20b1c8c504e2257a065c14d0022058c0658325176a06ec3dc830b0f99032e06580c882c7058c1b281e682c7032409783ca81af0cac3e289570f8225a410b83df12fa0fe44e1408d811a030e4c580a386122ee2046c14d002202344b38965057e035a046c14d0022030c0a68077011a028c0b440c38442058c0e1803103fe05bc2818195082e030a0b4c14d002223f447d82bf03bd02360a68011130e25f415f802b86162642007c39d06c20c84088802b04a206e4007808c82c32f5c26d8bf482bb085c20d844b0ba2108c144822b054e1654161414988ae0f1c539414388362d4a095cb3501c903d63e580f4821f016420d810f12d625fc1c18900821f0c2c4a18965021e2332047c11d011d012e49c804a821f114c13340e98836112c4fd80e392ca035e185896a8197107405a830b0f96234c01380f4816b1edc3d983f7119902a61b0839d072d022619080bd09b604441bc85a50b5216142a6800f011100f60088049122a00f4493817f122d00f6008831d016a00f422b81cf175e02a201ec03d00220124494892b073a0d844978397123502a6008803d016a119418c83b5039e004c00c8221046a012448a8029125224ac054802f154a271c1788039047e090410a82db05aa07a407488e504d203f45c740a9878a09cc0c084970a22146c054823f0482076c0f4812b175a22dc035825a816b004417e4053976e080c182404990a6004601e80110092014c05a80d7042e032c07181ed151a039429889bd13a6207a071c81110ca0392065c21717d2032c5468531137a274c4e88039148e25f455a88cc8197251c3d1879f129e2ad411488c311da00bc52881430195035e4a28029042e1eec3df83f31316115c4c38be9131e114427782dc816b012404b8be900ce21bc43b84ef08a2025c1b0886b065e0e4c2da85b10a162182029c03d0022012442f8955127e2fa44af8957027e2542024c0c90d520b3c4ed8a8d0a6226f44e9897e803b118418c4011807a02d400e80d708ca00440a480490052014c1b0839d01c60c345dd84d3038e2592071cb8d105604fc40b40538732208a024c29d10210046232805301c602140878049073a05740088b23076625b409f89a080230d84014822100b2106c0fd818717a20e5c07285390a622d9c10a856b163e) (ReplayFast.packedGroup 6 0x12601b8ba916ca071452583bf102e07f403185390666109426d882080830c4402080110092008a020c0230022003c039801900a610d4008816f004601740078041015e264c0488ab08083014c008801902de008c00780af073202fc010803b074a04ec1228041118d014e0088023003207142328081130e0044029802281032b64040853105be26f411c4081817e0ea44e5407381f6008401d8137152901264b581071562264200cc0110032008c024830d07c62ac2029c25f08aa2ac2024c3990031006e02380190046003c024808b06d20ea411080d300e600c40e181ff142e2c840b781a5045a014c4cc845f145e092412082e904ca0a3400d80810a2e012c300833708f20cfa045c049001e0884069808b00e713cc0448072811700c40e181ff142e069402989891332117c517840904ca0902029c1ff164200c411681c301ae117c0c44049801e107411080d3038600c40ff808900e60892022c10703fa135c4fc4041820e278c0cf403f83fa25dc5bc4019808201140088023011600644108109104a1194408802915ae14dc2d588271776134c5a0882280330044011805d001e00fc08483a9009200a456b85370ac6014c23281cf002600645d780b700ea054c0ac820b02660b7c4918241025a080c59b860c80a700a456b85370ac614c44de83a90212014c4cc8203047a04ec4c8405388be2662024c3a90212252423281cf002600645d780b700ea1dec0618135069e154a01fc0110046003c4a2898908ca073c0098019175e0c6403a8049016e00a43ed87dd07fe237402f803f0a6226f4029408b8082011400880230836022c05e881115be14c407c8822817b011402088210117106c20e801100460174007808b02120ea42ac80bd08ca073c1e98013003202dc03a820b0ef62b5c29b856302a604cc491812d05a622ca03ac4650632073c11080d300e9030e1d4810900ba1dec56b85370ac6054c099892311d902f600880230836003c045894915be14c407c899081170884069841d128a2b7c2988537137a158c4c48465039e0f4c18c801300320e6c05b841900a601d655280c304ed014e02e88fd124604cc0ad850d00e90106029808b002201042328409040605cc03c882b1046205c27781f70c89010603c80110046207c413882300822a6456f408b801e0044011804500a600a404580bd063e01f408f82d716b20704541802f104902f6469897f020202ec0208aa31321022e4808a9712fd014e022805280f3088c08640539292014c086881080a7088c408403f820214c44de81390a6e158c29a854d137200a409a80791536296c03a815101b627b4043803f06ce0864142829e808b0114008802308be014c185832d12f600a40848ad7177614dc4be84d30b562d02029c3e5008a117c5db805308122eec24e830b12fa05b44c24045962e0f94008830b07f9008e007806d0046004402e803d001e0112044c1c301162bd2022c221046a1e6c022880a8047003c011806d808e0c72011c0230022017401e800f101601cc4964023801e0b62008c0230192083c008808900da03ac1dc40898046004400780770196076448783690416011c06788b9017a0c8445c891508be2edc5dd849d04c604f448d40238022011c00780c903b2243c0678023074e02241b48b37041617fa044c0f11315008e0078011008e032448780cf03b2008c05f808906d2082c2ff8321118608042fe81f9118d02260088023017e003c02380c9121e033c0ec80f1128a08042fe81f912cd008e20d800f0022032402c80770046003c48d4023921e076401188b901120d8449540cb801e214a064c15f0021031e079840c811711945d7804480e7070c01880728093080c0e540118022076402487e50efe1e04022c1c303a90046024800f00220da4487808b08ca1f943bf8781005e073c4e38319008a09cc061caa5043a1c5411f4093860e0164159408b8092243c354406785f204d459340498092076403387e480e711944e3812716a1019e0e181ee8093003c00883690092033c105880b0ff20c8457e4049957a0da4105800f17be01ac43586a9039e004c43780ad065e04c43704011812e03c455e8820801f01cc0a6804900ba00440338369001e298c04580210bc214fc299805f00fe05c2045c09301160534024805d00e60044033800f156a01fc3fc4093801e0534024805d002201cc027408b829a012402e8011001e208c046802a80e7003c0338369029a012402e8011171a01ca03fc037040e28bc207816f052e0b540bb83c7045a087c0c8827d04da06a45a28185003e01fc04982cd062e0d12024c049001e081c4f4808b0622094c4e788708117012400789e900921f94007808b009f081c0274049801e053402480b5841209ec163806d03c2079422b811917ba28e45b082c88117003c05a804701160764532846c816b019c1b4800f08be022c0ec820d14ca028c5c68192814708340e1844300e5022e007845f029a0b1c024407388be28bc5db83710645019e0a6807700ba004400780730116019c05a837d029a0174008800f14c6049454280a3018617842a28579061a25944c281f10571030e40b881f105607c417184510d3d02d610680e714ca117c5c68989022e263a045c073029a01dc02e8011001e019c045814d00ba00440078a63014602d42f0853f0a66)) (q (ReplayFast.packedGroup 6 0x92c020821f04fe09b4010800f002200640008007007a007c207804100460da4103820b0fc21fcc0d183210c7d008e207816f040e2f7410f826d04fe092c5488809004300c452b400d8022003c006401f801e00040038011001b22e412b8852800f001c0198a6f000e002c0008019001e01644058a1b023a23941b1892f1236197c1838926800f000401e801100fe003c000800b000e23944298363034603f40318531001a24ba003c00f0002002c01e816f006e007c01c885306d201640d189d10a7e151429985bf0af2172c031806102260ffc003815d08362812005c00f0002004448b400180420174011800106d227a407840018032002c0108023004e000453887f8804f008c01080190022019a011c0210016008c013802d00562c4c58881e905dd00ae00c8023104e205c158881e804f008c01580018176085c010800b003200440078001143603ac02480268003208400088228057002c46a88cf0836233404988d08047008400c8011102a256c5898023040a08ca011c0110042002c00c8815162623144aa83a912a2000c102893e804300640118021012e014c02f810105ce208c01584f312d2251c12c8531137a274c4be405f8016234400580530042025c1d2813b0a4e150c2b18351118d009e17389868043009c010800100ca21ba010c027001620f401088d0804f002c008885f118a2ad44ab40238016014c0118369012e017c05d810105ce264c0808027042e112c0fa83d903a6021429a800908221534043824307ed017e3c588d50f1e0f7c0fa8063020e231a011c0530016008c04b88cf0f7e1eec1fb898a8047014c005805f004601960138ae30a6214d44de854d0552274202fc8d500da20f2029c00b0022217c46280270202017c29b856305da255a024c3690642082c32480410bfd000619081050176296400080bb0a9501061e2821f04f209ac068400b8092002c020801914e2205c41183a502760edc4f588048093002c008807f00a6025c020800f00e600bc0328053012e010400785270a7e150c29985b3151a25144a18049155623b2032c97d130e251c4e9802903da14fc299806501de012447f407380a6025c0208019103e208c40b83a5020e0932029c00b002201fc0208053165a21ac4e885430b6621bc09d8aae80a701040848053004304241d4813b0a4e16bc01085430ac60ce2029c94712fa29ac1f5402182760e24293400b80820064029800b104e286c075811d0252240c4b6898b026a0d8c1d483588017014c00c800b00422fb45b988208043002c029805d008200844b382b112f5002e029804100320ea41fd800b17da205a005c3fb0896085c40b8a1b023a23d44a0813506c6166c0058387055e25ac23085f480a7010400c8011001e022c04b805300e6262c18a8abf0a8a15e44c9821700762cd404080fb0eb501ce0298037012e085c22581f5036a091c04283bf035e10440a183d707da01cc4c487c700760f7c1e640738826105423080a5144d014e04b8053005e01cc4c5894b062a00a40f68abf0a7e14cc0248b3100c901ce04b82170896102c0da8247010a050c03983ed129200a407a407380e6025a042c5c70b9a172c299857b15ca053c031407387ca091c0d781b5077e102c10b8085042601cc0a183d7033a104c20a809908c215bc15783030e4d01ce10b85c70b9a172c299857b15ca2b7c21f8072811701040118041011600dc1d4806d02de085c59a896d16720b84298859b137a240c4e88039003d01b60fa806c81170104045887312962a3406a89928117102c1fd886100db112c10b8b390a7214c42e589bd0822274c3d983de80a71f940a5881080830064008804100a6019e538881480a7010400c801100a620544aa81291435014e020801900220ea440a895b1436106c075811d11e2019c4a840418022010403f80110032014c04b881512aa003c49f8029005e255c02488f104c203ec06c40538022217c020801100fe004449f802915ae03544ab4041802200640078041012e014c4ad8955007623c4195829112a5014e40a895b127e2554017802915be14c402488f101de2a5c2ed897c80930c7c554807d023e0a9414a4041802201644ad895112a6101c4ab403b82de02ba00cc00f00da0c34024803b003208440758ab112f900660208a530a86158c05f83cf003200844a28199128100ee05f80490082294c2a2857900a600ec045821700e62dc4040821b01da231a045c21716e601ca040c8f517aa240a039c98b17aa259a01dc0530082294c2a18563017e012401d83a9018e066403988c714b225a2039c9f711e9014e02080bf079e00644a58021128a0fec4a04049861a0064435402390e60fec430402186d203c200cc023017e0064008802100760c3402081d314a6150c4c083cf0ac6250c05583c712fa0e9409d82a112ca0ad40c7404180220c9a00cc0190047011c00dc00f06390066186897b04be25f2008c0530022008c00d804100321fe4411803f8202273409d85370ac62a8200cc0490036010400c8011004620940ff8037038a299450b8a4b077e205c4138107049e106c0fe803f00c614e4199842509a6026c1d6882a80930124029c01b00820592024c04900360064020882514ca209a024c01903fe106c00780110046006c02080490ff6082c067805d02622f1434583550d7d) (ReplayFast.packedGroup 6 0x13c005800317da00fa001c0390752000c01b404f943601741b48129024201dc009801900720e540204049861a004a004c0b90ad215ac273852f13da00240bd4001800210b2023c0010f1101060008890807f000444d403d800220d201cc001111d00de000889e80630004456402d800222aa015c0010fdd009e00088a6804700043c3402183e20e940de401f866e02b4198831b04de11c425f8356800f07d4003400f801a002c222800f0631006e000889480330004452401380022282008c0011151003e2288001075a22b2006c0011139002e00088a2800f018c4da8ae88003001c00088290022003c00680010032002c009894d12ba10cc5468531137a01c40998a51120a2ef44ca400b801e00bc00680c5001600044c683af024a01340504019801a003c000801e8027003400781230035003e000800f1052000400988d7156a2652009c00b000229c443a4011801e0004414800d00160da4051804e801f00044c6800d075e002c00081d7004d002e000800f00160004006812311ae01545ec898d130624144db8994801f0044007800d0002260c185899b17d20f52008c0010016006c007800d0002267c4c1801312ba0064092804d005e0044011899b132a114c17b4019800200341d788d7005a0f6456e811b0a62127c19489bd0106100456140138002260c03c8001003100461d7854f009a1454234400f8002260c008800f0042006c1848001130600ac4ae8095006200dc3e9800d018a0c2c52380131746266c02181c9123e059c5bf4037800226340fa844511ae00e41f789a308c20062018c00d16ae00b40928b9c805b07d4000818c8057119400080278032260a010c00f0631007e4c18a4f00330c2c4cd400f801a0ebc000839b10ea26344cf899506c20e5c4b7400d800224c40068001005624144c1899515862cf4555400d8002002c0068a710002003c0054011861a20a2007c00f000201244c6400f804e003c03e811f063e00bc16b81c116b200ec541400f8002006c08388d7000202ec4ca843315450036000800d001e00440138047133e0ea401080368023004400c8033023a023c03740198002235c000899f004e0034007800100322632007c011098600b4000802b028a007c00780cf0bf500b600f8011001a088400081dd001e033c01382e10062040c470802d0ffd00c60908691060621541d680b1086e1a54349867106861a5a00fc00d00222c4450d8129004e0b841108001028a00ac3108053050e0e942fd80bb11c1004600d800d002200fc08383f500c614dc2b1800d05c2006c018801100020514015818f003e0e944174031801a0044018801b004e0b8400082ff07ea018c29b8563000200f40ac818f017e04ec417403180620034008803f020e0b841fa800100c614dc2b1804107360e941d5882f135e0c4400e89aa8083041c0c7815902660c7c007403f800220744b685e30a6226f45a189688063003400880010fd621a41708889005b02fc1d2813b16862a740ab40118022003400d83f5004e041c170802d06b6041c03185370ac600041658904805b018c29b8563000200b2013c00112dd00460068001002200c41fa82ff004e000401e80630a6e158c511813b1329009e000802712f100c6446803f110900460188011005e01f408f831f035a01ec04e81c101662a0454380508023000402c800d0002006c1fa83010022018c05d8537119623842b1835280630034000803107520da405b887507ea0bfc59c85370ac60564170896e807f21a41c88888806302dc0068001006203040d68885008225e417f82e100c614dc2b1803d02b100c60008031026201ac01f88de80b30e944ca401180020c040088063027614dc47089690ac60b02018c00d000201641d28221050e25a44d682e103e618f4109816f006202b4053865d05360d0c3304059801a00041c58053027623844b48889135a0b845b588c90229014e1108627075a0abc1a04049800226541458982808f00044c64041935207d4442403f841600e4306403d874a0ea44d340398642263201bc001120900b60a8802b826a04ec488401982160ea405d83210031007e02382210c42239c00f4027967203544b44023866202b404f402185f2169c165401985c2160a006c00112ba003400c8001157a243c06781b7028a20a409b801e801b003400d401f817e17ea00cc0190002257200cc019001a2af400dc00110e90066000898d0032243c10580cf0002235c0078bc0803300343f2886f1562042c430400d801a00044cf400d801a0004482895d0032000400d88290fa2260c54b80290112253200dc13501de17a2006c00d0002006646b803f132900464f18062801f0e8405d87fe801b00340698001001e02244ae400f801a00044a6895d15be14c44de800f131a0c7c5d58982801f25343e983690752042403a899b07820aec4b740078002001a006c001001720a4003c30d130500060058001000e01dc02e803d0036003c27982fc8017002c000800700ee0174006400b8002001c03b805d007a004403f8001000e01dc02e803d001e002c49481a300ba24bc3ca879907be018c01d83ba800f006400d8a71001e000400d892f000e006450d800f01d6000402c841b124e0c1c45c8321156e24aa00dc00100350066000803d000e0044007816f003e081c2078bdd1522))) (q (q (ReplayFast.packedGroup 4 0x6c00b802d003a00c401d803701f6001a00bc02d044200fc014801b003a003c20d8031008a00da00ac00b001300440158011003202a401b40038006002c0018017007200b400c839d06c2002400a4021865e004a00ac3750079000e001801b075e005400881d70049005601c8003002a00f400d8025005a2fa40188271006d00761d6801c8007000c01c8041002200640128001007a040403c80210019000e01c8019000a009c0208079001a000c01e81010043008401b402b807a000e001802c804b0014013401780160c8401c4015805a002600080030021001e26b8006800b0c2c00940018002243c01c80370002076401f8251000207645db845f17762a3c55c8017041e07940f0821d158a133c06f8015121e127413180b515ce00ac005801b0172082c06783210d3500061048b1300560824000803300de03ac1b68123001a006c01b82e1000a009c22b81a1139e10c40d3803f077e134c0b58025036207ac0be85690ace16342bb82bd03c6089a002c30f002500061888035001a082405a80270036273c1df803f036200e401b800103d600240024035806a01a2001c0030083012401540038006013c0058a1b023a243c009803700820034183805a8007013c0058a1b01d6106c0018013003200e400d82f517b216941a580408007) (ReplayFast.packedGroup 2 0xf4010800d002600b4183805706c20424004803f07d614e429885790b3e2cfc19e839308762ccc01b4009800a05240124007800a000c0128023008e010401789c71392073c0218aa504d6012a002c007002a0014006802700f20102003c0150006001c261803c800f00140138011002a00240208003009a)) (q (ReplayFast.packedGroup 1 0x940208001007a001c026808d17d2002c01f8031027e00da003c005004a0084003802d08ae0024005800f003a007c3364009800a006c1d280070002) (ReplayFast.packedGroup 0 0xc80050006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16302 : (runProg 6 (evenMask 217) (s16302,get4 s16302 0) p16302).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h85 h94 h98 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16302 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6763,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1124 85),(R u36 Z2661 36),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u65 Z443 65),(R Z7008 u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1392 91),(R u121 Z2941 121),(R (R Z4898 u8 8) u72 72)⟩,⟨⟨Z682,(R (R Z7358 u34 34) u98 98),Z682,Z682⟩,(R Z1655 u94 94),Z3265,Z5199⟩,⟨⟨Z911,(R (R (R Z7738 u34 34) u98 98) u99 99),Z911,Z911⟩,(R (R Z2377 u102 102) u109 109),Z3572,(R (R Z6064 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6842 u34 34) u98 98),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,(R Z2776 u38 38),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z508,(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),Z508,Z508⟩,Z1470,(R u121 Z2979 121),Z5023⟩,⟨⟨Z706,(R Z7440 u94 94),Z706,Z706⟩,(R u44 Z2130 44),Z3314,Z5412⟩,⟨⟨(R u91 Z967 91),(R (R Z7767 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2439,Z3666,(R (R Z6363 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6911,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1253 u72 72),(R Z2830 u39 39),(R (R Z4807 u8 8) u72 72)⟩,⟨⟨Z593,(R Z7200 u119 119),Z593,Z593⟩,Z1553,(R Z3102 u108 108),Z5097⟩,⟨⟨Z751,(R (R (R Z7512 u34 34) u94 94) u98 98),Z751,Z751⟩,(R u44 (R u36 Z2228 36) 44),Z3385,Z5693⟩,⟨Z1025,Z2554,Z3814,(R (R (R Z6549 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z6982 u34 34) u94 94) u98 98),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1357,(R u104 Z2902 104),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z665 u69 69),(R (R Z7285 u111 111) u119 119),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1620,Z3201,Z5157⟩,⟨⟨Z816,Z7674,Z816,Z816⟩,(R u37 Z2278 37),Z3470,Z5855⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z2645 u99 99) u119 119),Z3874,Z6716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6781,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1131 85),Z2665,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨Z481,(R (R Z7029 u111 111) u119 119),Z481,Z481⟩,(R u27 Z1399 27),Z2946,(R (R Z4902 u8 8) u72 72)⟩,⟨⟨Z686,(R Z7367 u99 99),Z686,Z686⟩,(R Z1791 u39 39),Z3285,Z5321⟩,⟨⟨Z924,(R (R Z7755 u34 34) u98 98),Z924,Z924⟩,Z2388,Z3591,(R (R (R Z6132 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1224 u8 8),Z2794,(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z7134 u34 34) u71 71) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1501,(R u57 (R u27 Z3003 27) 57),Z5039⟩,⟨⟨Z715,(R (R Z7447 u34 34) u98 98),Z715,Z715⟩,(R (R Z2167 u98 98) u108 108),Z3341,Z5451⟩,⟨⟨(R u91 Z979 91),(R Z7840 u119 119),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u44 Z2448 44),Z3745,(R (R (R Z6494 u34 34) u94 94) u98 98)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6926,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u121 (R u91 Z1293 91) 121),Z2861,(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z605,(R Z7242 u94 94),Z605,Z605⟩,(R u27 Z1571 27),(R u57 Z3112 57),Z5108⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7527 u34 34) u98 98),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,(R u44 (R u36 Z2232 36) 44),Z3412,Z5729⟩,⟨Z1031,Z2585,Z3823,(R (R Z6554 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6990 u94 94) u119 119),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u91 Z1378 91),(R Z2907 u119 119),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z7303,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1629,(R Z3209 u94 94),Z5164⟩,⟨⟨(R Z829 u72 72),(R (R (R (R Z7692 u34 34) u94 94) u98 98) u111 111),(R Z829 u72 72),(R Z829 u72 72)⟩,Z2329,Z3493,Z5863⟩,⟨Z1095,Z2649,Z3880,Z6727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6796 u34 34) u98 98),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1140,Z2695,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z488,(R (R (R Z7058 u34 34) u71 71) u98 98),Z488,Z488⟩,(R u91 Z1423 91),(R u57 Z2952 57),Z4910⟩,⟨⟨Z690,(R (R Z7390 u111 111) u119 119),Z690,Z690⟩,(R u44 (R u36 Z1838 36) 44),Z3302,Z5390⟩,⟨⟨Z930,(R (R (R Z7759 u34 34) u98 98) u111 111),Z930,Z930⟩,Z2401,Z3604,(R Z6252 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6877 u111 111),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1238,(R (R Z2803 u102 102) u117 117),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u91 Z554 91),(R Z7177 u94 94),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1509,(R u121 (R u91 Z3038 91) 121),Z5070⟩,⟨⟨(R Z723 u94 94),(R (R (R Z7451 u34 34) u98 98) u119 119),(R Z723 u94 94),(R Z723 u94 94)⟩,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3372,Z5498⟩,⟨Z1001,Z2477,Z3750,(R Z6518 u94 94)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z6935 u94 94),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1324,Z2868,(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R Z614 u108 108),(R (R (R Z7252 u34 34) u98 98) u111 111),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u91 Z1585 91),(R u121 Z3144 121),Z5119⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7633 u34 34) u94 94) u98 98),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u44 Z2236 44),Z3420,Z5790⟩,⟨Z1035,(R Z2591 u98 98),Z3854,(R (R (R Z6562 u34 34) u98 98) u119 119)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z6997 u34 34) u98 98),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u91 Z1383 91),(R u121 Z2933 121),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z7333 u34 34) u98 98),Z674,Z674⟩,Z1641,Z3233,Z5175⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z7696 u34 34) u94 94) u98 98),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z2348,Z3512,(R (R Z5990 u34 34) u98 98)⟩,⟨Z1109,(R u36 Z2653 36),Z3891,Z6748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6830 u94 94) u99 99),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1168,(R Z2699 u100 100),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z501,(R Z7078 u71 71),Z501,Z501⟩,(R u91 Z1429 91),(R u121 Z2975 121),Z4922⟩,⟨⟨Z699,(R Z7425 u99 99),Z699,Z699⟩,(R u104 (R (R (R Z2063 u72 72) u100 100) u102 102) 104),Z3308,Z5408⟩,⟨⟨Z935,(R (R Z7763 u34 34) u98 98),Z935,Z935⟩,(R Z2407 u39 39),Z3620,(R (R Z6311 u34 34) u98 98)⟩⟩,⟨⟨⟨Z88,Z6901,Z88,Z88⟩,Z1249,Z2815,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z576,(R (R Z7192 u34 34) u98 98),Z576,Z576⟩,Z1520,Z3074,Z5081⟩,⟨⟨Z729,Z7476,Z729,Z729⟩,(R u44 Z2224 44),Z3378,Z5641⟩,⟨Z1013,(R u121 Z2516 121),Z3757,(R (R (R Z6536 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6948 u94 94),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1353,Z2898,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z621,(R (R Z7256 u34 34) u98 98),Z621,Z621⟩,(R u91 Z1592 91),Z3174,Z5131⟩,⟨⟨(R Z803 u8 8),(R (R Z7648 u34 34) u98 98),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u44 (R u36 Z2240 36) 44),Z3446,Z5811⟩,⟨Z1041,Z2600,Z3861,(R Z6656 u111 111)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7003 u99 99),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1388 91),(R u121 Z2937 121),(R (R Z4890 u8 8) u72 72)⟩,⟨⟨Z678,(R Z7349 u94 94),Z678,Z678⟩,Z1651,(R Z3259 u119 119),Z5180⟩,⟨⟨Z904,(R (R Z7721 u94 94) u119 119),Z904,Z904⟩,(R Z2354 u38 38),Z3550,Z6038⟩,⟨Z1113,(R u36 Z2657 36),Z4659,(R (R Z6754 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6765,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1125 85),Z2662,(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u65 Z450 65),(R Z7022 u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1393 91),(R u121 Z2942 121),(R (R Z4899 u8 8) u72 72)⟩,⟨⟨Z683,(R (R Z7359 u34 34) u98 98),Z683,Z683⟩,(R Z1656 u94 94),Z3268,Z5201⟩,⟨⟨Z914,(R (R (R (R Z7739 u34 34) u98 98) u99 99) u119 119),Z914,Z914⟩,(R Z2378 u109 109),Z3574,Z6080⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6843 u34 34) u98 98) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1208,(R Z2777 u38 38),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z509,(R (R (R Z7131 u34 34) u71 71) u98 98),Z509,Z509⟩,(R Z1473 u21 21),(R u121 Z2980 121),Z5026⟩,⟨⟨Z708,(R Z7441 u94 94),Z708,Z708⟩,Z2150,Z3315,Z5414⟩,⟨⟨(R u91 Z970 91),(R (R (R Z7768 u34 34) u98 98) u119 119),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u44 Z2441 44),Z3670,(R (R Z6364 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6917,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 (R u27 Z1258 27) 57),(R Z2831 u39 39),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z596,(R (R Z7205 u34 34) u98 98),Z596,Z596⟩,(R u27 Z1560 27),(R Z3103 u108 108),Z5099⟩,⟨⟨Z753,(R (R (R Z7522 u34 34) u98 98) u99 99),Z753,Z753⟩,(R u44 Z2229 44),Z3386,Z5696⟩,⟨Z1027,Z2559,Z3816,(R (R (R Z6550 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6983 u94 94) u99 99),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R Z1358 u94 94),Z2903,(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z7296 u94 94),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1621,(R Z3206 u94 94),Z5158⟩,⟨⟨Z822,(R Z7676 u119 119),Z822,Z822⟩,(R u37 Z2285 37),Z3472,Z5856⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z2646 u99 99) u119 119),Z3875,(R Z6720 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6783 u34 34) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1133,(R u36 Z2666 36),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z482,(R Z7030 u111 111),Z482,Z482⟩,(R u27 Z1403 27),(R u57 Z2947 57),Z4906⟩,⟨⟨Z687,(R Z7383 u111 111),Z687,Z687⟩,(R u44 (R u36 Z1826 36) 44),Z3288,Z5322⟩,⟨⟨Z926,(R (R Z7756 u34 34) u98 98),Z926,Z926⟩,Z2389,Z3596,(R (R Z6193 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6847 u34 34) u98 98),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1225 u8 8),(R (R Z2800 u102 102) u117 117),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R u91 Z546 91),(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1504,(R u57 (R u27 Z3012 27) 57),Z5064⟩,⟨⟨(R Z718 u94 94),(R (R (R Z7448 u34 34) u98 98) u111 111),(R Z718 u94 94),(R Z718 u94 94)⟩,(R Z2168 u98 98),Z3351,Z5458⟩,⟨⟨(R u91 Z980 91),(R (R Z7844 u111 111) u119 119),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2454 44),Z3746,(R (R (R Z6495 u34 34) u94 94) u98 98)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6927 u111 111),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u121 (R u91 Z1295 91) 121),Z2863,(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z608,(R (R Z7246 u94 94) u119 119),Z608,Z608⟩,(R u27 Z1572 27),(R u57 Z3118 57),Z5112⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R (R Z7528 u34 34) u98 98),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,(R u44 Z2233 44),Z3413,Z5735⟩,⟨Z1032,(R Z2588 u98 98),Z3824,(R (R Z6555 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z6992 u34 34) u98 98) u99 99),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u91 Z1379 91),(R u121 Z2930 121),(R (R Z4876 u8 8) u72 72)⟩,⟨⟨Z671,(R Z7309 u94 94),Z671,Z671⟩,Z1630,(R Z3210 u94 94),Z5165⟩,⟨⟨Z830,(R (R (R Z7693 u34 34) u94 94) u98 98),Z830,Z830⟩,Z2341,Z3495,Z5865⟩,⟨Z1106,(R u36 Z2650 36),Z3881,(R Z6729 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6801 u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1147 u94 94),(R Z2696 u100 100),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z495,(R Z7065 u71 71),Z495,Z495⟩,(R u91 Z1424 91),(R u57 Z2955 57),Z4913⟩,⟨⟨Z691,(R Z7400 u94 94),Z691,Z691⟩,(R u37 Z1885 37),Z3303,Z5403⟩,⟨⟨Z931,(R (R (R Z7760 u34 34) u98 98) u111 111),Z931,Z931⟩,(R Z2403 u39 39),Z3613,Z6272⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6878,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1240,(R (R Z2804 u102 102) u117 117),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u91 Z555 91),(R (R Z7178 u34 34) u98 98),(R u91 Z555 91),(R u91 Z555 91)⟩,Z1510,(R u121 (R u91 Z3040 91) 121),Z5072⟩,⟨⟨Z724,(R (R Z7452 u34 34) u98 98),Z724,Z724⟩,(R (R Z2219 u108 108) u111 111),Z3373,Z5500⟩,⟨Z1002,(R u104 Z2481 104),Z3754,(R (R (R Z6533 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z6936 u34 34) u98 98),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,Z1330,Z2872,(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R Z615 u108 108),(R (R Z7253 u34 34) u98 98),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1586 91),Z3158,Z5125⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7643 u34 34) u98 98) u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u44 (R u36 Z2237 36) 44),Z3441,Z5793⟩,⟨Z1037,(R Z2592 u98 98),Z3858,(R (R (R Z6564 u34 34) u98 98) u119 119)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z6998 u34 34) u98 98),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u91 Z1384 91),(R u121 Z2934 121),(R (R Z4887 u8 8) u72 72)⟩,⟨⟨Z675,Z7337,Z675,Z675⟩,Z1642,Z3234,Z5176⟩,⟨⟨Z883,(R (R Z7699 u94 94) u99 99),Z883,Z883⟩,(R Z2350 u38 38),Z3545,(R (R Z5991 u34 34) u98 98)⟩,⟨Z1110,Z2654,(R (R Z4007 u8 8) u72 72),Z6749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6833 u94 94),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1175 85),(R u37 Z2703 37),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z504,(R (R (R Z7085 u34 34) u71 71) u98 98),Z504,Z504⟩,(R u91 Z1430 91),(R u121 Z2976 121),Z4982⟩,⟨⟨Z701,(R (R (R Z7434 u34 34) u94 94) u98 98),Z701,Z701⟩,(R u121 Z2093 121),Z3309,Z5409⟩,⟨⟨(R u27 Z941 27),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2435,Z3645,(R (R Z6312 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6906 u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1250 u72 72),Z2821,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u44 Z578 44),(R Z7193 u99 99),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1521,(R Z3099 u108 108),Z5083⟩,⟨⟨Z733,(R Z7477 u119 119),Z733,Z733⟩,(R u44 (R u36 Z2225 36) 44),Z3380,Z5674⟩,⟨Z1018,(R u121 Z2523 121),Z3789,(R (R Z6545 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6949 u34 34) u98 98),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1354 u94 94),(R u104 Z2899 104),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z639,Z7279,Z639,Z639⟩,(R u91 Z1596 91),Z3178,Z5135⟩,⟨⟨Z809,(R (R Z7649 u34 34) u98 98),Z809,Z809⟩,(R u44 (R u36 Z2241 36) 44),Z3449,Z5820⟩,⟨(R u85 Z1070 85),Z2618,Z3866,Z6661⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z7004 u99 99) u111 111),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1389 91),(R u121 Z2938 121),(R (R Z4891 u8 8) u72 72)⟩,⟨⟨Z679,(R (R (R Z7353 u34 34) u98 98) u99 99),Z679,Z679⟩,Z1652,(R (R Z3262 u111 111) u119 119),Z5188⟩,⟨⟨Z905,(R (R (R Z7735 u34 34) u98 98) u99 99),Z905,Z905⟩,(R Z2355 u38 38),Z3551,Z6040⟩,⟨Z1114,Z2658,(R (R Z4734 u8 8) u72 72),Z6758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6769 u34 34) u98 98),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1127 85),(R u36 Z2663 36),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z459,(R Z7025 u119 119),Z459,Z459⟩,(R u27 Z1395 27),(R u121 Z2943 121),(R (R Z4900 u8 8) u72 72)⟩,⟨⟨Z684,(R (R (R Z7360 u34 34) u98 98) u119 119),Z684,Z684⟩,(R Z1658 u94 94),Z3269,Z5282⟩,⟨⟨Z918,(R (R (R Z7740 u34 34) u98 98) u99 99),Z918,Z918⟩,(R (R Z2379 u102 102) u109 109),Z3577,(R Z6084 u111 111)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6844 u34 34) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1219,(R Z2778 u38 38),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z511,(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),Z511,Z511⟩,(R u85 Z1487 85),(R u121 Z2981 121),Z5029⟩,⟨⟨Z710,(R (R Z7442 u94 94) u119 119),Z710,Z710⟩,(R (R Z2164 u98 98) u108 108),Z3316,Z5425⟩,⟨⟨(R u91 Z971 91),(R Z7833 u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2442 44),Z3742,(R (R Z6454 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6921 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2859,(R (R Z4812 u8 8) u72 72)⟩,⟨⟨Z602,(R (R Z7228 u34 34) u98 98),Z602,Z602⟩,(R u27 Z1565 27),Z3105,Z5100⟩,⟨⟨(R (R Z772 u71 71) u111 111),(R (R Z7525 u34 34) u98 98),(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R u44 Z2230 44),Z3388,Z5700⟩,⟨Z1028,Z2568,Z3817,(R (R (R Z6551 u34 34) u98 98) u111 111)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6986 u94 94),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u27 Z1363 27),(R u104 Z2904 104),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7297 u34 34) u98 98),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1622,(R Z3207 u94 94),Z5161⟩,⟨⟨(R Z825 u72 72),(R (R (R (R Z7688 u34 34) u94 94) u98 98) u99 99),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u37 Z2291 37),Z3489,Z5857⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z2647,Z3876,(R (R Z6721 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6794,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1134,(R u36 Z2667 36),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨Z484,(R Z7034 u119 119),Z484,Z484⟩,(R u91 Z1421 91),(R u57 Z2948 57),Z4907⟩,⟨⟨Z688,Z7384,Z688,Z688⟩,(R u44 (R u36 Z1827 36) 44),Z3297,Z5354⟩,⟨⟨Z927,(R (R (R Z7757 u34 34) u98 98) u119 119),Z927,Z927⟩,Z2392,Z3602,(R (R Z6194 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6875 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1232,(R Z2801 u117 117),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7136 u34 34) u71 71) u98 98),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1507,(R u57 (R u27 Z3014 27) 57),Z5065⟩,⟨⟨Z719,(R (R Z7449 u34 34) u98 98),Z719,Z719⟩,(R (R Z2169 u98 98) u108 108),Z3353,Z5494⟩,⟨⟨(R u91 Z982 91),(R (R Z7846 u111 111) u119 119),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u104 Z2475 104),Z3747,(R (R Z6500 u94 94) u99 99)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z6928,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R u121 (R u91 Z1296 91) 121),Z2864,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z612,(R (R (R Z7248 u34 34) u98 98) u99 99),Z612,Z612⟩,(R u91 Z1580 91),(R u121 Z3132 121),Z5115⟩,⟨⟨Z777,(R (R (R Z7529 u34 34) u98 98) u119 119),Z777,Z777⟩,(R u44 (R u36 Z2234 36) 44),Z3415,Z5741⟩,⟨Z1033,Z2589,Z3825,(R (R Z6556 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6995 u34 34) u98 98),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R u91 Z1380 91),(R u121 Z2931 121),(R (R Z4879 u8 8) u72 72)⟩,⟨⟨Z672,(R (R Z7310 u34 34) u98 98),Z672,Z672⟩,Z1632,Z3211,Z5171⟩,⟨⟨(R u65 Z859 65),(R (R (R Z7694 u34 34) u94 94) u98 98),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2342,Z3496,Z5870⟩,⟨Z1107,Z2651,Z3883,Z6730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6819 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1148,(R Z2697 u100 100),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z497,(R (R (R Z7072 u34 34) u71 71) u98 98),Z497,Z497⟩,(R u91 Z1426 91),(R u121 Z2973 121),Z4914⟩,⟨⟨Z694,(R (R Z7401 u34 34) u98 98),Z694,Z694⟩,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3305,Z5404⟩,⟨⟨Z932,(R (R (R (R Z7761 u34 34) u98 98) u111 111) u119 119),Z932,Z932⟩,(R Z2404 u39 39),Z3614,(R (R Z6309 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1242,(R Z2805 u102 102),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u91 Z557 91),Z7182,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1513,(R u121 (R u91 Z3041 91) 121),Z5076⟩,⟨⟨Z726,(R (R Z7456 u99 99) u111 111),Z726,Z726⟩,(R (R Z2220 u99 99) u108 108),Z3375,Z5506⟩,⟨Z1008,(R (R Z2484 u108 108) u111 111),Z3755,(R (R (R Z6534 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z6940,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1331,Z2896,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R Z616 u108 108),(R (R Z7254 u34 34) u98 98),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1590 91),Z3172,Z5127⟩,⟨⟨(R Z801 u8 8),(R (R Z7646 u34 34) u98 98),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u44 (R u36 Z2238 36) 44),Z3443,Z5799⟩,⟨Z1038,(R Z2593 u98 98),Z3859,(R (R Z6566 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R Z6999 u34 34) u98 98) u119 119),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,(R u91 Z1385 91),(R u121 Z2935 121),(R (R Z4888 u8 8) u72 72)⟩,⟨⟨Z676,(R (R (R Z7343 u34 34) u94 94) u98 98),Z676,Z676⟩,Z1649,Z3236,Z5177⟩,⟨⟨Z896,(R Z7719 u94 94),Z896,Z896⟩,(R Z2351 u38 38),Z3546,Z6013⟩,⟨Z1111,(R u36 Z2655 36),(R (R Z4035 u8 8) u72 72),Z6750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6837 u94 94) u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1176 85),Z2753,(R (R Z4768 u8 8) u72 72)⟩,⟨⟨Z506,(R (R (R Z7108 u34 34) u71 71) u98 98),Z506,Z506⟩,Z1447,(R u121 Z2977 121),Z5021⟩,⟨⟨Z702,(R (R Z7435 u94 94) u99 99),Z702,Z702⟩,(R u121 Z2100 121),Z3310,Z5410⟩,⟨⟨(R u27 Z945 27),(R (R Z7765 u34 34) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u44 Z2436 44),Z3661,(R (R Z6361 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6907 u34 34) u98 98),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1251 u72 72),Z2824,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨(R u44 Z580 44),Z7198,(R u44 Z580 44),(R u44 Z580 44)⟩,Z1524,Z3100,Z5086⟩,⟨⟨Z737,(R Z7479 u111 111),Z737,Z737⟩,(R u44 Z2226 44),Z3382,Z5675⟩,⟨Z1021,(R u121 Z2529 121),Z3810,(R (R Z6546 u34 34) u98 98)⟩⟩,⟨⟨⟨Z247,(R Z6950 u99 99),Z247,Z247⟩,(R Z1355 u94 94),Z2900,(R (R Z4851 u8 8) u72 72)⟩,⟨⟨Z640,Z7280,Z640,Z640⟩,(R u91 Z1597 91),Z3181,Z5136⟩,⟨⟨Z810,(R (R (R Z7650 u34 34) u98 98) u119 119),Z810,Z810⟩,(R u44 Z2242 44),Z3458,Z5853⟩,⟨(R u85 Z1073 85),(R (R Z2641 u99 99) u119 119),Z3868,Z6663⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7005 u99 99),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1390 91),(R u121 Z2939 121),(R (R Z4894 u8 8) u72 72)⟩,⟨⟨Z680,(R (R Z7356 u34 34) u98 98),Z680,Z680⟩,(R Z1653 u94 94),(R (R Z3263 u111 111) u119 119),Z5190⟩,⟨⟨Z906,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z906,Z906⟩,Z2371,Z3564,(R Z6060 u94 94)⟩,⟨Z1115,(R u36 Z2659 36),(R (R Z4736 u8 8) u72 72),Z6761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6773,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1128 85),(R u36 Z2664 36),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨Z480,(R Z7028 u111 111),Z480,Z480⟩,(R u27 Z1396 27),(R u121 Z2944 121),(R (R Z4901 u8 8) u72 72)⟩,⟨⟨Z685,(R Z7364 u99 99),Z685,Z685⟩,(R u37 (R u1 Z1672 1) 37),Z3271,Z5292⟩,⟨⟨Z920,(R (R (R Z7754 u34 34) u98 98) u111 111),Z920,Z920⟩,(R (R Z2380 u102 102) u109 109),Z3589,(R (R (R Z6130 u34 34) u71 71) u98 98)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6845 u34 34) u98 98),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1222 u8 8),(R Z2779 u38 38),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z7133 u34 34) u71 71) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1496 u94 94),(R u121 Z2982 121),Z5033⟩,⟨⟨Z712,(R (R (R Z7444 u34 34) u98 98) u99 99),Z712,Z712⟩,(R (R Z2165 u98 98) u108 108),Z3331,Z5432⟩,⟨⟨(R u91 Z977 91),(R (R Z7835 u111 111) u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u44 Z2447 44),Z3743,(R (R (R Z6493 u34 34) u94 94) u98 98)⟩⟩,⟨⟨⟨Z141,(R (R Z6922 u34 34) u98 98),Z141,Z141⟩,(R u121 (R u91 Z1284 91) 121),Z2860,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z603,(R (R (R Z7238 u34 34) u94 94) u98 98),Z603,Z603⟩,(R u27 Z1566 27),(R u57 Z3106 57),Z5106⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R (R (R Z7526 u34 34) u98 98) u111 111),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,(R u44 (R u36 Z2231 36) 44),Z3390,Z5725⟩,⟨Z1029,Z2580,Z3820,(R (R Z6553 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6988 u94 94),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u27 Z1377 27),(R u104 Z2905 104),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z7301,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1626,(R Z3208 u94 94),Z5162⟩,⟨⟨(R Z828 u72 72),(R (R (R Z7691 u34 34) u94 94) u98 98),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u37 Z2296 37),Z3491,Z5858⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2648,Z3879,(R Z6726 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6795 u94 94),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1137,Z2688,(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z485,(R (R (R Z7043 u34 34) u71 71) u98 98),Z485,Z485⟩,(R u91 Z1422 91),(R u57 Z2949 57),Z4908⟩,⟨⟨Z689,(R Z7389 u111 111),Z689,Z689⟩,(R u36 Z1828 36),Z3301,Z5361⟩,⟨⟨Z929,(R (R Z7758 u34 34) u98 98),Z929,Z929⟩,Z2398,Z3603,(R (R Z6195 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6876 u111 111) u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1236,(R (R Z2802 u102 102) u117 117),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u91 Z550 91),(R Z7159 u71 71),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1508,(R u121 (R u91 Z3029 91) 121),Z5066⟩,⟨⟨(R Z720 u94 94),(R (R Z7450 u34 34) u98 98),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u44 Z2175 44),Z3357,Z5496⟩,⟨⟨Z989,(R (R Z7848 u111 111) u119 119),Z989,Z989⟩,(R u104 Z2476 104),Z3749,(R Z6512 u94 94)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z6929,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1307,Z2866,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R Z613 u108 108),(R (R Z7251 u34 34) u98 98),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1584 91),(R u121 Z3138 121),Z5116⟩,⟨⟨Z780,(R (R Z7530 u34 34) u98 98),Z780,Z780⟩,(R u44 Z2235 44),Z3417,Z5789⟩,⟨Z1034,(R Z2590 u98 98),Z3830,(R (R Z6558 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z6996 u34 34) u98 98) u111 111),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1381 91),(R u121 Z2932 121),(R (R Z4882 u8 8) u72 72)⟩,⟨⟨Z673,(R Z7315 u111 111),Z673,Z673⟩,Z1640,Z3219,Z5174⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R (R Z7695 u34 34) u94 94) u98 98) u119 119),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z2345,Z3510,(R (R Z5989 u34 34) u98 98)⟩,⟨Z1108,Z2652,Z3890,(R (R (R Z6738 u34 34) u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1158,(R Z2698 u100 100),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z499,(R (R Z7073 u71 71) u99 99),Z499,Z499⟩,(R u91 Z1427 91),(R u121 Z2974 121),Z4918⟩,⟨⟨Z698,(R (R Z7424 u34 34) u98 98),Z698,Z698⟩,(R u104 (R u103 Z2045 103) 104),Z3306,Z5405⟩,⟨⟨Z933,(R (R (R Z7762 u34 34) u98 98) u111 111),Z933,Z933⟩,(R Z2406 u39 39),Z3615,(R (R Z6310 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6895 u71 71),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1245,Z2808,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7191 u94 94),Z565,Z565⟩,Z1516,(R u44 Z3069 44),Z5079⟩,⟨⟨Z728,(R Z7457 u99 99),Z728,Z728⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3376,Z5623⟩,⟨Z1011,(R u57 Z2490 57),Z3756,(R (R (R Z6535 u34 34) u98 98) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6942,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1347,(R u104 Z2897 104),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z7255 u34 34) u98 98) u119 119),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1591 91),Z3173,Z5129⟩,⟨⟨(R Z802 u8 8),(R (R (R Z7647 u34 34) u98 98) u111 111),(R Z802 u8 8),(R Z802 u8 8)⟩,(R u44 Z2239 44),Z3445,Z5804⟩,⟨Z1039,Z2594,Z3860,(R (R Z6568 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z326 u39 39),(R (R Z7000 u34 34) u98 98),(R Z326 u39 39),(R Z326 u39 39)⟩,(R u91 Z1387 91),(R u121 Z2936 121),(R (R Z4889 u8 8) u72 72)⟩,⟨⟨Z677,(R Z7347 u94 94),Z677,Z677⟩,Z1650,(R (R Z3258 u111 111) u119 119),Z5178⟩,⟨⟨Z898,(R Z7720 u94 94),Z898,Z898⟩,(R Z2353 u38 38),Z3547,Z6015⟩,⟨Z1112,Z2656,Z4607,Z6752⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z6839 u34 34) u98 98) u99 99),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z1199 u71 71) u119 119),(R Z2774 u38 38),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z507,(R (R (R (R Z7118 u34 34) u71 71) u94 94) u98 98),Z507,Z507⟩,(R Z1469 u21 21),(R u121 Z2978 121),Z5022⟩,⟨⟨Z704,(R Z7438 u94 94),Z704,Z704⟩,(R u121 Z2106 121),Z3311,Z5411⟩,⟨⟨(R u91 Z964 91),(R (R (R Z7766 u34 34) u98 98) u119 119),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2438,Z3663,(R (R Z6362 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6908 u99 99),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1252 u72 72),(R Z2829 u39 39),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u44 Z583 44),Z7199,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1526,(R Z3101 u108 108),Z5093⟩,⟨⟨Z739,(R (R Z7502 u34 34) u98 98),Z739,Z739⟩,(R u44 Z2227 44),Z3384,Z5677⟩,⟨Z1022,Z2541,Z3811,(R (R Z6547 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6972 u34 34) u98 98),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R Z1356 u94 94),(R u104 Z2901 104),(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z647,(R Z7281 u119 119),Z647,Z647⟩,Z1606,Z3198,Z5146⟩,⟨⟨Z815,(R (R Z7651 u34 34) u98 98),Z815,Z815⟩,(R u44 (R u36 Z2243 36) 44),Z3469,Z5854⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z2642 u119 119),Z3873,Z6698⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7006 u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1391 91),(R u121 Z2940 121),(R (R Z4895 u8 8) u72 72)⟩,⟨⟨Z681,(R (R (R Z7357 u34 34) u98 98) u111 111),Z681,Z681⟩,(R Z1654 u94 94),Z3264,Z5192⟩,⟨⟨Z909,(R (R (R Z7737 u34 34) u98 98) u99 99),Z909,Z909⟩,(R (R Z2376 u102 102) u109 109),Z3568,(R (R Z6062 u34 34) u98 98)⟩,⟨(R u85 Z1122 85),Z2660,(R (R Z4742 u8 8) u72 72),(R Z6762 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16302 ok16302)
