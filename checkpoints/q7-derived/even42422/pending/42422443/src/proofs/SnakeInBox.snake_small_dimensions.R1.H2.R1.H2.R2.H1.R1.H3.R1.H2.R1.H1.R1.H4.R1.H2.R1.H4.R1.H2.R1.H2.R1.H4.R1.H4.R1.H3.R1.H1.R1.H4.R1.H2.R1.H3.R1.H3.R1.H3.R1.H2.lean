import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s27921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027352) (lf 57349) (lf 57349)) (node (lf 7583703087) (lf 900818893063913524) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 1062927584633110542) (lf 14966972559) (lf 14966972559)) (lf 8389566549)) (node (node (lf 2080497671) (lf 1144021519011135528) (lf 2080497671) (lf 2080497671)) (node (lf 3825639465) (lf 9372063014101892137072) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 8191291198819703324692) (lf 16846135515) (lf 16846135515)) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 1144016569262653498) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808194401697948) (lf 1112518860265586708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 936856480001851434) (lf 130307497681061) (lf 130307497681061)) (lf 3514795)) (node (node (lf 99517413531813) (lf 1144039659006836836) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 990895278289027123) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007368016167116) (lf 9445732879214366670928) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457353))) (node (node (node (lf 1204359) (lf 139651063988248) (lf 1204359) (lf 1204359)) (node (lf 1080961229026328744) (lf 1117002670294368328) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8043744303020015894674) (lf 9445579720543152078862) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974951)) (node (node (lf 1812127763) (lf 131952939196528) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 78068748468238) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 8707655920994969059354) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249067199)) (node (node (lf 51131384569877) (lf 1135012668542779456) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575583) (lf 792723697793630244) (lf 12953575583) (lf 12953575583)) (node (lf 7584145509) (lf 7674728336952530599984) (lf 7584145509) (lf 7584145509)) (lf 3473689)) (node (node (lf 15503532199) (lf 1144052856904466556) (lf 15503532199) (lf 15503532199)) (node (lf 1646791) (lf 1112511167710609488) (lf 1646791) (lf 1646791)) (lf 1144046262184165550) (lf 3178845))) (node (node (node (lf 4630814725) (lf 1080971123422527516) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 8855274923874838855732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443482325) (lf 9445723835731228196878) (lf 16443482325) (lf 16443482325)) (lf 8255266875)) (node (node (lf 83418980840616371454885892) (lf 1116988374428614702) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026781) (lf 936847138313863182) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 882795691481841700) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 12819095707) (lf 1026937276360065108) (lf 12819095707) (lf 12819095707)) (node (lf 12953575613) (lf 114354578415658) (lf 12953575613) (lf 12953575613)) (node (lf 8121098313) (lf 9445795912016963928112) (lf 8121098313) (lf 8121098313)) (lf 3244331)) (node (node (lf 12416589993) (lf 1026915283510263836) (lf 12416589993) (lf 12416589993)) (node (lf 1695939) (lf 7305577264003856629774) (lf 1695939) (lf 1695939)) (lf 17248952497) (lf 3260781))) (node (node (node (lf 10134610055) (lf 1116999920575774750) (lf 10134610055) (lf 10134610055)) (node (lf 516119) (lf 8855464086054305038408) (lf 516119) (lf 516119)) (node (lf 14430036119) (lf 7231916391796985692180) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658419772)) (node (node (lf 14429642887) (lf 1116991672963498036) (lf 14429642887) (lf 14429642887)) (node (lf 103916399665325) (lf 738671706172063764) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 8117459195324550135844) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 1573020) (lf 126456924258400) (lf 1573020) (lf 1573020)) (node (lf 1614019) (lf 1112503468981616688) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 8117504248913009967172) (lf 1941613) (lf 1941613)) (lf 3277117)) (node (node (lf 1062952877965025444) (lf 8412616109902717845544) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 6493992582353198022670) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 2007219) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 107215269134360) (lf 155655) (lf 155655)) (node (lf 7583834161) (lf 864793394579767354) (lf 7583834161) (lf 7583834161)) (node (lf 7584096337) (lf 7305703364793423233038) (lf 7584096337) (lf 7584096337)) (lf 16980582645)) (node (node (lf 9961593105864873598982) (lf 102266125246522) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543129) (lf 135800692301860) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 9445723839029763080212) (lf 14967070875) (lf 14967070875)) (lf 9445872513900345131196)) (node (node (lf 8043618172539944263818) (lf 963877535526600768) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 806241100657721370) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 999913472794427434) (lf 130307497435301) (lf 130307497435301)) (lf 3195149)) (node (node (lf 6641602578041397330052) (lf 1135033563021803622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 1112503470323793988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9298226494919463764140) (lf 3293515))) (node (node (node (lf 1335435) (lf 810733704162213916) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1080981569856733270) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 8191237152325639897102) (lf 46734814781461) (lf 46734814781461)) (lf 2023655)) (node (node (lf 14161191059) (lf 136352529481848) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 806241099852414990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053717661) (lf 8191201130125690634266) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 14832345243) (lf 109964249792584) (lf 14832345243) (lf 14832345243)) (node (lf 17114325179) (lf 1112496871106445348) (lf 17114325179) (lf 17114325179)) (node (lf 8121098343) (lf 9445615768031868780592) (lf 8121098343) (lf 8121098343)) (lf 3195163)) (node (node (lf 15503515783) (lf 109962706092056) (lf 15503515783) (lf 15503515783)) (node (lf 1712329) (lf 1153035865829670992) (lf 1712329) (lf 1712329)) (lf 7584194641) (lf 3211615))) (node (node (node (lf 11074183301) (lf 1135014318951071772) (lf 11074183301) (lf 11074183301)) (node (lf 103916265447573) (lf 9298239976024551850036) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416725) (lf 7231817312605183361044) (lf 16443416725) (lf 16443416725)) (lf 16980598971)) (node (node (lf 954862087519248530) (lf 1144021519413788718) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 68723570860061) (lf 990890333842407438) (lf 68723570860061) (lf 68723570860061)) (node (lf 1004422578034032798) (lf 7305703376888051138596) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 70926889394241)) (node (node (lf 12819095695) (lf 1135023667417153620) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 129754385449002) (lf 12953559225) (lf 12953559225)) (node (lf 13282160192310947151912) (lf 9445615774628938547260) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3391797)) (node (node (lf 1342104577880973346) (lf 8855301932278463594524) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1794243) (lf 9445399576558056931342) (lf 1794243) (lf 1794243)) (lf 132507057660081) (lf 3457393))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 9150666034429723279432) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 8707655917696434176020) (lf 16711868617) (lf 16711868617)) (lf 141304224768221)) (node (node (lf 1261038683667218452) (lf 1144021519816441908) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115557138605) (lf 792714901700608020) (lf 106115557138605) (lf 106115557138605)) (node (lf 15504007331) (lf 9445669804630327558180) (lf 15504007331) (lf 15504007331)) (lf 9482770506747171700928)) (node (node (lf 1017911383462019235) (lf 136352529055840) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1613893) (lf 999897535378866224) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 8707854102468317904964) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408193)) (node (node (lf 11879702695) (lf 8855464068462118993960) (lf 11879702695) (lf 11879702695)) (node (lf 5436465167) (lf 7674584203072756809742) (lf 5436465167) (lf 5436465167)) (lf 2056419) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 13087014936) (lf 548899) (lf 548899)) (node (lf 106114751783081) (lf 1026926279700283456) (lf 106114751783081) (lf 106114751783081)) (node (lf 131955422773452) (lf 8707655914397899292686) (lf 131955422773452) (lf 131955422773452)) (lf 16980549861)) (node (node (lf 927837191354310794) (lf 116561320181844) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 666610813599121422) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057755) (lf 9445471640749164757018) (lf 68725987057755) (lf 68725987057755)) (lf 9445872510601273245884)) (node (node (lf 1946378261) (lf 1026927930309902400) (lf 1946378261) (lf 1946378261)) (node (lf 8523358271) (lf 936833390257528858) (lf 8523358271) (lf 8523358271)) (node (lf 1062975421309026468) (lf 7231970450385677025328) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3326221)) (node (node (lf 8412526040113556504708) (lf 1135039060579942512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 936857586157355078) (lf 44535120453701) (lf 44535120453701)) (lf 16175128751) (lf 3244369))) (node (node (node (lf 1597603) (lf 878307490923020316) (lf 1597603) (lf 1597603)) (node (lf 417811) (lf 1080989266438127716) (lf 417811) (lf 417811)) (node (lf 12544308438262509879316) (lf 8117459183229922230286) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17249018101)) (node (node (lf 1220629) (lf 139651064365182) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 846775145766289422) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763637916) (lf 7674737332057157451802) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 70927023841345)) (node (node (lf 14832345237) (lf 1080973874818842696) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 1112503468176310308) (lf 1581121) (lf 1581121)) (node (lf 8121016361) (lf 9445624775231123537968) (lf 8121016361) (lf 8121016361)) (lf 3326235)) (node (node (lf 3825541157) (lf 1080990361923141656) (lf 3825541157) (lf 3825541157)) (node (lf 876611) (lf 1153057309057876060) (lf 876611) (lf 876611)) (lf 8657969233) (lf 3514795))) (node (node (node (lf 1543626759) (lf 810734803673841694) (lf 1543626759) (lf 1543626759)) (node (lf 134702859460757) (lf 1144019866924875840) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 7231862348601457147924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 68723570810909) (lf 1062927584633184270) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371950412022486253726) (lf 8707655926492527198244) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926084087873)) (node (node (lf 122608365592731) (lf 1026938375871692886) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197695665) (lf 882802288551682096) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742763) (lf 8707800054874742849596) (lf 7315742763) (lf 7315742763)) (lf 3522869)) (node (node (lf 103915728511141) (lf 1080949679992864796) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 6936669404126758780942) (lf 1925259) (lf 1925259)) (lf 958547) (lf 3506547))) (node (node (node (lf 109962438164612) (lf 954870334661230632) (lf 109962438164612) (lf 109962438164612)) (node (lf 1466535) (lf 1135039055815114848) (lf 1466535) (lf 1466535)) (node (lf 16644751560) (lf 8117414150532183326740) (lf 16644751560) (lf 16644751560)) (lf 139105067049149)) (node (node (lf 32437673631771) (lf 107214866743354) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472877) (lf 891794094777851924) (lf 139101174472877) (lf 139101174472877)) (node (lf 6778806341) (lf 882802288551657514) (lf 6778806341) (lf 6778806341)) (lf 1157563659344281792)) (node (node (lf 10773132748219717271556) (lf 139651063988320) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 11953940565910645915652) (lf 1112518862144634928) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 8191291226307494019142) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 11745419407) (lf 9150666016837537234984) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 9445471634152094990350) (lf 14027448519) (lf 14027448519)) (lf 1859763) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 131954482479128) (lf 1204357) (lf 1204357)) (node (lf 132503030833321) (lf 1144019870012129344) (lf 132503030833321) (lf 132503030833321)) (node (lf 102157552558725185994768402) (lf 7674692289463813898254) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443547829)) (node (node (lf 663601) (lf 125355869429860) (lf 663601) (lf 663601)) (node (lf 12953526441) (lf 806229005224329230) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 7305703371390492999706) (lf 68725987057693) (lf 68725987057693)) (lf 115457138711704186634616894)) (node (node (lf 6241361947) (lf 1080969471201927232) (lf 6241361947) (lf 6241361947)) (node (lf 8523341871) (lf 1062934181702950938) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 8191201142220318539824) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 1477224663142154308) (lf 990906279244038224) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1144046262452797646) (lf 3359063))) (node (node (node (lf 303109) (lf 107212853477404) (lf 303109) (lf 303109)) (node (lf 1466515) (lf 1135039059036438640) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 8191291195521168441358) (lf 14295916693) (lf 14295916693)) (lf 2056315)) (node (node (lf 46731190542357) (lf 954858787842981934) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 891790796242968590) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690034775) (lf 9445669799132769419290) (lf 53332690034775) (lf 53332690034775)) (lf 70927023743073)) (node (node (lf 1302559) (lf 963886881576763476) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 98418102239274) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584129065) (lf 9445669811227397324848) (lf 7584129065) (lf 7584129065)) (lf 3326245)) (node (node (lf 11879653543) (lf 837764099160358940) (lf 11879653543) (lf 11879653543)) (node (lf 1679555) (lf 666610812995141646) (lf 1679555) (lf 1679555)) (lf 17248952557) (lf 3441003))) (node (node (node (lf 1171591) (lf 107212987695134) (lf 1171591) (lf 1171591)) (node (lf 9002839869819446395028) (lf 9372062987713613070400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038163) (lf 8707601874500905631764) (lf 14967038163) (lf 14967038163)) (lf 70926889492541)) (node (node (lf 10671546515) (lf 1026919680415924276) (lf 10671546515) (lf 10671546515)) (node (lf 106115557187765) (lf 1152999578522771470) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 7305793448880598712356) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969585)) (node (node (lf 1294492) (lf 1144031966183538774) (lf 1294492) (lf 1294492)) (node (lf 565315) (lf 891811144321777712) (lf 565315) (lf 565315)) (node (lf 1941739) (lf 9445732868219250393148) (lf 1941739) (lf 1941739)) (lf 3391803)) (node (node (lf 103365905588388) (lf 1026915283644481566) (lf 103365905588388) (lf 103365905588388)) (node (lf 15906513101) (lf 8117261024846317568014) (lf 15906513101) (lf 15906513101)) (lf 2023669) (lf 3424633))) (node (node (node (lf 1171595) (lf 1035935127954047016) (lf 1171595) (lf 1171595)) (node (lf 1368215) (lf 9150621013826612281444) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 8707745989688981749780) (lf 6241869851) (lf 6241869851)) (lf 141304224653533)) (node (node (lf 10404368998033204142098) (lf 1116994971498381370) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100905971869) (lf 1112503467102568468) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778560549) (lf 1062946276330831914) (lf 6778560549) (lf 6778560549)) (lf 3293443)) (node (node (lf 10773348927599102173188) (lf 1117018061242564708) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8412670170696942895236) (lf 936852081955274803) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091565) (lf 8191345275000580702288) (lf 139104396091565) (lf 139104396091565)) (lf 3260741)) (node (node (lf 35737416622121) (lf 1080959579624177710) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 891790796242894862) (lf 14966972615) (lf 14966972615)) (lf 8389599349) (lf 107212852920344))))) (node (node (node (node (node (lf 155653) (lf 107214463729688) (lf 155653) (lf 155653)) (node (lf 4362477609) (lf 1026919682630516788) (lf 4362477609) (lf 4362477609)) (node (lf 1695887) (lf 1152999578522697742) (lf 1695887) (lf 1695887)) (lf 8389566517)) (node (node (lf 3154239495) (lf 95669055479854) (lf 3154239495) (lf 3154239495)) (node (lf 3825639449) (lf 135799215906830) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 8707800032884510294036) (lf 14832853147) (lf 14832853147)) (lf 139104664395965)) (node (node (lf 120409073901723) (lf 1144021520219095098) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298023808194401632412) (lf 738675004706947098) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 125909316706469) (lf 990899676335603754) (lf 125909316706469) (lf 125909316706469)) (lf 3547567)) (node (node (lf 125905692598437) (lf 1144039662764933220) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 990895284127760444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167084) (lf 9445795929609149972560) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162443))) (node (node (node (lf 1335431) (lf 94568470110236) (lf 1335431) (lf 1335431)) (node (lf 1080969475564880044) (lf 1135017068803883080) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 7305793436785970806798) (lf 1744981) (lf 1744981)) (lf 974935)) (node (node (lf 82814444134824463330082835) (lf 131952938975299) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064422427) (lf 98415820488718) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492372788973043740) (lf 9445525683944693301274) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114816703)) (node (node (lf 6241624093) (lf 1135014321366990912) (lf 6241624093) (lf 6241624093)) (node (lf 17114341567) (lf 806241101328810020) (lf 17114341567) (lf 17114341567)) (node (lf 8121016421) (lf 8117450194722365145136) (lf 8121016421) (lf 8121016421)) (lf 3490073)) (node (node (lf 15503515811) (lf 94568469200920) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 1062963868517138483) (lf 14027399365) (lf 14027399365)) (lf 1144042963649282222) (lf 3195229))) (node (node (node (lf 1220741) (lf 1116978478823964700) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337364) (lf 8486403092794760036404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832803989) (lf 9445795893325266255886) (lf 14832803989) (lf 14832803989)) (lf 17114833147)) (node (node (lf 117110136348821) (lf 1116999921649516590) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723839311931) (lf 936826795805245454) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 936838887815594020) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889590849)) (node (node (lf 14966579355) (lf 1080980471888609364) (lf 14966579355) (lf 14966579355)) (node (lf 12953575601) (lf 114361222430762) (lf 12953575601) (lf 12953575601)) (node (lf 8121098281) (lf 7674728343549600366652) (lf 8121098281) (lf 8121098281)) (lf 3309867)) (node (node (lf 828759099802173604) (lf 1080958479038808092) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 7674512145478718750734) (lf 1794255) (lf 1794255)) (lf 16174948529) (lf 3309933))) (node (node (node (lf 11208351879) (lf 1135014319085289502) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123072213014) (lf 9150611991234194735176) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 7305703368091958116372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658288700)) (node (node (lf 963857191810515078) (lf 1116999922052169780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916399599773) (lf 806234503185203220) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 8117504231320823922724) (lf 15504023779) (lf 15504023779)) (lf 141304224686273)) (node (node (lf 1335331) (lf 131950724382816) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 990888681219186736) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 8191291225207982391364) (lf 68727060930661) (lf 68727060930661)) (lf 3309885)) (node (node (lf 1433647) (lf 8486403086197690269736) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 6936714440123032567822) (lf 1695823) (lf 1695823)) (lf 2056439) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 116561319460888) (lf 286727) (lf 286727)) (node (lf 97318524526761) (lf 102266124894266) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078771784) (lf 7674638246268285353998) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16712114405)) (node (node (lf 783713206178758790) (lf 107214867365946) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120705081) (lf 16576307242) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 6493992588950267789338) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345000124)) (node (node (lf 8043618171440365453450) (lf 105562445185088) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 1112485875318915098) (lf 4362592315) (lf 4362592315)) (node (lf 134705543946405) (lf 1062963868517138474) (lf 134705543946405) (lf 134705543946405)) (lf 3244301)) (node (node (lf 8412526040113757855906) (lf 1144040762276560998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 1062957276212330564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298240007367613317292) (lf 3342667))) (node (node (node (lf 1597579) (lf 878300893853155356) (lf 1597579) (lf 1597579)) (node (lf 434227) (lf 125355869110368) (lf 434227) (lf 434227)) (node (lf 64327672045637) (lf 8707745986390446866446) (lf 64327672045637) (lf 64327672045637)) (lf 2023639)) (node (node (lf 10403111059) (lf 138550008963196) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 792711607729127438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135028616763703500) (lf 9445579727140221845530) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 70927023841401)) (node (node (lf 103914386186389) (lf 1026930679290298440) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819226783) (lf 891802890870874148) (lf 12819226783) (lf 12819226783)) (node (lf 7584145481) (lf 7674737344151785357360) (lf 7584145481) (lf 7584145481)) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 125355869110296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 1153057308252569680) (lf 745551) (lf 745551)) (lf 7584194609) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1144021518205829148) (lf 13221666949) (lf 13221666949)) (node (lf 101716973625493) (lf 8855301948771138011194) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 7674539170375017906196) (lf 134705007206597) (lf 134705007206597)) (lf 17114816731)) (node (node (lf 954862087049461892) (lf 837768496066019380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738221977629) (lf 1112510063769780238) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144036915530088606) (lf 7674638258362913259556) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926621089889)) (node (node (lf 14966579343) (lf 1144030866671910996) (lf 14966579343) (lf 14966579343)) (node (lf 12953559217) (lf 846773490995847216) (lf 12953559217) (lf 12953559217)) (node (lf 13282196226605524254760) (lf 7674737350748855124028) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3424565)) (node (node (lf 1342130966160039970) (lf 8855337961075482624028) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1925315) (lf 6051225688587089690638) (lf 1925315) (lf 1925315)) (lf 141303419117745) (lf 3482023))) (node (node (node (lf 13490266247) (lf 878300894658461736) (lf 13490266247) (lf 13490266247)) (node (lf 1515671) (lf 9298239987019668127816) (lf 1515671) (lf 1515671)) (node (lf 16711852233) (lf 9445525680646158417940) (lf 16711852233) (lf 16711852233)) (lf 141304224768189)) (node (node (lf 153935386189846) (lf 878307492936286266) (lf 153935386189846) (lf 153935386189846)) (node (lf 106115557138589) (lf 806241100255068180) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772442787) (lf 8707854084876131860516) (lf 15772442787) (lf 15772442787)) (lf 1157564759124410560)) (node (node (lf 1351717) (lf 138547794247776) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1112511165563125808) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441600868452) (lf 8707863109667572662340) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3440961)) (node (node (lf 105015240155279) (lf 9150611973642008690728) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 8117306060842591354894) (lf 6375989319) (lf 6375989319)) (lf 2056403) (lf 3539325)))) (node (node (node (node (lf 9518817198302440767492) (lf 125353654517784) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 132503030849705) (lf 1080969475228827712) (lf 132503030849705) (lf 132503030849705)) (node (lf 131955422773448) (lf 9445525677347623534606) (lf 131955422773448) (lf 131955422773448)) (lf 16980549845)) (node (node (lf 401423) (lf 117660831809622) (lf 401423) (lf 401423)) (node (lf 12953526453) (lf 806225706689396750) (lf 12953526453) (lf 12953526453)) (node (lf 53332555816989) (lf 936833390257455130) (lf 53332555816989) (lf 53332555816989)) (lf 2089087)) (node (node (lf 33537051025429) (lf 1035933476740448320) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 936847139119169562) (lf 4228341807) (lf 4228341807)) (node (lf 1099004218327990436) (lf 7305757426680649449520) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162383)) (node (node (lf 8412526040113757855876) (lf 1144046256076603504) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 1112503470458011718) (lf 4899528773) (lf 4899528773)) (lf 17114734799) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482931) (lf 1117018063457157220) (lf 1482931) (lf 1482931)) (node (lf 12544308434414017740820) (lf 8191246159524894654478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16712114361)) (node (node (lf 29138736029715) (lf 810743599766863918) (lf 29138736029715) (lf 29138736029715)) (node (lf 855787295844221082) (lf 1112492471583473678) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298154428528259072156) (lf 8117504225823265783834) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023808625)) (node (node (lf 14832607389) (lf 1117002668079775816) (lf 14832607389) (lf 14832607389)) (node (lf 70922862567473) (lf 990882084149420068) (lf 70922862567473) (lf 70922862567473)) (node (lf 6912811049) (lf 8117504237917893689392) (lf 6912811049) (lf 6912811049)) (lf 3178789)) (node (node (lf 10920724719606218145828) (lf 1135039055815114776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 1062971569863491678) (lf 876635) (lf 876635)) (lf 8657969201) (lf 3539297))) (node (node (node (lf 2617368583) (lf 837756401438113822) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 8855464081656258527296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 7305649324896429572116) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 2080579607) (lf 963877534721294388) (lf 2080579607) (lf 2080579607)) (node (lf 11658630518499585720348) (lf 1062947927880466446) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 53332690051153) (lf 9445525689442251440164) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 8191210140077751713934) (lf 1035945575126450262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 882803945067020336) (lf 17248559289) (lf 17248559289)) (node (lf 7181459499) (lf 9445669817824467091516) (lf 7181459499) (lf 7181459499)) (lf 3359031)) (node (node (lf 130304007577765) (lf 8855464061865049227292) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226382986) (lf 7231817309306648477710) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 958515) (lf 3539315))) (node (node (node (lf 109962438164612) (lf 107213658783784) (lf 109962438164612) (lf 109962438164612)) (node (lf 1564839) (lf 1144046255204073568) (lf 1564839) (lf 1564839)) (node (lf 16644735176) (lf 9445579723841686962196) (lf 16644735176) (lf 16644735176)) (lf 141304224719085)) (node (node (lf 32437673615379) (lf 1026922978950807610) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472861) (lf 936830091722645524) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 891809487940616234) (lf 7315693637) (lf 7315693637)) (lf 3162371)) (node (node (lf 10773348927599102173218) (lf 1035953271707844708) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377215173) (lf 1153019922709741616) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057823949) (lf 8707800060372300988486) (lf 132507057823949) (lf 132507057823949)) (lf 3178821)) (node (node (lf 12819226767) (lf 9298239969427482083368) (lf 12819226767) (lf 12819226767)) (node (lf 14966989007) (lf 792711602964348942) (lf 14966989007) (lf 14966989007)) (lf 1728691) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 136352529055768) (lf 1335429) (lf 1335429)) (node (lf 132504104607917) (lf 109962706288712) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430150867) (lf 8117414147233648443406) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 1204243) (lf 125357413204068) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 738668407637180430) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 7674638252865355120666) (lf 68725718556701) (lf 68725718556701)) (lf 17249067259)) (node (node (lf 51131384569883) (lf 1080971125838446656) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 1062947928685772826) (lf 8523341855) (lf 8523341855)) (node (lf 15504007367) (lf 8707709976285125509168) (lf 15504007367) (lf 15504007367)) (lf 3375385)) (node (node (lf 11342766243) (lf 1144050654123114616) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 1112510068198965328) (lf 13490512069) (lf 13490512069)) (lf 1144046262452797614) (lf 3408215))) (node (node (node (lf 565253) (lf 1026906486276390940) (lf 565253) (lf 565253)) (node (lf 1482805) (lf 1135043457082949752) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 8707800029585975410702) (lf 121510330785989) (lf 121510330785989)) (lf 8523849851)) (node (node (lf 46732801155093) (lf 95666840535086) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 891811142040076302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001999) (lf 9445723842328297963546) (lf 53332690001999) (lf 53332690001999)) (lf 70927023743041)) (node (node (lf 52228882915343) (lf 116557561462868) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601584) (lf 135801497583658) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 8121000009) (lf 9445723854422925869104) (lf 8121000009) (lf 8121000009)) (lf 3424553)) (node (node (lf 101716705222821) (lf 864785696924631068) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 6493920524759159963662) (lf 1794253) (lf 1794253)) (lf 16175177937) (lf 3178861))) (node (node (node (lf 1237127) (lf 1026907585788018718) (lf 1237127) (lf 1237127)) (node (lf 9002857884217955877012) (lf 1080973869248675912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 936830091722571796) (lf 14430134471) (lf 14430134471)) (lf 70926889361469)) (node (node (lf 14429642899) (lf 1026927929504596020) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187757) (lf 1153019920428040206) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457348688) (lf 7674728330355460833316) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358969537)) (node (node (lf 12886196380) (lf 125353654517856) (lf 12886196380) (lf 12886196380)) (node (lf 581699) (lf 1112497971423395888) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 9445795918614033694780) (lf 15906726115) (lf 15906726115)) (lf 3440955)) (node (node (lf 129754184655012) (lf 1026915284315570216) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832738501) (lf 8707556835206096961550) (lf 14832738501) (lf 14832738501)) (lf 2056437) (lf 3449251))) (node (node (node (lf 1269899) (lf 1080971124227833896) (lf 1269899) (lf 1269899)) (node (lf 2023591) (lf 9150666049822886068324) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 7674737328758622568468) (lf 6376087579) (lf 6376087579)) (lf 141304224653501)) (node (node (lf 10404369013426501156891) (lf 1116999922454822970) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100905906333) (lf 990873288056397844) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 1153018270220419114) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 95119098552483) (lf 1117018065000661092) (lf 95119098552483) (lf 95119098552483)) (node (lf 8412670172895966150788) (lf 936852088599216188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590605) (lf 8707854109065387671632) (lf 139104127590605) (lf 139104127590605)) (lf 3293509)) (node (node (lf 3288719401) (lf 1144009974407479342) (lf 3288719401) (lf 3288719401)) (node (lf 1695943) (lf 936826793187688462) (lf 1695943) (lf 1695943)) (lf 8121131093) (lf 107212987154456))))) (node (node (node (node (node (lf 286725) (lf 102263909990424) (lf 286725) (lf 286725)) (node (lf 62126769446953) (lf 1080962878159061044) (lf 62126769446953) (lf 62126769446953)) (node (lf 1712209) (lf 6936768483318561112078) (lf 1712209) (lf 1712209)) (lf 7852564533)) (node (node (lf 3154370575) (lf 107214062059566) (lf 3154370575) (lf 3154370575)) (node (lf 8120639541) (lf 135799618560020) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 9445669795834234535956) (lf 14967070931) (lf 14967070931)) (lf 139104127525053)) (node (node (lf 6862900449933387776138) (lf 900827140743299136) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 84665818234906) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 134706081079493) (lf 936857579513495594) (lf 134706081079493) (lf 134706081079493)) (lf 3383707)) (node (node (lf 125906229469349) (lf 1080990367493259366) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 999902477677985843) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8855504637150434525356) (lf 3195211))) (node (node (node (lf 1597575) (lf 107213927710748) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880040) (lf 1026937274816561236) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 51132995625029) (lf 7674728318260832927758) (lf 51132995625029) (lf 51132995625029)) (lf 2040055)) (node (node (lf 10134659219) (lf 131954482970736) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232283) (lf 135799215833102) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441811996) (lf 7674692296060883664922) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 17114587327)) (node (node (lf 10537361557) (lf 1144019867797536832) (lf 10537361557) (lf 10537361557)) (node (lf 12819325103) (lf 846766893926080548) (lf 12819325103) (lf 12819325103)) (node (lf 6913040457) (lf 8191237171017337569328) (lf 6913040457) (lf 6913040457)) (lf 3522841)) (node (node (lf 11745419399) (lf 900805692213133336) (lf 11745419399) (lf 11745419399)) (node (lf 14027399365) (lf 1062963873282097232) (lf 14027399365) (lf 14027399365)) (lf 1974385) (lf 3277149))) (node (node (node (lf 1351813) (lf 1116999920441557020) (lf 1351813) (lf 1351813)) (node (lf 93091568007182266614972436) (lf 8855337974269622157364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416773) (lf 6493947549655459119124) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 810733704834072708) (lf 1135002772938129454) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504349) (lf 1112503466699915278) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 6936768495413189017636) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 10671546511) (lf 1117009268907638868) (lf 10671546511) (lf 10671546511)) (node (lf 141300197744817) (lf 135803645329450) (lf 141300197744817) (lf 141300197744817)) (node (lf 7583899689) (lf 8117450201319434911804) (lf 7583899689) (lf 7583899689)) (lf 3326251)) (node (node (lf 32438747488291) (lf 1135001674567352348) (lf 32438747488291) (lf 32438747488291)) (node (lf 1925327) (lf 8117234003248553295886) (lf 1925327) (lf 1925327)) (lf 141303419347153) (lf 3342701))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 1515699) (lf 8855473093253559795784) (lf 1515699) (lf 1515699)) (node (lf 14430150857) (lf 7674638249566820237332) (lf 14430150857) (lf 14430150857)) (lf 114852565098911132447113276)) (node (node (lf 153933305790484) (lf 1135006071473012788) (lf 153933305790484) (lf 153933305790484)) (node (lf 139100906021037) (lf 1112479277846396948) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 8191291207615796346916) (lf 15369789603) (lf 15369789603)) (lf 141303956250817)) (node (node (lf 2885984291) (lf 131954482479200) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 1112510066051481648) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 8707800059272789360708) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3350935)) (node (node (lf 26941189349391) (lf 8855337967672552390696) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465223) (lf 7231862345302922264590) (lf 5436465223) (lf 5436465223)) (lf 2023651) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 117660831105048) (lf 286739) (lf 286739)) (node (lf 106114751783085) (lf 1135009372222488634) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912791199944) (lf 8117360104038119899150) (lf 114912791199944) (lf 114912791199944)) (lf 16712114389)) (node (node (lf 927828394254614662) (lf 105564660129856) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825541145) (lf 135801497608240) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 7305649328194964455450) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 8043618172539877081226) (lf 107215269396544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 846761396367941658) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260036) (lf 1153035862406725674) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260685)) (node (node (lf 8412490009117514285188) (lf 1117024658312331376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489704943750) (lf 1112518863486812228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114734827) (lf 3178833))) (node (node (node (lf 1335443) (lf 837755301926486044) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 131952938975328) (lf 483379) (lf 483379)) (node (lf 51132995510293) (lf 9445615749340171108366) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 14161207443) (lf 138551552737404) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 1112485874513608718) (lf 105016045559963) (lf 105016045559963)) (node (lf 995415378645057692) (lf 7674728324857902694426) (lf 995415378645057692) (lf 995415378645057692)) (lf 70927023841393)) (node (node (lf 121506572230805) (lf 1035937878545055816) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325167) (lf 936838887815667748) (lf 17114325167) (lf 17114325167)) (node (lf 7584145449) (lf 8117459201921619902512) (lf 7584145449) (lf 7584145449)) (lf 3277083)) (node (node (lf 1384489) (lf 131952938975256) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 999920069864292403) (lf 876623) (lf 876623)) (lf 70926084186193) (lf 3375457))) (node (node (node (lf 13221798021) (lf 94568604327966) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 1080969471202164800) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 8117261028144852451348) (lf 121510330671253) (lf 121510330671253)) (lf 17114816699)) (node (node (lf 7822230220957683957892) (lf 878307492533633076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311925) (lf 999897533097164814) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144036915530023070) (lf 8117360116132747804708) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 70926621089857)) (node (node (lf 14966841503) (lf 117660831187030) (lf 14966841503) (lf 14966841503)) (node (lf 17248559293) (lf 846775148047990832) (lf 17248559293) (lf 17248559293)) (node (lf 1925227) (lf 8117504244514963456060) (lf 1925227) (lf 1925227)) (lf 3473717)) (node (node (lf 1342130966965370923) (lf 9298113862040845713436) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1925339) (lf 693632410759413774) (lf 1925339) (lf 1925339)) (lf 1153054011597390000) (lf 3391859))) (node (node (node (lf 11275387012) (lf 878307491728326696) (lf 11275387012) (lf 11275387012)) (node (lf 2023609) (lf 1080989262411497568) (lf 2023609) (lf 2023609)) (node (lf 14363033800) (lf 7231970434992514236436) (lf 14363033800) (lf 14363033800)) (lf 139105067180253)) (node (node (lf 153935386189844) (lf 954865384912748602) (lf 153935386189844) (lf 153935386189844)) (node (lf 139101174472885) (lf 1112485874916261908) (lf 139101174472885) (lf 139101174472885)) (node (lf 8634112179769926238370) (lf 9445795905419894161444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124345024)) (node (node (lf 55528894275619) (lf 138551552344160) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953868501719538221060) (lf 1062946276330856496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104396091627) (lf 9445795923012080205892) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 12819243183) (lf 8855473075661373751336) (lf 12819243183) (lf 12819243183)) (node (lf 5302181903) (lf 8191093037137563779086) (lf 5302181903) (lf 5302181903)) (lf 2056371) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 125357412614168) (lf 1106053) (lf 1106053)) (node (lf 132504104607919) (lf 1116998272247857216) (lf 132504104607919) (lf 132504104607919)) (node (lf 131955422757064) (lf 7231970431693979353102) (lf 131955422757064) (lf 131955422757064)) (lf 16980549813)) (node (node (lf 663567) (lf 11543863392) (lf 663567) (lf 663567)) (node (lf 12416622761) (lf 1112470481350590478) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057749) (lf 6936768489915630878746) (lf 68725987057749) (lf 68725987057749)) (lf 14093889002893577470046)) (node (node (lf 51129237069845) (lf 1035935129564659776) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 1112503467505221658) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 7674692308155511570480) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490067)) (node (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 990900775847247923) (lf 5436416071) (lf 5436416071)) (lf 17114734767) (lf 3342675))) (node (node (node (lf 1089541) (lf 954870333855924252) (lf 1089541) (lf 1089541)) (node (lf 1532083) (lf 1135032461966671972) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 8707754993589701623822) (lf 14832804051) (lf 14832804051)) (lf 17249018041)) (node (node (lf 29139004465171) (lf 878300895061114926) (lf 29139004465171) (lf 29139004465171)) (node (lf 1126004373065261234) (lf 882803942785318926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135028616360984732) (lf 8191291202118238208026) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 70927023808609)) (node (node (lf 121508719730837) (lf 1135017070347386952) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806208975238779568176) (lf 1062939679261089828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8121098341) (lf 8191291214212866113584) (lf 8121098341) (lf 8121098341)) (lf 3227941)) (node (node (lf 97318121824421) (lf 774706007795548188) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972610) (lf 5682263785514463297550) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7583965233) (lf 3539301))) (node (node (node (lf 4764852231) (lf 878307491057238046) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 9150666030031676768320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641470535) (lf 7674584206371291693076) (lf 52232641470535) (lf 52232641470535)) (lf 68727732019293)) (node (node (lf 5838675991) (lf 98965375418420) (lf 5838675991) (lf 5838675991)) (node (lf 11658900736126696767540) (lf 1062927585371848718) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 70925010329693) (lf 7231970443788607258660) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002353)) (node (node (lf 12953313437) (lf 1117010368419266646) (lf 12953313437) (lf 12953313437)) (node (lf 17248559281) (lf 1112496871911751728) (lf 17248559281) (lf 17248559281)) (node (lf 8255266859) (lf 9445723861019995635772) (lf 8255266859) (lf 8255266859)) (lf 3424567)) (node (node (lf 130304812916909) (lf 9298239962830412316700) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027432133) (lf 7305604285601620901902) (lf 14027432133) (lf 14027432133)) (lf 679987) (lf 3252619))) (node (node (node (lf 13423149190) (lf 1026913083346157608) (lf 13423149190) (lf 13423149190)) (node (lf 1564823) (lf 1144050653250650208) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 7674728321559367811092) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 50031738707987) (lf 1080966174479351866) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996946589) (lf 936847138716516372) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693605) (lf 936845484885409834) (lf 7315693605) (lf 7315693605)) (lf 3227907)) (node (node (lf 10773348921001831055364) (lf 1080989264223535204) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 1153057306105086000) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057823917) (lf 9445669823322025230406) (lf 132507057823917) (lf 132507057823917)) (lf 3195205)) (node (node (lf 855780697969049742) (lf 864786797510000686) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712335) (lf 846754799298101262) (lf 1712335) (lf 1712335)) (lf 9224480056518695862450) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 138547794247704) (lf 1597573) (lf 1597573)) (node (lf 132504104607913) (lf 1026930677746794568) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134419) (lf 8191201123528620867598) (lf 14430134419) (lf 14430134419)) (lf 991351)) (node (node (lf 1812111379) (lf 126455381057638) (lf 1812111379) (lf 1812111379)) (node (lf 16711622825) (lf 806234502782550030) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 8117360110635189665818) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358985919)) (node (node (lf 4093878293) (lf 1116998270033264704) (lf 4093878293) (lf 4093878293)) (node (lf 12953575611) (lf 1153006175593095194) (lf 12953575611) (lf 12953575611)) (node (lf 15503777959) (lf 9445579739234849751088) (lf 15503777959) (lf 15503777959)) (lf 3408153)) (node (node (lf 11745435815) (lf 1144050657881211000) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 999913472794427443) (lf 13490512069) (lf 13490512069)) (lf 1080992568866095278) (lf 3424599))) (node (node (node (lf 2483200005) (lf 1026927927893983260) (lf 2483200005) (lf 2483200005)) (node (lf 33538661720085) (lf 1144050656337707128) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330785941) (lf 9445669792535699652622) (lf 121510330785941) (lf 121510330785941)) (lf 8389615675)) (node (node (lf 46732801187861) (lf 107214061436974) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 1112497969141694478) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 9445795899922336022554) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969)) (node (node (lf 10671579287) (lf 116561319559252) (lf 10671579287) (lf 10671579287)) (node (lf 11806492703664705568816) (lf 103358119960618) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8120999977) (lf 8707863098672456384560) (lf 8120999977) (lf 8120999977)) (lf 3457321)) (node (node (lf 11879653541) (lf 963864888726962204) (lf 11879653541) (lf 11879653541)) (node (lf 1925325) (lf 6936642382528994508814) (lf 1925325) (lf 1925325)) (lf 16175177905) (lf 3195245))) (node (node (node (lf 1368199) (lf 1080950779504255006) (lf 1368199) (lf 1368199)) (node (lf 516153) (lf 1135017065582428232) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 990873288056324116) (lf 14967038151) (lf 14967038151)) (lf 68727329366109)) (node (node (lf 10671546503) (lf 1035935128759353396) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187741) (lf 1153057303823384590) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585337444088922204) (lf 8117450188125295378468) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358904001)) (node (node (lf 12886196380) (lf 125357412614240) (lf 12886196380) (lf 12886196380)) (node (lf 680003) (lf 936845484885434416) (lf 680003) (lf 680003)) (node (lf 1925347) (lf 7674737355146901635140) (lf 1925347) (lf 1925347)) (lf 3178813)) (node (node (lf 129754989985965) (lf 1035922483570327592) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480325) (lf 9445426598155821203470) (lf 15906480325) (lf 15906480325)) (lf 2007267) (lf 3506553))) (node (node (node (lf 17985404932) (lf 1116999921246863400) (lf 17985404932) (lf 17985404932)) (node (lf 9076653869361316282518) (lf 9150666050922397696102) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 8117459186528457113620) (lf 14967087323) (lf 14967087323)) (lf 141304224522429)) (node (node (lf 10404369013426366930962) (lf 1135009370007896122) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 7084401006900703232156) (lf 1062930883168067604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076771388835266596) (lf 936852081955274794) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326211)) (node (node (lf 125905424130211) (lf 1135032459752079460) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 936852084572684348) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 9445723872015111913552) (lf 139104127590573) (lf 139104127590573)) (lf 3342661)) (node (node (lf 62125695688745) (lf 837768498280611892) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 990869989521440782) (lf 13893165199) (lf 13893165199)) (lf 8121131061) (lf 107213658325016))))) (node (node (node (node (node (lf 548869) (lf 105562444922904) (lf 548869) (lf 548869)) (node (lf 7583703081) (lf 1135006073687605300) (lf 7583703081) (lf 7583703081)) (node (lf 6510223433) (lf 7231916388498450808846) (lf 6510223433) (lf 6510223433)) (lf 7852433461)) (node (node (lf 5301985295) (lf 107214464712756) (lf 5301985295) (lf 5301985295)) (node (lf 4362543145) (lf 135800021213210) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 8707854076080038838292) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345131228)) (node (node (lf 8043492070650799079562) (lf 954870336271843392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 792718200235491354) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081079461) (lf 990906273405468714) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 125906229502117) (lf 1117019164512288870) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093634) (lf 936856486645727300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9298240007368015970476) (lf 3260747))) (node (node (node (lf 1204363) (lf 878297595318222876) (lf 1204363) (lf 1204363)) (node (lf 1080969475564863656) (lf 1080980470345105492) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 51132995624981) (lf 8117450176030667472910) (lf 51132995624981) (lf 51132995624981)) (lf 2089207)) (node (node (lf 10403094675) (lf 136350985707640) (lf 10403094675) (lf 10403094675)) (node (lf 67623924883483) (lf 792711603165724686) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766813) (lf 8117414153830718210074) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099733975230)) (node (node (lf 12684861595) (lf 1144021520621748288) (lf 12684861595) (lf 12684861595)) (node (lf 12819325087) (lf 882803944261713956) (lf 12819325087) (lf 12819325087)) (node (lf 6913040425) (lf 8707746005082144538672) (lf 6913040425) (lf 6913040425)) (lf 3162395)) (node (node (lf 15503581351) (lf 1080956277062172696) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 1112518864292118608) (lf 1646789) (lf 1646789)) (lf 8657969261) (lf 3342685))) (node (node (node (lf 1613957) (lf 1134992877333479452) (lf 1613957) (lf 1613957)) (node (lf 103916265447589) (lf 9150485879449511854132) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295802005) (lf 6936669407425293664276) (lf 14295802005) (lf 14295802005)) (lf 16980599003)) (node (node (lf 954848892909928580) (lf 1135014320159031342) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860085) (lf 990869989521514510) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088654) (lf 7231916400593078714404) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 70926889525313)) (node (node (lf 14966579351) (lf 1135023663659057236) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 120952453488682) (lf 17248559295) (lf 17248559295)) (node (lf 8120770601) (lf 8191237177614407335996) (lf 8120770601) (lf 8120770601)) (lf 3375413)) (node (node (lf 58827831894059) (lf 7379508363183486566428) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695883) (lf 8707529813608332689422) (lf 1695883) (lf 1695883)) (lf 141303419347121) (lf 3285391))) (node (node (node (lf 13355901063) (lf 107213927809064) (lf 13355901063) (lf 13355901063)) (node (lf 1564857) (lf 9150620998433449492552) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 8117360107336654782484) (lf 16711868629) (lf 16711868629)) (lf 141304224768237)) (node (node (lf 1261038683667218452) (lf 1135014320561684532) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021021) (lf 81367283351572) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772475619) (lf 8707800041680603316260) (lf 15772475619) (lf 15772475619)) (lf 1157564759124410608)) (node (node (lf 15235063971) (lf 136348770959456) (lf 15235063971) (lf 15235063971)) (node (lf 1859779) (lf 999895880608145456) (lf 1859779) (lf 1859779)) (node (lf 1639378441600868458) (lf 9445669822222513602628) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3375425)) (node (node (lf 97318524477583) (lf 8486529186987256873000) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 7305649321597894688782) (lf 6376005711) (lf 6376005711)) (lf 2023635) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 9328918552) (lf 548883) (lf 548883)) (node (lf 132503030849709) (lf 900825490133680192) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360118984) (lf 8191147080333092323342) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712114357)) (node (node (lf 927837190347636870) (lf 107215270019136) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8120639529) (lf 135803645329459) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 7674584209669826576410) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 1286173) (lf 1026926277485690944) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 891797393312735258) (lf 4362592287) (lf 4362592287)) (node (lf 1099008066820260004) (lf 1153042459476590634) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293453)) (node (node (lf 8412526037914533249156) (lf 1117024662070427760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 936857579513495603) (lf 1646665) (lf 1646665)) (lf 17114734823) (lf 3211601))) (node (node (node (lf 1597587) (lf 878304192388087836) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 1035953270164340836) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 7674737325460087685134) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259515448)) (node (node (lf 7748434236364146507923) (lf 139649520590974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528627387) (lf 846754799298174990) (lf 138001528627387) (lf 138001528627387)) (node (lf 1135028616763703452) (lf 8707745992987516633114) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023841377)) (node (node (lf 12684861589) (lf 1080973871060746312) (lf 12684861589) (lf 12684861589)) (node (lf 17114325151) (lf 936847139790258212) (lf 17114325151) (lf 17114325151)) (node (lf 8121016393) (lf 8191246178216592326704) (lf 8121016393) (lf 8121016393)) (lf 3293467)) (node (node (lf 3288670245) (lf 1080973869248479256) (lf 3288670245) (lf 3288670245)) (node (lf 745539) (lf 1153042462899437660) (lf 745539) (lf 745539)) (lf 70926084186161) (lf 3490145))) (node (node (node (lf 1105927) (lf 107213927727134) (lf 1105927) (lf 1105927)) (node (lf 134702859460773) (lf 1116998268757999680) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 6493992585651732906004) (lf 134705007206549) (lf 134705007206549)) (lf 16846119099)) (node (node (lf 954862087519248516) (lf 954862086377865268) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 68723839311901) (lf 1112511163281424398) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144036915261587614) (lf 8191147092427720228900) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 70926620958785)) (node (node (lf 122606218076303) (lf 1026938372113596502) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953526449) (lf 1112492473865175088) (lf 12953526449) (lf 12953526449)) (node (lf 7315742819) (lf 8191291220809935880252) (lf 7315742819) (lf 7315742819)) (lf 3506485)) (node (node (lf 1342130966965346338) (lf 8855401011470265925660) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 1794187) (lf 6493947546356924235790) (lf 1794187) (lf 1794187)) (lf 1007733) (lf 3424627))) (node (node (node (lf 13422870660) (lf 900827139132686376) (lf 13422870660) (lf 13422870660)) (node (lf 1564851) (lf 1117024657037197408) (lf 1564851) (lf 1564851)) (node (lf 16644751572) (lf 7674692292762348781588) (lf 16644751572) (lf 16644751572)) (lf 139105067180221)) (node (node (lf 1269787) (lf 102263910301754) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 882803943187972116) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876069) (lf 846773490995822634) (lf 1876069) (lf 1876069)) (lf 1157564758855909568)) (node (node (lf 55528894308389) (lf 139647305891936) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 1062947930162167856) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127639781) (lf 8117504250012521594950) (lf 139104127639781) (lf 139104127639781)) (lf 3522881)) (node (node (lf 11879702671) (lf 9150620980841263448104) (lf 11879702671) (lf 11879702671)) (node (lf 6375989263) (lf 8707601871202370748430) (lf 6375989263) (lf 6375989263)) (lf 1859795) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 126456924258328) (lf 1138821) (lf 1138821)) (node (lf 106114751766697) (lf 1135012670757371968) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 7305757407988951777294) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 5436219407) (lf 13087637600) (lf 5436219407) (lf 5436219407)) (node (lf 16711622837) (lf 693632411363393550) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 7231916395095520575514) (lf 53332555767837) (lf 53332555767837)) (lf 14093889002893577470014)) (node (node (lf 4093878299) (lf 1080969473014235200) (lf 4093878299) (lf 4093878299)) (node (lf 8523341883) (lf 990876586591281178) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820014244) (lf 8117414165925346115632) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227925)) (node (node (lf 3154452519) (lf 1135043454868357240) (lf 3154452519) (lf 3154452519)) (node (lf 5436416069) (lf 990906273405468723) (lf 5436416069) (lf 5436416069)) (lf 17114652847) (lf 3391829))) (node (node (node (lf 172037) (lf 85771235885084) (lf 172037) (lf 172037)) (node (lf 1466531) (lf 1080990365949755494) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 8117504219226196017166) (lf 14295916741) (lf 14295916741)) (lf 1153058410315284664)) (node (node (lf 29139004497941) (lf 837765197531136046) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 1112496869630050318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8707800036183045177370) (lf 1826911) (lf 1826911)) (lf 70927023808577)) (node (node (lf 990895282651873428) (lf 1144024269602144328) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 96718788228421268288241712) (lf 96760446189610) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7584129097) (lf 8707800048277673082928) (lf 7584129097) (lf 7584129097)) (lf 3309861)) (node (node (lf 11342766245) (lf 810742501396086812) (lf 11342766245) (lf 11342766245)) (node (lf 1695949) (lf 6051198666989325418510) (lf 1695949) (lf 1695949)) (lf 13577380161132188794928) (lf 3309929))) (node (node (node (lf 4764917767) (lf 954870333990141982) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 9372026958916594040896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672278) (lf 8117306064141126238228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492573)) (node (node (lf 5838659603) (lf 107214464090164) (lf 5838659603) (lf 5838659603)) (node (lf 11658900736126696767516) (lf 1112518859862933518) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010329681) (lf 7674692301558441803812) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 12886196380) (lf 1135024766928781398) (lf 12886196380) (lf 12886196380)) (node (lf 9445602264933595545776) (lf 891809487940640816) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13355992207901063921706) (lf 8707863105269526151228) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3359035)) (node (node (lf 130304812884133) (lf 9372026939125384740892) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832771277) (lf 7674539167076483022862) (lf 14832771277) (lf 14832771277)) (lf 111830139851395718072385586) (lf 3375481))) (node (node (node (lf 13423149188) (lf 1026927928699289640) (lf 13423149188) (lf 13423149188)) (node (lf 2023615) (lf 8855473108646722584676) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 8117450179329202356244) (lf 6376104027) (lf 6376104027)) (lf 141304224719037)) (node (node (lf 10404224882845128286226) (lf 1080971125435793466) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 139100905971885) (lf 936830094340128788) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852564549) (lf 999895880608120874) (lf 7852564549) (lf 7852564549)) (lf 3260675)) (node (node (lf 10773348927598900822020) (lf 1080989267981631588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 891816085010481203) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091597) (lf 8191345269503022563398) (lf 139104396091597) (lf 139104396091597)) (lf 3227973)) (node (node (lf 1450033) (lf 1026916384095633454) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 882783596853936142) (lf 14027448463) (lf 14027448463)) (lf 2007157) (lf 125353654517827)))) (node (node (node (node (lf 1138823) (lf 138551552344088) (lf 1138823) (lf 1138823)) (node (lf 864788446912544936) (lf 1080973873275338824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569875) (lf 8707709957593427836942) (lf 14698569875) (lf 14698569875)) (lf 1040503)) (node (node (lf 5570207763) (lf 126456924831846) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120764072) (lf 1112479277443743758) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 12839366271999406669852) (lf 8191147086930162090010) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249067231)) (node (node (lf 6241361941) (lf 1116999922857476160) (lf 6241361941) (lf 6241361941)) (node (lf 12953575599) (lf 90163376373796) (lf 12953575599) (lf 12953575599)) (node (lf 1108012517094375590) (lf 7305793455477668479024) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424537)) (node (node (lf 11342766215) (lf 1144052853146370172) (lf 11342766215) (lf 11342766215)) (node (lf 14027399367) (lf 999913478498795600) (lf 14027399367) (lf 14027399367)) (lf 1144046262452601006) (lf 3490135))) (node (node (node (lf 4630683653) (lf 1080949681804935196) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299813) (lf 1144052855360962684) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832804037) (lf 8707854072781503954958) (lf 14832804037) (lf 14832804037)) (lf 8523833403)) (node (node (lf 83417800140907063963435012) (lf 1026916381881040942) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738222026805) (lf 936826793187762190) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 792723697592254500) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897)) (node (node (lf 10671579279) (lf 1026937272601968724) (lf 10671579279) (lf 10671579279)) (node (lf 11806492703664571351088) (lf 108856349188138) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6778593321) (lf 9445732861622180626480) (lf 6778593321) (lf 6778593321)) (lf 3162411)) (node (node (lf 12416524453) (lf 94568469757980) (lf 12416524453) (lf 12416524453)) (node (lf 1679499) (lf 7231790287708884205582) (lf 1679499) (lf 1679499)) (lf 17248952529) (lf 3244397))) (node (node (node (lf 1630343) (lf 1116979578335592478) (lf 1630343) (lf 1630343)) (node (lf 466967) (lf 8486529204579442917448) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 6936768486617095995412) (lf 14967038103) (lf 14967038103)) (lf 68726792364093)) (node (node (lf 14429708439) (lf 1080971125033140276) (lf 14429708439) (lf 14429708439)) (node (lf 139101174472891) (lf 693635709898276884) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585337444088922192) (lf 7674737337554715590692) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304224751857)) (node (node (lf 1573022) (lf 126453166162016) (lf 1573022) (lf 1573022)) (node (lf 811075) (lf 936847140595564592) (lf 811075) (lf 811075)) (node (lf 2056427) (lf 8707755023276515573828) (lf 2056427) (lf 2056427)) (lf 3244349)) (node (node (lf 129754989961380) (lf 1080958479844114472) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906611405) (lf 738668407033200654) (lf 15906611405) (lf 15906611405)) (lf 2007251) (lf 3539321))) (node (node (node (lf 1171471) (lf 1135014319756378152) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 9298240003512342544486) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 8117504222524730900500) (lf 14832853203) (lf 14832853203)) (lf 139104664527069)) (node (node (lf 10404369013426501148690) (lf 1135014320964337722) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808194401697964) (lf 1062947928283119636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681093) (lf 990895278289027114) (lf 130307497681093) (lf 130307497681093)) (lf 3416479)) (node (node (lf 125905692565667) (lf 1135032463510175844) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 1112503469786923068) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104127393965) (lf 8707863116264642429008) (lf 139104127393965) (lf 139104127393965)) (lf 3162439)) (node (node (lf 4362477615) (lf 864790096044884020) (lf 4362477615) (lf 4362477615)) (node (lf 1827023) (lf 999877188910399502) (lf 1827023) (lf 1827023)) (lf 8389566565) (lf 13087637528))))))
set_option maxRecDepth 524288 in
private def p27921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc6f882428dff378437f885f122e1c8a42fc6ff1bc20a6442f8611195222744c68925132522766f0829910be184465486ff124a264c44e492587a20f1c03c802b003e189c32183230d4e229c2ce81a11bee0e843db48a7833a08440fa485f90be1bfc6f082f10532228445388e18c4a37b2453c8a70d9614d44ad489d93361ae44b346ff90be238417682f11bc2087414c86ff0052005c49285710322070c0d088990a462272492c8e11bc208742e6891d878e0efc489c3a90819238637f8de1122e217c4928e170b1e238222ec45d0991238648b89250ea2190c48982fd0af208640ed818311c1244e0998e1911c32384367890f0a46244a470c95b0a46257a3a4c4350be91bfe6f0891710be38246f0891718e22474492859511820c3442f82bd11c208ac13f8e0d02ba0cbc71982fd0af208640ed816b030625e430282410e921bfc3b481ff0669386630885710d0d31c66f0891710be0bc445348af804e005c062488d803e005c037485f90be38046388de110be08cc14a861504aa06044578dcb112a223445348af90be378411982950c2a09540c088af114e1ad444a4c719bc2217c11982950c2a09540c2818104ae0f441e783bf0b0a1a342218963826212b242fcde110be245e312829d1bd9242e196859c90bf378442f87230532245c48589670d7239044cd490b9bc2217c39182991215245e6f0885f0e460a644c6890b93260c8c1ab82171c311c8e3918963131a1b3c48b47238e4631c4365890a9c33217c71f88a698e31b34367896292df184470c485f9bc2217c4b78dcb18e211ba6e5c299064608741ab496f90be37840148017124a0a6410e835704e611cc0e183a90b9a15c42bc8190924b24946e5485f9bc200a400b861310be12a4345868d0bc6190c70e896f124a0a644c985710af208740c88e2786ae09cc0e149939c4e1b2c35a89929c3b38746f0496f92ce266c35c8e451319217e309807b1bb237844b7885f0c861a2471e8e431c8b15e44534e43931a1c8c14c8e4186460d5c10b88a69c7b189c70e485f9bc2217c6e58e218c4a387614e863690bf378414c885f1953189431b485f85320f3c1e3807b12ce23e4470884313360b1435c898d043a0d5c190885f099a13040788ca892df184c71e8de112de1a2c34686431c3925be6f086131c7a3884321866d1c8225bc3598963043a077444a4e418d961ad44c9821d03ba22ba710c6131c7a37843448e411c3b388436586b51326087470e4e2192de1acc7104e419bc20a6419183570b7a085c71fc8a10d96225271ec9250c861a24446890b0d9a38864b185791129249671089249c7720dc36088468ea30ca471947038e061d42121c22b048538e63f387969c6f08cc17682930c2a095a71ac6291bed37be6f780e68e7b1f2c39e4e3380f638c611a864d057538be14983569c5b15e43464925924a1b3c4b74e2b8ed6267e3ed87d892d7267c4b786ab12d5267e36086b5133d38a6308868a9c4f258c359896e98e331c40af4e2581d6388e38087dc84b708cc12d4e218d6a1adc4854e0780f608d47034e1f8c861a2270ec9931c3622ba490c2330526095a446c88d1241386e2bc81dc911b1b2c35a86cf124a223448b86430af21a2270cc5710d11385e17682f7111a1b3c44a4e1591aa1b044724e13924225ac361890a92431b0436789209c230bbc4534e0f88860332706c2fb114d379e30885710a1a17a43434c71865e379a623cc47023231c2705c7030edd382617b88a68e3f1f6c38f4e07863a0aca6f3c07b00f2037c6f34e058162039a701c6250c1637dc13486369c03189430782970c6d37fe05d80e89bfb1f9c38e4dfb8f321c6a6fccdf30e3937de271851e9beb1da46f9c7e70e911d4e32686a68e0b1c143a982628e771f6c39d4df18e921bfc38e80e69b3f098c6cf871a9bdf1c7c3ed876a9bdb182431b47c98f961f226f5c5ed04f937a622c814701c51c8e48e86d112cd1c0638087229bcf13140a94de5846a189c32685f49bc708cc12a425984660962403c80f103a1b2440342a9845a0aa26f0c01f002e01b26efc5510acd1e663f787989bbb04c40b04ddb8ef21c663e387188d23120c08342538466094a346c6910bb61a326ecc2350c920ae26ebc23505653756309868e8a2f0c3419e82631b3e1d9a288c5110bba145a539ca5114e61b3453a4dd38c2e14323dbc45d071115263bd85490df71bec3db4dd18f7e373e3ea87769b9b09cc1ab438b86c60e2a6e5c99b12ce1af448e4dc98532057a6e3c079011d37162d58dbe9b871f8439f4dc186b21c1c3b9836d084601f408784b29b7f13cc2b24dbd894236ee3868db98f8e1e926dbc35909f601041b747438df61d0a6dac55907a536ce2e484109b6301041ac836f1b5f05dc6d6c77b0e6f1eac39b4dab890a17d26d4c48907a5369e02081af1b4b13e40ba47cd88ae175c3cd87e70f991dfe3f0877e9b4715442b24da184c61d1c6cfc7ef0ea536760de80709b371cfc3f087069b330f642dd8d9787ea103a389c7e10e2536563f087269b271f0c3d5870e9b231c2c39ac7d50e69363e1fb808e9b1b13d42b24415877a0f14206441388260edc20a4d8b892a180433147af8f621eba6c4c41708ad361e31481a104f93616194864d056d27c6187833c93df27c453e853913dd27c6290852713e129a6290852514d1) (q (ReplayFast.packedGroup 6 0x208c1d38d431d1f0e3c746c03b06b613cc1b78e8b8eee1f54385807c9d0b00840364823904601dc7424e8986de3a1e6e885649d0b0254741cd4300ea13cc1c981f1837a064e2888a610432287203bc3db06c210fc023837480eb01d400a80768317197c250408f8326006c0c5406380f2018c0f8808e9d0318443474e7f8526031273ec47f0be9385e3768e170ddd1ca63f187289cf700b40654e7986c20f541ba4e5197a2050c0ac414f80f212240a78e509a8f351c1d1c3d507451c263f187089cef0d941e94d459a8a195c6a44e759cea046c0908bb49ceb2f140898bd8920301ec4804d85846a36123e3c90d124e1ad448f47a58f4a1f1c3bc4e73807601f2738c29902c139be08781589ca339440834967827e259a325c64b0d4d39b632f856687470e8c2064e6b8d1a077451c4e69819604da733c0591ccb010c03642b7846a0c9c15b4e638bd2157c28f85a29cc308d415b4e5f8cb2197c62042b5846a0ad272ec1dd1385396e11d80ca9cb3048c6bd4e57874e0dd272ac0230319394e01181889ca3008404647a38f461e3a3dec7bd0fc61e3a459cdbf09e622ca727c32f0d4d39366c9807c9c97012c1bd47178faa1c5a724c3d71225391e39387e10ee51e763ed879c9c8b11f42584dfd8abe15742fa409180f202423cbcdfd0f2d390e1d484129c830f5c2064e3f812630ba71ec02f07a538ee35284cc9c671a7c2cf4e178c121a3a70ac6490569384e1b385f48e7f1cfc3f0875c9c2313542504e0d847605e26fac8bb02bd37b66e187ba8ec31f1c3b047118eca1c4267bc43f0959266e22184ac8f471f8c3d1499788fa23ba4b5c07b12cf029c348494780f201640464901814e122408344d18c56189c26848fd8c56189c26345498a920dba47cc13302c11cb63e3872c91df1a7c26648e5808e01ca335c66b0cee17d2467c447018d22ee1a3835304f922ae11c82370065229e6c98566912b1bc42ca86ea910705140a4827c90a7011c1bb47c3806e01f46c985648b271eac3e144cf809a0de2265c4cf0786132a2c6c5930b1a0f4a3a9c62706521d4a353c6270d4d214602383a706f1213603d82b3846a0aca423c2490189210e27c8db0906f09ac13381528f171e2c1da48338eea1e3a416cc051047025468a42b3864e0aca40ec32306ad203e03c889c900b247440283cf077e203c40e84b10e9601ec00b801f004e01e403783a708d638040658ded10462f3c6058c0d0222136441b482380f6025464d8d331a4204442168832903b203c40e88050e960f441e783bf00f6005c00f802700f20554037806d1c4211ac700860b0956032c09b834105de229c2c4882d11060214426481d923a201400b801f004e2074037846b1c02251c06588e5017637b2407c91d117620143a5884312d60c8c1ab880f11560bbc17488e5108e005c013881d018a2142407c91d117620143a5884312d60c8c1ab8017004e1b0444a82ef05d2208c70a80c5101e214605b8dec9087247445d88050e960f3c1df8079132e259c357899b06460d5c70884b11046126460680951a6520b660686571821208e71d8842900b0d344118e07100a23f441483bf078e22ac42981dc905301ec03c882905462f3c04a8c9a905301e45f9809519e9208e1df83c700f2301404a88511a2920161a68e07079e0efc1e3880502aa208c25881d903ba233c4298823002e007c013806d030203146f68113105a0b1c414482390460b2444448cf877e01ec1e38079179e327404a865f19363284429c5c5082120161a683bf00f60f1c03c8805179e025464d88518b7e1042402ce07079e0efc1e38851119e0a8c477880511f21b9436d841111ea13344808409098234d2402ce0710a217e44024851802e007c42982c710a221340ec818100d9201630e8e070d52233c151880501a60a44712862e919f0f3c1df83c700f22fcc09d809519ee33d446784cc927707d40d3859891db1f8c3de48d59bea090a467c6dd08212316238846d0db223063068e209177005c00f829900d90aae11682aa8fdf1d9c3f6c7ef0fd922e623d813b01f122de04e80f88eeb1f8c3ba48b39ba20dba403c0f90fd7365438347d98e221d943be476f812a34e231bc6371bc11d2e03c876e8c6f0cc43a880790b2a383431b88071c261f643f588c48c6f16543a88627053a380431b860d116e22cc70b827f0e9522ce1df83cf0956239446a88cf117222ca45bc3bf079e12ac47e88b711da23bc45cc1ff092a1b2469d480780f2265c4b388c10d921fae0ff876f9826025448e8d388e971d442ca8e0d0c4e0a7470086370bee1834305876f118a251c47281ff066a1dac3ed874b048602ec40e476f80560efc00b837b045a1d44706863d11761dbc3b887eb100e22e449f893b03fe1b2469484f30cc1201e3b787710fd6201c46a86c91b1522ee19c83350d9207fc45d480786621dac3b787db0ee21d2c3f58243048202ec4038d8b0cc213d44ad47d98d861f6270ec7db0e95385e1618e169c3302ec12147578fde1d5a70bc2bd057e239470b88aa8fb30a2c30e85f90c5e1f643ed876b06720af416182cd1196222470bc18103b13836185830d116d382613381c29bef0cac0fa4ded80f231c65dd809518c9264e0c0889892bf31dc08c8c48924b068428f489d863e229a12ac611053208cc176818504a9217e17d85848e47) (ReplayFast.packedGroup 6 0x10c09c8b7b16fe01f400180070072335c0de806d0042037402e8eb7194a05040928e7c9d6f11e407c872d1d2a0ed25bec00b1aa21c1c75b8c6f16fa1f5275ec47901f52df60218d4d16f62dfc5be8ebb821e04646528141027a259c0368e4b069e058275bc7071aa2002c6a687d5023e2df674a8eb6861f0c3c3ea8e6f00fa00ec01c8d4319ae24660de885d874e01d23b8c11f006e01f2187c30f0fa9195609287708a17140c28585f4884f12243db4419885a0dc204fc42708aa027c20c430f801635346a88e95061d0d7e006817486bb194c32b8d5306aa170434f86ec861f07dc38785930e222de45be85650ace17fc32b86551aa60d542e08eb90f160d7c1ae885d1232175c1878e0b06753ae623a84770f6e353a73ec0491cf93ade09c8eb3194a2dec5bf8143028204f46a7896708ee1bdc1ac835b1a86352c023805f073a01c2759cd9508f23acc07c4eb59b2a11e407e8eb3801e1bda758c4791d5f027407e4eab808a3aaa756c1bd044d3aae0de806c9d530d540af49018232047c652890118dd3a9e05381069d4b01b474bc3431d2d38ee2d58d148fa307bc6e34077928e3062005c7d100ee002c6a88b7b16fe38ec68a85af1aa6024c60c814500c6398e45d81609c7701dc0058d5102c20d544cb4e1588f6064a6c4c1cb19f929a674b806c900f0fec1c447e783de1f96201809082db05b4379407796f62dfc03b8c190fa204fc65287d318de399c0318883053237723e8c00b02b11dc605380c6801735440948ca50fca002c1d583e30fa216bc6a9880702721dc46a783ef07d630643f38d4a8fa30eac0948ca5026231bc68a87d118320fbc6a78a690fc704e40c947d1994a1f4c3e8400b8fca35442d5813118de04a465287e31a2a043c6a8813118de00dc3f2807d0e0e3654389870f0e8616940948ca5013a2dec5bf88b91a9e33f42a88d89027205340aa814712ce08940f181cb001602226c4cd5114d31dc44cbc5a71aa5259e0dc81c104f923be1fe87e780ca02323f2c13118de04a465280770fc730643e987e18806251a3edc35b0ded01de03b87d5812634523e9c1390296064c23d8d4e80ef07dc03b47d187c607bc048454986b215223e7c05900dd1f2e2f18e62832700dc0c947b98d5232a23dbc3ff11dd1ec61ff8e3a87f30fe43db436d86b20db21b8c35906e10dbe1ac836e88af188c22b47ab8c463622317c61d0c5d1a6630f86988d2b187c34a46978c3e1a5a1c0c35b07010e161ad83848f3f148c534424184560902122c22b04890e0e1ad83828f2b04944b34783846a38520a7c401029d1dc61ff89968e4b1dc439247658fb61e0a131c7db04c51bf63b286fc8e8b1d943a247398eca1ce2398c7650e611d563f1875481471ec405147898f621e7a3c0c7cb0f011e1e3f387e48eb31f9c3ac47638f561d8a37ac7d50de91bde3f086f68de71f8437945d78fa6175a3c2c7d10bad1e0e3e785d68aaf1ee42ab44198f2a10621dac78707691d563c283b48e2b1e241da46f78f060ed2131c75504c5028e38a80a280271bdc00946fd8dfa004a37cc6f900251bd637a80128de71bcc0094ea3808e0dda428c36110a124963148924899f0d842674dcb8dba372a348c07b0d21042603d8108820b01ec082410b80f6042a086c07b02190e361b1838c870f0d8c1c3408b80f2022a15dc23505750ae611a82b8820f01ec083442186ca10821bac36106e902be11c80ae84af08cc12b451f8c52147a1c4c363071113b61b384ec86f70d841bd437986c20de21bbc36106ed05a611b8168811b01e40464d8f80f2363a231c62b08c5112e1b0844a80c7100c0314ea187ee251a74fc6df122d1bfe35486fe9d1b108c25641938222064a403c10f026231bc01b8193813a201c03e407780ee352c68a8b7f16f6064c0878e9918de04447468ca49d33017c0218e93874201ba73ec27d04960312225c04d07b6112c285837a8e4f0fec1e941e7890239f20c9cb7f16f6079c3938c6f03263a361d0807502b233de0e081b910a7050409e827c8e4f017c6a8804300da01bc0de839d19ae14446a184fb13a608644e04193994a02c40c941eb87b633da0f3c12902623294637819383ce064c1c78d43006e02746a8807509e601f474987c30e0e057c1d987e102721c9c07c41939a86017c6a883a100de01d402284f30325079e63783631aa20e741ed8e9910a501de68a8b7f16f601dc60c807900b23a340878e9d18de0444652813f0d22022c00c80ab03d6079c13e8e9b838201b2746cb7f16f63a6c74e8e8d18dd3a767338777838206e4441877702ad3a367468d509d3735440988c6f1d1b10fc6a184f31d19259e03c89669d3313bc746ccfd1caf15443e14777910601e41a1821104fa0184045407780ee34541aa843f1cae1ddc741c10f02c1395e7418d508eef10fc6a18e8d1aa110fe02383db06c210fc72b407780ee354468a87771d070e3c7414e97869e392a3bbcd43007635441ad84f306de1ddc3ea87bf1b7e3a562a88cfc9d2706f410b821d0a2228c2747c0490319208e09c815880ef01fc6a8882300ed392e02d8e9290470f6c1b0810f087e12d425684830902329434481110c22392c63741f1868607b411240779046301460c8e8f00ee30541c88c1500ea13cc0f84e8f874e3a3c60a4823812a208a749c05d04f93a4674280c69047))) (q (q (ReplayFast.packedGroup 6 0x335c27c836f0ef61df439b871102f201f411d8119018a029c6524077807603cc03b842d06da1dcc6ca8159027204fc73e8ca49deb052c20089469de3100c0318883128d22de23d88b69ddb0e9c6a1803b1dda3454005838f01e62dec5bf8ef119ae06bc27c836f0ef61df439b871102f201f411d8159027e32940888c6f1de7110c0644ef180b201140368eef836e06fc44181589ddb002c775c0590fa3100c3e84ee98ae215f4113400b9832002c3ea4ee78fb20dba2adc55b0be93b960538d4b818a031c30d8de280170e3c1d38d430076352c0058cd709f20dbc3be87111a9a03cc3b8807d18de046465280a71dc7010c06280c7089205841a78de28017002c5bd8b7f0755352e1d38d43007630641d08d4a9dc3027408888b89dbf06240c6850704ad352e6a1838f01e6002c5bd8b7f1a960fb402a815902c204e41a18355069e392c76f8eab19ae33f43b985590b7a1c4c3bf8089070a078c28c859c9dbf01541f6800b07be03cc1e183c5096212b4336842306da1dcc389877f01120e140f185190b7a0ffc353859a9c1b108c1b58e0d01913a3e1b083dd07a5033e74782568193033c00c80c89cef19fc33681e71cee17d23edc13f0fb53b761928782916f044445b4ecb8ab2074c76548cf8096233a6a7c3fd1b8d155e3b2855699fb0e4c28440f399fa03cc60c8059021e2dec5bf8edd1a8600ec03e870f0e0e1cdc6ca840300c6251c3e888830272052c09f8d151a9e329423d819301f231bc0068e67037e369c66b4edd99fa03cc60c8edb80b23b6602383a700dd11764b3806c81e703cc6a5845d0fa93b5e33985f494d319e42c0445d821e002c5bd8b7f0756335c01c8165038e350c03e870f0e161cdc6e7845d16fe2dec00581c71a860eac66b8075071e142627c836e838f011c75c40f3821e002c5bd8b7f06b601540498d15038e350c01d807d0e1e1c1c38587370e861c4c6e785bd0756335c0b28ed70de6353422e81f114d208940f180f3194a01d4092838f0a113696216836c94d32dec5bf834f1c9601d4036838f008614261b6842d18dd11760d68da48757074c53441c7801601541f6835b021e142466b803902ca3b5c6a6807d0e1e1c1c3a187131b2a1bcc1d58c6f024a329423c86f701e6071c04280fa81e701541f681c901e602221d5c10f0016142466b80391a9a01f43868db90b7a156402383dd06c22dec5bf80b1075604dc03d84cf08ba353c251849f0ca613542c08d53074e13fc1aa86ed06ea1a6c7644ed782ca00e402a835b021e04c40948c6f194a027476ac6f31da1142602381d30a1206f47614ed39b863b46383807c9d9f0edc1e2858480c30234030827c9d9b1564765c5bd0b091e2e23d878b0e6203e2764c437088a17d2763c47901f929a602285bd037a07c453482269d8b0e3c0374ec3831a008c0364ec187ba14142c4861306f50dce023844706e53afe309868a9d770f740268509074e0dda6a8cd511cf93ae61ce8eb780be01ba759c69f098d3a562c986f89cfb027408a80f89c7709f406cc0d901ba00ca6d4c14102161e0c2584d898cae16bc2b54d519c8e10625bec02100dd24060b281ca899f0ffc6d4445d88ea11dc1e983ff1a9d0f8e30b850e8757108c1b9c3a706e90d7602f8032861f0f343db414f8aa2059437e878a80ef11e423b8ca5029e353a01ace4b00d9002e6a8800b1a9a00d418783e300ee0d7460c814b1a9e0fac6a580650fa238ea1aec139075a0eac2d283ed07de352c6a78143194a04640c98c6f06e60d743ea4077861e0f8c01a85a50016353422e80770ee231bc1f783731202353a22ecd51006a0c3c0058d4d08ba30643f38e3a88bb0eb41d583ed07de352c6a785ab1a2a24041aec70d1b721c3c2c9835d0ad2128c21184ef09e613d42678d42861f002c6a68b7b16fe0c3c22e877118de2df460c813f194a046403e803900c6335c44181bf1ccd2df60058d4d08ba1dc4637830f006a16945bd8b7f06e6043c08c8ca5028204f405387d50086259c036805d1c9639f41a7899783be089a22ec30f02721c1c5be8c19027e3acc652430f8fc235440058d4d006a169460c830f0ee231bc1b9810f012634544cb835502ad0dce0218b7b16fe01f4049803b007234546a18cd7037a07c403680750042008c725824b031e0dcc065430f9aa23a543868db90e1e164c3838d51001635341878d891a96117437b83591a863adc2b48eb90846128c08f844718dd3ae627784f5099f335c1ce84ce9d6f3544383800b1a9a0c3c6c48d4b08ba1bdc1ac8d43000e00443878737006a158c02f839d008e16ac68a8071035a06f40ba8cd688bb11d423b845d1a9d36266a8800b1a9a1c1c01a835b0dee3ae44cb47db824a3a9a187c3ff07f61f6a01ac00b1a9a0c3c60c8ebb07560eb41f18eb7029604fc6a78ca507d604646a580651b1201f401a803b1a860e740374d89827e329409c870f0e0e1d0c6ca80f9001a371c0f18d889d770c3c60c800b1a9a2dec5bf8eb7027204fc65281191d661c1c03e80350072335c02c806d00c606fc4414eb38016353408c8d511d2a3aca75bc30f0fc230623edcd4f1a9611dc3ed430f801635346a8830f075a0fb41f78d4b1a9e3adc3ea4901821e240275bc35d0ace1f1438887711d3231ba187c7d51aa20c3c5be800b1a9a1dc4637804316f62dfc75d877118de) (ReplayFast.packedGroup 6 0x1f8c0464fdd8342070a7edc8b71a4e3f6604c8d649faf011412381bf03113f5634185f49fa7118428e827c9f9b17d46fe83671e653d861e585a285af0ccc16b4d5f809e3d82261c3fd00ca23bc1c4813908a6130a45bc8b71fa635947e683951abd3f361d08fd49f971e8c25048b79fa6359445b8fcc91f309340538f7e916f3f4c6b28ef51ad623e426b8fcb1ada35a41aa8ddd02c231e445b810f006e1faa47ccfd31aca3bd46b583e70b4a102c3c78729116f3bd46b5805911f2399c63c8fd7027204fc45b8cae9faf057c10a808a8f1b1e342054e558dea1d040e74015802a39527eac8f900e93f4e47c8f589fa30fc41cf8fcf80be0e2a47cc8f90b86359247cc21317162e3447c8fcd812a30aa6c7c0591b1d3f2e26984d51aca172c6b648f980b207040dc888301150b5e32d82d687630d2c47c43af8282055a007c3af001e0ec47e382a30e5e3f263a181ce9f8f0a8c08d80fc815702ac09e81069f8b0a541294fc3849a06227e0c12f069a0c1a7dfc0a5019538f628385010be9122e0238378851b0a340d942b180f6122c1588e3c9f7b0f6434281330b123eee25885070a02079a7dcc55907be3ccc32583d28e2b154415183b50e2a1cb43a180fd001a3d427dbc7bd0ac93ed601d836c8adb0f7c1e6856d09653d7e1f88f5e9f67368470c4dff8776103212fc67b0b0503b61418dfe81cb03b412f80e496f70a14317406780ce2dea7d8c3f107e6118a73dc0491cf606424dbc23d136d1c9e1b187269c7b38f40854faf87e610321bdc3db06f53eb6023837a9ed30fb47b44fab8bc217644418ea09f53027445c4fa78d0a1a0c28649ff826a03224ddc5fb0c5d26e64dc8be509e62fba4dcc4f909ea30aa160c9b9058226dc15f89ba858326e416082c513fd383e0e98f36941b08cc11c8e0e9413027401b8a0781fa1fae3f5807c93fb08cc5068fa7140e0b244db49b9937227f41658a089f4f283416382c51389283611a8233141a27f416889b89f4b3e9450b8a07057e28327d2cfa514120b1c4ff4fa585860b344fe4431897e10c27d1c09301322b127d0c131089a012c0664f9f826619f42574aa99f262aa27cec1af047a05e27cdc4f3072e0dba7ccc5b91e6d3e5e39b81709f2b025460f4f3f9e7e03aa554cb5f012a2aa27c9c09301322b026d6c36f1b5a05e27c8c7370e1e01f27c7c62b0c4a11ba7c6c0db006530467c68d37012a30427c6c099012630ea7c5c44103cd175e38185d69f1312f43d5408980aa0fb40444f87812630927c2c3e918113e0e1e683c31f0318a431385989eff01240624f7d814a03127bdc4f309ea2c9a7bcce4b00e53dde00c801501c503e608c847901f13dd623c84a08eab11dc1f387549ee701541c244af895e0eec25a4f7187ee1032453c8a700f93dbe1a582229edb05340a389669ed704a43484f6980aa0e0a7b3c489028613227b2c047073a1f3a758ceb101820b1c2514e7d88f239f27b1c3a91b313d860f18d8e9ebf0e7c2064f5d869a0582398c7310f4d3d6e1d4806e9eb30ea403a4f5786da1e9424f4f5580860d0c1a5834f1a96392c052845c9ea704fc7504da99b52041a7a8c551039d37c66f882448b1738040c445838b060ef42c54f4f833a070a7a6c7250f653d2e06a828301ce1c6c38e87991be6115c2e882428c8f034c07546458c8a191c1e9431986321a5a0f9c1f3029202427a4c4770e293d1e1eb84109e8b18fc15546018c02126c3314d4f80ca353a7a1c63b0d2d38663008289059a38627a0c5fb01ce3cfe711862e9e7b1ac418883389e770f547514f398d860a2c3178e2b06713cde2ac85869e6b190c3534e1188ee3842799c47d07fe0f4a798c5bd08061672797c4d308153bee77d8ea68bab175422b4f2d8252120c2564eb387fe3aca24ecdb909393cae09281431d4d3ca609f81588ab7162c2c286450ab53b560b28ed49e4f10040a5808c9e4b0d540b04f23887617d2790c355044d1e3637b878c829f027423c814e9e3f16a42a884f50aca3c6439cc7390f89396e04d8e5a9e3b14841c24f1b8e1e1c1c39b877f070a14b429081749e3305940ba478b813a1e2a78bc14b0fcd1246248840a9e2b010427c8da71b5a0dba744c35909e616ac7444f13804201ca788c5590b3d39863248e609e1f059477fc0411dfd3c366d681749e17121c2428ef89e1315442b285930e293c1e02084fb06e13c162a886f6839715440e54f0387421f3a780c05f06c60e841fc4eff99fa36b46d34efd896212b430986450be91bf637e877d06dd3bee193810a9b4b00fc6d24ef989fe14142fa439b87360dd277bcdc31b813bbe01c807c9ddb00e47458cfc9c731c4403e4dc58aa237126a6cee700f9350e09680a702151e6e201808c8863105c22b84311c721e6a326c3290c9a0ad2652c50b1d4531be011818e8eef0d8c3bb4b7f808601ca5bdc06904f91f4e05380430886031a210c4590841133e03d84ce8eef1564393416d8e321c32079c16d018101de09d8192801701dc02c800b01e62dec5bf806f00ea01140218c6f0eee1f4c0458157033a306614c81c28fa704fc3e98ca48fab008c76f4077983201dc3ea4cd78efa1c443b84077801603cc5bd8b7f00ea07040ac816106860d544b380df08e211b43068ca880170e9c6a1803b1dda3534005838f01e62dec5bf807718de010c73381ad1dde)) (q (ReplayFast.packedGroup 6 0x253c078c0d501d502d60fe890f04ce22fc05a82bd058603c205ac267117e07f4487865300a21bb43758635051e09fc14388d910ea067410980b4851f0a3c0fe890f1e7a2602133c1fd121e099c15cc2891025099e0fe890f03fe099a147c05103fa194c375895b1302243c188876705721fb449f8ff908ce12f44a7426780a207f432986eb12b6260448783110c761aa4133893f05720cdc4f8828e857326040fe890f062218ec02886a90ece1da43f687871ff2362c260828f857a0b0c42d884d11e5099e4ad8981121e0c4402886a908ce253c25e833d0fde1a620fec26703fa22fa133c9810c760144354807b00f2203c18f887504ce1b9410a897903ea17e414782790c5e1f5c3f686970d2a0c6c25b8fec84cf0c7c133820d1131099e1e883c700f224ea0fec9810ca6099c4ba81fd05723fd440241fd80a221d40fe83551009099e31d80510dca25e42fc8266854f037c0a9426780a21b944bc86a906321fcc0f2c99f0c5e0a4440940b59326070a028c0510dfe25f40f280b51301079613380510dfe25f46f083cf077e01e4153889d053222fc162880511320ba417788d9115e403c41d89790f72183449f84b3093602f462e81e517890b166f082a70573085c44c42a78ea2099c02886ff12fa378448786c70d8625d44bc86371c02086417f426780a21bfc4be8de104ce2604153890f0d8e25d431b821911310a9e133898100a21bfc6f083d1077e372c2c0900284cf014437f897d016b1abc4ad405180f601e480c80510e9602d415e8267117e07945ee82a3105a23ca133c89900a202d415e81d90e9600a400b8079064a23cc133890f113a0c7c717818e84cf0af480282c311b225f47f18e1b10ea08144ba40f1864a23ca05ac26700f601e41538bdd016a03c441d8133025e31048008bc881e301e403d8bdd002e009c0878ffd0232031c2218c40816b01e403d82a717ba099c44c82ab016a0bbc07888f2855704e40af42a780a2024c3a5426780a21d2c03c8093184101461558267113201440e882a68557099c44c805103a2170c8064267913201440e881f700f6405c0c08875055623cc7ef8dd70572213448782670612176c42d828704ae02c440980d31bdd0aae80c82a300f201ec5ee8095123a32e2028c89900a20af40ef82ab121e401446c8fe310ea0b1447982c312fa15e480d8974858b01ec7f042ab9132014415e81df20320f441df807b00f2083410d80b5117e1604479900b054623645ee82c5010a20ec0aa885a80a32264028890f04360d2c153d01d201902d616d8e0680a301441858311202501460fb889900f2014446c80b510760bd461081df1fc6158443a8287066e1db404a87c90b6e16f44ba40b5816a014446c901911320f3c1df810f05561dac3b4871f0f0e0a9c08c81111aaa266c63942a785ee0b844be88f3054e180449f861b1e7225e414b846704b2204c4a780b105123642155c1f7067502d602888d903ee226403d8cab05ee0b844be88f30c7a0aac3ac87690675014619881f7203222643fb807b00f208ac13f83370ed61d9c70e87570cc22c746558c9117ba075401c816500a232f42a882e31076366c4be85691fe21eec47986f3055602d42e782429b3708ec32986030602090c15080b51ca90b8e17182fb11e63fec4be466183ee09fc19b876b0e3e38743308111048617f43038979127e119c409894f1b230354073466183ee09fc19b87690f0e1db43e4876b1c3a406444c883b0cc206b410c89751b22077c80385610b6d364644c82e305f623cc4be82a70c060904121866300721dc46c88f188cc320ec0fb827f066e1da43c387670fda1dac39d8e1d0662406444c80790cc222fc107901d201a075417182fb11e625f480f82a70c060904121866302ca1dc46cd81caa03f310c04a8d82a03b0efc1e384108cc321d441d81f7203222640f18197044a40742d2901f0cc225f417d857903bd19863018f430cc2260431e875111e5407e2a88e57202a229a80ec0390365406e2a18e0112f1406603c8c03012a247468650178052005c46c818f200a085c4875005857e401280ac6030485404e4798751130120b67038325121e07fc45f482980f220a44165011812a30127f7cfef0ecd34564ba8ff5077e0f1c4ad8411081220a468a500f8d82256a806d0070015402e14990098c2a378a803c079012a3082802c2cd11e63fc44be50039132085c0ee4e958aa2059474a8564a00311e40c94e0f8266383a7ffc6cf16f717f45bd40f181e220ea7fec07b00f22f740888bc8864b01ec1924ffb8c7a0aaa7fcc6b11fef18ec34c4ff58402082410388bf121e203c43a4ff38e02191a7f8c07b05ca37627f7c7ed0d2d3fb60a9885a829f00f40a740fd9b8636540e681c90766003407e4f6d9eda01b27f5cd9102ed3ce62fc8f389c1f19f425842638b7a383a029c2950c32061412c405180a2014c1314def9bde0cf27f4c29704ad3f9e14b860f1bc51d863b0870c9fcb170c7a34fe387a20efc14a818103b2077c6f182190c3218542c04fe19bae0ae413385db1bc5248630d80c312413f7e16c8e069fb7171c33d8586864b0c946eb4f5b8d0a161a40ec29b0db620726b5c04300dd22de0e180748fc73f6c45b8d27012630ac02c87e318f232be0218f5a8fc73f6c45b8d27012630ac7a98caf1dea35ac23d83f700b2) (ReplayFast.packedGroup 6 0x1f4e0fb80130fa602541f847d3802600ec1ac8231045e01541c980950de62e5c399877307b222bc1b78b3309de3b2a09dc03b045e08ac59e8093169604ec0e9808310b62c9209dc0931696004c5c08081161a120c03d83df007604ec3bb8b76825b04b43e9413b8b7a0f7c76684ef06b208c411780550de61dcc1b7838f0722104c0054081802600ec1ac8231045a08bc0408117170223cc5c2813b08f603fc39586f500aa2ddc2e7890f812a002a479c081022e025400583f30612024c5a5408180760d640408ed087e30fc45ca4081846208b41178d950de6020407b43f196c60fc45cb48d989de162245fc483096122ce2418129096120ee09484831d1920160498b628dfb1bf44028ae1150a08a404983ab15d11bf657e801315f6025457985cf15e2015437e4805807608bc1158ae710b6020e01d8359046208b411787331b861bcc04181c88f9304f40ab43f187e20e7c1464787885a2012009c83b0752004a161c03b023e36946ed87868027024c41d803b06b208c41178d9900260b0c3bd87730e6e1bcc02788b309e61f246b58ae90b6e2b82161c83b01263664009803b06b208c411788d90dea1cac43a890f0586017c45f42c39b320fd411488f30b860b0c1de8f8115e20ebc587490f80760e4c37e836d15fa2c64485c423113123ce5ab86fd16d9236602788bf8b3635ac57448b39ad62bf2009c03b023e1e1c0098719009e1de420c84f309f22db42db8b3490eb046443a48af807608bc115885b89f205da0f2c1250282079418e815a909b186428643f986c60fe241dc84d00760d64118822f012a20ec588811910ea1cac38b86f50f0e013c6b58af290770254547809316ba213401d8231045208ac42d83af15e610b406087190ef2106427984f910750ebe0218d6b024a1a5c74b83ae90b72a3c114811f02462bcc5bc8043014e041434b484d90b6024c42648998086195243ac231045a3b1a42dc09507422e3a426c03b06b208c4114822f00aa1bcc3b98095151e2d7437e8cfd10772e8c1d58b2c905b0e4c5a848139216166237ec35b046208bc01d84f307261bf2407ce4b00dd2016118822b006e047c060445d814e042c7538327008602ac22e47f787422dfa3f7c0491f851f26117822b007205da3dcc3dd06e5004e118822f06b21e1c38c80128f0f08c4115842d01811db6096896a8ed300dc08e807c8ecf3a940b04759873a3a8a3a8c3a51e751cee23e84aa820b049c156814102091a5e037805b12ce01d231bc1430c6d198e5d5809515b919865d4809515b518de2448127020d18062648d530b4235241d283d51f5e13246a985a11a920e9479d80471cf2185c75c806f00ea016c7108471086e118a2e7c3d71ebd16862648d530752168461080590992354c7938d591ea632ac23d8ea102720fdc01d8d6b1c8231cc6aa8d5109e6356c1ec8f70851b0f6414645a18992354c1d485a08b6f01146ce45a1812634742648d530b37170c20944c9812a308404c8eeb1a39103e023806c879f399c0df8ef087371e3c205433780b63ec4238432587860232184c3d91b650b8e1ef84ac85c30d9470942c38b86365a15cc35b08ee0fac37b428f89123caa0f5c483025207aa146c5c9081d0a1e023839a84cf3c341b7420f88463ed2102c359116507f62d083c50b3507960538104832f117c264405180a2226205ac291137501460f282bd016a25f402886a9032e243c37186e112ea25e40fe87f3133e150c43a8fe316f623620fec07b016a25f40f282bd1bb20ae4479419780f602d44be81e5057a376447981fd13020c5c02886a9057e23647f1881310ea0a241028e1b0af2083c0fb81df117e0cf40b581970ed61cec1464205816a25f40f282bd00f6376447982bf11b2204c1448fe310ea185419881fd13020c5c02886a912ea08143778635067a095c3b580b10e3e03920fec07b016a25f40f282bd1bb223cc02886a90dae1b4c36a890f12f225d418582bf05c20a2c44c88d90fbe3f8c7058875040a0cf20f2c0b512fa014435482c3121e07940fe89810ea21b4c4798979050e0a2c3b5899f0c5e17f413341fd816a25f414781fd11e50a3e31f80510d520b0c487831103ca3fbc14341e5816a25f4028807b1bb223cc14781e513021b5468a41e58586243c03d80b512fa3764479830b00a21aa431f82e31fde0792171c2e31fea25d2171c0b512fa0a3c70d8898851f0b0c487807b016a25f46ec88f30616014435481f703ca1dac3b3899f0fda0b84147898085c302d44be80510d520f441df86d30daa190c4bc8975051618bc2fb85fd0bf6150c46c893f10ea0a5412b8fe3088616146ea42c58886095a161c05106aa0b1402880b512fa0b0c47986e31a290b1605a897d05e22262161c07b05be376215cc051016a25f436b89810d520c5c147c63f0d2d0a1e18580b512fa0144354833904fe099e46c82f7113107f67f8889883cb01ec05a897d1bb223cc02886a906160ae419b40b580a21aa405a81fd121e1b6c4bc85f904ce0a1c0f287e884cf0f4432983bf016a01440fe890f0dba160415e826711310a1e05a805103fa243c36d89790bf20f4432983bf0dba16044ad875111e618f43548663093220ec44c82ef04cf0d540ee41fd816a1d44479863d00a21aa4161830b12b6204c14483391e721dac3b489790e3e1e1c6c5893f08ce)))) (q (q (q (ReplayFast.packedGroup 6 0x5b45578231045e00ec1ac8129090612c425682d508461d743af87630de6373c387804f06da01f41c7811d1ad62a4216ac22d0456194c33c82d506662b6216bc47f0b92004c1da8aa702da2abc116822b0076048c03e870f0e0e1c2c3b18d950e2e0b5c16988750f0e2b6454b8a910b8a049410489c288ff172400983b5154e026455f416d80260ed45418229045e08ac01d816d158e0f7c342813308fe2afc25884af079a108c7de8589153613bc6d7837082db004c1da8231045e00ec1ac847f157e05b454b88750e561c5c37a8787009e32bc548416d876a004c2e48aa710762a443b8816d0f0d20ee0938a83045208bc0538043020a211c0628e4b049a35ac54d87a9871e3c5223fc5c900260ed404c8aa6876b0ed423f83df0f52026446c84c28ec301f43b082d2898708c4116803b00163bd45ce883b09862c4241dc231045600ec3ca8af310760474060816d00f923661fb8e488fa704a409f8691004202323d4c3b50b922d2c118822d00763bd45b387e1160e130e08b847b140d11fe1da847f079f02642618f5300763bd47508d8f0272078c3d48a850fa60f3c58247eb837e01b23e9c231045a00ec58b8bad08f61fac07f47a98132130c75081491b1e3d4c1fb8afb1511130e116822b00762e5c005812300fa1c3c383870b0ec6365438b82d310ea1e1c1988b1115e604fc092815a88ff0ed42e4803b16962d8c09182c316ba101e7a9840685872d2c091803b0586101e58383cf8fd621d21dac231045a08bc01d8359079e0f7c3428133076a1cbc20383f71c820e3c25884af079a11d423f8481084616241b6877b0ee61cdc6ca86f3009e023409c80ff1b4e1f4a203c3cf0d0a0f7c0998407079e1a141ef81331c8a0ed404c8b9d0e5e2c4423d8059046208b401d813901fe1cb4386807d0e56373c6ca83df007604445798d6b071e37041b783cd11b10ed61e781330d0a0f7c2e48229045e08ac54683b507ee39041c784b1079a16247de84ef1b622c821dac5c9079e1a141ef81331c8a2d9c118822d00762d743978b0708f60ed407f8139080f251c1e184b0876b0f9c1ac872b0e5a1ca46e783b50f5215342c484ef06de0e3c1c8840709862d5a397c1330d0a0f7c45f43cf8e5e172457080990fc22bc41fb8ea11b1e05240f18afb15fa0f3c542c22d045e00ec56e43cf84522c1443a872b0e2e1e1c5428ae715160f3a542c3a915092bf61178a8e95f70164114822f023e046456f8a871ad60e3c7338f15033a2c0c0df80608e5f172457080990fc22bc4118822d162e3bd47508d8f175a04e40f1847b01fe1cbc3a1822d045e07245a34af180762e5c588887502321faa3f0c13f0fc12b86118822f00760d645b18af1160e21d408c84790e56365438b8dcf0dea1e843c3804f15d23c9c5b38ae1025e134c24f8e9908462d5c064890b049a2c82578c2c315c32d741fb840187b216ec20842c3827e23bc5ab80ef07220b0c4a383c308012b7676981c8951f00ec7c88da695132e0408b8b16950b2b84504c0591ad5100658387db15d10246200814b0121248600e80310311088630c8de280c3220c03040dd83de100c2ac89210fa2167c11082230122037419782991b0d260631580df04f922be01d8f91115d17260098eeb13022afc2e483d9045a08bc01d8d991d9a0e3c277836f0ef61d0c5508843153606f411081e3039126060098eeb150608a41d58981153527c61ef8685026639124cdc1330961264e308851293030e5c421c22f0456210a4bec24d011d099e020826692f300f47ce4975850637c24b5c0391da9256e01f8d5080ef11ec03b494f8222282249fc2911e8124ee1f38f48813f0d6c04f401188f23f1a007c011001d211e0218846924307bc798490b808233f2051c2310145106601f8418905b010c7df480586223fe237ec3ed1ee50c5e18b8f4483e7100c0f94421890a1082213c143084d12d6743836e87e30bac490408385da402a040c60b1c41004e040801303aa020a009c013012a2014049808100760d64118822f16c62d7434286fd0266015425a84b10de6108c1e18773081a0e3c7da43c5878a161a041c5bd010200ec0098093012a0fc434288050b0e0f147a38081012a004c4028ecd09de2d041a580831d5a2cb21f8c359046208bc1f88b9700aa0d2c2e486f31d5a1dcc67e8b32900b0f641ef8b96810700ec117822b010605da3e9c22916062a1c71e426387be3d6a09dc34b044d020609d82630dfa098c1ef813b010200ec1b48359046208bc02a86f301261dcc583882d0e7f120c0948e8d1f69033e067808e8dfb024c04a8b570b9e2d72131c13b0026201209dc13b010200ec1ac8231045208bc13181d30e7e1f4c485870f0df2025403e804f021e047449f86fd010622bc5818a8909061172485c0810e6e0f7c2ac88af16062cac03d84830e4d1f4e09d826303a6020401d8359046208bc02a86f30e0e1dcc03e811d0fa61bf242dc3f51e8d1f4e01d839319fa3ed44858b028e7f004c5a38b33010622ba131c13b0fa60f7c04a885b037a24ec49f822d045e08ac2de82630442089c32981e30662072439f82d4927f24fc59f485b812a0f7c49d885b127e020c45785cf165924fe2e78b4090b7216c595493b80760d64118822f00aa1bcc3b98ecd09de23ce1c9836e90b708bc1158b8f09f217246d8838f0825) (ReplayFast.packedGroup 6 0x100c54b8dc691e701f43858dcf0f0b00ec27988f2821304a408444af888612ba051c0a30f092a4609884ae942304c4257815b010603222e4c11f0cae229a0b6c3eb02d9072e5888ef503963a641d087cf11de04fc03a83fd00b20e2c0d081c305320da428888ef0272353c1fe8059071616442e48a9109e628c41048a10952335fc6418e15196d081e6fc80e483972cf402c8b110806371c0f181cb040e1e1c58241cb97260e4c0e54207967a100c4a381451dea3bc4103838f00ea0a742398b2b08e1081e77884f300760dbc3be871100fa043c7388b11152213cc01d836f0efa1c441b4851103b6100c4a3814500c6276c1038b24952301642018dc703c6251c0a281f30f9e01141c7806d1522072c5034b3d962235cc1c98ba7174a016477887eb1a16339c59bc1651e292cd611980ca9667117c7bb4b11872e2c42596c6110a292cae20d84629643110c2394b1f826612ba58ec29304f92bae5b48b091c2a2baa588c099163a2c842018947028a076c031803b06d214442798b11163e0dbc136877d0e2216a4592c07d1462043c73185cc96432c7404c80590fd62c4601d8b1f1de22c4459d4b1f80762c4459c4b1d81322c746688ef51a7a100c4a38cf9027204fc0b28ca108f6064c6348e67035a13e41334b1d81322dbc5b88b1980b21fac7784b179b9e2a1a588c551040b16a4102495b88f2256a587c4231e0d2c361c787cf808a1f3a583c47d0f61072e0e58b60960b2a445af414b82962e845cf8882960736943d28479085a045424f44cb8c56189c2654afd87ce3cba57dc13f1ed52bc609481588fd701143f54ae9825e0d240b047bd8f7a15aa573c31f06ad2b86312847095bf40240644add8aa233d22b4c36f1ba215a23e6cdcf06d910ae0168f7e884b10ac21287cc955f10e455748438886210a56cc6690cea3f32563c1390f512ae625584670dcd2abe05484209543059c2764a9b88b23aca0e5c1cb16892a5e0f188bf19e92a465a181cb8b56072a546c2f5031d2a2e3bd85930ad52a2627d826684a7060414a82f504a52a1e0208508950b08cc11b85e10be214340c74a83808602940634a07837e06dc13e49ff84963dfa45fc5511201072e27985510396001425a48af88f2046c38a41cb9b8a37b40e54875898a1baa421c24d13fd20ee0228f02871b0ff41c647a9813a0a8c07b478787262e423c1c5511e321ce42b4476d801a03023b1c5510d0637b4480412b814e04ac7bf410989060422341c4fb0ac917263e7804503b5079e2e284ad0d06079a2e2c4b11f1612ba2c1c4831a8515b603c8059008a22aa261c233046e064223fc03b02320fdc203cdbb00f90fde23c811909410f3e1a58306871b18a4315806507190f1609f8108876b0f7c2c1856d0b110b5e03e87d906d90b566d28e471cf9037662e811d19fd02460f7809103e6156420185bd0b3e037411185ed06aa1a9a146ccd71b49098e05280e2846313e40b28266845f18a41c6422983aa098a0e4c3b7078905b623d86f6829311e423b8cb481ff08e411a810a802700ec115822f045a004c07f814903ee08a455f816d155e08c403e870f0e861d8c16981ff03922a82118caaf07b2043c0918117023a2b1c54b8a9109061db405380430962050406281610cf238ba0b6c14901fe05b4009822f045600ec0eb8aa1153608c403e8a850e1e07ec7cb423181fe004c0a4816d03ae2a6c1148abf045e08c456385cf1dfe2ae2118c11f02322a4441d8a96845302640a4c01301fe05b455381d3153607545578149158e0f7c4578aaf150608c4114822f00760d640878117023a2a5c54884830eda029c22e83af0282042c027838f0f061bcc6e04149824622ba07fc16d046208b4117803b06b2052414683f701fe0b5c03e810f1c823d1c1c7857905aa12ba07fc28d07ee05241ef816d046208b4117803b06b21f4c7a3857901fe043c03e87071b2a1bcc027808d027203dc58240ff87ee39041c787d3046208b41178359095e12c4211847506da1dcc6ca86f3009e023409c80ff16090b56211836d0ef60b543b942d78e1e1c1c16ac7430de6357c0e4428d82920f7c14682d50132130a16ac28d029208c4116822f00760d6416a83cf05ae01f438787070e861bcc0e4804f03c6100c6e342d7821e047408b83b505ae08a456f8a871d390f3e7758b4a85ab0a340b682d5167a2c7c59b88af151608a4087811d1d3a2b9a1dac11d022e2ba43ca8b0685ab074c59b428d82920f7c0b6822d045e075c342828d0266391404c8b2d173a01641618b1108f6253c57987a91ad50b0e09988be851b0524342816d03aa0f7c1168b5d166e04cc7228b6700b20a34583847b0586253c57442c380b205b40eb81d516420ed46b5428d845a08bc01d8483027e23bc0458b5703c60e4477b81c882930a341e7840705aa0a3416183f71d42363c7a9814903c62bec542440785aa05b40eb828d05860fdc58f8ea11b1e3d4c0a48afb15f90b560b681d705862ccc421838f1b310a3616183f705aa0a34184803b1696048c203428d85860fdc0b68b6303a60a3459983b5871e210a161c2c301321f8457842c385aa3bac5b182c316b90b5e09f87e685ab05b40ea8ae082db004c116822b007617241da8aa702da2abc16a8a97022e01f4387876305a607fc5428aa085ab0ed400985c9154e11fc16b8ac707b2)) (q (ReplayFast.packedGroup 6 0x72a42dc233046e06223f7c3a91f5d1f660f6827c8f9b08cc58e4787809209344be87ef005a059c6e980cc8f0718ac5704741872e1e1a348c12702ad198e09181171965198624683d28823170c20840879dd6021a2d0c47b022e1c522c1c833020515a63d08e108207135c2054087810e0e3c2cd81028a9b1dc43ec8418875b13cc2b542a187de1bda0bace01031d040e043838f168e021c1c7817502060a841d68ba9187a0e4c0e08d7507f6017c7808e9907120e2c6c08c8508c201dc6c38cb9079f0d0c0a0815e875b0a840d6810309e6021c01d83cf001619641d687830ad21efc3e287351b9e1c440bc8f0700fa08f4087854c8ad32da400543ad854207040dc810309e615841b48511010e0eb42d38217043a28c21e7c2a1038206e4081808700760d2c1d683cf132e3c1a1e7c08702060a840dc81c106960eb40d684f30076108c1e787bf0f8a1cd43888f1902f201f408780bd0a9b383462d43cf820613cc1e786530cae2c7c2d38dbf0aa2341a1e7c5a70ad50eb61c78be90726337c1fd805f1e023a641c48b5102bd0a86043838f00e9040e1cb80868037008c00d806e81bb36e4251408782ea00ec043810309e60dbc3bd877d0b261c4403e82a1012a2dc426480dd16ae168206ec03b09e60dbc3be871100fa1dec2c985a7096a15ac2a8865701b90a862798741179204742d041cd837a3d62081c03b09e62db2043c3ad02ea00ec1ac810309e60dbc04a877b0ee61df42c987430e2201f408783cf0542180409185690ca60b242c18551039a36fc0f180870b4a1bdc23a854d0a962ebc5d881bd1d563a5c112454d8cc2198c5bb854c8b0734342648d0e8ad315a42b585510b4a343442d8d0e879f00ec279836f0efa1c4403e810f0ef6164c04a85a70aca15ac2a886530cb2195c1e7800b0b860fd47a38cfe879f074412683ce854307445b3410382ea00ec15084f306de1dec3be85930e2201f408787410c02300c08b81230aa22f7462082050ad2029c2c18691020630f4329854a8e83169c2b2856b0aa219645fa42a1875a05d401d834b03a204bc12683cf05fa194c150874109e60dbc3bd85930ad6169c6014741809215442b484ef032200b40b180cd039e108c3e6874096ef3a5c7554b67849a01240de8e531d55294e09884ae8a970f5c25843ad82ea158401d83690a220eb404a854b09e60dbc3bd877d0b261c4403e8a5306962dc42e183f51e8e2ddc2d38b6696ef2d5c3004b71801604746428b698b4e19642b54a5389e600ec1b789978efa1c445b4454b82ea0eb404a856100762d8c279836f0efa1c4403e810f0a96180408b8123132e294c2e183f51e8e2ebc5d88f5494a719843318f54932f15342e183f5132e3d1c65d804303823b922a6cddd1af9152e1d6803b012a2d8c279836f0efa1c4403e810f0ef6164c2a585a70aca15ac2a686590cae002c2e183f51e8e3e045c18f548df7189c0fe454b875a00ec04a8b6309e60dbc3bd86fb0b2615841b485110b4e15ac32c800b0b86265c52981ad0d86152a5b3c3a914c10eb65b883ac964b2f5c0888bc2875b0eb401d856106d226e41b7877d0e221dec2c9817500fa2c942d285a7187a1804091885b18812c962b58b25187a18042648e5e964b196432b800b183613261fa8fe4875b00ec2b0836913720dbc6e787910efa1c443bd859302ea10142d48b6716e22c9403e83ad09922ef408784d70222394460e4b71807615841b489b916db0dbc3be871106962da6741807c87ef13641fb4b6782ea16a401d856106d226e41b7877b0b262d8c2b2856b0aa22fd432c8c0296c70d2c5aec12f02c10eb62b283ad08152d2e0218b4a96af04740918c8895bf04c42218adf095d2d2e0988e90951713ec5458db6967f196408e88a6964b00ec3be871100fa1dec2c9811d176e2f245e184fb0cb216b42b5497d83a225f2586c34b164922e602f85b682eb2cfc586838f16560d5401d8b4b09e60e5c1c9807502c23aa40d681b90382043c03e870f0e0e1c2c39b8d951b9e0dc4211846d16ae337c3c38175130200340a681411ae222e46584b5780760dc4211846d00ea07040dc81ad1e023a645a88f1902f2316c20c823d00160ec46834b51965e339462a898100ee05046474b0d8b8215841b48b3f071e2cac5a589b9161a0e5c1c98ac1185e017c03a8ea9037207041958981100d2c361c78b2b16960d5401d839717d20584087807d0e1e1cdc5864b4b871e2d1e0de80749683189431386ee967f00ec279836f0efa1c4403e810f1e492cf6094816080cf0fec37886ed0c6a1a8403383891fa60e2a595c5cb08252c960e8822696230a3c5e54b0d844a06b454bcf1917f523e62a88bfa8fa70a8c08b80fd1da11d261e083b908211c9e1b187270b3e3ccc2408e4e87f311043a442d7807612ac2588423021e0b5a095c24d0255072e03e84ef1dcd01965928b11039634dc1fc8c6500ca13cc3e98ccb11f236dc3bd8743152d23e61c78d6a8fa700ec47c8b0d1a990fe65928b11039634dc1fe80650fa60e3c1fc89471a6a04e409f8e1519351f4e279803b06de1df43e98e38964b072c5888d37164a332c695890b0ef61d0c02c8a96964b2c440e58b2491f3043c5958d330232048c64d88f900152cae42187950016045c64d47d3851a044469987d319352c965b08b5f16312c1601d88f2952f) (ReplayFast.packedGroup 6 0x11cc238841b1f62296477a805908c616441c54a59875201d42098213033a294652081f4949f00ec568807c945f28bc50e852f1465292e1d480750826084c0ce8a4111da1f3c0fa4a41863e0cac0af48ed84263d3a465c679096112be6ee8131166a020c25748b9874a3eba22cc47d1d661a7c22c8ad915711d6633d8f98850f1d641f182868ebb0a8c07e875d05a513a60d184e90a3d22ae14180bb04891e1e08b811d17691d563aa8787149e1aec53a47878d721b4452c47558d9a1b2c3598a508e8b012412681908923371c195808c87ef01146378072873b0f7c33c8f98846f0e7445c4235892208dc04a82fd010e08cc11c8ab507ee2b6c54e8aa30b5a08d455886590e8a04740918a931f422b223a2c2fd1bbe1f143a288a7000a00dc7a88a93054622ac54c423585fa15842f685e1046a08cc1a58c4d03a204cc34382fe846f124417e8087046e08cc1aa85c1012a2ad41fb8a9d154601342d4875515321e1c5588c4d03a2043c0978191172e2a4a3c3c23504660a8c08b8a4b14820b346ef88a70f7600146e18f508eab0bf42488a9d0b520fdc5d68c4715922b3457e878f11da1d546ef88a30cbe0744558449185fa05ac04385610be217842d484f50a1e02540288ab507362a4c023835d15760d6c1f283f709221f0c5648111175a2a621fbc55115450e6e02584470f0d0bf6202839b194202545758ad31552216c54e88cb07ee2a1c549877d05fa22ac3888ab116f22a621fbcaa302ca00ec14684f907ee2b22575ceeb013201645bf8ef50736328401d8403128e371c59c813903c62c24119823915d61f4c0218b4d188304bc0624b3582623bca465c39b072e3282455c04316690bf609782fc87372ec41cd809515a50e6e5d883dd194e02541cd837315250e6e5d8804707362aec1ce888d06b90fde56a8c4115610e6e5d88aa310b62a740b2803906b60f941ca83f7153201ec5d68c4711562b24566804f0ee2134c3848f1b07350fde5d8885b153a00e4551823504660274088807d12d61c340278db911560fdc558823d0546232a59ac23304722cd2212cd95084a03f2653cbb1080a2aa2650cca101322d4a650ceeb1923025455a4c898086031217ec23504660d2c0ea82fc988307546204c47891208d411c8c4698e70ffc7194bad82522eb2634c55907be3cca62cceeb00c9313611a82330696074417e43f7846a08cc0ea834b18820bfc17e8ac90ca619ec0938adb07ee2a62623c1430219310611a82330d0a04cc1824b7f846a08e45bf4bb180f22ec247bc2350466082446f82bf11ed3086286819098071cd40b8485b83a606f442d477787be1dda5eec1ef080615642de859c86bb08dc11c836306b92f261b182370472010c1ae4bb180b222aa5d7c0430f0d2eb624180fe97471eec3d08565093e13bc2118378973b0a8c6804b9789de395a000c00100f92e563aa8b8f8f1e2bf2568cad10e152e1602683db06ed124608f80370ee2229c38387090dee1e3c24840d7813a25aa051c0d701452e0e1d38ea29703154427a85a91f6e102a455c361008e22aa5bfc13f011a0f0c0864b79822e3bba5b8c1391c292da602383a70d2d2cf6443816f11352cae2f58688962f00e401b8c5095ab047411e8feb00f9264e1cb83931ae516161b383b90796161c4c9858490b7011442d4ad19b9e0dc2563c111194d040e2d88102943704fc34845838b62160a4decc47022e048c62649b5898a1bba4cbcb170e151fde0868107024e0ad2338c6711fa91ea616f810a8ecf178c6f5421f83be087a22ec9bf136a12fc4de443d8a9a2bd21d7c4f90a990e0e21e80a9018d07360978685095d03ee03e87d305461c3c38380850e86365407bc0f701f600340ddc3b3039d0286050808706d20ea472181cd00ea2cac2888219043a287450d8a0f09f233b436786c914423a7c51140a1814206ec043803b012a002c5d28ba7075e320c1c1811d00fa1c1c3858d951b9e2a1c6738d0b1d563a5c59e815f158e32da1d7c0950016021c01d83af16e235ec03e87070e1636546e7836d0846342c44c8cb70fa60a8c212c0851d790ebe5d38ba516d10e0e6bd828d1905072e02f87f6814306ec043803b06d2307c05083af187e048c03e870b1b9e0dbc0e689b88143021c0dd8c1f15a22b5401d83691876072c383870b0e1236543bf8dcf0f1e0dbc1b689b909e2108c60083af187e0a340918bc71d56013c02f8899186a2f6c1f2801105463ad41c28383014215542908afd08490ebe0438369007606ec60f81cb0e16373c1b789b9180206f41b684230e0e365456b8ad316962f1c08e8eab1d2e057c59e81390f522f6a0e5cad715a601f4087811d0246045c5e38c3f17b61d9c1d7848300d611720ddc997037a072c0dd81cd012a021c641828d076235ea0ddc087132e06f40e581ba96ef0bd40654997810e00ec1a583b116ee265c5434b7799d60a345ae8c5883772f1c14683b1187d06d60dd81b504f904260a082ad02112dc672c800a85570aac16a43b586de0db4277842307692db6710847296d304c45ab8ddc92c711f44b14b678076101e09184070cb6384212fc1d504bd2d5e5bb8f54894b196c2524b51814e2cd609280c48ecf010c3b34b1d813603e23d8c68507be16220a8c1510f6125f6191859e8fb307a43ec478784722cd20e5c1d100760da43c3897d021e))) (q (q (ReplayFast.packedGroup 6 0x194417049e186461a9a3e6c065182101c666884f3198d0056022801500e11e7e63f809918cd13061dc83cb0b110486260831b1fed046e1e08f60822b1e7c4f04097822a046c3e68e750242025c63f47cd9836025c00541219cea044c04b8cb2823701ac6338113193904563e68115012e01ac090811b1889045673a8bbd022a2f423e6c00b0242046c62543bb876e0eec266479b8f3607d20d2c31f034a1f324f1c3b9079212b24dec9e3137a047c56349e5939a35143ed49cd8cb619646b449c586c6147a3cfc79f139a299c29a8a64889f13bc4e2844e93c704744de49e193c2278c53b854114f1278e297852b14f527865318a5f0a5229824e6c5370a7629f24e2c53d0a6a21ea227c87d131e14e44bd43a5874a27bc53d844f14f1265e24d84991279243e48789ed0a4a2792487c5270a7e2992462c8c5121e14b42a28a5e921f23144f0852b13cd231629085390a6e278a229c5870a190fce32f89c486130c241eac0991f0d0c266908095180d067e32f8121085a27320cdc19f033501ae0358ef5180a0c241ea890e861301ac7808d131a220c2400583a907e61fbc2098d9900ea0eec3ed88c508a60e4c0358ef5180a3da43bf875e918b2314263430980d63bd4808406b80d60c246028e6718be01d41c783a90742002c4cb8d12861301ac03a83a9121d01ae50e800b075201ac022830915b629744c08d1294bb18046cc87db07ea390468b868d09aa195c1d18a5d0726344256dca1d00160ea42df8412943b01ac5a78b4d012a2c64602498180be3a4a035c06b13020e846894981930234446628039035a13e4485877b0e6e3c646774981874e01ae50e800b20220c240358d6b18be100c4a384391301258e23b84d312c528761d4806b1ad6317c0378047198a344427c83a9143a344c2e7854d1a2d28766628d1109f236641c981e10a222872035c05f00b601740358adb08c6106c549847295b711c4549c29d038527ae32b8e10932f0f9401b8405132e180476d8ef51a220c2414680650206345c3c783df0e121dd403e8ad10222108c7968c94932f101476d8ef51a220c2414680651a2e19e41ef82d70786120c4a3898196e232524b1c11f006e0e442168f568f0b110c4b1475f8ee61e123aec00b010e3bac04a8c148e970604525419b833600ca169c16505461d7416981fb18061d7a39cc44708e5132e01d81231a9905e603c84031b6905ce03a81c1037205cc0a6814713022b844b3417380ea132c0af8e97068601bc5998966800b05e4002817282d313940b446618bde17a4246458d85223642275c03102d217bc2f484eb0cc1113e29689ea874b0e9422789e90a4627b2227c53d0a6229da1d2c5430a5214d44f343379e321ce46d1408b874a34fc0458ba51a71022e4cb8d3b11b2304c4cb8d3b07ae0e9469f847d07e60cdc694808b18d62dcc3a58b750262258c7228423089e2dfc7a38a9308a6131c32182e10b19265e1d28d3f176a0cdc69489970e16373c7b18c1e932f0cdc69489971ce52a0e0a3814d140d265e1d28d3f011631ac08c828f19451dbe2ac83ff1d1d0e960458c6b074a3a646984439827e251a1d2c3a51a720df425b808b18d6010c1d48f59159a35ac02d8439019638042394439887211242318e2108e10e961d28b9687072cd4221813115060e0c2318e0108dd0f661908356874b022c635805916e62dd42018edb1de2251c6948dc715d204fc01d8cfb03c618043e98ca28117022c69483379db6304c3b782c3874a0cdc3a8408b87b234ec0458ca302520b0c7948c1285870b0c3b7408b858634e45cb82c31a720e5c77a8d3f07b234ec0888b7100b2022c0af8159063e04cc1ab87eb19a61ea64cb8eee85871ea41618d3f07b2307469d47a987b2173c69d42c38586311c6ca84b707b234ec46c8c130f523ea465147a987b234ec1d483d7090604a47968413096202ac03a843515b50b0e1ec8d3b07ae043c08e81110c02328c16184830752058456687a8988f0f6469d8773188e047408885cf0c02328c698872f183d311e383803f00f9307e3c28d4087b3047c216803f07b23a2c6d243d9872e0e4c69c8d3107b23d7a60ec3a916fd053e02a814e976b3c0469843d987b235042798a4e95270e3c1cf8fb5152634c25d2cef5172f02546094337808e39e421b83a300ea3b64040833694970a54804433f833a292a162c29705890cee119829504f9097619f825d0675232e1ef88ca8b0b0d842c2416d86b605b2508c4431421027e23b809e9157029c77d46078c0e22aa5bfc3d71f5d2c5e01d8b1684bf171c12f4b07829a2c1a131c05b04c52df617e8ba481e700f40794b09879a3bf23edc7db00162b9c3ed800b07522c22208c3f508212c263ed800b183e024c20985c31a3522e61c980a08fb73e5404c8eeb1a350c9602c813f064a1f6a32ac04b088e195225fc4bf06110f561ea88b886130c240058b091a323bac04a8c1c96130c24575c09900152b9e1358d8e86130c241358d8f15cd0c2668c83f50612355c0438d4695cf024c60e4adb88c62b6674f847095a30e447da4acd80322df2564c12f02ad2ae608f8dbd0ee12ac65588d6d0b66349a558c5ab0b4e34a254cc1231ddd2a4e3b9877f1ed12a36546818c94eb348c0498c2694b30e4c1464a4b865626022c8c21105322b9a135c3a900ea104c525826b053a) (ReplayFast.packedGroup 6 0x104c07a82b7158e392c76c8070856f0ea42098075001a057c10e8dc91fa226040d08ab480e3158400681590752104c03a815f043a372407a878304d62b9c5638e4b1ad601bc02281db07ea16fc72088c106ae070c17582f3034201c423382b680e3158428881db00e20b0e5128a35145626ac50189f713b2125405d808517890ade2b08511145e01c64dc84f5012601c215ac3a9159a104c46c800d02be056403a8dc9043a1e0c07a8e4b1ad60ad40378045082a006c09b8dcb06ae375c1eb86e30dca1944255851108e2106c22084ed0be90ad67b581270fee0d5c2f585db0dca1144239400d8752104c03a800d0b7e2302006c00d0752166a006c3a90f0601d420980f5056e177c19d80df1f62177420a826b05860ad420680df0752104c07a807515ce3f447808d87054e0a6400642c384e6382215ac2b70bb609ac1d480df0bbe3ec4200878300ea104c07a833b056a076c72084c51fa23a642c78d871f8a16fc14e82990d1a285c7d282c3142a1802262c0df056e177c7d883a900ea09ac20a85dd081b118c49284c50b450ad655d82b48677037c0228a071302053423142b78752104c2df82b6858727ec0ff8a18856f037c1d4841301ea01d4566878304d624741618e2108e6106c7d884010b9e390420689ef08c611441dc8173028605340218d6b140e066c725833b05321f2c0628687025e0adc0f08fa50c02285451e45cf8b9e3a642284ac791b209cc137827704ea057c6fa832311822b1c2ef841b16d92b1e2318fb10999230623688c108e12aee18e832702bd2ad602281c291b30f0c6ff45c58cf609340eb8fc08223171446c8111021e04740058ab519362c5458980b10126058459283491de1146e1d0851b1f9d2ad608e85c511b2002c1d887ee91b31fbc088811d06da3bac04a83b117a1160e2c786ea86db0db43f785c50222025404c8bcf18b210fc64b436d8fde044401b811d021e025404c8bcf00d61a1421f8c971dea327c1f38397163e0584211834d06da160c04547ef823e17140888cb301323274775809517b11716088811f0162043c2e289bd15ce05845ec834b012632722e2c10f07ae0ea40ac88d90fde244c03a816108260f0c190854b054e2b620f3c5c503ce10d433843878c5618a41c34a3f8b7a3cda51dc29d08e115be2b7857b07a5285e17f8fa500d5285651d8a170d56285251dc6b70d6228ea51eca3f14321b0c51e4aa396ee031a3b7cf0b0edd2a761498299031d1d160eb874494f30e4c53c4a878cce19cc1704a858a7a247a340c66f0d020b8253ec5bb0b0d095e30a82568e33027423c842d1b4a1dcc3bc8d950e3236e47584a7b89f23c6253cc5511d11299e23e8e0e840b0e5c10242a188ee0a8228ec3a702e501a6034851d0715127623b8d890cae135424e87c08b6f017c1d085b6946715447364a1d8076046423c8f5693b7388c5bd47f5853632a23c4c3230c951d461958e3a8b87180c16682408a8f0a5c30780cf1fcd12d63038df901d90e96023819b11c90e7e3c487f48737183c7f442b382020aca1aec60f052e0962070c0e11f190b9e17686e106ad03a66fd80e884cf0b9c7304237825e0c0211ac5131d9d052e0a5823706b9052e0a581cf01e608d417e823716fa216c2ac8b43165e05947808b2f07fe03d42f885e104e20994289851f0e8213e42cc82670d3e06b465483a4846b021c0e7414b846e073c775823506ba021c17e8b9f15822cbc27c814b15ea03fc5d7810f0846293a0a5c0770a9a052a1aec1cf1dd603cc6488b86846b03cc0e7885b037a011454240f3839e00161cd8eeb000a08d417e4005846e3b64027804713020e9c03a81ad168e10fc57a8b99165e2e4408f835b06ba2c4c002834b001b049c0b04005887e2e6408f803700163bbc11e870f0e0e1c2c39b871702e2001400684ef01e6108c428435d95ea2cbc5c8809d06b625ac5a1428789de001211cc69f1c2d073e0e7823781ea390a0e7cb5f05fa158450e8aa882972c4c5d68b9881ff08cc11c8c8881eb08cc11c814b01ea170c07f8b6f01262b4c6c78bb11d423d4c77a8b4903c62e2c09c8b1b176600ec3e98e150fb6299c57f40ff81ea16fc2e185a501fe08dc1ae81cf008a0b0c143839f1d6d0a1e2a8828716a62d6401d84f3072612d2143c547050e024c55a428787260a1a2a3c09315750a1e2a8828686bb2b9c07a428780763a2211bc5c31672024c5738aa2839f2a740498b2281ff09942f080f50b7e32a42e1814b0b4a17c40b5850f0ea2076c0b58f7b04ca09c40e180ff13b606bc59c40ff8aa203fc2b281e30f76370c45f40ff84ca09c40b581c30aca28cc4ed89f70f7e07ec6e78b530a8e2a1a07ac14b0b4a2df452e8a79155208d45608b430aa2021c5c38047046e2e441ad805507da246459784f5007205942b28e950f761f146e186f70e22073c23a80f500fa2c4c08780fe846f17c411b8287077e0d7211ac095046a021c1ca8ab5038e2aea53cceeb143929767c9809914b9052e1388265046608e42b085bd0b760bf4554840300b22ec45a18dc7011a2e1c0f18139007610e40a58b131c2a1f4c57a800b14cf010c6204a659222247c531c5231229297e1c982aa94bb31645d88b86829f0d6c1f6814e943b31645d88b5287470fd41d149ef898a0cbc06f86a70bd6118a4f6c36506c20ee4258845093cf)) (q (ReplayFast.packedGroup 6 0x2582260c433144a0d8401283c10b2a371c2dd830888670914512873307960d9c1b083c106c621e426085b316a610cc5918269053618cc28f82e10b32245432186c7131110ce1b08a250e6613042d98b5310f209141b383630a8629dc53e868115ce1c0c492844f08662442381c9870a6a25ca2a1c733098216cc4358879048a0d9c1b1870304d20a6428f8543130d21ae1e5836707820d8c499470386c228945a9873306ae1a0455a455b818a1fba260c24506ce00740128363130a24940364245848a156c38184c10e66091443c855b0e06207428c8a2507960d841e0886b0b6616c42948b531a42247c4bd88130b3a0a641ab819d148e060c0e1486b848a156c381881d0a3228944bb891b053221ac1e583b90782161c0c181c3033a167243cc3cb07823e02435c57d1149207643c8921131d1c0e59185850536246c296886c8ab7091439987030c4a380458d8b230b0a18cc2ad87b5103a14b436388770afa21fa40ec7b512ee15f44c886c912c91ed6290852710f51c0e12284330983148c290898e88670cc45128733086613022c2c29d164513061b08365131e29dc4bd85b314fa15f45a98b550b0910ce39986cd0d9e2592140c6270c860b82122cadb048a0a0426089170ff9091656d87330af221ac14084330302075c2bc8a25001a2074122899911c60b3427ecaeb00d5091640e857915b61ccc12284e192fe1b244ae4245850238842fb881d144a003421981810af205ac2b08361004a0f0427084fd0f6a1c0c5ac82448b8709fc2e142459c4218342fb8733154609fc2e18245129202ec40f481d8a320a0421981d710de06040b58adb123e2444270881c90df16446e5811a903b28942b083cb078238842fb860d09fa1ed4381886f103a16442d1486f919a241c3038808886716ec219486b8a462574360897e8ffb22a4291889a886728941408adb08661ccc1b0802507821ff4291886b123e0c246e38595133a1ac44cc8579115121ae512836110d51ff6512873306c225ec3fe891110d70a640e1806306111ff6361897f0af2226a219ca250502003414e88ed16bd0a0656d8b4f0af21ff429385310a6625fc4bd892b1c0211ac46d89410502180c2348951086620523fec031003a21dc292852310de21f42358e01031e21ac438887f07920ee41b0801d005e12ac439892f0ffa125405d8c76969f2b6c44d852710cd2b6e28c8575169e162c56d4b6d81763142219c0bb08652d662ca8b5896bf0d8401283c116b3371c1844b4f810215c42ba8733169b22b44548b498d82225a56ccad910fd162e1b38361006200742c5860b0a252d0e00e8b39804a01b2599c031003a3804595c08103112486298887a8ab70ee41b3836106ca2484289855a96470f2c1dc88e11952182c2c04b1b84ca17846544ae787960ee41b3802b078239dc3218e2895c302546114ad395a6262256dc8a9113e14c44334ad990da1b0c43e4ad3930e1b0c48a4ac78d9225a253bca771322263c361891a957700941e0820d1b8d2ad655a896912da1afc4b24ab5956a26443658998956b1b14360898e9547235c35e88e894fb29f435d86cd133929f649386b3123d29de53b89230d7e247a53bc6cd0d8e2662530c6cd12d116162c286431c79291e1e583b90d0229f2521c2a301ed28f600e802500dd21e6294852d10f9150e2a18878946b18540c74a2f847a36b2515c97710ee150c4bd4a17911e27ee15f888684f718a413b827b0c4e07d42d147d18ffe209405b88868e6727ec045873306c23bac616800d012a359a399ca1713f6052c04580250fa202841e083cb0b7a3e041b3801d004a0d8c03683ab124a1cca512c36307960d9c00e8025078201b475589250b7a1cce2ce820b0b090b4e151816505a6080c0ff817101fa1cca50cc4b708c5285e00e80251d8928560498c3c93f700341b089fb0132359a4fdc00d06c602640498d7517562ea461e83931632343459b8ce88e33044c38c44a39b76128a38cc03f0e3127de308850c93d3047477749dd80f6120c3bb45df8bbe2caa4eccf4d01c926ae0228980894b1364252410387ce040a4afc5b101151fbe3f7895e931b0b0c71a859888430fe421045458a8a277c29589dc8a8b15142998a36926709cc28f88128edf1dbc1ee83768d4b291c2948a4289cf147c27386a507fe167a497c0cb15463f9a487c90f14c227a42998a768a77014429d85370a6a24ca29dc92f0a76263248ec05f0352147a46cc6430c121b4c34448d5897a1fb43cc8ff704c23e22460c4a91d7d1fde05d84008f97192434747978c1614323a5c8c70d86230a391c5f91e7218bc1308e2484bb235412e4433882e36443cb84328c0317e4360862e8bfb31940988d328bbb1b843fa43d781aa0f5a2e7c57d1d0116fe06a84b484cf040419382668b37181412044ed85ee1d2a262c1ff061a0cf220ac299042e0d5a206c60d0fe91006141901487eb02f405c880287af17f4391433b85260ba41ab42c38b32069c2cf42b78d3e170475984690ddd0ad61ee837484d713a428f8367006501c66b484f519b900367b183a900ea00346e4841302be08743c180f5056e2b1c725806f008a070c0d080711db235ac0ac826b15ce14443f181db056a04cc1a682eb05e623041eb846706760b0a1ebc7e30a2228bc19dc9b909f2024c668407187521e0c03a800d1b92) (ReplayFast.packedGroup 6 0xd94312856712ba1b4435e897711c2260a270c2410e66138412283610a210906122836104821444208836706c624443408747124623ac43689251d3e2992475c41112221d1c49183610d0203d4120807110620d9c1b288eb05f627343388b3d165123ae2088a8506c2090420887471246243448988cd02de335412286090d12192447581df142d244e20882450e6618547f38689123e190c35a89268e8f1a04208888f1226247c3a3897c9227104412283610d021f8c44787330cb20904038883107720f04495886d0432244c2e6492b82660d8466a8fe702de2332340c83108220914399891b0d02248c208892a8d03243435c86cb124e247c12788d8848320c40188241003a1a04546841100e20f241dc89cd03220bec4ba891f13ef388430684aa939b0bd4447468188220904488888f0d02247c4ba818112fb14f4436497592220d9c018801d06c6063c4928a628d031a04120807107920ee4018801d095618341628e21031d24ae399891b0d8a2432340c24108220914399890d0d02246c35c86cb124e236448f468188222444018801d0d02247c48b81748d03104439986b5124e163c531424180e209141b3836113ee09141b083c907720d9c6e984aa80e320c4120841100e2248c122868d049f0bec4474071882209143998361049e144448880710cae1f8c48d85210a72150a127c24f0e66104443b891e849f0d8412283670f2e1ccc1228361049e27947008411006200744888a8d032206b410c85430b9a14941d48904849f1ccc122836113ca3804208891b048a0d84018801d15620744599819084831ccc12086c70d92259441883610e66091412089e5049e0bd4340892b03a204bc3638031003a00941e087e30cae340c63b8a751cae371c277818f053a38840ce8fab0b991a06340873292571ccc36486c712ca09142b387330d920d843f1865700e225723a3c2450432113a127c7330d8e09141b0824f1256159c45287e30cae337427a889a849f0d84399824513ca00c400e8747049e2a323a3c031003a24ac040874692571ccc3e0c6c31151090641882410f82091434682fb0e66219e45486cf112d1f0612087c0909709141b38361006200740c6884d03111f0649587328c0b29dc5a182f5062f08640f042419062090418b87570c0a0bd47f346058eae239c3028e21048a159c4bf8361003a00bc3068949103e1f0449780bb09ea31e2302c8e7048a159c4bf860510fe05bc1b08365103e1f04233860d08a2255c05880d512e91f0640f8361003a00bc4a4892f16d9159e1b383610acd1d5e122836706c21e5c018801d1c02063c4b687330da21af44c889a11c4208643068595118e25244738361003a00bc40f80cb017607fc63047479c0206422b3c60b0a290c5e456824190620914399868d0c121a1c32482fb109625f44e6889b05f20bec44386bb05f20bec018801d0c1225f40c882bd06c209fc3028a35114a222c74f8867167a337466082410aa21d1c2b387570f820c5c6dc8f74946b0d843f188a4939b20c4122868d05f618243438643116125f61b383610a19212e30482450d0e1a3417d86430e661af4458483188220914399883112fa273442288390d921af4424884b0c12190c34349cd882220c44e6873293db11e455c497d882220c4399897d108a2736367883892fb1044418886b048a1ccc1b383650c4a20e436886bd1082212c470c0f50ce22362435c3c9077212c240ec6b5131d1d761e4860d13d9156e018801d0c2228d22a5c3cb0782132618f897c882b158c44d4411848a1ccc1e4802f08221054264834b0b9a20743ae82e905b60bc408583c90a960d8400e802f0ab6212442286c110711d763998411082a09142648b4d11520d9c1b1886b124a093c3ae486b86ce0d8444f87fd1f4e379a40ec2ef05e62d323aec8670a7a226a264c4c9114a1044122836106962ac2264c41508221ccc1788ab48967007401780c4882b1044122873307920ee41b0801d005e38043fa829b11c2183420a82ef05b612cc08580cd0fde13243a48a2b1081132620a82450436113e00685cc882b38043fa860b006200740c8829b11c209143998361115a226c20a88a50e9228aa20ac7f50c1a0a6c47082450e660f241dc83610fc6195c2558070882310445a1836706c6249443744118e6609141b0844f145610541dc8410889f105412283610782229410b820d0992113c3ed89910eba3d1c6a244c9882a229455d820d042e09143998361089e264432c89cd185613243dac0951ac9113e1e583c10b3e190c46c86890c22113a20ac24506c22ac4452824506c22ac41b383630c66147c4c287b510d610523dac7b5103a25dc30587f49457169c2d88d64944b21fc49a853f12fd113e2278a2a849f0d9c1b08031003a1444286824f03111aae5128a4712e21aac4b64a478d6a1b044d04a259332267435789689317184c228497380162e7465649518d62268435e896c8d631b24358897086530ca471849338d0224ae4cc86cf12d9248643986d10d7a21ec2ca888091b72674358899890f30bf45c348778d822432340c6c3158d18ce1348dcc8b670d9c1b1898b124a22022a1c36706c62454492886c898306b45a1443386ce0d8c4b9892510ed0916122801d06ce0d8c4928b38848b10cc12284c10af2227a260c2450e662624260898b0d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x7e455a427781da247c074899d0e6600740128ab504ee0af417242778e6603b448f80e9133a238c55a801d004a09dc40d8401016e211417082e59b9601b2170c2ef11510b2e1918e3084ef206c074899d06c609dc06980d510c227bc4aa42778e9e1c04471822b850603aa074c7330d2603a435541f9843622a20d9c3cb079209dc18e89e681d31ccc07481b30d5a1abc4b241b393221ae44b640e9836607e4235881f08d225b4700894912ae239c25e80d501760a0c07487aa83f30ac40d982e1126906ce15887330d5e257431d87330d5e187c03885ff147a11ac40884691c0224f44a688d7082e08ac27c84f10bae181a076c733066203b434981f881db1e5c165836301da020470182b110fe2624296899081db1ccc0d982cb1342163c4c486211c02239c115827f05c224d4235894908d2255c40f859501aa231c076830d0332367a170c97f00e20e3c1b589490c1a388451242cb8e660b2c4a8859503650b2e3cb82e10e661b241b3836312a222f44f7830d129a188c1658e011c42249446b860d12c208ac13f893d0332204406a8fb285971ccc0d982cb12a10b863cb87330d9225440d988bd10b20b84165c2e512ba0ac615882ca85cb21cc2c7852712c10b8618687330d920d9c1b18e011c42249446b860d12c208ac13f893d0c4206644088e1901a63682165c0810b150ac62ba86ba817b235c05e893c848b0fd446880b71015061e4a180bd11bd01c63998411030e01c40fcc951124e248c357890c831f181449386b9123501c6158818f0c4a0d9c1b28747031e18240fc8071021e09141e48361005e1a24324810b022231b408b8c488563063c30481f900e2043c12283cb07720d841e0868d0d0e0ac43f741f985ca0bd20c3c18f1c0201c4087801d005e031420882cb03f22334491818f00e2043c122873306ce0d841b2886b13ca0c046f2860d120e126c0c342cb831e01c408782450e660d8400e86090c860a04343823301ea2e2c506814b15de16bc17041f983f201c408782e5003a00bc062886b048a1ccc1b086c705961f8c63c82e191be02dc40c42cb80e20b3c1b082e11a8907e6038810f05ca007401780c508220ee41b0881f11ce02dc1658c6d06021d4c31b8e4503f10b96700818e836723844c886d112d9063e39982e512660b9403881b3031e1cca0d9c2e509c2125c0d944e18f2e0b962088733123e1384208891f0b86091439982e505021844488853d0a46150a24bc49705e9170e39984110a6321f43e344e190ee248a24bc4110e6608cc30a8281092e249c35a890c892f08cc30a828110f90bd6038810f09650b961b080f51716246c120c5af029506ce399836706c20d9436786b70d9a06cc309845110fa2594313864301ea0fe20d9c1b304810b86038810f079200bc0fc810b055b18dc3a9424180e20d843f782450d1a01c408783c9005e042c15682e50c6e3cd445841f986c21fba0d9c071021e278a0c7c10f07920ee41b0801d005e21f44b486270c86138407a82e10c26185425680cd128a238c24b8187817a31da038c18700e20bd40b5824108220914399836706c2063c286861114ee14c4471899911b609fc2e1858f0b2a1d34569874b0e7a06cc56c8183115106ce0cc81f9036514c612283610e6601c4208818f06ce14343088a7704820bd436186b7115a26840c1858f15b214c4569418f830e01c417a82410e6600c400e818f0f821b3c1b38363124a220434047c1830e0bd4018801d0322063c03882411062091439987c105f625a4270821903b91f0603888ea8f2f24cc399418780e209044188411048a1ccc2b38a770f2e2b640c386c311b6163c56987c10a4e25ea3e0c36706c221320c3c73300e2104412288310482159c3cb8ad905ea266442581870a7a25fa3cbc2450e6601c441882410ace0bd40c087c1115901c617a824500620074038875782ea1aee1b383610f2d181648986d10d7625c2038ce010e6601c412081ad10f60bd418b88e10ead01c603883c907723a7c4fb431780620074595819085eb01c4418831705ea3f9c09a835c85eb0c5c12088310822091439982f50d86159c30288ac8acf1ccc17c88fa85eb0c5c41882f50acd23ee30a8e1f10f90bd617a88a88acf0c5c0388831168604c47e243178ace0c5c475c7331266090218bc56704821ccc18b85ed89c229844b244e18da21b3c4c743178e6609042b3883100e221f431384a909c209141b3836501ea19c447586cf11c623ec0b785ed062e22a247dc87d07720d8466a82bf11f63cb46c248eb92d223ac29e887291d70d9c1b189251103148c4b0487d90fa25c435b896890fb1b3c35e899c8bdb21cc367887c8acf090412287330ace18242f688eb11b2388443986bd110121ee1208733122e21ea489c9950d7a259243dc87b0da221ca475c62500e20d9c1b28747963619c22f6c5670c1220c403884e109de0904122873306c21d1c2f68b270d120bec59e47478c1218941b3836106ca19c417088d90c922a8c0b78cd5057e23c4358c6bd1205159e27084ef0d621d1c512856700e11d1e03883c9077211ac25546b189c20904038873307920ee43a388e10d6212ac293853f0b1e11ac49648e18d921b1c4b2474784821ccc364807110e6159e1e483b913ed13861208071048a1ccc270836706c2159c596868192ba1b3c4bd456786ce) (q (ReplayFast.packedGroup 6 0x1f5c3ee87ed0e0203ac1308f42859b02f435481ad06ca0d8c16686e50dba26744b885b3059e208414886010fba1c043d780eb01e203444ac846508c6252c25b849509b90b3e2978936859b0b841678927059a06741098df702bd0b3600e802500de232405e86a910420a2416684c5133a1dac234871f01e22562167c0bd0d521b642ca82cf123e20242fc82910c5e1f7438080f10c8e242410b8854859f02f435482cd1186206c0ff830d05120cf43b5871f01e2191c4aa821710c10b3605e86a9051617e431787dd0fbe1c0470584c510021c8c07282cf059a02c4442882704a622d2170c2e1078200946e38595078200946e3819d092202f407a86eb0c4a0a7403042e1878200946e3808d017a1aa407a82990dca1b7419f899d12b217e4410829101aa3cfa16ece2b0679097660383911815085e076836506c6037c43a846284272d0c0de821281db03b405e8922842700745a1821704260f040128dc700de0f2c10c83b906c20e3c12e82dd0b1222b405e85cb113626e405080950fc613d466d425d843208741b38363124a0d8444f825d1246266407685230b8e14444bf425d8b8202f210bcb4307960ee41b3836106c6249417782e1037a085c4c48703130e205c35f8300842f07dc1e583b906ce0d8429485211332206c4bd80bd0a22144c35485870bee185c30c8217128a238c12e891e85c32d0c0de8b4305ea0b8417783cb077216041b18367124a06b4173831684bb0a2412e42ef85c20d8c1b38b43124a0f2c1dc898505de263c17a858112ee149418bceeb01410bd61e583b906ce0d8416e860b0306114a177c991017a1aa41b18367168624944c283cb07720d842918977037a0bd2170c36306ce2d0c49283cb07720d8403886a9037a0b844c8898505de263c291897705eb144428988190b0e1864148821711be0bd448d42ef86c60d9c5a1892505c226144c881bd00e21aa40fb801d005e0b744bb85250bfe24c423588191286229410b892f12360d7414488df04bb0b3405d825c85c33bac5a181bd06c60d9c49283cb07720d8417785290a420cc416e8581062e0b943a482e0862f0f2c1e0831686630d8c1b3892507960ee41b083c112f614442c3831784161672177cb4306c60d9c49281bd00e21aa41e583b906c2262440b82ef0e06261c180c5110a260a442c38619042e237448a82f5859a1c8a177cb4306c60d9c49281bd035a26241e583b905ba160421985630e920d846b2840912c10b9e29585410a6e261c16e843285cb22b420a88a485c31ed461542dd8c160d9c1b0851285b700f456a42d981fe2d5a168c6af11a90b1e14b82e6858b07547ed42ad94ba052a142c3a70e7109d630d82c4842b03d447b420d80760dba090c6af024107e61fd851a836718242ee406987f601a205ec653017906ae1fd872680cf2d040334197806e2cfa0c3c0370b9105d61de8b08820f216c1d540e386ce0d8c49240bd820e38040768107017a243446687330d8a246c158891100e22024071890706d62414234890909f216fa071c2b1122218342358e21120a14fc43640bd820e03a41e4836507820d8c05e827504de0c8c190831d03660d044b8890310ca1334307846311d2256416384be817b038c083829b06ae063400e802f02ea061c177833b018a0bbc083875d05b6063415e80e300e2113c2b081d7017a065c415882f106a180c31e84950cca1fa470e87f70ff1065e24c8363048a31f462b8c5d1e1e319a05ec75d056201c44ae8839127a02f44cb836b0f3e0ea4494418d87920ee44cd4187820e0ac403880250782061c087815505d604bc0468897110e226c3ff884f0c06034c0c68891017612541b58363007601f4383877f08622f147b48c7c831b0d841b2860d08a1061e0748107030e38041824187805e22c415682ca82eb05d439988970d8a22920bac0e3020e0a6c1ab83c907720bbc19d84b109661d7414d80710e661fd4591860b02ea1b14420818712ee265c2798c8682eb259441c80bd12ba265c2b18c86821b0f241e08147032d038e071810707960ee41e08363021a08342ce8e030b02041c1b180e307960f04086820d0b3a380c0188217069600740ba81de821b04340838e01062d04361a5810701d20f240178fe7116219340c68155021a10341e483b9003a00bc168418d869603a41dc81071fce22c432683c9096212cc0fc40e383ee052c1a58343020e0a6c31280e907920ee4018801d004a00bc158821b042a08740c68547050a0554458858f0c9a06ac086827d01c6119c168c0cb095604da142c3c90772007401784b11a9607e432688b083f30f24017810b137a2092083c733020e0a140fc42c9843a2d0a142c01d004a2ad410e806c83f31ccc0fc86c101da2432083c73303f21b040768107121909de30e829101d61c6c3cc85d50e09041e39981f90d820f2401283c1005e041c13b86ab156a20e40aa8859011a04342ca88f1117a02141428bcf17e60a8c44b82ef00d50a160fd889710e60bbc6e542778e661aac41c82dd0c99041e39981f90d820f24017810f04ee0b2435588d705a20a1408382ca85930c7414982d906ad09de39981f90d8223c413b87330d560b2439981f90d820c8c19d88d71cde0a16142836313de20441eb894c84ef1ccc5a481f981d203b448f899d064609dc0fc833b115107e6076891f0e66) (ReplayFast.packedGroup 6 0x2e407482f30366250c4ca822b8c8623020d9c73302aa02e417980e908121b2c0d98725045a190c460880b10ae034c115422d9296219441086130236034c1418e04836703a405c87b3045a06cc4ce422d85e6190c1918f35118212dc4a284db0c12123c345410b81721b8c39982f301d2042c30986110c1224f44a089450d6a252c6e5853d10e1042e05c86e30e6603d407482810216046c49e894b0d6a25140cace9f1685046e1b0836509521142085c0b90dc6009417980e9006200740988e2d0d1a15c4085819100da02e43718299043a389a085c0c3112104061b3836515c62b9433840e987960d9c1e08363032a1aa45a1811b0202084407441018a960a6405c83c9004a00bc1ab82f305be042c080819d113a1e6c793814505c2278405e411b81722d0c74f821d06ce0d8c49280f5032a1aa42118025045a0a04437811b0682067444e879b1e4e037e06f846e848700946b5422d8d521764116821d06ce0d8c49280f505320f04437811b06820674121422d8172184474f836706c624946e582f104271ff444f419581721ccc37186d7017906367d18aad012a2d82090c7cd1a4d043604a8be081db00ec6a640e3998e322c6668b03189d02f61e5801d005600941e0802f06c60b0c135859881732d0c1e583c1017203b405e8213032a04340c1812101c61b6c2cc412186ce0d8c0c68925024106361b38363131e24940c6410d821a08b407680bd01720b9417a82610dcd065611680ed017a043405c819505ca0bd437482618b2e227c45285291151065610980b907960f040c180e30b3203b405e869b01720434076822d059602f41488561032a0d9c1b28631055a17d2109c0b9045a1584109836103b61444172422d817203b405e8261045a0a74378422d821a0674109822d03850986116810d033a084c60c422d832a04340ce80b904260f2c1dc82610306161c116829906c209dc608422d877202e41e582610306161c0ca80ed017a04340ce8213052230440df822c84c302e407680bd04c20a441e583b90b020654086819d04260f0416580e3053a204c11681f4859702f4374859703010a4631286270dd109de0328b8d0459098614c83cb01720ee42c08195021a06741e08f81113a08b65be80250782220c046419581721d220c0c12103010636090818d130906060ca89848243060438140ed81721d2405c8991021a08b42cb8989042603b4104892302420a641e083cb1f021b6c2c2873316363bc42d78c10845b043405c83c1079606741b38363045903b605c810d033a0f2c1b383c106c603b4116c51f0b3103b6086859713120cb4109814b01720f041e58f811322067411680ed0532090e03081f4845b052c1b383650d3617d43188120842f0d9c4e2419980ca35920cac98f031b148c4bb41818a4214a44bd41218a522662086c0b902030f2c1b383c106c603a6492859c81cb025460440b98202207c0808a3d0172255c07280e913320d9c1b189251312035408680ed12461aa40908595118d04861488621033207fc26285170ed6174c4cf8120821b03946e583230532040451e80b912ae03a44cc80d50c4e0d9c1b18925131203d41e0846f031a060425b8f67021a0b2c13e859511fe0654463831304ed060636e829101aa18841b0836513c21d4c2ed859511fe1144463822d062602c40cc8d9f0b1903a623586d91292207c0768e010fea372c47385db057a02ec4f084b71e95039608080b912ae28f407a836706ca268407486a901ca248c188818113321894235863112da252440f85f5097a035431c87ab073e1a620c0c9a101d218b437540e58202268407480b912ae1b944b68999103e12f407486a9052203c406a871b0e4a1e643ef84570ba2048205cca3d020211a4232881f1332252414881810d561ccc05a86eb0fba1c0432380e510c602e40aa88488303040451e881f08d2266414884651292060435486dd016a085c3ee8ff310c506060808a3d08d2207c23289490302239c1b180ed13de372c1758158830326642fd829112da02ec072871d0e4a37cc3ef824313763ffc15e86ab1b96248a06fc36506c6037c2314121852218ba080c0bd06ce03d410983cb07920d941e082cd0d26048451e82610dd6057c0b0829d08d618c423485f5098e1944193810105c2034413c81c302d60b3c4068939096a234c0c08892859f0b3c16888050fe61c7c3ce87ab10160a2407842e1804a0f043b38153033a371a168c0bd0d522434483849505a21eb426e42cf817a1aa425e890d10220c4414480f10e361fb47a1426182420b3434980bd0c4a1baa090ca3d06c20d8c05e86e505320b3431d86a906ce249407a812112c225a440885f9052218bc3eb87ed063222f42dc8f430636148c42c895d067e374c237412186c602f437282cd0c761aa41b3892506ca04844c38817052218043eb87dd0fda1c0407580f101a209844a98a190d31048605e86e505320b3431d86a901ea0b3c173812106322184461833f05c22552173c0bd0dca206c166869305ce05ac17788e3030222a2177c7f30e3e1fc46f9860705062514078846512a90b9e1b1829906ce24941e583c111da168a167c299059e02f4354836706c20b9c3f9899f16f6148c4018815030a186428942e78c7602f435481210ff60c64400833f101a0b8625e8694859f02f435482910c02))) (q (q (ReplayFast.packedGroup 6 0x1d5a068c0cd00560d9c1e58025010602d406983c1077202e40388333029639dc15e86a906ca07840688867142e18242fa86491115033601583670796009404180b501a60f041dc80b900e20ccc0a58e7701860af435480cd01a202f429880df043222a450b864d0d9e23c206fc5950106087a05ec02b06ce0f2c0128083016a034c1e083b9017201c4199814b1cee030c15e83650c1223642fa8aa30c920afc35880bc81a33f9c2b340cd80560d9c1e58025010602d406983c1077202e40388333029639dc3548031003a03342ad82810eae14c2066c02b06ce0f2c0128083016a034c1e083b9017201c4199814b1cee030c3548031003a086474f80cd0ace18440c84071836602d404180d3004a02e41e583b906ce0d9401583c101a219c40618e7701be01ac3ed86a9010e01c206fc0b5010602e410181ff1d3e14c42ca88bd0d9e230a068c02501ea052c3a4813315d502d639980b5012f025c7c740b58172009433486750cfa0d9c1b283c10bea03d40a58f4703ee085427e40978106009405c84a902c1009626080b5012e00945a180cd81ea02e4140808306ce0d841b182191d3e249429887330b8e14341094025810602e41b383630c221824012886d005f24945324025803a00940d9806d019a02e430480b5012e08640688097004a02e430a801d0c2600bc06585d901ea020c33b81371d3606e4429815e81a3090c39940cd816a025c05c80cd11ae02f4308860912ba037c068887281bf086444b40d18a7a25a205ec083121a09fc07a81f701720d9c1b2828112e20c4405e85f50c9223c415f83350ed638742e087330a623a7c158887312ba05bc2cd40cd816a03d405c86150502020c04b85c103021cca05ec36706c218a431280d312c225a439985c701d102d605e80b5012e07dc0a580c31d521cca05ac0b9012e07dc0a5836501861ccc1b38083168219ac05a86431baa1b4c06f80b9012e07dc0a582810c2a18441b280c30e660d9c0418b410cd602d43218dd50da6033400e802f028639a2066c01d005e033406881431379034642088450a6a20f2061c0830172063c0858232816b020c05c8b41150d025e04180b906c200941e083630366043c1158733012e1d245a080c3016a1584543814b10f23e4c01d807d011a04fc3858137175e373c21187411f6902d611587330106025c5a080b5018607740db40c381720d9c1b2867b043502d604b8749036602e405a82fb09fa020c1158733012e2d0405c80c3150e08540a540c3817206cc05a82fb03b902d6041822b0e66025c5a08749036602e41b38365042e052c3358a8700d602d430a82810f961bbc1cd8125114a225c445840919360a8c67a40b5812e085c1b2808304561ccc5a080b906ce052c335806b150e27ec05a86090f96222a05ac21701061ccc05c814b0dde0a0430888a9114a14d444d409784561ccc0d980b901ea1b7c36a810102362d0c04b8083017202d4133815e816b08b445488b1111627ec31f828b1fde0ce204bc0830172185417c82950186057c12b8267016208b405a80d10bc6025a05ac7ff1152224414482dd016908b6188830b120503460ff88a911221ffc442893f033a2904068827c823702e411681b28187030c08d4101817204040d9422d85f6386a115c1b3010602e4354822d046608ac433888e84871b3c45442338bda243448f86cb123508b635481b3010602e41e583b90c122d0c74f8081031e190c343885f0d1508ae17d8e2c840707fc101892110d1063e0c786051219086e062866a842f082445241b78106223a080c083036e386c44740e78c5a020c05c853102020a0436586cf01cd06de041824f017106ce04181608303380429841018106243405c853112d20a0436680f512c903a6291850d12b9039e07a891a81a718943138530818b03d43a482ac812f020c05c836706ca1a2c34785f50b722d02041c0830642034c0ac408381060d3403880b905e20bb400e80d301d20d9c1b08365005e0314448861308a21a1404b85150fa2226c08084fb16022bfc3384097817203a4069801d05da0bc401888910c260d8401780c506ca114434283671841020e07380d301d202e4041893d106a278c04b894b03020d5c371874912861024005801d005e031c71b824502461e7a0c0c35305361ccc35a8944812f034c04189e301d220d407380b9004a1b5c79a835702b21a34793814303023d8c04b4083810606ca0c0c01d005e39fa041c0b901ce00740698025005e0314036808305260b1c12a81b706ae085c3718180836702e430980e7003a034c1e4836706c20d94012836308a201b4037829908d624941ab86e31196374c0c040e786aa0b24399821b01ce06cc35c86b312d106ce40e896481cf039c00e80250365086e0fb814b0172039c30982810e6600740128971132a1b2c4ce81b388d601ba073c1f702961ccc07480b9127a039c4a186b90d96252c4a2810b8c120a02073c21b01d22242069c0b902aa0bcc074810b0366259449e881110b20fc430984a90236034c46b80b10506039c39287df045a1a2c321822b12e108b635486e116f625a2115c0e9127a1ccc359896908d6090a0d9c10b03661a4c05e41b381d202e40d9823307e21854140894a836702e40aa80e903661aa436b86e111d208b44ed899c836702e417980e90366234411588e88367) (ReplayFast.packedGroup 6 0x1e4413c806b025e07346068f5d06c3022c143c4d90b62102a13cc4f916f23bbc2658bcf021e303403d84830516232c081808a81bf02cc04a809917762f84485877d0e2227a403580df06c2303206fc72f012d02ce1bd83dd06e60dec13c83210166302c5f48c37178606bc3b8870f0e6e0b3c2778a9681670dec02383dd04f20d6c02a8093065a332c699811f050e002c1d283a91936049c1d3885d134a0dd406f8cf5138e02cc4b543a9823e024c02a835b013a25ac67a43a586f6011c1ee8aa9031a0df41c78375086e21744468ed9159a066c3b7805b07132a4c2318470850f09e40498d33065a047c665837b047a3bbc387873710ba0b3c0d6828686f70c2413c837b00162aa40c6838907520eac5f48c37074a2f5a1d5c00b0752024c6658d33074a326a1d4c12f008601ec0538105108e00d40cd81c2874b0e4c27c839f823203b21c4c389186e29645e14389865a024c66583af1a650dee1c48be906f630da1c4c093199634cc1bdc4f90726132a13cc43f06f607341c4837b13e204cc34283090b720f7c58f844102b21cbc258816108460f0c1a087f50f120a9c238838f02a609e42ac8fb50ee61df43bf87111bee168c28c80970dfa2f0a1c4c43f07be15641bd86850b02073427783090e5e0e4c0768111065a2c921bdc4af00160c2401d837b18162fa45e181af072613e4517437b81260cb4665836f823a3bb21b5c16505b50d9e38c8d0704ce338a1b2cc0b17f62f5c00582a30fa6045c0ff876083770a8c0dd894e86c70f7c241817886c30e44146433f81322f3c606818b18e10cf65e78c0d17761c64035433b98fe32cc70a8d7884eb36e421384a50115028e02a835b0efe0ae437980a31ed1099e01e81650546099c04e827483170e44155818b069a13640454339890636a219ac00b1ac2336c65689731a02048c77784250e0d028e2aa80a2866301dc64d432d81263192193c42d17850c8601c803718a908562de807903de100c5ee806303e63c4471a826304290c76088811718950c6e1478c9a8633029c0928d4a84870694121431783ae093473d4313986e132c6124311891a13ac20f8032861f1d6476f430d8152029c246430b80f6029c01943018b3a204c0fa42f585ea192a17cc8c5121d02be2758033083e02ba17ac2731c6a204a179c41d08c50bbe126812f1efd0bb65e3811f187d0bae2218b4a84db074c0de8045020e01b413687d4848b091406542e7888e0322171cb190bc60b8a172c12f0e8a093421542e39632100c0bc8ef50bce10e424642e1884238f209ac685026a075c1268305060e0c7415d42df83ae1ec216ec5590b721662169c6ff04310a960e985bd0ab2041c0de85d90bc63e047908b0d0d160722131c3df0b72098a089c42902263abc15282a30aad0136225804d06f62a84791426b81a6247420740bd817a09aa168c2190dfe1cea167c3dd17050b3678b8b11176d0b2e0f687c904f90b2635181fc858f3bac5f642bf9dd62faa158c8471c950ab609882d91bb90a6e0fb80f316d10a4e0ea8f6e8523120c707428b8432303a0dbc12d07be073450481b685030c3c639427f89ae349213bc551032908e60d2823884eb1be41d98fc884cf044c04e816505461bd43958eae836f1e14508883715bd04061ff8100834b0ffc0db41898046016c0d28188836f121c2af81b684c71564534426188be098a12ccbe51dd6331a12acc2b1dd6349a127c3ff1f0623f2122c0191e25090e1ff8f811b5606da120c3970a1108ce1d3869f0f6e0eec2438485194906161d38047030908b62a8822c845716f4115422d80722e040ca87bb0f8a1bdc388849300f908ae0ea866f1e6d0616223885100ea2b340c280ca84430e9c56688ce803b00742b740d9803a036210fc01d0749086e00e875081c30074070419b803a066a0bcc01d02f1086600e8c68842f00742b64215803a3ee2109c01d0c89080e00e84ce836f00741e94033803a00ca0d9c551117e37b40ca41a99f8a01d20d1c4f9099506562d48d8c8323281c01a418f82e2149c37e418b87222c0a0c0c42d093d05be23b84d30941003e00788ae823700f411e82d2821718a437d41018d3e2632074c1230315039e3338ed681bf186c14a825881a7068471a40d18e2e1db2066cd2500ca303a062c48305c5030e14a8185044102f600e81a3035200ca05cc60b088a122a05ac6351c95025e01b811100f9020e2c186f080e3017c1fd83a1071100c67758d1e805f0bf4597402b9fce04bc1ae40259e0e3744341401d805e02e4012801d0e6619a433a802b01060d9c1b28b41018a17d2017c01d0e6602e401286690cea0d9c1b280f5012e17d200ec083003a009405c836706ca1aa4069807101ea19c40188531123e190c4b7891112fa007404186a9017201c407a80310a620d9c01280d306ca19c4321896f06c600ba018c03100e300ac00e80830e92246c061824116f900c60ca80b880570074012808301720f2c1dc836700560f0433c867f0e66039c069891f163639da00ec025010602e41e583c907720d9c1b2802b078202d40698071057a0ccc0a58e77003a12b430982810bea14c43248275058202f40ee401d80560d9c1e58025010602d406983c1077202e40388333029639dc06182bd0d5200c400e80cd01a2037c2b385310c8625bc0ee819081bf02e4018801d1d3e)) (q (ReplayFast.packedGroup 6 0xdf42ac81f70b7a07bc5ee80911e2e1f9c10a814b1f023c4428f813f00c217a4330834f0d4e05e4112857f053a020a000c0b3003e00040198b63095e028c01e838f00ea06b405f8393066900f605184af001600f46128be909f20c4a051c043024a0c640e080a2807b002c19a866300761ea40c74001803e02cc5b1803307ca007c05880b303ee052c2de8559012a0e54257800103e23994051805b021e0494052803d07fe3e0474b822502be078c09c80c504b22f8c5ef82cd00af00ec3e9403d80ae037c01e40a5984e1ea45f5403d98521ea4163400186fa12bc1ca85bd0ab206b40528001015a00f2000c04303820c6407781ad07ca030400080de81df048c08c8bd081bf134c23b80df0f522f8c5b38bf081bf30b406f8c148003010c0e0831906aa3c94754810f05660002052cc2717d608c45fe4001968204e40d680c103ee134c0008967054e029402180c504b22f8c5ef8bcb143a0a8c2118a0b125e11ba062c0390f5201f45fb8c1517a61c1c1518d951d7900061f281ed0d4207f437685190ca605bc3d087a70efe1c440008384818330a4163823117fd00f61ff8f81037200f44b340ad828e098201ec3ff03da00f2051ce6500423b8a02bcf251d5204940a9403d89ce204a019c7b9003f02cc0fb814b06fa16f42ac805707ba011c01e822903aa0a4c162822b02763b047668a3f03da07a40e080d30ca605a400f86a70b320f1c01980a317362be45d08bab08ee135455c40a3816607dc0a580570b7a00f414983dd04560754766813b03820df40f481690ab2034c0f682c5008e3b0400f86a70b320f1c0198a3f0ca608a4051809515962b3c23b84d3157100ce0f680470065007e27f83dd0b7a15641ff82431f02009c00f87d91bd23be2019c7d91df2392c056803281470254060403d80ae011c1ee80b303ee052c1be80a3018a10fc1d382cf01360dd42778a9f15962acc211803d023e0342062c37d01832a5404d40a3812a028a04dc04707ba16f41d3885d059e0a6c1ba80d309fe026a051c057039a0df4059800b01462fa45e1823d018a03ba051c057016605c40e6800b018a0f74023837d0b7a0c8405183a7059e0dd427f80c08147002c1be80a3047a03be2de83a710ba0b3c5228a0101a6082c352810b03fa0204350829a814715641ee820301de01541f6800b0b7a2bcc57b8c5b1902059421f8c7f024601f43838f1b0efe0ae47b4855308aa028c1d3823f1489031602383dd0b7a0df41c7837506ee13fc06280c1007a06c2060c04703ee052c06041b1823a011c1ee838f06ee13bc1ba842301a1026e04d8ec882e302cc02b800b06d60c840b8818f998603ec6474171801605c40d881f70296063a0e6c3dd04b6186c2828fac831f27a40c7870702ca36545a28c931dc2073468441b18642312c07d8c5a82e30c8402383dd03ee052c1be85bd071e0dd41bb842309de13fc06280d101832cc406040d1847a27a416d80d10e15031602381f702962be4060c6971d9209ac04dc1ed0591015e05981f7029616f404d805703aa04ec0d680bf07ca0e542de81d502760704149834b0ab208a40fb8b17018209645db8a9f057e0aac0788bca818316f40ea813b038206b4149834b0ab208a4062823101822a94078c127059503165df8bf7184e1dc438787090e6e1e3c78c828709de097c61640c184622ff45dc82ab179902fe5fd8c25018a2fa202bc09b016607dc11a82d3072a2c5c02b8259176e2f8c08e807d051a1c2c5f58dcf07be04a42418e8d15a1015e1ca83e506de090460a8bf7023a27a411e81650e1e1c1c385870905b61cdc3bf87170f1e05c40d681b10a72149c1c28381009e002402b806d018202fc00c80f1041e1c6c613879915fa1eaa120c36f04821ea4146877b023a306c39b8bf5041e29ec00c8021035a01b21b7cbbf177a2ee427c84cb04622f140d6820f00323a12169c00b184a2fa41b78bc2846b08d41ca81bb8b7a07dc2ac8b1706f606ec12c8bcb176e2f8c5ef871905462fac076894f07be13bc23d82630b020b1c1698bf086f704443c38bbc83771ea403e8bbf17a630545fb870f02ca1d0c0dd4235964a30947768be8813702cc0fb814b0b7a156404d822903aa0d2c149813b035a07041bd8127059617642f282351f010b2e0f482ca86f70dec04a811104cd0dee02a809504ce0dec6478cdb14be338a1bdc35b06f632b406b8d0086f70e4c1188c930556341a133cc5518ea316c062c3930461026e13380c5012a002c08e800b00aa0d6c62a8c7518b60104485812302ca1dcc63f86f30136083a062c0950189083e1ef8338818b09e41bd8cdb06420e4c146807d19c61c2c0948dcf041e03121bdc27906f6002c3d48d0102ca063e11e803d00fa0b6c38787070e6e1dfc0c7437b801608f401e838f0726340403a8165035a05c439b870f13d10ce6094833884cf099c04a836b863a002a133c0b30b7a02541334085810a03da133c00b04f2099c1b3cc8f195a324c27c836a84cf01541ad8267072603b403b84ef09f233941b3855907be098c2c082190dfe33a2133ccdb04ce340213ccc551dda31d206fc65b1f960a1a059c0b31552063406f81cd808e0e9c446876e81bf02cc1be804707ba0e9c42e8ed906ea2b34446819b00b610dc1c440b381660c2406f830907220f9404a809917c2242c3be8dcf0e22) (ReplayFast.packedGroup 6 0xbf401f805f00ae3c041d081f91d32201c230845b00ce02546138c1518522efc61684d308ee196c55c40c58b6a257a033c3fb070e01a42dc88bb01ce019a051c00912ce0e842308806807f000403d85bd0ab200fc11480570002028c66f8d051aba002c27c816505b612bc63d40a3807e015c00080c50b7a156411480a3095e00e41cb8095048206ea051c00115c100fe000803f009301245c9403f80ae000401f8cdf185e35bc6828d5d09f2153463d8b6319be13e42a68c7b0072002c051812301f632c201fc1f7029616f402b8001007e07541a582930276070406f80ef19c23364646839705562d8c62940ef8b7a075409d81ad012a2fe46118397046100fe00080c50002015c01f8095182e308c1cb81a281bf0d2c07840c5812a2f9a060ce3503f9015e00080570137071c03dc07b1c7e34aa03dc09901c9015e0e38057000a00045c9809a80af00142de80010ab2015c7c081c7013501861f383e91865015e1fd809b0093025455e403f812a30c200fc1bd008a0624755401d808e0e9c21b82b480270124126812f1ef900260f6834304450006000801f0012004c03c840303e61f8477a821700b2251c58c8dc70272178c5c48ba1162a2d140f182bb007638543e98af90016093409782ef03ae04d41728305061a0072009c0010ab200fc1ef8057031a2aa4060803f00ae0024030801f00020c2401d8aa9031a002c0098bc30262029c1b2823b1de5004e1c98ac3002600ec1ef8561023a01ec076807d187a13c427b87070e1636546e78fb508463cb45eb80c5187211ec089816c818b0f7c1684061800200fc02b8aa9031a0f7c2ac80c10126007c000803f00ae0c2401d8aa9031a00240058061014e33d464d811701f50186004800b0126007c01f8057061200ec196811d00c2007c000803f00ae0c24004839300160cb408e807b07be04a419c8159004205840a087eb06ad030616f868502663eea01fc009003e00041528309007e30dc1c980c501820a345e140c182560b940608bd6818b007c00082a50612002401f8393186e00ec022800b024601f414687070e162f0c6ca8dcf17f63ed4211889917ae0d9472d8010807f007c00082a506122aa40c68009012634cc1c9803f00162964196812b05ca326c060c4ef073d00ce26a8477006502fe0938f5c807f00041528009012634cc091803b14b20cb401f806199ea03ec64d403f824a00fa004c01f0002158417e800908063bac3f08ef500b22c641ca8dc70c52189c0f182dd00c202645aa8b6b16162cec045810300761f4c3c7806b0eea075c342813307690186201856105fa2c6402c8dc703c615647c083951dea1f8477582e30ae602645aa8b6b16162cec5b2803b12c6134c23b81190fa63d5c576806b08460c5a004c01f0002026404a83950012015c184803b00c2075c4f8868502660e7460783b5011620cc0814061803e00040048057061200ec0c68099012a0e542b082fd00d601845dd8131014e2fcc5e782a3022e01f438787070e86365441180f680c302640358095154e2aac1ef83e506b6158408e8061179e01ec04585b1017e303c145847d160e20a46eb888911ea15e416b40bf8b6211ec08184d70f1e1e3439487751f6a02fc106407b84c613bc076406187be025404c807b0252120c14588cb0116040c3c787750e7d015e2ac85bd04520182004c01f013202540008045072a0a9460683090012015c12685c5025e2d44064808b179e108c26c8a1c80af026404a8c0d07ca31c419f8da512c6373c6078791084e0d82004c01f00020a94184803b01320254606839507ca01ac09180c117e601f426587070e161c246ca877f1b9e1e3c7da82870846022c44c8057179e303c0088afd00123c72060c099012a30340358123067a31c42168da512c61de413a8c0e814f04c40228483014e02ac45589ff032102fe21784f102250186000826d037a0baa02bc3ff0ab216e4639869f05ba069c528403f814e27fc022815903ca04f40c84033885a00fc7ab401f9d76000600080570066007c03184030fc23bd44a38139014a018405f8c55191e385467240bf8806251c09c8ef50fc202b405981af04ce044477640b3995a358c70a8c74815b326c69a8e1518c901860008063003e015c0528403128e04e477a87e1072a018404c8c4f19163854667406181320004031801f00ae0184052ce6715d2070a030c56105fa0004201894702723bd43f080570066007c03181f30122018427c836d01d9018657680610f520d24741409198c2325c70a8d2480af000420180591b8e078c0f987e11bae00cc00f806303b2024400580a5015a399c50481ad03860a5414c838f0582043c0598cc319b6015c64740b39dde1c3c39b80b30f523402059c0390fa63c6427c8cac815b002c18e8b1704f20d9c05687d3198502b608d8eed1a0102966908cf500ae326a048c01f0002100c02c8dc703c6251c09c81f30fc2375c019806300fe02447338a09035a070c14a8299071e02640ec806b0582043c0528259007602ca052ceef0e1e1cdc05287a919e1029601c87d31e3213e464b4091880601646e381e3013201ac58b809106da02cc4f480ad0e1e0ecc3a18901014a33c2059ccbf0fa6322a056c193192e02961c887a8812301ac6308c4f188a0e4401ec1170f5100ce76d8000803f000403181f30806)))) (q (q (q (ReplayFast.packedGroup 6 0x14042b88f8105c1030600080df01a60f7c00480c11d9601ea060c5610002037c0b6810701a619b401789e10d0a15c406081910c6638d40fa81fc8323158400080df02da041c069866d005e27842b880090d0a019c175826c81a700242b0800101be05b408380d30362063e20181a682f315c42bd819281a7000406f807b054a0022033c0d3042207f2017c5610002037c0b68107005e063c00485590356064420181790af2019a0bcc00101be15840b681070d0a00241ef8ecb09fa05e425383631bb20b040df8ddd04ad06ae2b0800101be05b408381910ac2000406f816d001206ac0d8c57705c506ae20185610002037c0b68009034f156403341918002037c03d802f037a0022017c009031e158400080df02da041c0178579028900be2b0800101be05b40048559005e100c033cf81163100be01780670011063e2b0800101be05b408380090ab2140428385710af606441ff824300f2063c069859d033a06f4180418f8ab2158400080df02da041c2b8857b001214042838191048601e40c7807a8323037c2b0800102da041c2b881910af601ec0c9c559080605e417a898c8323158400080df02da041c2b880090afa3ab20c7c0df0ac200040b68ee9020d06263c1821b02bd05c626c84d71aed05b617e8b9082d32a0c0af41478d421bb2060c27306460c7c060413b8b723ab2083c009020e037c000813b16322d6c04c8b92828b0114761413b820e00be06f802e826b10740704107801215642de81d303923e04083401f8012074c00f40e181c2118a08dca9d160e0d5a089c4c90149042e02f83a100e503c633782af05fd03be0df824706920a7a071cd6109aa358a047ce011c42023a06fc9ab00110236046800a819305641ec8160818b112406440b38c5608ba057c27f011502b605689f903fe284a056c209040227d2052c2c303ea167a051c66300150246197832b0b3d0236091811d18fd019e0e985bd044d018e34f86ee80af1d545398a6f0d6e2932020c4f901e100fe11d8b508013018c02b800900f208641b1803f0806251c020813916262f245cf8e1515e9018e02b803f0012100c03187e11dea251c6478ce50272385474c8c5480c7015c01f800900c6019c20187e1128e04e477a808d1a0e0cec0528b36811b06bc0468a09071e08c43d481191925023627c854d1896316c08c8165151d019e004803f00ae100c3f08ef5128e3d9409c8e990165018e77584030fc23bd44a381391d3202b202bc057007e000466f80091a0a05941ef817908ea0d8c6588eeb1a56100c4a38139087e357478a8193071e282463d4057807e000466f8009007235bc5c98b9100b2100c3f08ef5128e3bc46e38cb10292341409c81e30232064c3e9807d18f6002c383812f1b2a2c74423404180f21ddc240838d00ae3bc201fc001001200fc04c856105fa3bac66487e1038e331c01d839700820f7c7758c8b00b2100c6e38cbf03c61f4c051806a80833bac6668f01199e134c74c80e2807f00fc004804100b20e84403846108b6100c7e7851903f2158417e8eeb00ce01d40d6803909f20e5c0628548807f002477a80990012010401f80591dd6100c7b2808d02723a640484057874207e403a83f9053a11ca020c03f0012000402b80410132018a052c38f1411018e02c84031b8e078c4a3813900c63bd47758d2f193233cc70a87d318c6029403540579dd6015c04c8d1f087e34b202bc0390ac20bf4247809900b2100c6e381e3128e05140318ef51dd601e42ac8d1f19322d6c67983dd008e3a3c3e98ef1062202bc03582130c9e09241a48236807f1f84004403380860c2a017c00100f500262ac8057007e00cc78083a103f200241ef89dd036e00bc06f86850146178407a85130b01037e005830901be00ec18e807d0e1e1cdc077810381262fa2077c4f912f2039e0498bc281bf302c01ecd3506623192017c1f70296037a004c03f00be0e84403845b08c20fec1c3806903f23c0401980e701de002401780671d3200f4081808b1a6634d463284d509f211dc08f80f188321e940c0400983ee052c00440ef81ce00fc02f83a1100e11841fd83870066015c5c38309001316f40ea80090275039e01f805f0742201c22d846100d207e4780803300ae002c0778309005e019c0738f0101e23a64081c4f9012603ee61b854d178503c60458d3316ce34d2017c56104ca2e6401781c309f2072c21e40ef80be0e84403846107f60e1c2ac81f70b7a01d40a580f101f5039e6718ce916ce339201ec03d17d100260048966807b024c6654033807e158417e803307be028c04a803f006627742b082fd00ae00f406fc3a100be201c22d81f908c2019c1fd838707be15642de8075111a07044b387d9068606ac0af403d86120e5c04c806b17c200f45e740a382660fec1d081f9070e079a019c56105fa00fc02f805701be02540518f01074207e4403846108b6019c18480991ad63034607808b17760e5c08f8032814700fc1fd805f0ab216f40ea813b1f02028a06fc03f01de025406f81031d32039a081c56105fa15642de80fb87f63e0402f83a11d3201d44038137038211844b387d90686167c197815681df00fc06f80951d3203ec073c0ef072e039a07dc05f0742201c23083fb070e158417e807501e30f3c4b340ef81323032073c28d176e068c5de40df8ac2) (ReplayFast.packedGroup 6 0xf0c707402f802a022c06d80a7005e10fc18480f716aa16a40338167198d03de017843f1a4100be07b806b005e016476d80e987ce348c23b865f09a616a40748ab91b7231843c98d6b071e102a017c095181a11dc32f84d30b522ae40178c71071e0e546b5805f00f503de690804713022d840a58047074e21744468ed90036017402d80e1117637d431a81611c96070c0a08185026d029e07b801502ba0194035803b012a029c5e7811700fa1c2c6e78f9a814f0e5c032818d06d201ac0a585a909e604d407680a7023a31c20aec01501ee01941ac806b01b6302c1f7815d193611ec08b871519e905761b4806b02520574279806b1d3226046328045023a078428889c082bb34ac0968c65023a2c1207bc01501b603dc2d480f700ca01ac1cb8095005f303432f8123005d03de032835900d634cc6058477024600ec1f780d580fa1c1c7828cf4815304a4241813f08720f143f283b71dba22ca00ac099002a02a406d80d51ace058c6128b8900ce006600c8133069a37740ae8c75027204fc70a8cac8033336c01c800b003232b403cc0f71a01006666d807902521e5409f801915f5059e27a813482c701fc00a80a90611006600c8c7481530264054415382b60a9c1378175012105264e889cf097a275a085c1db06520c0a054c1490f99006600c800b03c204744db845d1f8a042c054414980ca052450a413b9bba04ec73241498292035400a80290b5613cc4d581358a2204d20a4c0d500ca00540a4809315822b1461784f3072603b4014800b022e04745eb80a7178505262798511005207842d58a3081ab005406a8fd900ca035460840e188e611c420d80e081ab02640a480d501b601940498c3700f61d7c03288f90571052606a801501b635846b38d5d061203ec66d8039028e1c1c3b8807d18ea048c08c800b195a0d3409f8ac8828f0ae42a88d0081f72e2403340d58132035207cc1db1461035600a80db00be26ac06a80650067024c5f48c3709f603ec6b58e65071e06b454480ed02c604640198bd681ab35841848cdb07fa23bc01c8439027232b408c8e1500fa31d438787071cce1cdc6ca81ad01f213d41af40ad89e603ea040ca070215005604c801480e70e5452d406f825e233a017cafd0f4605ba014c1331eb9005600a80279db6304200ac5ab008e26041d3802f1d460ef41df8029004e10dc222804700e6130c00a8a310102059c55080e100de11c2040c0ad143d01ce1d3802f1d460ef41df8029004e10dc2228047010217c40b38aa101c211c40ee878300de01cc1fb805d00b6380412382e905ee051c13e406f8f0638840d081bf00de0ef41db805b1c9602446fa4081805e00a401381dd074e020475183bf05f20e9c76d8783086e1114023817b01c211c4710834d01aa03ae0498ac081ab06fc21b83a7008e3b2433586ed0d3a203a040c91d124a2392017c0290a0609ac1d380db004e10dc023802f143e28b451b88a3114213bc2a2817d01c228a425c84bb06fe3c24682402f80520e9c0b64029804e10dc1d38047005e076c5188a1f005214fc29289df010228da056c53f0a4a277c4928a36810328ec7ee402988ce118c02d8028805f0204013802f07c502060ed88a0805f138c2728447086e0e9c023836901c211c41ae81db1452287c4d68a05146e0354141837f01d60e643c08720804f011c4c0802f030a0e9c0238375077e0a142368027015200ac063402f90a20e9c0238375077e3b6c21f81490a0609ac0a9846d015200bc239846d02d602041cd80ad144e281405d82070c0d02b6005818302fe03842f585cf0236197c5358a7f0a6627ca040c16d143e15140df817d010203841a685f3031202b20b6c18300e9054e4d789b10a66269c0c189ac829321441d3804706ea0efc236847300c2143c2f784e501c1051605b8a4481a30474068413b80ba016c45d411b812630da054c02d0151036e08d813b01b6025406640db823604ec76d80da8277026408dcd35023634d476d80de826b0784518411b9ac6019406f401d803a3be416740f7822e0a8c3e9807d03c61c3c38387e50e86365409c80f6822b052423d8cb2820f047c3b88dbb0301037e0498c3881b7025460740d98072101a047c609011d034e04a8c0c80af1d5402b80d30d9e1af454040d380ae1d5452b86b514a9033e0988b3504960322060c1d31d5902f60b88d6f09aa35c205cc3231e6902a600c813480cf085c58c4061874e02e2024c2890e4500be02e821e803f048c1f9401780c235c41f78c2e801303640a94001802e16e42ac801f08063e0400485610002037c0b68b18805314ec238811501b602f2013c46d105a0bcc065401f81be000403d800903a6158400080df02da041c00b86730cf616e42ac80270dae0d4400f8ecf0b323c442748211019d007e00b80270ac2000406f816d020e1b5c2dc8559131a100c02480170ac2000406f816d020e1b5c2ac85b9131a0f1c033857b001201141a8834503a6199c71e801f1c9607f405e84e901520c3a013c00903a604ec00bc5610002037c0b68107005e00240698685002e01e4201821902f2009c2bc8059028a16446e3402781be1584000816d002e063c00440178ac2000406f816d020e034c34283df005e00240608219002e00a40138ecb0235009e10c802707fe158400080df02da041c33680090ab2)) (q (ReplayFast.packedGroup 6 0x15c00f8edb021a007c76d80150052015c0728095181a00961f28395004900a600f843f002a169c00f8057002a34cc32b8ccb0d5200a403c84f518ca15ac6c9877080af026402b408b935e287c0458a6a811f16bc017877108461c3c245859309de3622045c2fb05ee05144e54057803e10fc76d8057023500a6354800b0cb200a202bc01f038e00542d78657003e3b6402e885d002a1aa421f8029074e070c6e4829d14760d244f7805680f304bc07f402983c200a2012c4f5011d007e0128121004a022c03c801f012a2d540338c0681170094045408f8b5a195c3de82868117007c04a8c5900760206102855117e501e60128079003e00542d686a9012a301c77a80af198e144427a8a6c80f3009462c801f002a02545f084fb0b5a144407c40298d1a28e2012c099003f007c69b80150b4e007c69b8d21004a00a400a8c6500f234cc099803b09e605840458653163e108c1b8877b0b262b742b240798b4e10b4017c11f0cae1dc40c3870d07660372014c015003e009469b800b0cb2169c69b8c6500161da438785931bbe33d2012c01f002a00a46908d370b4e00940178d32804b04bc0218657130200946958ccb0256055464d4029802a007c0218d210d5226046958029019e12ba014cd37001600ec699812311e5009627d8a8b0ad60e3c3df8acd1b9e2c3c063401f8126007c0cc8c3a803f024c00a85af0052007c099802f01222b045628c25011e01e43298b1f086a054c58f8423158a2b040998483021202ac012808117d102460328ef51e52036a047cc25185e023601d8a7917f5009647c802480f32f0c09980ec805f210c257401f812600a400a85af07c200bc0218981003d00be00a8079005e019477a80e31ac231d4656865713d900be6128c3717862f5c592802f0cae11e4251877080f30054093807900ca358463a80b7143501e60568c24803f00542d7812f018a007c03c80651dea35846568d5d1ac6195c08c81470ad101e63548c25186e2f5c32b811908fe275441f84d50d0e069461c401f851e0c9444c812b184a30dc61c8423003e2fa2014c015001619642d780930d5200a47808079011a0324047806511de31d46568b711ac5023e32c8c2517861da4089870e811b0e840e58a53166a2c840618a4b09da023a03cc0150d5239aa014c0150016196419985af01261aa4046802901220c740518c2518ea32b401b80788147316401d88f9114d0246241812901563ca4048800b18722f0c08e89d51392177c05c8463029100a600580150d5200a4098812d1dea2f5c08b8e5c811b005400586a90d1a02f4046815d014502f632c8a71017a3bd46128b05185d02f605e8b0501c505761478325187230945b38c3682a704cc1d08f0100be0fec40381f900d2054c23081008103011404041138b260eb2064c3a1002a1aa409480c91ce201d2076c08b02c102de32b808a8123050c578408b81160bc471b89ad138602dc502408b936628e44ea80b705d22922014c0430705007e27d849c802b000400a8ef51822005477a80ed031a022c0e7801f008e0e9c42e8ed9111a2b340cd805b1bea22ec0a68e4b0c6a26d451d401f802a3bd400f811301da3c0403d809518e20c2412e80290286056408780908053007c04a80151dea09740458bcf02ba062c0148c0c8227044c015c043074e111c1428221030a2b3401580ca822703b40458135002a3bd4608801501da007c77a8309051e044c1c8815d80d602540488117179d044e78080e482030d241a0827c81ff0a1470082e681db026400fc001003d03ae08b811d06363192052c34d02861a42048c4f301d9007e00a8ef507fe093c00f815d01221a7c0318b07014a0f441de845880c7046c699401f802a093c1ff8ef502ba1a7c00f834d00c618c404880eb014a290463940eb879a2a6c6fe409181d6052a00fc0151dea057421380ff0162123c09b81dd001603fc24780150122360c346801e81230774005848f049e0ffc77a869f0122157c2ae8101077a011c1d383751d9237544fe41019dea0ffc34f8091079a2a6c2af80b1091e093c0808dfd0c621b9c4c58473071e0a341844091814a044c048815a8203002c058848f0bc22df45c384510d1e067a07fc0151dea03fc0738c6481ff123c00a8f01051e040407f8d371a56326c690815582322c12080c0431e020e9c1b98447050a0de41de816300c2040465440ff802a2abc12783ff1dea285434f8155069a04bc0ad80ff018a05346fe80a482ab005477a8a1507c20a3c02184b7014607740b3824f1dea055452081f504e209a40ce803482ab0a04639815507a208e20b3c9bf1346276426f416380860a5c14e8244818b0944062415d942a022a083ca4f022231c207bc09518e230345e7839705550056000801481b7358c6568c7510463852017c327186d005600a802f004e0482039c55119e100b61ca83971a3d002618c8d4b005a0022017c0db002a022c01780f70052041c0238981020e3b6c04a807b181a134c1d385a900e504fe0978220820f057474c810700ca23bc09f8c610272058a083c09506123034638847709a6041a0aec095026a0d347ae815f024e04e40ae806518c2058e70a8c9682bb0c2403d8c0d04ba31c416a8bce826b04bc7ae40f7802a00bc04581351db603da09acd2100ca03de6058f5d025e049c01e40a7876e) (ReplayFast.packedGroup 6 0x2b24097814d00b23db2008c1c7080a000c7758095003e24647758003080a000404a839507ca001c3ed812315ae123c0028bef1dde1c243c7828718860e9c03a8f251d5200ac67b8136800f000c2028eeb0002025421f8c3e8007071c48c805b012a3bac023800317ce2fe401c84f502ca154413b802d0f7e047c08c873517822f5401f81768007016c2d48eeb012a000c002835b07ca0e541d38ed902e6008403780070aa208b45ca8bec800f2ee45ff80190ee1000e0e3804900b63bac2d48095182e2fe4091865f0aa228cc45387bb0b26000c00380371b2a24ec0088bc1005230ca024c919072a16a402d848f080a00040ef83a700ea287c4d485c1043a1a340298a0f1446288432b865f0091016e04a8eeb074e10fc03a8b4717d606b401c8f1f17f9016601082b080a701847104051807a1eea026c405002900f66ca8dc3010a03f201dceeb002900760ea834b074e0b3c00e80750536014c078403385da2f1c0828c0101ae2f6a017c7bb1bbd00b601c8e4d032900a61478bd4803f000461a401b89aa11dc32b8ab8802b00a44d580091db60054004801b006600a407a805b0002304400a80f50012006c019802900ba0e9c016803d0076007c02880470b4a0254638807b181a2fcc607811106b611dc26985511e0a2e8a016c34d01ea0f6c33e80a71f3e383c1e68481005a0164033802f1b8d00b621d827b009900a60048edb00360054019802900f6002400d8015006600040168029007a00ec00f835b012a30445f08c0d072a08b45f9402d869a00b201ec0990077002476d803a805b0f6c099867d116600b4034403b8076026c004403b80123b6c00a8033007a00ec0358c0b1a6a326c004801b00ca34cc1a6806280cb0f6c5334063800234dc1f6835b0036046423c8b5d18ca00dc06a40579e0a3b4201dc03d002a00cc00d8009014a015c01d8d34807b0054019806500d6302c25b801b00c604bc01e406b80ca006c00a8033069a002407a800100760f6c099867d014e3e7c707844d08760f34240827b00d201362858b85009a11ac04140698216076c375835d060d019600d80150066049c031cf5d0035015e1ed8290807700ec00d80150066002407a85a500a2015c03180df00b7011c1d3878304660534541805a80c7037c2138001012630ec5928be9178613d472b8bfa80af014400d80150066169402b8063096e04541f5800106b6024c61d8c3717861dc43838f0517f5018e00d8009002a03d402ec127069a011c1d3878302b604f40a08a0700b73de431a80ee80af12dc00082bd017e04540498c3b186e2afc5618b2517d22f5c5e184f51dde253c70a8e570f861c3c38883150c820aa42a78593013e1d6c2b5865d0ec9014600d8015026a00ca01dcedb001100be3128894803700240e3801a805b11345484027806e034200dc015001200cc07a83a70f0610fc0238ed9111a006c015805d00b622ec6fa8161026e050c0a080b501c100663848b8e8013000401380190012316402b8d230012316400c802f1a3e0d6c6908ef500fe033469380150b4a00b40398b94804f009c017c019001231646908d271076353c66381e3036633c2013c00918b2006468f835b0012316400c8d2700d6348477a807f019a0f9c02c80e90152325c2d08cf0803f0f947c24009861200040048095003200ec0408120801300640048001008a007c00a85a51a6e13cc106877b0b2633d42a88dbe803f0e4c4c08d2a80130064004801f004e015c0354027802a00cc07a818d012a0e5c5f08bf309f2059411882db035a04ec638401f80120064013805f012a0e5c5f08c0d17e608c4146801e804f002400c8027002a00cc1a68b5d1eba049c07b4027805a01ac04a8be103463032004c03b002a00cc00c85a5199613e467a802f1a56009c004834d1f3e108c1b8877b0b262d746d1810713ba0482004c001002a00cc00c8027091e332c67a816509f201ac16d85fd18ca0764288805100122702013c019002a16946658cf5005e009c695402f89f2242c3bd85930002368c69b400981d60022013c019199634cc01380290029009e27c806b0a9a132c63283931d3234aa00cc099003200bc01380fa805f0f54013c027013200640228981000200ec0498c2f17f629e461d40198032026401380150b4a00040178103182200ec3b184fb03f60cda00cc3d50132005401980010031009e00080648033009c62c8ef50032358a004c043026237740ac834706a6002202bc01502663d74019402981ea00a2013c099004d00ce00085cc804f0004013402f81262fea013c0150b4a009c0328d65171234040338cdb09ea06bc01c8336804f009c4d5805f182200cc1ea402980be0e84403862b08c201a445d845b07f60e2c0fc866b010618d445b402798220f5403d80930119007e0d68e6518e100560008015004e007a00ac01f087e015c00f80151db600bc014865701a500a600f8edb008e260400a802900ae00bc03d8395030a31c41d385ad011616b4354868d072a29aa017c057003e00a403180151a66195c76d8c0b16c20e9c0e781851db221745668c6500ba016c503811f005e04040828169193634d470887311dc100be08f86570d521a344d989d5147200bc12980bb1491018e2d3801480af026400a8029003e3b6c1d3818500c6023c0734029803e10fc00f81c70052))) (q (q (ReplayFast.packedGroup 5 0x49416c8160806300c401ecf63000100c6018805f001a00f202ac551011100f600a808b07da0d6c039808d007a0214026811f006e01bc2a8807d01121c1c0408f0505420d5423a8083056e05ca01ec08d009a0ec4005855100aa02047548f25027204a401e806280bf003400a807f014200c40438992806300344d5807f016e0c24780808300e60234018807700c601c423084f5074201bc1fd805f0166144403a8acd12ce33dc05c81051d52021400580d9010102de4d5851100fe02dc60880a709f20e8404d80b90a9a026205cc3b1001606a40ef823d140502de0438014807f053c01f409d89e613d40184051854601446ef40138696074400980b68113169c0c340558b4e065a01ec05506b6044401b8097013a1c1c3798713007a071404440b78446089c0f681b4801f002c007804c816b045c52140af8b760002001c003064102b60018ba68157000c5cd400b8006002a054c0031589029e0018ce6814b000c6b940a3800635fa04fc0031b05026e0018c828133000c6bd4095800635f2048c0031af1023e0018d80811b000c6b2408b80063572042c0031ac1020e0018d628103000c6b3407980063092039c00318e901be0018b8680db000c5c4406b8006316a034c0031901019e0018c7e80cb000c6424063800632b2030c003189501760018c9280b7000c5eb4059800632da029c003191d013e0018d06809b000c680404980063422023c0031a1901160018bfa807f000c6b84039800631ea01ac0031add00ce0018d748063000c66d402d80063392014c00319c500960018bc28047000c61c402180062fa200fc003186d00460018ac08013000c61d4007987a000e20280010006101462c804d072e0282001c0990006001c04a8254800f001c0018405010e0022003c099012a001c00883a10f9e000c2db8c068023001c022814b012a000c202801f06b60f940048eeb037a2adc1ca806d0b52008c74b8bf70aa200446148b95184e0bac0af8161177e04e408781290f162f4a008c003080a00247758bf7168e2adc0de804502be05840a6810f006a004460a81d11fad0046001840500123bac0af814317a6154455b8715115e11d461382b7055a30b40cb8bbe800f101401d80070006025412c8003012a0e8401c8075035a3c7c5fb40078006025412c8405003e002477580110e1e164c0034011800610140048eeb007201f40878f25185a009461383b1095e004200fc0030062308a008cc150ed22efa003c27717ed000e0268eeb000610140008095038e001c48c8bee800f00447758003080a000404a8ad7000e123c00f835b074e3b6414d8acd009e01bc01940198696) (ReplayFast.packedGroup 4 0xa400d80030032003c0e3802d00d2019c01c806b08f60464017402d80ee0244016803f009100a600d80030026003c03080970e1e1cdc02984f510ba06b478c805c8037003c00bc9190029004e00a800f00260ffc0a184890062134414d4013801e0e9c0078001168e004c05180a703d6026405681f701e6217414d8acd19ee0414754800b01b2027a009c00f00260d542e08b4103ee03cc01e4013801e071c0078655168e000c0f580170052006c019835b002611dc01a80688027015c08f801300c900a60f5865500ce02ac04a802905360d0c0a081570b4e13d40878e57009d006e024806b0036011a01ac055011d00ce019803900aa00d201ec85d19ee057a018c48902a100be1ad83ed00ad006621f800e8027169c7828657005d003e0078e990061003e006801301160fb41ad806d001e02bc3f180f50b4a00c402180150b820ab402f8081010a018c32b8119007a00640058051009900f623c8119010627ac3d08f050099004e0068013001e02bc03f80a5010e01ea009c00d001e02bc03f88b90029003e01e800f0126052a007c00f001a0052007c07f00e200c4006808d00da022c02f83ed00c60ab40428119001e0034036808d002604bc09a8511013a01bc4e94071810e02841c78413132501be5158080802f01fc1f6801680bf)) (q (ReplayFast.packedGroup 3 0x1e43838d951d5204e401e8e7d00b5002e00180a9055a007c1aa8b631d5205840058139024a016c54c870f0e0e1d0c6ca80b50089001600180b106aa02a40088ea91e4a001403c801d007a04da002c0030272007c00284f90046256c0a1805a800b000c00f842d023e00dc23b80870012001426a80071d520d542e38f250272030401084f9004e256c005812700b50016001842d1eae01041c78b470041000e00783a3001e0014007802b0002000c051801300b2003c04d8ee10e5a10fc38687710131000e0078003000b0054002851c8007003c0018019088e012c1d3885d10a22b3406180ca8033000c09f800e8007) (ReplayFast.packedGroup 2 0xd007600540018005004206f403a8017071e01e400080a0800b000c002800700020022003c003000e002c00f808700f200ac01280550089002e0018087087e01e2002c00300020024001808700f210fc001800b004a0014004801f06aa02a400880870ee2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27921 : (runProg 6 (evenMask 217) (s27921,get4 s27921 0) p27921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h22 h38 h52 h68 h70 h80 h85 h108 h112 h119
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s27921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4068 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1211 8),(R Z5433 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1999 101),(R Z7104 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u8 Z305 8),Z4312,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u27 Z1396 27),Z5870,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z7267,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3202⟩,⟨⟨Z647,Z4510,Z647,Z647⟩,⟨Z1549,Z6224,Z1549,Z1549⟩,⟨Z2574,(R Z7589 u85 85),Z2574,Z2574⟩,Z3337⟩,⟨⟨Z920,Z4690,Z920,Z920⟩,⟨Z1786,Z6509,Z1786,Z1786⟩,⟨Z2800,Z7811,Z2800,Z2800⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4120 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1250 u72 72),(R Z5470 u22 22),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2112,Z7127,Z2112,Z2112⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u1 Z417 1),(R Z4354 u22 22),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1447,(R Z6117 u85 85),Z1447,Z1447⟩,⟨(R Z2353 u38 38),Z7340,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u119 Z3246 119)⟩,⟨⟨Z690,Z4546,Z690,Z690⟩,⟨(R u91 Z1585 91),Z6353,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2648 52),Z7644,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3436⟩,⟨⟨(R u91 Z971 91),Z4732,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6612,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,(R u119 Z2857 119),Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4176,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1329,Z5594,Z1329,Z1329⟩,⟨(R u108 Z2155 108),Z7162,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z3123 57)⟩,⟨⟨Z484,Z4410,Z484,Z484⟩,⟨Z1503,Z6138,Z1503,Z1503⟩,⟨Z2392,(R Z7491 u85 85),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R u80 Z753 80),Z4600,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u80 Z1635 80),(R Z6417 u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u52 Z2664 52),Z7686,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3521⟩,⟨⟨(R u68 Z1032 68),(R Z5096 u22 22),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1894 101),Z7044,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u119 Z2894 119),Z3814⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4244,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1372 27),Z5775,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2205 108),Z7228,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3180⟩,⟨⟨(R u91 Z558 91),Z4458,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1531,Z6177,Z1531,Z1531⟩,⟨(R u57 Z2490 57),Z7533,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4656 u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6464,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2753,Z7742,Z2753,Z2753⟩,Z3602⟩,⟨⟨(R Z1147 u70 70),Z5376,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1957 u70 70),Z7083,(R Z1957 u70 70),(R Z1957 u70 70)⟩,(R u121 Z2934 121),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4080 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u8 Z1221 8),(R Z5443 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2031 8),Z7109,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z326 u5 5),(R Z4322 u22 22),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1400 27),Z5898,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z7282,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3206⟩,⟨⟨Z668,Z4524,Z668,Z668⟩,⟨Z1553,Z6246,Z1553,Z1553⟩,⟨Z2586,(R Z7607 u85 85),Z2586,Z2586⟩,Z3373⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨Z1813,Z6540,Z1813,Z1813⟩,Z2804,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,(R Z5484 u22 22),Z1254,Z1254⟩,⟨Z2126,Z7132,Z2126,Z2126⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z441 65),(R Z4360 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,Z6122,Z1469,Z1469⟩,⟨Z2374,Z7348,Z2374,Z2374⟩,Z3264⟩,⟨⟨(R u80 Z701 80),(R Z4564 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1592 91),Z6364,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2652 52),Z7651,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3443⟩,⟨⟨(R u91 Z982 91),(R (R Z4956 u22 22) u76 76),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6626,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,(R u52 Z2871 52),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4184,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1345,Z5648,Z1345,Z1345⟩,⟨(R u108 Z2159 108),Z7178,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z508 u76 76),Z4420,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1510,Z6146,Z1510,Z1510⟩,⟨(R Z2430 u112 112),Z7503,(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3280⟩,⟨⟨(R u80 Z758 80),Z4616,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R Z6438 u85 85),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2670 52),Z7696,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3564⟩,⟨⟨(R (R Z1063 u5 5) u22 22),Z5144,(R (R Z1063 u5 5) u22 22),(R (R Z1063 u5 5) u22 22)⟩,⟨(R u101 Z1898 101),Z7052,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2901,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1380 91),Z5783,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),Z7235,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3187⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4468,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1537,Z6185,Z1537,Z1537⟩,⟨(R u121 Z2529 121),Z7545,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3312⟩,⟨⟨(R Z878 u85 85),(R Z4664 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1712,Z6474,Z1712,Z1712⟩,⟨(R (R Z2778 u22 22) u38 38),Z7756,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3615⟩,⟨⟨(R u119 Z1181 119),Z5404,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u37 Z1962 37),Z7087,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2939 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4096 u76 76) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1232,(R Z5458 u22 22),Z1232,Z1232⟩,⟨(R (R Z2061 u72 72) u112 112),Z7115,(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z350 u72 72),(R Z4336 u22 22),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u27 Z1404 27),Z6101,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2332,Z7319,Z2332,Z2332⟩,Z3210⟩,⟨⟨(R u6 Z676 6),Z4532,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u27 Z1560 27),Z6261,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2590 u116 116),Z7633,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3380⟩,⟨⟨Z934,Z4716,Z934,Z934⟩,⟨Z1819,Z6570,Z1819,Z1819⟩,(R u119 Z2839 119),Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4148,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5495 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2140 u44 44),Z7139,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u108 Z3090 108)⟩,⟨⟨Z459,(R Z4368 u22 22),Z459,Z459⟩,⟨Z1483,Z6126,Z1483,Z1483⟩,⟨(R Z2379 u112 112),Z7362,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3268⟩,⟨⟨(R u80 Z710 80),Z4576,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1606,Z6372,Z1606,Z1606⟩,⟨(R u52 Z2656 52),Z7659,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3449⟩,⟨⟨(R u52 Z1004 52),(R Z5047 u76 76),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u37 Z1883 37),Z6672,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z2876 52),Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4202,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1352,(R Z5737 u112 112),Z1352,Z1352⟩,⟨Z2168,Z7205,Z2168,Z2168⟩,Z3155⟩,⟨⟨Z512,Z4436,Z512,Z512⟩,⟨Z1519,Z6157,Z1519,Z1519⟩,⟨Z2434,Z7509,Z2434,Z2434⟩,Z3284⟩,⟨⟨Z766,Z4628,Z766,Z766⟩,⟨Z1650,Z6453,Z1650,Z1650⟩,⟨(R u37 Z2710 37),Z7709,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3570⟩,⟨⟨Z1132,(R Z5174 u112 112),Z1132,Z1132⟩,⟨(R u101 Z1903 101),Z7057,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2917 57),Z3840⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z4280,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R u91 Z1384 91),(R Z5848 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 (R Z2274 u76 76) 108) u112 112),Z7242,(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112)⟩,Z3194⟩,⟨⟨Z621,(R Z4488 u112 112),Z621,Z621⟩,⟨Z1541,Z6197,Z1541,Z1541⟩,⟨(R u52 Z2544 52),(R Z7568 u85 85),(R u52 Z2544 52),(R u52 Z2544 52)⟩,(R Z3316 u112 112)⟩,⟨⟨(R Z904 u22 22),(R Z4672 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1737 u38 38),Z6484,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,Z7771,Z2790,Z2790⟩,Z3620⟩,⟨⟨(R u119 Z1193 119),Z5412,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1985 101),Z7094,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2943 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1240,(R Z5463 u22 22),Z1240,Z1240⟩,⟨Z2086,Z7120,Z2086,Z2086⟩,(R u121 Z2981 121)⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(R Z4346 u22 22),(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨(R u91 Z1425 91),Z6106,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,Z7334,Z2345,Z2345⟩,Z3234⟩,⟨⟨(R u6 Z680 6),Z4539,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u27 Z1571 27),Z6281,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z7638,Z2594,Z2594⟩,Z3417⟩,⟨⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1840 u4 4) u44 44),Z6606,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,(R u119 Z2853 119),Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4164 u112 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5504 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2147 108),Z7147,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3105⟩,⟨⟨Z472,Z4386,Z472,Z472⟩,⟨(R Z1498 u85 85),Z6133,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2383,Z7376,Z2383,Z2383⟩,Z3272⟩,⟨⟨Z724,Z4592,Z724,Z724⟩,⟨(R Z1629 u16 16),(R Z6402 u85 85),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u52 Z2660 52),Z7666,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3496⟩,⟨⟨(R u68 Z1021 68),(R Z5090 u22 22),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1890 101),(R Z7040 u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u119 Z2887 119),Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4228 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1357,Z5751,Z1357,Z1357⟩,⟨(R u108 Z2197 108),Z7212,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3173⟩,⟨⟨(R u91 Z550 91),Z4446,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1527,Z6165,Z1527,Z1527⟩,⟨Z2449,Z7522,Z2449,Z2449⟩,Z3295⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4648,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6458,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7726,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3591⟩,⟨⟨(R (R Z1142 u70 70) u85 85),(R Z5216 u22 22),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1934 101),Z7062,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2930 121),Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4296,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1390 91),Z5854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),Z7254,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3198⟩,⟨⟨(R Z640 u5 5),Z4502,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1545,Z6204,Z1545,Z1545⟩,⟨(R u52 Z2557 52),(R Z7575 u85 85),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3325⟩,⟨⟨(R Z909 u22 22),Z4682,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1762,Z6501,Z1762,Z1762⟩,⟨Z2794,Z7803,Z2794,Z2794⟩,Z3637⟩,⟨⟨Z1206,(R Z5427 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1995 101),(R Z7098 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2947 57),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1218 8),(R Z5437 u22 22),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u119 (R u101 Z2000 101) 119),(R Z7106 u85 85),(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u8 Z306 8),(R Z4314 u22 22),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u27 Z1397 27),Z5882,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z7269,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3203⟩,⟨⟨Z660,Z4512,Z660,Z660⟩,⟨Z1550,Z6237,Z1550,Z1550⟩,⟨Z2577,(R Z7591 u85 85),Z2577,Z2577⟩,Z3339⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨Z1787,Z6510,Z1787,Z1787⟩,⟨Z2801,Z7816,Z2801,Z2801⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4130 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1251 u72 72),(R Z5471 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2117,Z7128,Z2117,Z2117⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z429,(R Z4355 u22 22),Z429,Z429⟩,⟨Z1455,(R Z6118 u85 85),Z1455,Z1455⟩,⟨(R Z2354 u38 38),Z7342,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u119 Z3252 119)⟩,⟨⟨(R u6 Z691 6),Z4548,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1586 91),Z6354,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2649 52),Z7646,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3437⟩,⟨⟨(R u91 Z977 91),(R (R Z4906 u22 22) u76 76),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1855 108),Z6617,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u119 Z2858 119),Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4178,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1330,Z5612,Z1330,Z1330⟩,⟨(R u108 Z2156 108),Z7171,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z504,Z4412,Z504,Z504⟩,⟨Z1504,Z6139,Z1504,Z1504⟩,⟨Z2404,(R Z7493 u85 85),Z2404,Z2404⟩,Z3277⟩,⟨⟨(R u80 Z754 80),Z4608,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u80 Z1640 80),(R Z6418 u85 85),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u52 Z2665 52),Z7689,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3524⟩,⟨⟨(R Z1037 u116 116),(R Z5098 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1895 101),Z7045,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u119 Z2895 119),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1377 27),Z5776,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z7229,Z2222,Z2222⟩,Z3181⟩,⟨⟨(R Z560 u76 76),Z4460,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1534,Z6178,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z7540,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305⟩,⟨⟨Z830,(R Z4658 u112 112),Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6469,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2764,Z7743,Z2764,Z2764⟩,Z3603⟩,⟨⟨Z1148,Z5377,Z1148,Z1148⟩,⟨Z1958,Z7084,Z1958,Z1958⟩,(R u121 Z2935 121),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4088 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1228,(R (R Z5447 u22 22) u112 112),Z1228,Z1228⟩,⟨(R Z2032 u38 38),Z7110,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z347 u72 72),(R Z4324 u22 22),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1401 27),(R Z5902 u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z7308,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3207⟩,⟨⟨Z669,(R Z4526 u112 112),Z669,Z669⟩,⟨(R u27 Z1554 27),Z6248,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2587,(R Z7609 u85 85),Z2587,Z2587⟩,Z3375⟩,⟨⟨Z931,Z4708,Z931,Z931⟩,⟨Z1814,Z6558,Z1814,Z1814⟩,Z2805,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5488 u22 22) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2134,Z7134,Z2134,Z2134⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z443 65),(R Z4362 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1470,Z6123,Z1470,Z1470⟩,⟨(R Z2376 u112 112),Z7352,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3265⟩,⟨⟨Z703,Z4568,Z703,Z703⟩,⟨(R u91 Z1596 91),Z6365,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2653 52),Z7652,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3445⟩,⟨⟨Z985,(R (R Z4960 u22 22) u76 76),Z985,Z985⟩,⟨(R u37 Z1879 37),Z6628,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u52 Z2872 52),Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4188,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1347,Z5659,Z1347,Z1347⟩,⟨Z2160,Z7180,Z2160,Z2160⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z509 u76 76),Z4422,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1512,Z6148,Z1512,Z1512⟩,⟨(R Z2431 u112 112),Z7504,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3281⟩,⟨⟨(R u80 Z759 80),Z4620,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1646 80),Z6449,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u52 Z2673 52),Z7697,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3566⟩,⟨⟨(R (R Z1065 u5 5) u22 22),Z5153,(R (R Z1065 u5 5) u22 22),(R (R Z1065 u5 5) u22 22)⟩,⟨(R u101 Z1899 101),Z7054,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2905,Z3830⟩⟩,⟨⟨⟨(R u68 Z177 68),Z4264,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u91 Z1381 91),Z5784,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2263 108),Z7237,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3188⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z4472,(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨Z1538,Z6186,Z1538,Z1538⟩,⟨(R u121 Z2532 121),Z7554,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R Z3313 u112 112)⟩,⟨⟨Z883,(R Z4666 u112 112),Z883,Z883⟩,⟨Z1726,Z6476,Z1726,Z1726⟩,⟨(R (R Z2779 u22 22) u38 38),Z7760,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3616⟩,⟨⟨Z1182,Z5405,Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z7089,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2940 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4098 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1234,(R Z5460 u22 22),Z1234,Z1234⟩,⟨(R (R Z2062 u72 72) u112 112),Z7117,(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u8 (R u6 Z356 6) 8),(R Z4340 u22 22),(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨(R u91 Z1421 91),Z6102,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2333,(R Z7324 u85 85),Z2333,Z2333⟩,Z3211⟩,⟨⟨Z677,Z4534,Z677,Z677⟩,⟨(R u27 Z1564 27),Z6262,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2591 u116 116),Z7634,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3382⟩,⟨⟨Z935,Z4718,Z935,Z935⟩,⟨(R u52 Z1821 52),Z6572,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u119 Z2840 119),Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4154,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5496 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2141 u44 44),Z7140,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u108 Z3094 108)⟩,⟨⟨Z462,Z4370,Z462,Z462⟩,⟨(R Z1494 u85 85),Z6128,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2380,Z7371,Z2380,Z2380⟩,Z3269⟩,⟨⟨(R u80 Z713 80),Z4578,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1621,Z6377,Z1621,Z1621⟩,⟨(R u52 Z2657 52),Z7661,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3488⟩,⟨⟨(R Z1010 u4 4),(R Z5052 u76 76),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1885 37),Z6678,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2877 52),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,Z5739,Z1354,Z1354⟩,⟨Z2170,Z7206,Z2170,Z2170⟩,Z3158⟩,⟨⟨(R u27 Z518 27),Z4440,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1521 u22 22),Z6158,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2437,Z7511,Z2437,Z2437⟩,Z3291⟩,⟨⟨Z776,Z4632,Z776,Z776⟩,⟨(R u80 Z1651 80),Z6454,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u37 Z2719 37),Z7711,(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3572⟩,⟨⟨Z1134,Z5179,Z1134,Z1134⟩,⟨(R u101 Z1904 101),Z7058,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2918 57),Z3841⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),(R Z4288 u112 112),(R (R u68 Z191 68) u76 76),(R (R u68 Z191 68) u76 76)⟩,⟨(R u91 Z1387 91),(R Z5849 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 (R Z2275 u76 76) 108) u112 112),Z7247,(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R u108 (R Z2275 u76 76) 108) u112 112)⟩,Z3195⟩,⟨⟨Z630,Z4490,Z630,Z630⟩,⟨Z1542,Z6201,Z1542,Z1542⟩,⟨(R u52 Z2553 52),(R Z7569 u85 85),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3317⟩,⟨⟨(R Z905 u22 22),Z4676,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1752,Z6490,Z1752,Z1752⟩,⟨Z2791,Z7773,Z2791,Z2791⟩,Z3632⟩,⟨⟨(R u119 Z1194 119),Z5413,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1986 101),(R Z7095 u85 85),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2944 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4112 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1242,(R (R Z5466 u22 22) u112 112),Z1242,Z1242⟩,⟨(R u121 Z2093 121),Z7122,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z406,(R Z4348 u22 22),Z406,Z406⟩,⟨(R u91 Z1427 91),Z6113,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,Z7335,Z2348,Z2348⟩,(R u119 Z3239 119)⟩,⟨⟨Z681,Z4540,Z681,Z681⟩,⟨(R u27 Z1572 27),Z6282,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u119 Z2632 119),Z7640,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3432⟩,⟨⟨(R u91 Z964 91),Z4726,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 Z1846 108),Z6608,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u119 Z2854 119),Z3718⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4166,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1307,(R Z5506 u22 22),Z1307,Z1307⟩,⟨Z2148,Z7149,Z2148,Z2148⟩,(R u57 Z3106 57)⟩,⟨⟨Z475,(R Z4394 u112 112),Z475,Z475⟩,⟨(R Z1499 u85 85),Z6134,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2387,Z7387,Z2387,Z2387⟩,Z3273⟩,⟨⟨Z739,(R Z4594 u112 112),Z739,Z739⟩,⟨(R Z1630 u16 16),(R Z6404 u85 85),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u52 Z2661 52),Z7677,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3510⟩,⟨⟨Z1026,(R Z5091 u22 22),Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z7041,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u119 Z2888 119),Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4230,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1358,(R Z5770 u112 112),Z1358,Z1358⟩,⟨(R u108 Z2198 108),(R Z7219 u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3174⟩,⟨⟨(R u91 Z554 91),Z4448,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1528,Z6166,Z1528,Z1528⟩,⟨(R (R Z2457 u16 16) u44 44),Z7523,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3297⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4650 u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6460,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),Z7731,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z5321 u22 22),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1936 101),Z7065,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2931 121),Z3861⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4300,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1391 91),Z5857,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z7257,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3199⟩,⟨⟨(R Z642 u5 5),Z4504,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1546,Z6209,Z1546,Z1546⟩,⟨Z2560,(R Z7577 u85 85),Z2560,Z2560⟩,Z3326⟩,⟨⟨Z910,Z4684,Z910,Z910⟩,⟨Z1763,Z6502,Z1763,Z1763⟩,⟨Z2796,Z7805,Z2796,Z2796⟩,Z3639⟩,⟨⟨(R u8 Z1207 8),(R Z5430 u22 22),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u119 (R u101 Z1996 101) 119),(R Z7099 u85 85),(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,(R u57 Z2949 57),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4074 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1219,(R Z5439 u22 22),Z1219,Z1219⟩,⟨Z2011,Z7107,Z2011,Z2011⟩,(R u57 Z2955 57)⟩,⟨⟨(R u8 Z308 8),(R Z4316 u22 22),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1398 27),Z5886,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z7271,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3204⟩,⟨⟨Z665,Z4516,Z665,Z665⟩,⟨Z1551,(R Z6241 u85 85),Z1551,Z1551⟩,⟨Z2584,(R Z7597 u85 85),Z2584,Z2584⟩,Z3341⟩,⟨⟨Z924,Z4696,Z924,Z924⟩,⟨Z1788,Z6513,Z1788,Z1788⟩,Z2802,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4132 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1252 u72 72),(R Z5475 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2122,Z7129,Z2122,Z2122⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z434 65),(R Z4356 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1457,(R Z6120 u85 85),Z1457,Z1457⟩,⟨(R Z2355 u38 38),Z7345,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u119 Z3257 119)⟩,⟨⟨(R u80 Z698 80),Z4550,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1590 91),Z6357,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2650 52),Z7647,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3439⟩,⟨⟨(R u91 Z979 91),(R Z4911 u76 76),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u68 Z1857 68),Z6618,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2859,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4180,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1331,Z5613,Z1331,Z1331⟩,⟨(R u108 Z2157 108),Z7176,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z506 u76 76),Z4414,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1506,Z6140,Z1506,Z1506⟩,⟨Z2427,Z7501,Z2427,Z2427⟩,Z3278⟩,⟨⟨(R u80 Z755 80),Z4612,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1641,(R Z6420 u85 85),Z1641,Z1641⟩,⟨(R u52 Z2666 52),Z7691,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3525⟩,⟨⟨Z1053,(R Z5100 u22 22),Z1053,Z1053⟩,⟨(R u101 Z1896 101),Z7047,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2899,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1378 91),Z5779,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2251 108),Z7230,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3183⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z4462,(R (R (R Z587 u4 4) u16 16) u44 44),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨Z1535,Z6180,Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z7541,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3308⟩,⟨⟨(R u1 Z836 1),(R Z4660 u112 112),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6472,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7745,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3613⟩,⟨⟨Z1151,Z5378,Z1151,Z1151⟩,⟨(R u37 Z1959 37),Z7085,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2936 121),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4092 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1229,(R Z5452 u22 22),Z1229,Z1229⟩,⟨(R (R Z2059 u72 72) u112 112),Z7112,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z348 u72 72),(R Z4326 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1402 27),Z5906,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z7311,Z2325,Z2325⟩,Z3208⟩,⟨⟨Z670,(R Z4528 u112 112),Z670,Z670⟩,⟨(R u27 Z1558 27),Z6249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2588 u116 116),(R Z7611 u85 85),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3376⟩,⟨⟨Z932,Z4710,Z932,Z932⟩,⟨Z1817,Z6560,Z1817,Z1817⟩,(R u119 Z2834 119),Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5490 u22 22) u112 112),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2135,Z7136,Z2135,Z2135⟩,Z3052⟩,⟨⟨(R u65 Z447 65),(R Z4364 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,Z6124,Z1476,Z1476⟩,⟨(R Z2377 u112 112),Z7354,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3266⟩,⟨⟨Z704,Z4572,Z704,Z704⟩,⟨(R u91 Z1597 91),Z6369,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2654 52),Z7654,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3446⟩,⟨⟨Z989,(R (R Z4962 u22 22) u76 76),Z989,Z989⟩,⟨(R u37 Z1880 37),Z6653,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2873,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4194 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1350,(R Z5734 u112 112),Z1350,Z1350⟩,⟨Z2161,Z7182,Z2161,Z2161⟩,(R u121 Z3144 121)⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨Z1513,Z6150,Z1513,Z1513⟩,⟨(R Z2432 u112 112),Z7506,(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3282⟩,⟨⟨(R u80 Z760 80),(R Z4624 u112 112),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1648 80),Z6450,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2700,Z7706,Z2700,Z2700⟩,Z3568⟩,⟨⟨(R (R Z1066 u5 5) u22 22),Z5163,(R (R Z1066 u5 5) u22 22),(R (R Z1066 u5 5) u22 22)⟩,⟨(R u101 Z1901 101),(R Z7055 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2911 u116 116),Z3835⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z4272,(R (R (R u68 Z188 68) u72 72) u76 76),(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨(R u91 Z1382 91),(R Z5839 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),Z7238,(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,Z3192⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z4478,(R (R (R Z591 u4 4) u16 16) u44 44),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1539,Z6188,Z1539,Z1539⟩,⟨Z2537,Z7565,Z2537,Z2537⟩,(R Z3314 u112 112)⟩,⟨⟨Z892,(R Z4668 u112 112),Z892,Z892⟩,⟨(R Z1734 u38 38),Z6481,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2781,Z7767,Z2781,Z2781⟩,Z3617⟩,⟨⟨(R u119 Z1183 119),Z5408,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u37 Z1971 37),Z7090,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2941 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1236,(R Z5461 u22 22),Z1236,Z1236⟩,⟨(R (R Z2063 u72 72) u112 112),Z7118,(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u8 (R u6 Z357 6) 8),(R (R Z4342 u22 22) u112 112),(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨(R u91 Z1422 91),Z6104,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2341,Z7332,Z2341,Z2341⟩,(R Z3232 u55 55)⟩,⟨⟨Z678,Z4536,Z678,Z678⟩,⟨(R u27 Z1565 27),Z6264,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,Z7635,Z2592,Z2592⟩,Z3408⟩,⟨⟨Z936,Z4720,Z936,Z936⟩,⟨(R u52 Z1824 52),Z6577,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u119 Z2841 119),Z3706⟩⟩,⟨⟨⟨Z35,Z4156,Z35,Z35⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5497 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),Z7142,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3097 108)⟩,⟨⟨Z465,Z4372,Z465,Z465⟩,⟨(R Z1495 u85 85),Z6130,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2381 u112 112),Z7372,(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3270⟩,⟨⟨Z716,Z4584,Z716,Z716⟩,⟨(R Z1627 u16 16),Z6389,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u52 Z2658 52),Z7662,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3491⟩,⟨⟨Z1016,(R Z5058 u22 22),Z1016,Z1016⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7037,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u52 Z2878 52),Z3783⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4212,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,Z5747,Z1355,Z1355⟩,⟨Z2181,Z7207,Z2181,Z2181⟩,Z3166⟩,⟨⟨(R u27 Z522 27),(R Z4442 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1522 u22 22),Z6159,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2438,Z7512,Z2438,Z2438⟩,Z3292⟩,⟨⟨(R u80 Z806 80),Z4640,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1652 80),Z6456,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u37 Z2720 37),Z7722,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3575⟩,⟨⟨Z1136,Z5188,Z1136,Z1136⟩,⟨(R u101 Z1932 101),Z7059,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2928 57),Z3854⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),Z4290,(R (R (R u68 Z192 68) u72 72) u76 76),(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨(R u91 Z1388 91),(R Z5851 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z7249,Z2276,Z2276⟩,Z3196⟩,⟨⟨Z637,Z4498,Z637,Z637⟩,⟨Z1543,Z6202,Z1543,Z1543⟩,⟨(R u52 Z2554 52),(R Z7570 u85 85),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3321⟩,⟨⟨(R Z906 u22 22),Z4678,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1760,Z6492,Z1760,Z1760⟩,⟨Z2792,Z7775,Z2792,Z2792⟩,Z3633⟩,⟨⟨(R Z1195 u85 85),(R Z5420 u22 22),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 (R u101 Z1987 101) 119),(R Z7096 u85 85),(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u121 Z2945 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4114 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1245,(R Z5467 u22 22),Z1245,Z1245⟩,⟨(R u121 Z2106 121),Z7123,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u1 Z411 1),(R Z4350 u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1429 91),Z6114,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z7337,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3241⟩,⟨⟨(R u6 Z688 6),Z4542,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u91 Z1580 91),Z6291,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u119 Z2639 119),Z7642,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3433⟩,⟨⟨(R u91 Z967 91),Z4728,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u68 Z1848 68),Z6609,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u119 Z2855 119),Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1324,(R Z5507 u22 22),Z1324,Z1324⟩,⟨Z2150,Z7151,Z2150,Z2150⟩,(R u57 Z3112 57)⟩,⟨⟨Z478,(R Z4396 u112 112),Z478,Z478⟩,⟨Z1500,Z6136,Z1500,Z1500⟩,⟨Z2388,Z7396,Z2388,Z2388⟩,Z3274⟩,⟨⟨(R u80 Z751 80),(R Z4596 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1631 u16 16),(R Z6405 u85 85),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u52 Z2662 52),Z7679,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3512⟩,⟨⟨(R u68 Z1027 68),(R Z5094 u22 22),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1892 101),Z7042,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u119 Z2889 119),Z3811⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4239,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1363 27),(R Z5772 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),(R Z7221 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3175⟩,⟨⟨(R u91 Z555 91),Z4452,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1529,Z6168,Z1529,Z1529⟩,⟨(R (R Z2458 u16 16) u44 44),Z7525,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3299⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4652 u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6461,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7733,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3598⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z5322 u22 22),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1937 101),Z7067,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2932 121),Z3863⟩⟩,⟨⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4304,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨(R u91 Z1393 91),Z5863,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z7259,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3200⟩,⟨⟨(R Z643 u5 5),Z4506,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1547,Z6221,Z1547,Z1547⟩,⟨Z2566,(R Z7580 u85 85),Z2566,Z2566⟩,Z3327⟩,⟨⟨Z913,Z4686,Z913,Z913⟩,⟨Z1765,Z6503,Z1765,Z1765⟩,⟨Z2797,Z7807,Z2797,Z2797⟩,Z3641⟩,⟨⟨Z1208,(R Z5431 u22 22),Z1208,Z1208⟩,⟨(R u101 Z1997 101),(R Z7101 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57),(R Z4060 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4078 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u8 Z1220 8),(R Z5441 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2029 8),Z7108,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u8 Z310 8),(R Z4320 u22 22),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u27 Z1399 27),Z5890,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z7280,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3205⟩,⟨⟨Z666,Z4520,Z666,Z666⟩,⟨Z1552,Z6245,Z1552,Z1552⟩,⟨Z2585,(R Z7606 u85 85),Z2585,Z2585⟩,Z3372⟩,⟨⟨Z927,Z4700,Z927,Z927⟩,⟨Z1812,Z6538,Z1812,Z1812⟩,Z2803,Z3666⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4136,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1253 u72 72),(R Z5477 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2124,Z7131,Z2124,Z2124⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z437 65),(R Z4358 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1467,Z6121,Z1467,Z1467⟩,⟨Z2365,Z7347,Z2365,Z2365⟩,Z3260⟩,⟨⟨(R u80 Z700 80),Z4552,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1591 91),Z6362,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2651 52),Z7649,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3441⟩,⟨⟨(R u91 Z980 91),(R Z4948 u76 76),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6620,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,(R u52 Z2870 52),Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4182,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1344,Z5614,Z1344,Z1344⟩,⟨(R u108 Z2158 108),Z7177,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z507 u76 76),Z4416,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1507,Z6145,Z1507,Z1507⟩,⟨(R Z2429 u112 112),Z7502,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3279⟩,⟨⟨(R u80 Z757 80),Z4614,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1642 80),(R Z6425 u85 85),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u52 Z2667 52),Z7692,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3563⟩,⟨⟨Z1057,Z5117,Z1057,Z1057⟩,⟨(R u101 Z1897 101),Z7050,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2900,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4256 u22 22),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1379 91),Z5780,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z7232,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3186⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4464,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1536,(R Z6181 u85 85),Z1536,Z1536⟩,⟨(R u121 Z2525 121),Z7543,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3311 u112 112)⟩,⟨⟨(R u65 Z866 65),(R Z4662 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6473,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7747,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3614⟩,⟨⟨Z1180,Z5403,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z7086,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2937 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4094 u76 76) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1231,(R Z5454 u22 22),Z1231,Z1231⟩,⟨(R Z2060 u72 72),Z7113,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z349 u72 72),(R Z4328 u22 22),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u27 Z1403 27),Z5922,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z7312,Z2329,Z2329⟩,Z3209⟩,⟨⟨Z671,Z4530,Z671,Z671⟩,⟨(R u27 Z1559 27),Z6257,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2589 u116 116),(R Z7622 u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3378⟩,⟨⟨Z933,Z4712,Z933,Z933⟩,⟨Z1818,Z6569,Z1818,Z1818⟩,(R u119 Z2837 119),Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5494 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2137,Z7137,Z2137,Z2137⟩,(R Z3075 u44 44)⟩,⟨⟨Z455,(R Z4366 u22 22),Z455,Z455⟩,⟨Z1477,Z6125,Z1477,Z1477⟩,⟨(R Z2378 u112 112),Z7359,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3267⟩,⟨⟨(R u80 Z709 80),Z4574,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1598 91),Z6370,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2655 52),Z7655,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3447⟩,⟨⟨(R u52 Z1002 52),(R Z5017 u76 76),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1882 37),Z6670,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2874,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4196 u22 22),Z88,Z88⟩,⟨Z1351,(R Z5735 u112 112),Z1351,Z1351⟩,⟨Z2162,Z7203,Z2162,Z2162⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z511 u76 76),Z4434,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1516,Z6152,Z1516,Z1516⟩,⟨(R Z2433 u112 112),Z7507,(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3283⟩,⟨⟨Z765,Z4626,Z765,Z765⟩,⟨(R u80 Z1649 80),Z6452,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u37 Z2706 37),Z7707,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3569⟩,⟨⟨(R (R Z1067 u5 5) u22 22),Z5168,(R (R Z1067 u5 5) u22 22),(R (R Z1067 u5 5) u22 22)⟩,⟨(R u101 Z1902 101),Z7056,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2915 57),Z3837⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z4276,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R u91 Z1383 91),(R Z5847 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),Z7240,(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,Z3193⟩,⟨⟨Z618,(R Z4486 u112 112),Z618,Z618⟩,⟨Z1540,Z6194,Z1540,Z1540⟩,⟨Z2541,(R Z7567 u85 85),Z2541,Z2541⟩,(R Z3315 u112 112)⟩,⟨⟨Z898,(R Z4670 u112 112),Z898,Z898⟩,⟨(R Z1735 u38 38),Z6482,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2784,Z7770,Z2784,Z2784⟩,Z3619⟩,⟨⟨(R u119 Z1184 119),Z5409,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u37 Z1973 37),Z7092,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2942 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4104 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1238,(R Z5462 u22 22),Z1238,Z1238⟩,⟨(R u57 Z2067 57),Z7119,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u8 Z363 8),(R (R Z4344 u22 22) u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1424 91),Z6105,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,Z7333,Z2342,Z2342⟩,(R Z3233 u55 55)⟩,⟨⟨(R u6 Z679 6),Z4538,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u27 Z1566 27),Z6269,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2593 u116 116),Z7637,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3415⟩,⟨⟨(R u27 Z941 27),Z4722,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u52 Z1830 52),Z6605,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u119 Z2850 119),Z3708⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4162 u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5499 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2145 108),Z7146,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z471,Z4374,Z471,Z471⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨Z2382,Z7374,Z2382,Z2382⟩,Z3271⟩,⟨⟨(R Z722 u70 70),Z4588,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1628,(R Z6401 u85 85),Z1628,Z1628⟩,⟨(R u52 Z2659 52),Z7664,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3495⟩,⟨⟨(R u68 Z1018 68),(R Z5089 u22 22),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1889 101),Z7039,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2883 u55 55),Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,Z5749,Z1356,Z1356⟩,⟨(R Z2193 u44 44),Z7209,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3172⟩,⟨⟨(R u27 Z528 27),(R Z4444 u112 112),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1524 u22 22),Z6160,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2443,Z7514,Z2443,Z2443⟩,Z3294⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4644,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1654,Z6457,Z1654,Z1654⟩,⟨(R Z2722 u55 55),Z7724,(R Z2722 u55 55),(R Z2722 u55 55)⟩,Z3589⟩,⟨⟨Z1139,Z5189,Z1139,Z1139⟩,⟨(R u101 Z1933 101),Z7060,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2929 57),Z3858⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z4292,(R (R (R u68 Z193 68) u72 72) u76 76),(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨(R u91 Z1389 91),Z5853,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),Z7251,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3197⟩,⟨⟨(R Z639 u5 5),Z4500,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1544,Z6203,Z1544,Z1544⟩,⟨(R u52 Z2555 52),(R Z7573 u85 85),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3323⟩,⟨⟨(R Z908 u22 22),Z4680,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1761,Z6497,Z1761,Z1761⟩,⟨Z2793,Z7782,Z2793,Z2793⟩,Z3635⟩,⟨⟨Z1201,(R Z5425 u22 22),Z1201,Z1201⟩,⟨(R u101 Z1988 101),(R Z7097 u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2946,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1248 u72 72),(R Z5469 u22 22),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2109 121),Z7125,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u1 Z415 1),(R Z4352 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1446 u76 76),Z6116,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R Z2351 u38 38),Z7338,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u119 Z3245 119)⟩,⟨⟨(R u6 Z689 6),Z4544,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u91 Z1584 91),(R Z6349 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2644 u116 116),Z7643,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3434⟩,⟨⟨(R u91 Z970 91),Z4730,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u68 Z1851 68),Z6610,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u119 Z2856 119),Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4174,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1325,(R Z5508 u22 22),Z1325,Z1325⟩,⟨(R u108 Z2154 108),Z7160,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z480,Z4398,Z480,Z480⟩,⟨Z1501,Z6137,Z1501,Z1501⟩,⟨Z2389,(R Z7489 u85 85),Z2389,Z2389⟩,Z3275⟩,⟨⟨(R u80 Z752 80),Z4598,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1632 u16 16),(R Z6413 u85 85),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2663 52),Z7681,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3517⟩,⟨⟨(R u68 Z1029 68),(R (R Z5095 u22 22) u112 112),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1893 101),Z7043,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u119 Z2893 119),Z3813⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4242,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1365 27),Z5774,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),Z7227,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3178⟩,⟨⟨(R u91 Z557 91),Z4456,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1530,Z6169,Z1530,Z1530⟩,⟨(R (R Z2460 u16 16) u44 44),Z7531,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3301⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4654 u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6462,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7738,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3601⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z5323 u22 22),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1939 101),(R Z7082 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2933 121),Z3864⟩⟩,⟨⟨⟨Z300,Z4308,Z300,Z300⟩,⟨(R u27 Z1395 27),Z5864,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z7266,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3201⟩,⟨⟨(R Z644 u5 5),Z4508,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1548,Z6222,Z1548,Z1548⟩,⟨Z2573,(R Z7582 u85 85),Z2573,Z2573⟩,Z3331⟩,⟨⟨Z916,Z4688,Z916,Z916⟩,⟨Z1773,Z6504,Z1773,Z1773⟩,⟨Z2799,Z7809,Z2799,Z2799⟩,Z3642⟩,⟨⟨(R u8 Z1209 8),(R Z5432 u22 22),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z7102 u85 85),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u57 Z2951 57),(R (R Z4064 u22 22) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27921 ok27921)
