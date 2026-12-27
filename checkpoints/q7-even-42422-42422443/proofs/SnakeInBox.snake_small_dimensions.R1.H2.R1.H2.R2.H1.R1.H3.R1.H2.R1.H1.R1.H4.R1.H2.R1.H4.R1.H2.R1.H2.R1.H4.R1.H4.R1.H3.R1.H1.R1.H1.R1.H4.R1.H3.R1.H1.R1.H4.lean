import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 8781713113267584204826) (lf 57349)) (node (lf 15235063971) (lf 1026927929504596020) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311901) (lf 1144006672785145896) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195735) (lf 130853897240686) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 756688309946753156) (lf 3424553) (lf 8191237171017337569328) (lf 756688309946753156)) (node (lf 11342749833) (lf 1134992877669023772) (lf 11342749833) (lf 11342749833)) (node (lf 96718788228421268288241712) (lf 9371954901322555981888) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911047) (lf 8707863076682223829000) (lf 16040911047) (lf 16040911047))) (node (node (lf 7895918115861830975622) (lf 3162463) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458762415) (lf 1135032460087623780) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679557) (lf 135799082319884) (lf 1679557) (lf 1679557)) (node (lf 140203773255855) (lf 8707754992490189996044) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 18144022421519) (lf 878287699444989976) (lf 18144022421519) (lf 18144022421519)) (node (lf 93696104730989123072213014) (lf 7084387479601361141788) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 1112496870435356698) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 129753110380576) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335443) (lf 70926620958785) (lf 7231970441589584003104) (lf 1335443)) (node (lf 99517413499043) (lf 1144021520621748288) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665309) (lf 9150422824656682041388) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329633) (lf 6936615357632695353352) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1171471) (lf 3408183) (lf 8781541999571487998020) (lf 1171471)) (node (lf 33538393350181) (lf 1008898685172187176) (lf 33538393350181) (lf 33538393350181)) (node (lf 1597507) (lf 9298276029010826690656) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 122055186694156) (lf 1925227) (lf 1925227))) (node (node (lf 32437673631771) (lf 3391851) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737416605737) (lf 1008889885857742872) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 135799216537614) (lf 7449731087) (lf 7449731087)) (node (lf 1007699) (lf 107761669537806) (lf 1007699) (lf 1007699))) (node (node (lf 105014032031887) (lf 1026927927893983260) (lf 105014032031887) (lf 105014032031887)) (node (lf 1515577) (lf 8412670146501176623132) (lf 1515577) (lf 1515577)) (node (lf 136354475966616) (lf 891800691847618592) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980599003) (lf 122057602613296) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 8191345248612301635616) (lf 13221798021)) (node (lf 6912548903) (lf 1117015865977405536) (lf 6912548903) (lf 6912548903)) (node (lf 9298023808194401697964) (lf 9298276000423524368428) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 130851011411976) (lf 15772475619) (lf 15772475619))) (node (node (lf 97316511015049) (lf 3522881) (lf 8781650087062056714310) (lf 97316511015049)) (node (lf 12684992677) (lf 963872584503050298) (lf 12684992677) (lf 12684992677)) (node (lf 1026937276495052932) (lf 1112477078017802248) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8389501035) (lf 7305631306099873546252) (lf 8389501035) (lf 8389501035))) (node (node (lf 981886983952621714) (lf 3424633) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864788446912544936) (lf 6862945485923151052828) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15034073232) (lf 16577331248) (lf 15034073232) (lf 15034073232)) (node (lf 1859795) (lf 8707601871202370748430) (lf 1859795) (lf 1859795))) (node (node (lf 53330676293663) (lf 954870334661230632) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711688377) (lf 9372080982320913285148) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 990890335318802468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 13154385988) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1122313) (lf 3162395) (lf 8707709969688055742500) (lf 1122313)) (node (lf 31338833158153) (lf 1134990678645768216) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 7231916385199915925512) (lf 15906676933) (lf 15906676933))) (node (node (lf 10109185075051814371347) (lf 3342667) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8707709976289488437388) (lf 1008922874427998292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745551) (lf 806222408020246540) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 7305703363693911605260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386186381) (lf 3539327) (lf 103914386186381) (lf 103914386186381)) (node (lf 93091568025198314593337380) (lf 9297933718055750565916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916741) (lf 15838576691) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 96767358402586) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 1135014320024813612) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 9372080983420424912926) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1062957276212330564) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139544861982818492) (lf 6936696432321592819738) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 286727) (lf 70927023808577) (lf 6936714450018637217824) (lf 286727)) (node (lf 24741763391523) (lf 878307492936286266) (lf 24741763391523) (lf 24741763391523)) (node (lf 68723570745373) (lf 9298167911833444024360) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202833862815) (lf 5903588682303826657288) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1155085) (lf 3359023) (lf 8191345257408394657840) (lf 1155085)) (node (lf 6789194545579406164104) (lf 783713206245113886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228420168508112928) (lf 9372062987713613070400) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143297191) (lf 1062924287440945160) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1261025489527685128) (lf 3342687) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819226767) (lf 1144052853481914492) (lf 12819226767) (lf 12819226767)) (node (lf 14832738501) (lf 16577052686) (lf 14832738501) (lf 14832738501)) (node (lf 1144045712696787118) (lf 8707854071681992327180) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 52231030448159) (lf 1008913529116033048) (lf 52231030448159) (lf 52231030448159)) (node (lf 1515671) (lf 9150422815860589019164) (lf 1515671) (lf 1515671)) (node (lf 16711950551) (lf 1112511164086730778) (lf 16711950551) (lf 16711950551)) (node (lf 1693419988264583224) (lf 103365099356196) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1089541) (lf 3227907) (lf 8781496943784004911136) (lf 1089541)) (node (lf 125905424130181) (lf 126456924258376) (lf 125905424130181) (lf 125905424130181)) (node (lf 139100906021021) (lf 9150449846254446313516) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 8781289765007005958152) (lf 1843423) (lf 1843423))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 990899678751719492) (lf 9961593105864873598986)) (node (lf 59927477755949) (lf 837764098355052588) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630403) (lf 2023475) (lf 1630403) (lf 1630403)) (node (lf 8255299691) (lf 5903651734897633214476) (lf 8255299691) (lf 8255299691))) (node (node (lf 85232590957989897477251082) (lf 3285391) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11215908654132681343016) (lf 9298275989428408090648) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695887) (lf 16577151002) (lf 1695887) (lf 1695887)) (node (lf 2023669) (lf 129751902421006) (lf 2023669) (lf 2023669))) (node (node (lf 122608365592719) (lf 1135014318951071772) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 9298122869240100470812) (lf 8120639541) (lf 8120639541)) (node (lf 6241869851) (lf 999897534305124384) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 107764756545596) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3162383) (lf 8781650066171335786528) (lf 4764803079)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 9298023808193998979228) (lf 837765193034842158) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162274341) (lf 8117261021547782684680) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11879456911) (lf 3227973) (lf 1071965571556163654) (lf 11879456911)) (node (lf 15906349229) (lf 1135009370343440442) (lf 15906349229) (lf 15906349229)) (node (lf 98530627489893313900199942) (lf 882803942382665736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693613) (lf 8781370831999322030092) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521691) (lf 3539321) (lf 51129505521691) (lf 51129505521691)) (node (lf 864788446778294416) (lf 8264898035527627112476) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5704933395) (lf 16577429564) (lf 5704933395) (lf 5704933395)) (node (lf 8389599349) (lf 7305757407988951777294) (lf 8389599349) (lf 8389599349))) (node (node (lf 53330676293657) (lf 1135014319756378152) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 7084324430306089467934) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 135800692932644) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 130855172161606) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9740205143286557491204) (lf 3490077) (lf 8191345250811324891172) (lf 9740205143286557491204)) (node (lf 10920688686960707141640) (lf 774704907478728732) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12819325087) (lf 1144016568389795898) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 7231970428395444469768) (lf 15369543845) (lf 15369543845))) (node (node (lf 945853788618670227) (lf 3539285) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61026184060943) (lf 1144030863249358932) (lf 61026184060943) (lf 61026184060943)) (node (lf 12175328519692063621130) (lf 806232303625043980) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8523735147) (lf 8781442889593360089100) (lf 8523735147) (lf 8523735147))) (node (node (lf 121506840682637) (lf 107213927612460) (lf 121506840682637) (lf 121506840682637)) (node (lf 134702591025317) (lf 783712101901647900) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 15972810803) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549813) (lf 120956614574106) (lf 16980549813) (lf 16980549813))) (node (node (lf 123708011454621) (lf 107214061240366) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 9150359772062875484200) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 990900781685899334) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634616894) (lf 8117360110635189665818) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 8781388857392947822624) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 107215269199936) (lf 55528894308389) (lf 55528894308389)) (node (lf 95509714830349899919622172) (lf 9372080988917983051816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 8190984947447971807240) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9887652997285959254020) (lf 3211569) (lf 8781650074967428808752) (lf 9887652997285959254020)) (node (lf 15772115117) (lf 1008893187614048286) (lf 15772115117) (lf 15772115117)) (node (lf 106115557171361) (lf 1117015860944044104) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711999657) (lf 84671790792716) (lf 16711999657) (lf 16711999657))) (node (node (lf 1261038684137005064) (lf 3424613) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 131404458745999) (lf 7084261376612771282968) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738445) (lf 882803942785318926) (lf 14832738445) (lf 14832738445)) (node (lf 7449976881) (lf 8781713105571002810380) (lf 7449976881) (lf 7449976881))) (node (node (lf 88521357615247) (lf 878288799225069596) (lf 88521357615247) (lf 88521357615247)) (node (lf 1466519) (lf 7822284264148849655836) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 738678307805233184) (lf 15101239449) (lf 15101239449)) (node (lf 2056315) (lf 122056797306916) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 8707745996286051516448) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 963886881576763476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557073053) (lf 1144008871808401452) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101304993) (lf 90169080578056) (lf 15101304993) (lf 15101304993))) (node (node (lf 96217938911367) (lf 3473723) (lf 8781713136357328388164) (lf 96217938911367)) (node (lf 59926403915789) (lf 1008900884195442732) (lf 59926403915789) (lf 59926403915789)) (node (lf 55531042054213) (lf 806221308240166920) (lf 55531042054213) (lf 55531042054213)) (node (lf 16846266603) (lf 8117261023746805940236) (lf 16846266603) (lf 16846266603))) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 106114751783081) (lf 7084261378811794538524) (lf 106114751783081) (lf 106114751783081)) (node (lf 16040845519) (lf 16577200160) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 6051252710184853962766) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104910) (lf 878307491057238046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825541145) (lf 9298167905236374257692) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 98417029152800) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 129754989428796) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3293455) (lf 1071944680835235872) (lf 11208302727)) (node (lf 15503581351) (lf 1135043458626453624) (lf 15503581351) (lf 15503581351)) (node (lf 4362592287) (lf 1026916379263565870) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382180388) (lf 6493974564656153624584) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 10805715085) (lf 3162439) (lf 1062970466929311836) (lf 10805715085)) (node (lf 130304007577765) (lf 1116998270368809024) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035945575865442498) (lf 990866690986631176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104127639781) (lf 7231862344203410636812) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 33537319477261) (lf 3391869) (lf 33537319477261) (lf 33537319477261)) (node (lf 417827) (lf 6641602571436743295004) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 13289021510) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 8781541969884674048014) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756967207516209176) (lf 878300894926897196) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 11585104750433446281242) (lf 9297942726354516951070) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839492374438441861204) (lf 990888681219186736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527037) (lf 130856648556636) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 84122371432583) (lf 3211553) (lf 8707863092075386617892) (lf 84122371432583)) (node (lf 11342766245) (lf 864776900026302492) (lf 11342766245) (lf 11342766245)) (node (lf 17114325151) (lf 1035933474257174592) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 882780302345797640) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10268893331) (lf 3473751) (lf 10268893331) (lf 10268893331)) (node (lf 11142328850567594819598) (lf 1135024763506229334) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925325) (lf 882803942651101196) (lf 1925325) (lf 1925325)) (node (lf 8523735087) (lf 8707709956493916209164) (lf 8523735087) (lf 8523735087))) (node (node (lf 990879889489084556) (lf 116561319952468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1098981675520925874) (lf 8412499009715336232988) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104419007622332438) (lf 1048627) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9298276040562678857908) (lf 10335813658) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123708011454609) (lf 1116999921649516590) (lf 123708011454609) (lf 123708011454609)) (node (lf 33539064438813) (lf 837761894499958824) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 1112519964609069148) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 8191237158922709663770) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1597573) (lf 8658067521) (lf 8117360113933724549152) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1026927930309902400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 7084360466799689891884) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371950412022486253726) (lf 78074452492296) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 918820095555379332) (lf 3473717) (lf 8707854098070271393852) (lf 918820095555379332)) (node (lf 128655344124076) (lf 774711504548495400) (lf 128655344124076) (lf 128655344124076)) (node (lf 869299194305118368) (lf 1144040757645852744) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15436906664) (lf 103363488743436) (lf 15436906664) (lf 15436906664))) (node (node (lf 12416458905) (lf 3359079) (lf 12416458905) (lf 12416458905)) (node (lf 3288719405) (lf 864774696171208728) (lf 3288719405) (lf 3288719405)) (node (lf 7449731143) (lf 999897533097164814) (lf 7449731143) (lf 7449731143)) (node (lf 202318730330160) (lf 87970459942926) (lf 202318730330160) (lf 202318730330160))) (node (node (lf 122606352326799) (lf 107212853280796) (lf 122606352326799) (lf 122606352326799)) (node (lf 1368215) (lf 9298023790048298139676) (lf 1368215) (lf 1368215)) (node (lf 123159665344664) (lf 846764698862321696) (lf 123159665344664) (lf 123159665344664)) (node (lf 8523833403) (lf 103365904662576) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 8191246169420499304480) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1144030866671910996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100905971885) (lf 9371900847131911159852) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837191354318991) (lf 3309885) (lf 8707854103567829532742) (lf 927837191354318991)) (node (lf 11879686309) (lf 1144008873016803372) (lf 11879686309) (lf 11879686309)) (node (lf 11953940565910645915652) (lf 16577003528) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1958123) (lf 6051252709085342334988) (lf 1958123) (lf 1958123))) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 97318390276241) (lf 9297870667660967264284) (lf 97318390276241) (lf 97318390276241)) (node (lf 15034073292) (lf 16577232932) (lf 15034073292) (lf 15034073292)) (node (lf 2023603) (lf 720654014295048206) (lf 2023603) (lf 2023603))) (node (node (lf 35736342749213) (lf 878296496611885096) (lf 35736342749213) (lf 35736342749213)) (node (lf 12416622745) (lf 9371972895929856196636) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 846775147242684452) (lf 16846151899) (lf 16846151899)) (node (lf 70926889492541) (lf 120959433146436) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355835527) (lf 3375385) (lf 8707655926492527198244) (lf 13355835527)) (node (lf 22542605918217) (lf 774702708455473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341883) (lf 1144009971320029230) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 6936714436824497684488) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 11879587985) (lf 3490121) (lf 11879587985) (lf 11879587985)) (node (lf 103915460010125) (lf 125353990062152) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 1062947927477813256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135037413930598604) (lf 8781388846397831544844) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10478164998020239958042) (lf 3359103) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1466531) (lf 7895981168451274506268) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 14764925020) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 990869991937769486) (lf 7852564533) (lf 7852564533))) (node (node (lf 106113677910169) (lf 954870334929666092) (lf 106113677910169) (lf 106113677910169)) (node (lf 138001394393243) (lf 1008893184392626206) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 990895278289027123) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054703804) (lf 14899216478) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 684626317392527492) (lf 3227941) (lf 7231970450385677025328) (lf 684626317392527492)) (node (lf 97318121808009) (lf 1008892088102420508) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862567473) (lf 9150539929242110165056) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400242012121219110) (lf 8191345235418162102280) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10671546515) (lf 3195229) (lf 10671546515) (lf 10671546515)) (node (lf 16040468655) (lf 1117015862554853472) (lf 16040468655) (lf 16040468655)) (node (lf 1794243) (lf 999897532962947084) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 8781532961585907662860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 990895282853224588) (lf 126456924602470) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466967) (lf 9371729701549977747484) (lf 466967) (lf 466967)) (node (lf 14967038103) (lf 720660606197432346) (lf 14967038103) (lf 14967038103)) (node (lf 974935) (lf 107762877497376) (lf 974935) (lf 974935))) (node (node (lf 8265006124671490523280) (lf 878307492533633076) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738221977629) (lf 9298023796645367906344) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658228184424664186958) (lf 122057804218462) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1148553160883421374) (lf 8781641055673546145818) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 1062934183045595162) (lf 155653)) (node (lf 1368227) (lf 1116999922052169780) (lf 1368227) (lf 1368227)) (node (lf 33538661785629) (lf 8265096200508301541416) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 5239505895649074839560) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 106507) (lf 3457321) (lf 8707746005082144538672) (lf 106507)) (node (lf 12416589993) (lf 1144000076923781148) (lf 12416589993) (lf 12416589993)) (node (lf 96718788228421268288241696) (lf 9150611986836148224064) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 8781650052977196253192) (lf 16040911015) (lf 16040911015))) (node (node (lf 1253401) (lf 3211615) (lf 1253401) (lf 1253401)) (node (lf 131403519221903) (lf 1144039659342381156) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810637) (lf 9529876494) (lf 1810637) (lf 1810637)) (node (lf 1144045712696983758) (lf 8781541968785162420236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 52229017165847) (lf 878307490654584856) (lf 52229017165847) (lf 52229017165847)) (node (lf 1515699) (lf 7822257242551085383708) (lf 1515699) (lf 1515699)) (node (lf 15101255893) (lf 891797393312735258) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 130852622024736) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 8657838145) (lf 7305757417884556427296) (lf 1597587)) (node (lf 99517413531813) (lf 117660831105096) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021045) (lf 9297996777246626889772) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 8117206978352254140424) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 9961448981879698046982) (lf 3424567) (lf 891820486949388356) (lf 9961448981879698046982)) (node (lf 26941055082509) (lf 1116985076229275688) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 9372063005305799114848) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 50029859676187) (lf 3178861) (lf 50029859676187) (lf 50029859676187)) (node (lf 3288703017) (lf 1143997876692123672) (lf 3288703017) (lf 3288703017)) (node (lf 1695943) (lf 10335182874) (lf 1695943) (lf 1695943)) (node (lf 1007667) (lf 108861181181966) (lf 1007667) (lf 1007667))) (node (node (lf 122606218076303) (lf 1116978477548142603) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362543157) (lf 9150539909450900865052) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 891811143248035872) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 129754184122416) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 882795696314450053) (lf 3260685) (lf 8707854082677108604960) (lf 882795696314450053)) (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808194401697948) (lf 9372062976718496792620) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 9127854088) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731956873) (lf 3547567) (lf 999907977518104646) (lf 9731956873)) (node (lf 11611185293) (lf 1008908580776837178) (lf 11611185293) (lf 11611185293)) (node (lf 8412670172895966150788) (lf 806234502379896840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478821) (lf 8117288045344570212364) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 797232803100295312) (lf 7084306414808068325404) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15034056848) (lf 12616958003) (lf 15034056848) (lf 15034056848)) (node (lf 1859763) (lf 8781388847497343172622) (lf 1859763) (lf 1859763))) (node (node (lf 35736342732825) (lf 1008913530189774888) (lf 35736342732825) (lf 35736342732825)) (node (lf 12416524441) (lf 6346436652957855711262) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 999889283538378788) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 120959567364166) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541666164743) (lf 3195163) (lf 8117450188125295378468) (lf 22541666164743)) (node (lf 31339370061833) (lf 1143997877900525592) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575583) (lf 1144013269854912564) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 7305703361494888349704) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1026937272937513044) (lf 1433647) (lf 1433647)) (node (lf 876623) (lf 12013633548) (lf 876623) (lf 876623)) (node (lf 1135037413527748780) (lf 8117360102938608271372) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 121506572230797) (lf 107212853870620) (lf 121506572230797) (lf 121506572230797)) (node (lf 11363716799950966136882) (lf 9371720694350722990108) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 15839158380) (lf 14832804037) (lf 14832804037)) (node (lf 16712114357) (lf 103364428267546) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863938201) (lf 1144021519279570988) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 6862963506918730334248) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344076) (lf 1112518863486812228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 8117288053041151606810) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 8658083937) (lf 7231862355198526914592) (lf 548871)) (node (lf 29140078370853) (lf 1116999922454822970) (lf 29140078370853) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 9371954888128416448552) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612319) (lf 6936606350433440595976) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1206980094170578948) (lf 3408175) (lf 8707854091473201627184) (lf 1206980094170578948)) (node (lf 11745468579) (lf 837756401773658142) (lf 11745468579) (lf 11745468579)) (node (lf 106115691421873) (lf 9372081002112122585152) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870067985174806694) (lf 1071931486695702536) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1261038684137005078) (lf 3514795) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16040583343) (lf 5829873772398985314328) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 806232303759261710) (lf 15906480325) (lf 15906480325)) (node (lf 1144045712428351662) (lf 8781641047976964751372) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 52228882915343) (lf 1116999920173121560) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023609) (lf 9297996768450533867548) (lf 2023609) (lf 2023609)) (node (lf 15101255833) (lf 135800021843994) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623416) (lf 107763145932836) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7305793446681575456800) (lf 872488965)) (node (lf 99517413499013) (lf 136352529055816) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138605) (lf 9298023798844391161900) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321377) (lf 639585922467348488) (lf 15101321377) (lf 15101321377))) (node (node (lf 81605370723245044522893318) (lf 3359035) (lf 8707863109667572662340) (lf 81605370723245044522893318)) (node (lf 59926672416781) (lf 864785696119324716) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728707) (lf 135800021213210) (lf 1728707) (lf 1728707)) (node (lf 13355992209000642732130) (lf 6493947545257412608012) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 85232590957988797898440714) (lf 3309935) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97318524526761) (lf 6346391615862070296604) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966972615) (lf 10737836064) (lf 14966972615) (lf 14966972615)) (node (lf 2056437) (lf 130851414065166) (lf 2056437) (lf 2056437))) (node (node (lf 7010483411371519295630) (lf 1144021518205829148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362543145) (lf 9371909845535072895004) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 1112518861070893088) (lf 8255168603) (lf 8255168603)) (node (lf 16846250171) (lf 108864268189756) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3211535) (lf 999887086797176864) (lf 4764852231)) (node (lf 11745419427) (lf 1144039662764933220) (lf 11745419427) (lf 11745419427)) (node (lf 1564735) (lf 864786790799114286) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 8781343808202534502408) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 97316510998665) (lf 3260741) (lf 8781650099156684619868) (lf 97316510998665)) (node (lf 15906218125) (lf 105562780532800) (lf 15906218125) (lf 15906218125)) (node (lf 98531217785703672605851654) (lf 1112496869227397128) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 720652914783420428) (lf 8389500973) (lf 8389500973))) (node (node (lf 33537051025421) (lf 3187075) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466419) (lf 9150341751067296202780) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 13154803780) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 7305793436785970806798) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625612834976808796184) (lf 1144021519011135528) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11584834534455804051482) (lf 774706002158518302) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555767837) (lf 846773490995847216) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 13288603718) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9740205152082650513412) (lf 3408159) (lf 8707854084876131860516) (lf 9740205152082650513412)) (node (lf 10920724715757726105608) (lf 783712106733486108) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114325179) (lf 954868679756546112) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079493) (lf 8117414143935113560072) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 2080579607) (lf 3359063) (lf 2080579607) (lf 2080579607)) (node (lf 61026049777679) (lf 1008923973939626070) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695949) (lf 1112477078286237708) (lf 1695949) (lf 1695949)) (node (lf 7449960495) (lf 792710508821479436) (lf 7449960495) (lf 7449960495))) (node (node (lf 121508719763613) (lf 107214867136570) (lf 121508719763613) (lf 121508719763613)) (node (lf 134702859460773) (lf 7822203199355556839452) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 15973376110) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 122056126218266) (lf 16443547861) (lf 16443547861))) (node (node (lf 106113677861009) (lf 954870335063883822) (lf 106113677861009) (lf 106113677861009)) (node (lf 33539064504365) (lf 9297933724652820332584) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 999907980940656710) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711701987074490430) (lf 8191147086930162090010) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1106053) (lf 70926889590881) (lf 738678308409212960) (lf 1106053)) (node (lf 55528894341157) (lf 954870336271843392) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714816837451367415836) (lf 783720897994670124) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194654) (lf 8707493781512778776584) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 86321394720901) (lf 3309873) (lf 8781713125362212110384) (lf 86321394720901)) (node (lf 12550791331) (lf 1116979578671136798) (lf 12550791331) (lf 12550791331)) (node (lf 106115557105825) (lf 1135030259721961544) (lf 106115557105825) (lf 106115557105825)) (node (lf 16711983273) (lf 87970325725196) (lf 16711983273) (lf 16711983273))) (node (node (lf 10805780631) (lf 3457381) (lf 10805780631) (lf 10805780631)) (node (lf 8781505959783715618958) (lf 711652308840333336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15906480269) (lf 891811142040076302) (lf 15906480269) (lf 15906480269)) (node (lf 8657952817) (lf 1062926486464200716) (lf 8657952817) (lf 8657952817))) (node (node (lf 122606352326811) (lf 878300893853155356) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564839) (lf 8265006121918684200988) (lf 1564839) (lf 1564839)) (node (lf 16711852185) (lf 792721498770374688) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 129753378816036) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 8781532972581023940640) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1008922877850550356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139101174472877) (lf 8265096202707324796972) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101304993) (lf 96766150443016) (lf 15101304993) (lf 15101304993))) (node (node (lf 783713206245908614) (lf 3506491) (lf 1062957272789778500) (lf 783713206245908614)) (node (lf 59927477723149) (lf 1026915282704957484) (lf 59927477723149) (lf 59927477723149)) (node (lf 11953868501719538221060) (lf 806222407751811080) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941739) (lf 8191048000041778364428) (lf 1941739) (lf 1941739))) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318524493969) (lf 7895918118056491204636) (lf 97318524493969) (lf 97318524493969)) (node (lf 14966972559) (lf 11006271524) (lf 14966972559) (lf 14966972559)) (node (lf 2056439) (lf 7231844330904412749838) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627843072142) (lf 954870333990141982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8120639529) (lf 9371954881531346681884) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 135800424497184) (lf 16846135515) (lf 16846135515)) (node (lf 70926889607261) (lf 130854501072956) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 13355786375) (lf 3326223) (lf 6936768495413189017636) (lf 13355786375)) (node (lf 15503515783) (lf 1144050657881211000) (lf 15503515783) (lf 15503515783)) (node (lf 8523358271) (lf 1035923578652524590) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 7231844327605877866504) (lf 15906676963) (lf 15906676963))) (node (node (lf 11879456909) (lf 3211591) (lf 1071977666184069212) (lf 11879456909)) (node (lf 103915728511117) (lf 1135012668878323776) (lf 103915728511117) (lf 103915728511117)) (node (lf 963883583311200390) (lf 990890333439754248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127639725) (lf 8117306059743079727116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129505521677) (lf 3416479) (lf 51129505521677) (lf 51129505521677)) (node (lf 417811) (lf 6862963500321660567580) (lf 417811) (lf 417811)) (node (lf 8043744303020015894674) (lf 13288529990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 891790800135438350) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521357631641) (lf 878304193461829676) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819341499) (lf 864777994706092062) (lf 12819341499) (lf 12819341499)) (node (lf 12839366271999406669852) (lf 96765613596720) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664395965) (lf 14764998748) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 84122371432581) (lf 3277089) (lf 8781650068370359042084) (lf 84122371432581)) (node (lf 11879653543) (lf 85771571232796) (lf 11879653543) (lf 11879653543)) (node (lf 9371810785588751483038) (lf 1116998268757803072) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074083391570215076) (lf 8707754990291166740488) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10671562903) (lf 3490135) (lf 10671562903) (lf 10671562903)) (node (lf 11879702695) (lf 1144031962760986710) (lf 11879702695) (lf 11879702695)) (node (lf 1695939) (lf 1112496869495832588) (lf 1695939) (lf 1695939)) (node (lf 7449731119) (lf 8117450174931155845132) (lf 7449731119) (lf 7449731119))) (node (node (lf 990895282853224602) (lf 117660831580246) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1098979476296319140) (lf 8486285986010308657180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967038163) (lf 1466496) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 90170691190816) (lf 991351) (lf 991351))) (node (node (lf 8264866511433774596240) (lf 1135014320159031342) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860077) (lf 864783492264230952) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 120958292590684) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555360443678942) (lf 882790197950447642) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204359) (lf 70926889394241) (lf 8191147090228696973344) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1035935129564659776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557187741) (lf 9297969755648862617644) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843297) (lf 5682236760618164142088) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 3506485) (lf 8781641074365243818044) (lf 918828891648401540)) (node (lf 128655344107682) (lf 864783497096069160) (lf 128655344107682) (lf 128655344107682)) (node (lf 869299194305052832) (lf 1135043453861691464) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136354878750888) (lf 107761535320076) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 12416393353) (lf 3408231) (lf 12416393353) (lf 12416393353)) (node (lf 35737416622121) (lf 8265006119719660945432) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 1062947927880466446) (lf 5302181903) (lf 5302181903)) (node (lf 974965) (lf 90169483231246) (lf 974965) (lf 974965))) (node (node (lf 122608365609119) (lf 954870333855924252) (lf 122608365609119) (lf 122608365609119)) (node (lf 2023591) (lf 9371810766343270563868) (lf 2023591) (lf 2023591)) (node (lf 1117015867253227672) (lf 1112492472791433248) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8255266875) (lf 107763951239216) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 8707755003485306273824) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 1135024766928781398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971869) (lf 9298167914032467279916) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 120955406614536) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837191354310790) (lf 3350935) (lf 8781641079862801956934) (lf 927837191354310790)) (node (lf 12685025453) (lf 98965710766132) (lf 12685025453) (lf 12685025453)) (node (lf 1026937276964839618) (lf 806229004821676040) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925347) (lf 6493974566855176880140) (lf 1925347) (lf 1925347))) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106114751766673) (lf 9371657643955939688476) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159128408208) (lf 11811577904) (lf 123159128408208) (lf 123159128408208)) (node (lf 2056419) (lf 7231862345302922264590) (lf 2056419) (lf 2056419))) (node (node (lf 53328528793629) (lf 878300894658461736) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622837) (lf 9298194926834138529820) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 882803944261713956) (lf 14967070875) (lf 14967070875)) (node (lf 70926889361469) (lf 122058944790596) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13355901063) (lf 3408153) (lf 8781442902787499622436) (lf 13355901063)) (node (lf 26940786663433) (lf 810731505474502680) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228243487) (lf 7084387492795500675124) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 7305649318299359805448) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 6493974569610265067656) (lf 3162443) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 130304812884133) (lf 136349106503752) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 1112518859460280328) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598572) (lf 738667313292935180) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88521223397517) (lf 3383707) (lf 88521223397517) (lf 88521223397517)) (node (lf 1466515) (lf 8264916049926136627228) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091538) (lf 16577691740) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 7852433461) (lf 999877191192526862) (lf 7852433461) (lf 7852433461))) (node (node (lf 106113677910161) (lf 1008913530458210348) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325083) (lf 1144001175227007006) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766813) (lf 1071960077420576828) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054572732) (lf 130857722298476) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 756683911430455428) (lf 3309861) (lf 8707709976285125509168) (lf 756683911430455428)) (node (lf 11879653541) (lf 1026906486611935260) (lf 11879653541) (lf 11879653541)) (node (lf 70922862567457) (lf 9371900858127027437632) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012120989734) (lf 8707854069482969071624) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 14429642899) (lf 3277149) (lf 14429642899) (lf 14429642899)) (node (lf 97318524477583) (lf 1135030261064368224) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 1112511163147206668) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 882782501369053196) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302559) (lf 136352529252472) (lf 1302559) (lf 1302559)) (node (lf 417831) (lf 6862999529118679597084) (lf 417831) (lf 417831)) (node (lf 14430036119) (lf 738675004706947098) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 108862389141536) (lf 2040055) (lf 2040055))) (node (node (lf 1335331) (lf 107214463893556) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 9371810772940340330536) (lf 68723839311925) (lf 68723839311925)) (node (lf 105784551419033653416149022) (lf 135804585246814) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 990876589007536154) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 8658083961) (lf 1071941382300352538) (lf 286725)) (node (lf 1859747) (lf 1135014320561684532) (lf 1859747) (lf 1859747)) (node (lf 68723570810925) (lf 9298113868637915480104) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 76974940848136) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 122891) (lf 3391789) (lf 8117459201921619902512) (lf 122891)) (node (lf 11879653513) (lf 756691608480841758) (lf 11879653513) (lf 11879653513)) (node (lf 96718788228421268288176160) (lf 9371972915721065496640) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 999873892657643528) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143619768329) (lf 3277151) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745419407) (lf 1135043455203901560) (lf 11745419407) (lf 11745419407)) (node (lf 1941709) (lf 12013649934) (lf 1941709) (lf 1941709)) (node (lf 1144045712696983726) (lf 891789700623810572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 34636831121423) (lf 107212584845336) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564857) (lf 8264979100320919928860) (lf 1564857) (lf 1564857)) (node (lf 16711868629) (lf 999897533902471194) (lf 16711868629) (lf 16711868629)) (node (lf 1693423836756623476) (lf 10738466848) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1597603) (lf 3162371) (lf 8117414157129253093408) (lf 1597603)) (node (lf 125905692598437) (lf 123158389325896) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399599773) (lf 9371783753541599313964) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321437) (lf 8190993954647226564616) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961593097067773902854) (lf 3473719) (lf 8707854102468317904964) (lf 9961593097067773902854)) (node (lf 59926672416805) (lf 1134999474738790440) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 9372081019704308629600) (lf 581699) (lf 581699)) (node (lf 7315742819) (lf 130851279847436) (lf 7315742819) (lf 7315742819))) (node (node (lf 85231410240267290920763402) (lf 3195245) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362477613) (lf 9150593950447406153752) (lf 4362477613) (lf 4362477613)) (node (lf 1827023) (lf 12013748250) (lf 1827023) (lf 1827023)) (node (lf 811059) (lf 120955809267726) (lf 811059) (lf 811059))) (node (node (lf 122608365592731) (lf 1116978477548462108) (lf 122608365592731) (lf 122608365592731)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 990879885126164512) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 130853695766576) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3293453) (lf 8781641058972081029152) (lf 1105927)) (node (lf 11342766243) (lf 1144037463741677664) (lf 11342766243) (lf 11342766243)) (node (lf 9298023808194401632412) (lf 9372080991117006307372) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 7231817306008113594376) (lf 1876069) (lf 1876069))) (node (node (lf 97317584773263) (lf 3178821) (lf 8781713137456840015942) (lf 97317584773263)) (node (lf 15906218149) (lf 1026922979286351930) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 1112479277041090568) (lf 1630279) (lf 1630279)) (node (lf 59930565189677) (lf 8191075021639542636556) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 18143888236557) (lf 3473785) (lf 18143888236557) (lf 18143888236557)) (node (lf 864788446912544912) (lf 756690504137375772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 12617932860) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 7231916388498450808846) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777241) (lf 1026927928699289640) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622825) (lf 756691603649003550) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 1071955128611618852) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 122059079008326) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 8707745998485074772004) (lf 40134926082057)) (node (lf 89462576903014139050622984) (lf 711654512695427100) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114341567) (lf 864793387868880954) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 8117360100739585015816) (lf 16443547845) (lf 16443547845))) (node (node (lf 14161207443) (lf 3424597) (lf 14161207443) (lf 14161207443)) (node (lf 26941189316623) (lf 1117009265485086804) (lf 26941189316623) (lf 26941189316623)) (node (lf 647179) (lf 16577036300) (lf 647179) (lf 647179)) (node (lf 1957999) (lf 8191147079233580695564) (lf 1957999) (lf 1957999))) (node (node (lf 121508719730843) (lf 107212988088350) (lf 121508719730843) (lf 121508719730843)) (node (lf 11363716797751741530148) (lf 6862972507520915324956) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16443482325) (lf 15838666860) (lf 16443482325) (lf 16443482325)) (node (lf 16980549861) (lf 107762474844186) (lf 16980549861) (lf 16980549861))) (node (node (lf 106113677893777) (lf 878300895061114926) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738222026797) (lf 774711499716657192) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265136760400524181660) (lf 1071964475467087940) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 8191093043734633545754) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 286739) (lf 8658083905) (lf 7305649331493499338784) (lf 286739)) (node (lf 24741763391493) (lf 1135014320964337722) (lf 24741763391493) (lf 24741763391493)) (node (lf 95509714830349899919687724) (lf 9298275998224501112872) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202699579551) (lf 7305541231908302716936) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1206988890263601156) (lf 3457327) (lf 8781641067768174051376) (lf 1206988890263601156)) (node (lf 12550791341) (lf 864777999537930270) (lf 12550791341) (lf 12550791341)) (node (lf 106115691421857) (lf 1144030862041055304) (lf 106115691421857) (lf 106115691421857)) (node (lf 16711999717) (lf 78074720927756) (lf 16711999717) (lf 16711999717))) (node (node (lf 1261038683667218440) (lf 3375461) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16040452239) (lf 7084252369413516525592) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 806234502782550030) (lf 13758931085) (lf 13758931085)) (node (lf 9372022478413690945710) (lf 990868892426141708) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 52228882882575) (lf 1135014318682636312) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564851) (lf 9371783744745506291740) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 738678303241830432) (lf 16711868569) (lf 16711868569)) (node (lf 2040053) (lf 108862657576996) (lf 2040053) (lf 2040053)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 8117450185926272122912) (lf 2483101701)) (node (lf 125906229502117) (lf 138551552344136) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138589) (lf 9371810775139363586092) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101321377) (lf 84671522357256) (lf 15101321377) (lf 15101321377))) (node (node (lf 96217938927759) (lf 3391803) (lf 8781650085962545086532) (lf 96217938927759)) (node (lf 33538124849165) (lf 94567664255020) (lf 33538124849165) (lf 33538124849165)) (node (lf 1859779) (lf 135800423866400) (lf 1859779) (lf 1859779)) (node (lf 16040960235) (lf 6936669403027247153164) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421711769747) (lf 3441009) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751783085) (lf 6420178592157042720796) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 12013797408) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 9530507278) (lf 2007267) (lf 2007267))) (node (node (lf 8191075032088930599054) (lf 878300893987373086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362543129) (lf 8412724189696705167388) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 1071955128343183392) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3244303) (lf 8781713116566119088160) (lf 9597689991)) (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 4362592315) (lf 8265006131814288850990) (lf 4362592315) (lf 4362592315)) (node (lf 13134568224772871192612) (lf 693629117995892744) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 9731940489) (lf 3293509) (lf 999920072146010204) (lf 9731940489)) (node (lf 103915728511141) (lf 1008911879311720512) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 891787497708085256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792429613) (lf 6493992581253686394892) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 51129237069837) (lf 3219847) (lf 51129237069837) (lf 51129237069837)) (node (lf 434227) (lf 9297915703657241051164) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 16577495108) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 882783600880680974) (lf 8121131093) (lf 8121131093))) (node (node (lf 10625756950164884652056) (lf 783720897659125804) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11585104751533025091634) (lf 7822194193255813709854) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 882803945067020336) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 122060555403356) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 9740205152083657170950) (lf 3440927) (lf 8781641061171104284708) (lf 9740205152083657170950)) (node (lf 10920724719606218145800) (lf 810733704497758236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12819226783) (lf 1008911876090298432) (lf 12819226783) (lf 12819226783)) (node (lf 134706081079461) (lf 8781496930589865377800) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (node (lf 11142112670088899641358) (lf 1026938372449140822) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679555) (lf 806234502648332300) (lf 1679555) (lf 1679555)) (node (lf 8523735143) (lf 7231970430594467725324) (lf 8523735143) (lf 8523735143))) (node (node (lf 121508719730829) (lf 107215269789760) (lf 121508719730829) (lf 121508719730829)) (node (lf 846777897163571364) (lf 7895990175650529263644) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641470535) (lf 15972884590) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547829) (lf 129752707727386) (lf 16443547829) (lf 16443547829))) (node (node (lf 123705863905425) (lf 1008913530592428078) (lf 123705863905425) (lf 123705863905425)) (node (lf 33539064504349) (lf 9371720700947792756776) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 108863664685126) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204578824415) (lf 8117414153830718210074) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 70926889590849) (lf 7231916398394055458848) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 963877535526600768) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 95509714830349899516968988) (lf 9150368781461153497132) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 8781280757807751200776) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 95118293082253) (lf 3375413) (lf 8117450201319434911804) (lf 95118293082253)) (node (lf 102266259734690) (lf 1134993977180651550) (lf 102266259734690) (lf 102266259734690)) (node (lf 106115288670369) (lf 1144037459110920264) (lf 106115288670369) (lf 106115288670369)) (node (lf 16644882660) (lf 90169349013516) (lf 16644882660) (lf 16644882660))) (node (node (lf 10268893321) (lf 3506533) (lf 10268893321) (lf 10268893321)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 1112497969141694478) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 1071933685718958092) (lf 8657936433) (lf 8657936433))) (node (node (lf 88521357582479) (lf 878304192388087836) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564823) (lf 8412580074508629049372) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 1112485875721568288) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 130852890460196) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 882793496485330976) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472861) (lf 9150539918246993887276) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843361) (lf 103363220307976) (lf 1843361) (lf 1843361))) (node (node (lf 927828394321764486) (lf 3522875) (lf 1071964472044535876) (lf 927828394321764486)) (node (lf 11068532865974057410596) (lf 1116987275252531244) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 11953940559313576148996) (lf 9127223304) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943843) (lf 8781343810401557757964) (lf 16040943843) (lf 16040943843))) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751783057) (lf 8264852999531353325596) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040714383) (lf 12013830180) (lf 16040714383) (lf 16040714383)) (node (lf 2023651) (lf 7305631307199385174030) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 1116999920575774750) (lf 1318945) (lf 1318945)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 792723697793630244) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019293) (lf 12617515068) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 10134610055) (lf 3391763) (lf 7231916400593078714404) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 1144052856904466556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228341807) (lf 1116988373153153070) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 8191075019440519381000) (lf 15369789637) (lf 15369789637))) (node (node (lf 10805715081) (lf 3227975) (lf 8781713150650979549278) (lf 10805715081)) (node (lf 130304812916909) (lf 1144019868133081152) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035941177349128326) (lf 1112510063367127048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127590605) (lf 8191093036038052151308) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 51131384602653) (lf 3441021) (lf 51131384602653) (lf 51131384602653)) (node (lf 1482931) (lf 7084324429206577840156) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 14764703795) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 8707854072781503954958) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910173) (lf 878307491996762156) (lf 106113677910173) (lf 106113677910173)) (node (lf 12685107355) (lf 8265006123018195828766) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441861148) (lf 1112496872717058108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104127525053) (lf 129757271130206) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 92919001391241) (lf 3326241) (lf 999889285820432420) (lf 92919001391241)) (node (lf 11342766217) (lf 954848892573876252) (lf 11342766217) (lf 11342766217)) (node (lf 1581121) (lf 1135012667535720512) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455))) (node (node (lf 10268893319) (lf 3539287) (lf 10268893319) (lf 10268893319)) (node (lf 12819243183) (lf 1026943870007279712) (lf 12819243183) (lf 12819243183)) (node (lf 1794255) (lf 891811141905858572) (lf 1794255) (lf 1794255)) (node (lf 69826438324271) (lf 8191237151226128269324) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8117414157133615939724) (lf 123158389719136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1098981675319574692) (lf 9150368772665060474908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430134471) (lf 1048695) (lf 14430134471) (lf 14430134471)) (node (lf 1040503) (lf 96767761055776) (lf 1040503) (lf 1040503))) (node (node (lf 8265006124671624773776) (lf 1144021519413788718) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 1062971569863491678) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678910) (lf 8191246166121964421146) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335431) (lf 8658034785) (lf 8707655924293503942688) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 1116999922857476160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472891) (lf 7084387488397454164012) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329693) (lf 5903597689503081414664) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 918828892453732493) (lf 3522869) (lf 8117459212916736180292) (lf 918828892453732493)) (node (lf 128655344124066) (lf 92368640999464) (lf 128655344124066) (lf 128655344124066)) (node (lf 869299194036617376) (lf 1144050653250650184) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16644882600) (lf 108861046964236) (lf 16644882600) (lf 16644882600))) (node (node (lf 828750302635278472) (lf 3457383) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3288719401) (lf 9298023787849274884120) (lf 3288719401) (lf 3288719401)) (node (lf 7449862223) (lf 1071955127135223822) (lf 7449862223) (lf 7449862223)) (node (lf 1007733) (lf 96766553096206) (lf 1007733) (lf 1007733))) (node (node (lf 87421577519247) (lf 963877533110681628) (lf 87421577519247) (lf 87421577519247)) (node (lf 2023575) (lf 1144000075715379228) (lf 2023575) (lf 2023575)) (node (lf 136353804877976) (lf 882803943993278496) (lf 136353804877976) (lf 136353804877976)) (node (lf 17114833147) (lf 108863462883376) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8781541979780278698016) (lf 11074117765)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 139100905906333) (lf 9371954890327439704108) (lf 139100905906333) (lf 139100905906333)) (node (lf 6778806307) (lf 122054918258696) (lf 6778806307) (lf 6778806307))) (node (node (lf 9731956877) (lf 3408193) (lf 990900778263347270) (lf 9731956877)) (node (lf 11879686285) (lf 1026919680751468596) (lf 11879686285) (lf 11879686285)) (node (lf 954875284410613892) (lf 720650710592782344) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056427) (lf 6936696424625011425292) (lf 2056427) (lf 2056427))) (node (node (lf 981886983952629915) (lf 3375481) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106114751733905) (lf 6346436651858344083484) (lf 106114751733905) (lf 106114751733905)) (node (lf 13826097296) (lf 12013928496) (lf 13826097296) (lf 13826097296)) (node (lf 2056403) (lf 7305649321597894688782) (lf 2056403) (lf 2056403))) (node (node (lf 35736342749209) (lf 878307491728326696) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526441) (lf 9298275991627431346204) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 1112496871106445348) (lf 14698569883) (lf 14698569883)) (node (lf 68726792364093) (lf 129755526299716) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 7231970443788607258660) (lf 13356032135)) (node (lf 31339370061861) (lf 864774701003046936) (lf 31339370061861) (lf 31339370061861)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 125909316706469) (lf 8781388844198808289288) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 138548129792072) (lf 130303739076749) (lf 130303739076749)) (node (lf 180324806459400) (lf 98415418540040) (lf 180324806459400) (lf 180324806459400)) (node (lf 1067481769849749676) (lf 6936768482219049484300) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 103914654638235) (lf 3408255) (lf 103914654638235) (lf 103914654638235)) (node (lf 1482805) (lf 8412490002516081475612) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 14898937907) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980582645) (lf 87971265249306) (lf 16980582645) (lf 16980582645))) (node (node (lf 123705863954577) (lf 1026927928967725100) (lf 123705863954577) (lf 123705863954577)) (node (lf 16845856923) (lf 9371954882630858309662) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 990899682174271556) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548160517701820) (lf 15838740588) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 756688309476966532) (lf 3375401) (lf 7305793455477668479024) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1035913685866692636) (lf 101716168319113) (lf 101716168319113)) (node (lf 35737953509409) (lf 9150593972437638709312) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911075) (lf 8781641045777941495816) (lf 16040911075) (lf 16040911075))) (node (node (lf 14429708439) (lf 3293533) (lf 14429708439) (lf 14429708439)) (node (lf 131403519221927) (lf 1144037460319125600) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 1071955127001006092) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 8117459182130410602508) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18144022454287) (lf 138551552508028) (lf 18144022454287) (lf 18144022454287)) (node (lf 516135) (lf 7084360458003596869660) (lf 516135) (lf 516135)) (node (lf 118211661586583) (lf 792718200235491354) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 120957017227296) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 954870335466537012) (lf 11208532131) (lf 11208532131)) (node (lf 35738221912093) (lf 1008898681950765096) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186910) (lf 1071986465699643500) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70927023841401) (lf 8707863086577828479002) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155655) (lf 70927023808609) (lf 6493992592248802672672) (lf 155655)) (node (lf 1351717) (lf 1144021519816441908) (lf 1351717) (lf 1351717)) (node (lf 68723570810909) (lf 9150593959243499175976) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862863) (lf 5682227753418909384712) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 221195) (lf 3457325) (lf 8191246178216592326704) (lf 221195)) (node (lf 12416524425) (lf 774706006990356510) (lf 12416524425) (lf 12416524425)) (node (lf 96718788228421268019740704) (lf 9298276011418640646208) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 8781713103371979554824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 31338296188937) (lf 3318163) (lf 31338296188937) (lf 31338296188937)) (node (lf 16040452263) (lf 1144050654458658936) (lf 16040452263) (lf 16040452263)) (node (lf 1679501) (lf 9530433550) (lf 1679501) (lf 1679501)) (node (lf 1076488969238724782) (lf 8191345237617185357836) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 52229017165839) (lf 954870333587488792) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515687) (lf 8412553052910864777244) (lf 1515687) (lf 1515687)) (node (lf 14430150809) (lf 999883787658313754) (lf 14430150809) (lf 14430150809)) (node (lf 13872528070710259515448) (lf 96768029491236) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 873787397950718084) (lf 3195139) (lf 8707709967489032486944) (lf 873787397950718084)) (node (lf 125906229469349) (lf 125357412614216) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021037) (lf 864785691287486508) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212065) (lf 8707502788712033533960) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 9961593105863866925062) (lf 3506487) (lf 8781641078763290329156) (lf 9961593105863866925062)) (node (lf 33538393350157) (lf 1144006673993547816) (lf 33538393350157) (lf 33538393350157)) (node (lf 1614019) (lf 9372081032898448162936) (lf 1614019) (lf 1614019)) (node (lf 7449960547) (lf 9396289548) (lf 7449960547) (lf 7449960547))) (node (node (lf 85232590831888008332066826) (lf 3309933) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477609) (lf 9298167903037351002136) (lf 4362477609) (lf 4362477609)) (node (lf 1958095) (lf 10335739930) (lf 1958095) (lf 1958095)) (node (lf 111830139851395718072385586) (lf 122055320911886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 122606218043535) (lf 1116999920441557020) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 8255152219) (lf 990890335050367008) (lf 8255152219) (lf 8255152219)) (node (lf 17114816731) (lf 11812208688) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1006706695) (lf 3326221) (lf 8707863089876363362336) (lf 1006706695)) (node (lf 11745435815) (lf 1117018065000661092) (lf 11745435815) (lf 11745435815)) (node (lf 9298010295745849426076) (lf 810743595270570030) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 64328745918533) (lf 7305604282303086018568) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 10805715087) (lf 3195205) (lf 1062958372301406278) (lf 10805715087)) (node (lf 12684992653) (lf 1116994971833925690) (lf 12684992653) (lf 12684992653)) (node (lf 56630687899719) (lf 846751500763291656) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501029) (lf 8707583855704349605900) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477275) (lf 3506553) (lf 33537319477275) (lf 33537319477275)) (node (lf 864788446912512144) (lf 7822176177757792567324) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5839167571) (lf 12617441340) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 7305703364793423233038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 53330676293661) (lf 1116999921246863400) (lf 53330676293661) (lf 53330676293661)) (node (lf 16711622809) (lf 6420241643651337650206) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 98417297588260) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 129755660517446) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9740061028098481635332) (lf 3326235) (lf 891802894763343908) (lf 9740061028098481635332)) (node (lf 10920724719606218145828) (lf 756690508969213980) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12819325103) (lf 9298023806540972556346) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 8191147077034557440008) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994319) (lf 1135023663994601556) (lf 34637904994319) (lf 34637904994319)) (node (lf 876635) (lf 806229005090111500) (lf 876635) (lf 876635)) (node (lf 7449960551) (lf 8707655913298387664908) (lf 7449960551) (lf 7449960551))) (node (node (lf 103914654638221) (lf 107213659177000) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916265447589) (lf 7084333436405832597532) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 16577822828) (lf 16443416773) (lf 16443416773)) (node (lf 16980549845) (lf 108861986488346) (lf 16980549845) (lf 16980549845))) (node (node (lf 123705863938193) (lf 878307492130979886) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738222026781) (lf 7822194198753371848744) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 107764153057348) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 738675009874329626) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 548883) (lf 70927023611969) (lf 8191093047033168429088) (lf 548883)) (node (lf 55528357437477) (lf 1144021520219095098) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899919687708) (lf 9372062974519473537064) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9371954918371161194702) (lf 8117197971152999383048) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1206988891270258698) (lf 3522863) (lf 8707863098672456384560) (lf 1206988891270258698)) (node (lf 15772016813) (lf 963857191340261406) (lf 15772016813) (lf 15772016813)) (node (lf 106115557171377) (lf 1144031961552699464) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 639588121490604044) (lf 15504023721) (lf 15504023721))) (node (node (lf 10330428900450345598984) (lf 3391845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 131403384938639) (lf 8264843990133075312664) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906611405) (lf 846775145766289422) (lf 15906611405) (lf 15906611405)) (node (lf 8657952877) (lf 999876091680899084) (lf 8657952877) (lf 8657952877))) (node (node (lf 86441664369572614550798358) (lf 1144021517937393688) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466535) (lf 864776895194464284) (lf 1466535) (lf 1466535)) (node (lf 16711950549) (lf 806234503990509600) (lf 16711950549) (lf 16711950549)) (node (lf 2039993) (lf 120957285662756) (lf 2039993) (lf 2039993)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8191237162221244547104) (lf 4630585349)) (node (lf 125906229436549) (lf 139651063988296) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472885) (lf 1135001672419442732) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843421) (lf 87970057289736) (lf 1843421) (lf 1843421))) (node (node (lf 113810124972175) (lf 3440955) (lf 999906878006476868) (lf 113810124972175)) (node (lf 59927477723173) (lf 954857688666898476) (lf 59927477723173) (lf 59927477723173)) (node (lf 1613893) (lf 135802302988339) (lf 1613893) (lf 1613893)) (node (lf 15906726115) (lf 7231817308207136849932) (lf 15906726115) (lf 15906726115))) (node (node (lf 102815008792731) (lf 3457393) (lf 102815008792731) (lf 102815008792731)) (node (lf 97318524526737) (lf 6641539521041959993372) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 10738393120) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 693632416530776078) (lf 2007251) (lf 2007251))) (node (node (lf 8191210140627843104918) (lf 864777994370547742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8120705081) (lf 9150593952646429409308) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 87969520574496) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 122058407919676) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134560903) (lf 3260687) (lf 1062937481580478496) (lf 10134560903)) (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 4362592303) (lf 1008901980485648430) (lf 4362592303) (lf 4362592303)) (node (lf 13134604253569890156580) (lf 6051252706886319079432) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 97317584773261) (lf 3342661) (lf 8781713149551467921500) (lf 97317584773261)) (node (lf 97318390243469) (lf 1026926277821235264) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 891811141637423112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 6936714439023520940044) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 51131384569883) (lf 3375485) (lf 51131384569883) (lf 51131384569883)) (node (lf 483379) (lf 6420241642551826022428) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 13288128563) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8191246159524894654478) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756967207516225564) (lf 878297596391964716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 94905178124558541550665754) (lf 9150359766565317345310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1112496871911751728) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9740205152083657170948) (lf 3178785) (lf 990882086565675044) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 837755302262030364) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325167) (lf 1026926274868215872) (lf 17114325167) (lf 17114325167)) (node (lf 130307497435301) (lf 7305793433487435923464) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (node (lf 11142328850567662002214) (lf 1117010364996714582) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794253) (lf 846775145632071692) (lf 1794253) (lf 1794253)) (node (lf 7449927727) (lf 8117414146134136815628) (lf 7449927727) (lf 7449927727))) (node (node (lf 846764701413228684) (lf 13087408200) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9002857885867424759972) (lf 8264925057125391384604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 16577839214) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 130852219371546) (lf 16443416757) (lf 16443416757))) (node (node (lf 123708011454617) (lf 1026927929101942830) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 783718698971414568) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1071977669606621276) (lf 1826911) (lf 1826911)) (node (lf 140204578824383) (lf 8117450182627737239578) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1335429) (lf 8658067553) (lf 7305703374689027883040) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1008913531800387648) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557187765) (lf 6862999537914772619308) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 630578723212591112) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 774704907479523460) (lf 3391797) (lf 882808889648119868) (lf 774704907479523460)) (node (lf 128654538801314) (lf 1144001176435408926) (lf 128654538801314) (lf 128654538801314)) (node (lf 869299194305118384) (lf 1144039658134208584) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136354878750888) (lf 96766418878476) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10805780617) (lf 3539301) (lf 10805780617) (lf 10805780617)) (node (lf 26941189365801) (lf 774702703623634968) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989319) (lf 990890333842407438) (lf 6375989319) (lf 6375989319)) (node (lf 1657395038999380016) (lf 84671925010446) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 105014166282383) (lf 878307490923020316) (lf 105014166282383) (lf 105014166282383)) (node (lf 2023615) (lf 9150449837458353291292) (lf 2023615) (lf 2023615)) (node (lf 136354475983060) (lf 846764694902824992) (lf 136354475983060) (lf 136354475983060)) (node (lf 8389615675) (lf 11006902308) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 8117459193125526880288) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 1135023667417153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103915996946589) (lf 9298113870836938735660) (lf 103915996946589) (lf 103915996946589)) (node (lf 1859683) (lf 107761266884616) (lf 1859683) (lf 1859683))) (node (node (lf 927837190414786694) (lf 3277117) (lf 8191345269503022563398) (lf 927837190414786694)) (node (lf 11068532865974057410572) (lf 1135001673762045996) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 97926681115941660810297348) (lf 12013600776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846282987) (lf 693631317019148300) (lf 16846282987) (lf 16846282987))) (node (node (lf 120409073901723) (lf 3473779) (lf 120409073901723) (lf 120409073901723)) (node (lf 106114751766697) (lf 8412426952121298173980) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101173905) (lf 11006828580) (lf 15101173905) (lf 15101173905)) (node (lf 2023635) (lf 8707583856803861233678) (lf 2023635) (lf 2023635))) (node (node (lf 18144022470681) (lf 1135014319085289502) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416622761) (lf 9298185919634883772444) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 846766893926080548) (lf 14967070931) (lf 14967070931)) (node (lf 70926889492573) (lf 108864805060676) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11208351879) (lf 3490067) (lf 8117360116132747804708) (lf 11208351879)) (node (lf 1384489) (lf 756688309945958424) (lf 1384489) (lf 1384489)) (node (lf 4228341791) (lf 1135002771931070510) (lf 4228341791) (lf 4228341791)) (node (lf 15369789605) (lf 720650715760164872) (lf 15369789605) (lf 15369789605))) (node (node (lf 11879456905) (lf 3342663) (lf 1071986462277091436) (lf 11879456905)) (node (lf 130304007577741) (lf 123154966773832) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 999897532694511624) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 8707601870102859120652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 51131384569869) (lf 3539325) (lf 51131384569869) (lf 51131384569869)) (node (lf 1532083) (lf 7822194192156302082076) (lf 1532083) (lf 1532083)) (node (lf 51132995625029) (lf 14765416540) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 8781641049076476379150) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357598865) (lf 107213927022636) (lf 88521357598865) (lf 88521357598865)) (node (lf 16845873339) (lf 9371810767442782191646) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441811996) (lf 891816085010481203) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054703836) (lf 130856782774366) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 6198790635083801870468) (lf 3178789) (lf 1071946879858491428) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 963856091828633628) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738221944865) (lf 1144019866924679232) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219142) (lf 891787501600555016) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14429659287) (lf 3178845) (lf 14429659287) (lf 14429659287)) (node (lf 11879702671) (lf 1035951069262037088) (lf 11879702671) (lf 11879702671)) (node (lf 1925327) (lf 990890333708189708) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 8707745985290935238668) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 990895282651873420) (lf 125357412974692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516153) (lf 9297942725255005323292) (lf 516153) (lf 516153)) (node (lf 14967038151) (lf 2023552) (lf 14967038151) (lf 14967038151)) (node (lf 974951) (lf 103364830920736) (lf 974951) (lf 974951))) (node (node (lf 8265006124671624741008) (lf 878304193998700596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977645) (lf 9150449844055423057960) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418591) (lf 1112518865231642718) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443547838) (lf 891797397205205018) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597575) (lf 8658034753) (lf 8781442900588476366880) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 1135014321366990912) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 103916399665325) (lf 7822257251347178405932) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051105) (lf 6051171642093026263048) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 918828892453707908) (lf 3359031) (lf 8707755023276515573828) (lf 918828892453707908)) (node (lf 1417261) (lf 963862688898400296) (lf 1417261) (lf 1417261)) (node (lf 869298094524989600) (lf 1144052852273938504) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16644866216) (lf 120955675049996) (lf 16644866216) (lf 16644866216))) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (node (lf 4362477615) (lf 9371810764144247308312) (lf 4362477615) (lf 4362477615)) (node (lf 6375989263) (lf 98415821193230) (lf 6375989263) (lf 6375989263)) (node (lf 958563) (lf 103363622961166) (lf 958563) (lf 958563))) (node (node (lf 122606218076311) (lf 1008913529384468508) (lf 122606218076311) (lf 122606218076311)) (node (lf 9076653869361316282518) (lf 8265096193911231774748) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136354475983000) (lf 1112496870838009888) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599019) (lf 120958090969136) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 891800695740088352) (lf 13221601413)) (node (lf 3154452519) (lf 1026943873429831776) (lf 3154452519) (lf 3154452519)) (node (lf 7084401006900703232156) (lf 9150620983040286703660) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504023779) (lf 129751499767816) (lf 15504023779) (lf 15504023779))) (node (node (lf 88520417992841) (lf 3440961) (lf 8707863110767084290118) (lf 88520417992841)) (node (lf 15906250925) (lf 864793392700719162) (lf 15906250925) (lf 15906250925)) (node (lf 1026932878448541828) (lf 806232303356608520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 7231844329804901122060) (lf 1941613) (lf 1941613))) (node (node (lf 981886983818403986) (lf 3408249) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7084346957107568115856) (lf 6420223628153316507676) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 123159128408208) (lf 11812134960) (lf 123159128408208) (lf 123159128408208)) (node (lf 2056371) (lf 8117306060842591354894) (lf 2056371) (lf 2056371))) (node (node (lf 53328528793625) (lf 107213658587176) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953526425) (lf 9372062967922403770396) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 990882084149420068) (lf 16846119067) (lf 16846119067)) (node (lf 114852675792889672658419772) (lf 130855037943876) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 8117414159328276348964) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 1116976280136253464) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575611) (lf 864790089333997620) (lf 12953575611) (lf 12953575611)) (node (lf 16443613413) (lf 738665114269679624) (lf 16443613413) (lf 16443613413))) (node (node (lf 5570256915) (lf 3244363) (lf 5570256915) (lf 5570256915)) (node (lf 130304812884109) (lf 139647641436232) (lf 130304812884109) (lf 130304812884109)) (node (lf 647235) (lf 135798813884424) (lf 647235) (lf 647235)) (node (lf 1135037413930401964) (lf 7231916387398939181068) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 121506840682651) (lf 3441023) (lf 121506840682651) (lf 121506840682651)) (node (lf 11363464596172608782372) (lf 9150359765465805717532) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14832804051) (lf 14899634270) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 90170288537626) (lf 16712114405) (lf 16712114405))) (node (node (lf 123708011454623) (lf 1116999921515298860) (lf 123708011454623) (lf 123708011454623)) (node (lf 9224227824150620029082) (lf 9298194927933650157598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 1112511166905303108) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 15972958318) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 756688309946753158) (lf 3408169) (lf 8117450194722365145136) (lf 756688309946753158)) (node (lf 12416524453) (lf 1116978479159509020) (lf 12416524453) (lf 12416524453)) (node (lf 70922862469153) (lf 9298167925027583557696) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007367) (lf 990866693402886152) (lf 15504007367) (lf 15504007367))) (node (node (lf 14429642887) (lf 3342685) (lf 14429642887) (lf 14429642887)) (node (lf 105015240155279) (lf 1117018061578109028) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053962173398220994) (lf 98415686975500) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203773452463) (lf 8191246158425383026700) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 52229017165851) (lf 139651064135806) (lf 52229017165851) (lf 52229017165851)) (node (lf 516119) (lf 9297969746852769595420) (lf 516119) (lf 516119)) (node (lf 122609976533143) (lf 846761396367941658) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 122056528871456) (lf 2023655) (lf 2023655))) (node (node (lf 1351843) (lf 1008913530995081268) (lf 1351843) (lf 1351843)) (node (lf 68723839311917) (lf 1134999473396187176) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664121374) (lf 129754385612908) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658083965) (lf 999883788262293530) (lf 8658083965) (lf 8658083965)))))))
set_option maxRecDepth 524288 in
private def p35174 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30366068c09100e304293fc309073d49f6063862d0a0614fa1efc35708d20f7a754cea902a2051c0aa8eb09fc70c348754ea99fc6055c0a78ea89fc73b0c0a58fe2a4f71ef456952798f62104293bc4e10f7649d631185d4a4e70d5c1ef5271861a1ae414b526f8c4631fa936c6bd0e8d49ae08b81f6a4d30b0c933c1ff0535499635c8298a4c707d40f983bf092d152e2a58746926b24d43935261a41e2e6292fc01b0281497600e8234a48f0c3435c924680df495c3a3406d80de0004036525b9086496643981d091df250c4775257895a1aec27f52558d7a4942929c04d018602d2928c6bb0e8d493e186921aa3c716bc8f14875917621d2926c4ff24971adc35a8746a49311dc0e75247853a007405d5245804613fa921c5bb02794906102829ca47f26440ed8996a44300f4910523d895a1d1a91dc2c322b548e60ff8294a46f07fc11852358c3a1752919c3bd092d48c628186330a7d48be00a813ea45b13f414e51558586455290bc03d03fe485a915c0bd22a948a62dd8140a44f013406190f4916f24a445b48479176211a912c5630bc9488e00e80b6a4430b0c04f4873925221ca90fc6b923fb0a748fe8298a43b253447c521b8d721c2290cc6b909fd485e1618230a42b0c3435c915aa42703bc47552118d720a72907cc2b012a2b4a906c02b0119482e27784eb24131e043be860ea40f06a423780baa40b07fc0135203860602da900c02b00d547fe1ea813c90cb24a443251fd83fe0b828fdc1ff053947e616091f783fe08d28fac35b06b2009a10ac25f042947ce18680b69127241c44951cb8066472a8f8c513013d47be2879136a3db06540cb839ea1b3090486c4927920e249a8f5c50d013d185e02084c08c27185c27a8612a2fb1df4235917c8fef1df43fb51e9807613028f3c7930eea1ffc37887e6a3cb0d541dc8370909321244a58834a3c7189c2f448e191c213a28f0c465092d20e649d8838a35315542f14959a3522562492c94d124945fe8bf8362879f0d3c09083cea3bf0d3c1e751dd87120e140d551db92b625628ecc5ad0316049a8ebc395093947560f4849aa3a7472404651d19096231e4a688c6a39f158c25e51cd90c220f28e5c08b0966472642388bb119d471e1cc81aaa38b235449d884ca3871ddc86c48ab92b622aa8e0c14d1ec946fe7bc8e9b028a3d928decea5028a3dba8ddc6530e8d46e60d88362926724cc1b151b78aee18428dac55f0e8d46ce231849ca32b1dcc1d49194a36311bc38348eb8ee61d348798789235223aa8d7c267221f0e04887887c913b1da41b94831906222721b1c34d06c546b63be879d0fe5238e4a988e2a3570d5421783b50ed20dc28d4c95b1279467e1d98773233d220e4988882a34f172c0908f68a34b22fc4a0c9431281468e3b287daa3431da48cd437586aa0dd28cfc26d0f12467644189311289466e1aa83b506e146660a28f62a32f0ecc3b9834d0e9e082c8cac78906c206c644b893e835b06b41ca81b0839b07348c9c83f23232534438518f8e761f5a8c6cf63029a3eb28c5c7690fb5230641888c0a313119424e51878c5e17928c2c62f0bc5460e478891d92622472499d181021520ce41989330e4d45868b08858a303225c42d517f917a225e4a98896a2fb1ea43fb489f9066227c1c048819286220248cc95b123145ee0858381221e2162497c931125d45e60a98f5ca2ef1cfc1cf51758d060e7a8b9c76d06e545c63be846f0fee1fe439f82fd073d45be08b807ca2db08c4339485d829a05147be482f905e21728b5c3570efa1ea43a3436f86aa0dba1b9c35506e545a684187b720fd459e22a91658f2e0f361a783cca2c724644ad887ca2c3256c475515f8f3a1fd28aec6b322b707fc14b47e183fa09523eec5b502750db61aa836c893f1f8439587dc8937127c1c2849a97ef2fec5fa880717ed456601f8098a2af11943fb5155807a43da8a9c57709a5454616e8513007a026a464c93b1191453e1c98496a1d300fc87444d5895213528a6c03f0a1a026a167c2cf01352236498888ca29718b430b5149907e25344485147816a02dc03d807901fa11b41e190eea28b0be4383482b811a210441588c90969450e1da8498a283210c89fc92911f544f62518649096944ee2518649006a12d289cc7650e8d44de35984fea26b1ab427f5133840a1d1a466c8cd10f7241c43d51318b6e1d1a897c6ad0db944b61749122a25714a429e51298b7613fa43cc03110f20236041808ca24f034c88f5125806a097c26d804900d5448e04280a6a24314a488e511f857a43da88ec2f7016d446e00e801722330a1403d51178b8a1b3a88ac3c50511444e1df849c91a3252c468511187022254887c95b113d443613c807aa1f7009400b90faa217012c0535109850201ea883c505220b149c29e510388e21e748785101907a43fe4a5884890c3252c43050fd90c6253442550fb8a0212fa87cc927120e211287bc507013521e610c8841127621e287ac529016d150e27884f70a7515062a084eb0a850dfe1bc837f090543ce2a3856ea1e31df430487f6a1df1dfc124839ea1db11ac3d483dea1d714d405d50e98a1a12fa873c4510382121a872c77d0dfe438e128868aa1c31bbc12182eea1bf160407b85a0a1bb18e43254273850609cc1cf50db87460f8c24050d98c7219e23c2c7730f09) (ReplayFast.packedGroup 6 0x1d743ed53338b7e0f7409f53318a3e4652997c25700d54cb615f86dc8cdf142c337532ba5a62124033531d8a3e4c72994c02104694bc629092f1224519be3379288a64f0eec1b85321a5e2442a8e2c4cb238a442a8d7c2c50469125635982bf052d065e287866d0cb64c820cac5bd0e8d031606291af06060c3c0cb819523da09cc24a834691bb246c46e864aa64b143c36c928d8f9e1f242d8928d0e8d4c8e287865f0ca64c862d885e90bca1f248da531f85464494948920ca63b062c052531b858a1b7298cc2cb0135436629690d8a62f142c33092c8a62b1acc15f92e8a62720fc0485311909620fc047530f8f621b62986c83d01214c2e3ce87faa61311ac3d487faa377197c8dd48a78c96241c453530789d613dc36e48a1923a2282982c0b500aa0e7a969c52125a54c0e32286dca60315842b38746a5ff16a409552fd8b4a174a97dc8cf25f3211c04552f7907a022a97ac66304694bce33186dca5e30b8c8ae52ef88ce49ca976c1350b7a16fc899829a8987142c33586e10ece130a975c7670fb54ba628586610db94b9e3d683dea5cb43fc052486590ca213c05252e38c6217a2970c76b0ad11d063a08672a5bf1a0426851298a6244a296ec5f3099d4b6e1719122a5b3014c01352d78aee1342961d2c309694b5601e82c3012d45662869158a29b0af48a652d3808e44b28e5c20123954b462d288e0a59f16a40944961916a2582966c4e70ba919c632e86710e8d4b2e3468706a56321842d48127001e228a93bc02b0115493e35c92478a5a1a043835205808e02928ecc2ab2419472e32b867d0c8546be06283030a6a02e28cac0472245454e27b8296a29714bc02c91f2a28f14bc02c80ba84ab0e7c3418254a1e70ba488550df831624c486dc0070149436634084d49fc314bc02c80b492b7011c41e90ff2245254e02984a92409254629a9246929b00ac8d7494b809a451a4a1c083239520ae019882a92771e0486f49398e9e465249bc4a3256124d60aa92769263021c8ec49218eee4362489c52b22a52446292914a8cf71ddc33d46778eee19da33cc7770cf112ce25184b2896f128c25b44b9894612e225ac4a309690f2e1a783ca8adf1de42b747e98ef243ca3c5c7730f151e1e3b987868f131dcc3c445718ef215c23bac7750fd11fae3ba87ea8fcf1dd43f344cf894a133a1e8c34f07a1049604381248257021c0954129810e04a2266c4a50999132e25284ca824f021c09340a9810a02a21afc34d06bd0d861a6836086cb0d341b240a3810a028a055c0850155029604280a489931294264490f889a436a045c0830115023e041808e8123020c048490b8a6a493a461c5331fc122d646188b4911f230c447485f9186217a42bc94310ad23964a189109177250c472482d917620b2433c8bb10cd214e45d8852914b25344524011929a0042070c90b01c123ce48588f291cf242c47348d992162362434c90b10d1241e4988912910f24c4443490192a624d2355c9530d55209e4a9882691bf254c4a848dd92a6243a456c953115922164a988849113256c44448b9920e22e2414c93b1051235649d88d49147252c45148259296209246dc94b12011c9e49c8726914f24dc39346ab92421aaa274c8df09d1229646e84e89147236c2744381914e0e02450c8a50701215e451838090ab22841c040e190ae0382413c85501c100464138010905b20b4008482990520042412c8250021442e28d808522154b2601d84bea3d3129c8f451e788ba479a8afc77d22bd185e2538616a2af1df48ab44d989521362268c4a909a11fce3be87f28ff71df43fd47f58efa1fd22a9c4ab0aa512f625384bc8ff31df43fc40e986b603a21b8c35506e1438e3bf90e28d171dfc34544d78952135a269c4a909a5190e25686428977129c25d44c3894e130a260c4a7098112fe25384be8b031e042c0430f8a6a0c3a929c52924a54576162915ca1d3129c87452c78aaa1792494c0590a5e4472482c92912094b1615c915aa587231c41b52c1857208d295fc7690fb14af6118876d23354aee13d8234a57318c491245b18b6616c295bc6a10535481601c9204a44b142491251b78a5646da95ac4eb09ea179217dc2fb073d24ae483892aa56719543328746a40714d490140a78096021425288371096234c034806b014a029c26480ed08b608fc8d752b180660ac4324882aa55f1e8c14d52a7809e4a9a956c257255719d434c52a9819e14440b482bd01394a9e028839ea35f480403483b1235d458e8b18266a54b00dc04c483b917620ea3eec15f0fb90206142807f80fe004c04052a38eca1f62950c4a70a12158c02084bca53f1ae417c8296a53b1ef42ea529b8092480211dc27f073d08ce11d801704650c3e02b830f016d4a663b287de8a9b15342e05297833a0e7a2d8c5b10e8d4a5643781ce91530e0446188a890c7253443152418d764902949c39f00ae0c1405d51918baa074447cd19111f14a1634f869d0c7e1a2a8e7c4a70a1200ec8e74fed894e140425e4fe18b76068c9424ead9fc23af475681491ddd3f867f0814502a63fb27f0d025029a3f82948c837107f253441f528f88fe1edc569528d895613fa945c6290a714a262538041097d425e84a87b7212d43b61ab90eca50f285c5108807143923ee47d892911954a1609d9283803602d2940c7a70fed)) (q (ReplayFast.packedGroup 6 0x31e663c84b1190548ce19e9232a95f052c86f493b9276165aa56c04909b601a2a55c27b046552a613394a7a33a1e22a52c5770b2d3c463898f10a9430d9444b94a0a93f11eca4f54a38a8e156aa50c93f2835527e23c901ca0f7409c23f907aa93b0514a1852df80b214bc2694b958a5a4b7a5c8cb8f172212c45ca549b877e1262922d245027d4dfe009937ea933149429d54978676126aa4ac51b2889524e0c59204a9230ab404845098a1212ea539ca7314ea12c453d548f95ae2b842588af4a91b1d343c3548b8c12522623887f8a90f14440b6809ea90b0ff420183f118b5307660e948316a20f8c5aa5483983a0f9c1f68c18a8f3011c9f0806a983b2d4c60b83f918393bc6a3c8ef0a9034164773547f82d61112a3ed47d1856306c1f18c22a8fb51f460e83ef183151f61f483fb182d03c607a80f1004d51ee019808c860f0c1c185839ea8f30aac82c50df90c243fc28f90dea6274d54498884b00064c4a2cdc7810ef6166a706c047009638329b6c03326d951de1ac82050b6151d63bf877d0e1941863b783729d9b3b3476e505385660ac48295059a0c241ec1569058a0c30a9c15190609de33b3c778947385423b5aa07c46d08d248424aec793281e1f0446f895ca8e315942d8546f8096146c0554ecf85560a941548ecea7571d3c9d5546d9156253aa35c03323a612caa34c77f0efa1c0aa33c04b008e398aa32c04700d5518e27e84ef013e005c14d4ecd855e3b3287ec05b09a920ae251882a92634d5487e8930a8c320f4046545f808e4b9441e545d82f6184286dd0db024d516e8a085d2a8b30a6c14b8467060e0e7a2f6c04b0995179e2f384ef0bd9515e27e813705395156283853ca8a71e8ca03545180664f8aa27c07900f6091c9c740cb806e032aa26c8f70ba9512e294853aa8931f942ff544782da0b4c04e544580961322a21c2cb28831acc14d543f832202d2a1ec02b008e4654052920100d2116c0758317047e2532a1dc4f109de0f54a1cc13f286f008414d543580921322a19c14d286300cc04542918026006c2da816309fe04fc148809ea85f0f5409f40cb8a26032aa16c07d0b1a134aa15c24104d51b8e3a587848db71b6c27886e2a85318148ab54278f3e1e8427f54258026007411c5423865201ac17180450175508602990d8a83f1ae4962541d8f3a1f5aa0dc74f0f1150663cc91dea82f117c93954158ea6173c3e0541383d210b424c541180b214bc05b540f8f261f9aa06c05309a6162c03c540b88a6120a228c45109054b2628092c8a81310ec8f25407825e0f7aa02c6ad0dbd500e3ce87f6a803034c04e53cf8a0a14e291ac5a5246944f6042818b0b5a4f3c05248ed908220fc464913d11da12d2442c267056a221443f53ff80624ff6158808ca7f7000404545b3857207fc27e85b50b66456c14d82f524e54fe602280b4a7ef1a843d886de859f00f416753f5820a238a476c049106e234c034806b09960ec447653f38d5a1b629f8c88311314fbe27e86dca7db057c2da85e4a7d70b8c88553e989fa17929f3c55f0aca4d329f2c02b27c7054c04540cf82d2033a089c11902260e7a9f0d2e510694f7e3bd8696a6971b8c36e879f26954f764148840a7b705f40524827904e21529ecc5a911494f5e28f818701514936254924ca7ab43fc9df53d38b7606ca9e8c6ad0e114f3e42988e0a79b00bc28d84db240a47468e884b4a7731db49dc533d8d724cf2004c00900d54b0e26d802f25854f2e3d19272a633198487448cd8a264c6210cc8cd04314f2641d806aa78f069c05a53c5803a0a5a961d1250c924b0a9e1c63f0e8d4e5e2dc9396a78300d432484b8a77f012c28d80a4a77b15ec26953bb873206ca9dcc22d06dd4ede2fd856b09a54936296924ca76b0ba405453b389ee0a6a4a5c52f00a613544a584d2a763014c9d15391806e4e42896c52122594ebe288816301314eb63db86230bad4eae1d48786a753236c47b53a78bd217943b3879f0e8d4e9602c93a38952244a235c7a908d61fd29d0c14126fa1862065c0cb273f0b5c04d539d8d7a4c029cdc5bf0b7a196632c866b0e8d4e6697e937510a623fa9cbc6bd09fd4e560be9204a72719a411b539181960af404d40c1809a03029c7c11b022a0e7a9c6c51d11450bee05a82fb016d4e2e2588a18a35f07fc8d7527f860a49fa9c4c1a703520e7a17dc46d05f54bf630f92fc8183030488e5387906e20fc93b5385870a06ba9c1c5ad024d4a5e02a8057073d458e0d092968e4f239c39348ed8482458c49048e38a8e15bc2ad88e311d94e062d4817d10ca049a9bfc01d046d4df61ed83dd0fe94dee439884ea6f3198425d537780ba0e7a9bac51f030e0292996c6b326594dce025851b02fa05149b8c0a52202022a960c1ff258144a63569128a6df011c034536da6a2022a9b5c6b922514da614b829b048e4d9e2338312a6cb18742e8535f8a264d7a9b1c6810d314d8628982dd007a027a9afc2cb013d033e28980cf05ae02729aec68509ad4d6e151808ca6b308143215357a69e442a9aac51f031602a29a9c461092d47ce29a91f2a6a3472425a534f909620fc046534d8d624d2e3578746a6931db41ba5347846208d43368370a68b132c9a1c2e3268319d4383533f8d621abc980533d861a0a7299dc64509694ce64528902a66f129c28584fea66b) (q (ReplayFast.packedGroup 6 0x561aac4c635279d561e33084beab0b1acc14b55838a3e4eda973c13725cd086610c84b4ab030a7c14b544589b65112abfc03f0ac61432a7ec1870a3e187c2d294fcaafb18549be957b82f204f2abcc5770b31556e28f80a4a7934f2446754f38c6a15029c6c5a52719513e2809104a4a70334a884961809a494ca2794f28e1711643cc83cd12c21f9a382c70b09ee1c120d8d55b03624eaaabbc5790c211c0637e870109fd507e17c941e8f831e5c3e055698eb20d8a756c75907d655a2754cea91d5955d62f98110aae7172ca5155718ede4792ab7c2430dde470aab6c74b2ad70ecc3c3556984260d82ab3c87b108a0232ab2c8ab22c9558e032826caac31d243c3555f847e099aaaec75506c5556e3a78360aab31da41b755578f2e477aaaac46f0ff11dd63c98774a8bf517c93b54ed829253b29fec8df127d472601993fd23924f02aa9c46f280555462f586450aaa12e2aa7c7990ee94e1e0158047270e01aaaa6c3b70eda089c1b9554b8c8a4db2aa4c4630931551e1dd876306dd4d1628d9344916f22dc42155458ede466aaa1c7d50dbd25d64ba8026a3c30f048f0544f88da513aa78c0cd29e155061288312a4d718d42f780d50fca2bf43fc846508e249aaa7ed4fd0bf554fe4298908aa7b10c424d553b82a6023aa9cc17d028a02a4425883f10c6022c0018124aa6f00e41b3827d046154d60b69516aa67058c04f553180624d6aa97c5b5285d54b63e98746a3ff16d40b291feaa5701940df8c6caa5318bca255527873e49fc1e98294aa4b0f5409c552386ce09fc1185521818e512aa49c51f2925545e01e9516aa3f0b1c04f551d8a0e034404c551b817a4552a8cc03d05b2026aa8bc2d9013d104623c8410aa2b18d429d551387320a22a88c5072931543e1dc836c8e1b1ae438652d78a564b5a9d0c5770b76006c9d0550d82060742a85c4f10535542627d8026aa0f0c0ca0853e1a7c201a2a82c7e515bd4976009925caa07146442a52c180724b0288fc0d7006e447aa80c52329ff014c26a54fd9212214c05254fb8a4614eaa7cc29529ef008409f54f58b5205f409454f3809a43d2a78c03721ed53be0a08021052910463dd8410a54b14440b192a4a9db05f40e7887110de218c87f80a901461384093c007024d53ae1db836ca9d3059c04b54e782aa4922a72c2c122b5538e02c90d8a9c3450404754df85b61acc6b654dd8cda196c3a353ef89de4fba454c34f08ae22a2a6dc433093d53660c39478a9af0614902524587aa0a621ecc5bf07b2491297cc51b25f15356282853ca4d7035431a926aa9a70b1493352898a024a229a2c04b21fe23449a29122a98f144c16f809c859f141c06982cea93318a4a4c540d806e0334291940d298d53462d48149024d533e0aa861f0b4a4a72a65c037058e43daa64c1510121530601984b2a847158c28453b78b4a236c87f861f26ea061c02293b6a5f3234487f804b288a0294963c56b28b935b60ff83d50535252e29189138c5e14ea42ac049099518f6312853a8bfb0aac04644e582864b1a0c4c5030c5e14e2031c0630c5e018c28185150a71018e28a80631f92146c28b8f2b1fae06240648fa50c524f3c271cfdb0e2a3f7a0c4c0631f92145c7eb80e18c521502031cfd109c635ac4898fd70a3e3cac03180c3129600a401d803700723efc7528f95299203842828fdb056219240488845124e530436740e19fae147c79580c32995018e4898fd70a3e3cac02c851500c603847528507017a134c2c1853a81c3018c72089131fae147c7958fd10056532497c855512263f5c7e884e10ba618747ef40639c82244c7eb851f1e5601647e885fd017a031c0648ea51f063e94a6493e50c3e210c43994cf1f7e03840e793e5108621cc30f81d109c244fc2ea87b1108a224c28f8f2b0a2a05ec0bf8183031202ec171806326da0194194829f05560a8c7ed8f9509bf198c36d406389c24f94421913f0ba6155c258806281c311fc7ef40638c8a13849f28843227e174c2ea87530f6221cc4208839108a224c015851509ca137c6b48d6d03a2041ca11825b04be018c44f838110aa243407088290c7a24043da864aa84700aca11829f05561b6c7ed54cf89c2187c9f28843227e175428084bb0cc253047ed45fd8a2a17f47df94cd8a0214f22fecd6b12263f5c28f8f2b1fc2145402c80b708da134c2bd8d6f09aa09441cf817b1fa2532c2838ea529921e3c2b58fd71ad635bc2fe8f830c6a044c2d045fd89c2187ca28883d1086236c439913f0bfa073c2ea88031fbd532e28a853ca993054c0a68f831ede031c0c88fe0a98f141ca62c0cd0a75530e0a994bf8baa4be697c88fea97703642a04913a9763f6c7e885151ad635bc31494bf0aaa14e4254891300ba007400985150aee4ec472086291ad635bc27785070a0218443078ea51f7e11c401993770f1e167c08983c307723e0c9f28841119212e49e08645046e3e52a60c7b71fbd52fe254891300b615dc31493b1294a16641e39377023a066c30884ef0a7152f60738552a9771454a5cc629279d516e8e6808a84ef123c13b83488fd3516c0474379874e042a088c0ef0fd104260888379021152de28392a4a93f503c0d9535d80ba4d729bbc05b26ed143628684bca0f7527c83d54b588e20502a59c07507860472a58d0df1079320e29185250b01) (ReplayFast.packedGroup 6 0x54caed84290876305aaedc34f069a2d442118b52997b572c65e4cd199a2572e06195caabb30a0c69d51cd8eda47920cac5bf032936feaec91cd1b7d57663318d7aa23319146e591190cc636d2977c29b25de0a5a205c40b08f236ba6aacd55239a348a6ebc6b31bad376601081389afb35f48e68dd086a3143c1a84da5806637646e88da5116f0a9cadf88b701190a0e14195d78022340aaeac5750e8d574e29981990171516e00c8025046104961a9834f00660514a2d8124a60b1db41b751eda3da4c12ae8c1531aa9573e3c080fd073d5726220812f08914f7e3bf93de881f11ec20742838d660bdc14b801d0532032405980b706860d1423184eb0506572436f87a3282e064424c55cd82a2054c6ec55cb8a525352060c529018136fe3318dbeab931acc17b86df053210741a255738066022c42288b9069e0d341569119082619143d886da843300d410c552b837a54aa89ec51f22794e060a49380a5db13f497652b1810e4ac2a6cc75b2ae5521628f94d8852314441485483a90a520aa16c053285908560168214a88b146ca2241b1875206c2a7ac14929e955864089560a94b18a4a5254c980565322829c2ab20a5504e1da9412a5e70b449794939869a24e2adcc2c92b71571e06b944e8bdb146c2f6554f88b2553a6b6c2c11ad9532e06694caa88f1444a2354018a0e5002a0dc3a92835506622c9418a40f14cc90355358a2254d2aa2c42d2a89534e35994d28a1b00fc28653598d764d62830c3b920c150263b49408a3971ad48e555c389ee1b7aae0c34b1af632aca6e511b8066446aad3cb0715aa205458455438a1e550aab3c493069154de1b88232a86f14848ca535b80a64432990c5230245446601982ad22320232981c46129354bfe3318db6a5e30364ad34d698a4614f265ac1450296365a654c5b502be17a2414c52329a9048e06b94d4802300446aa812306f6353a391c461062510361da849c86f7148c0c443518d661f5437041238066128c042835306a2012c414884d02460dec9908d328247048c65a837b1a6632a41a58d61081a0a7c15582b31a76350c0ff95372b7a4a9c886440d824632d41bd80111aaa00cc251808506a60d44046883d104a01140258d4f1a66254c25485030a461c8c26980fb0aa203a42da92190e2235a21bdc033081a358432482b12ace0dea206c0111aaa143c01986b325e2350c156840d1a760afcab382ad00660d441a69303043910369788d43055a1acc0088d550a1e00cc1a78351069a4d6c422887b1172087432286d90f62103423c8d70a5e31acc0088d5524d7143c3ea913785921b7a88dd35b05464466422887b2b85048e0088d550066128c042835306a2011c412883d241a0a7c0918d3305620ab46b08d430a1e1f546c1c6b30dbd048e6c18d3b094600cc042835306a2011c412883d241a20a442693dd0022355488c8d610566350ca0f8d690a421a8c05284e902f6048c8ff8d22a2334464a0f8d68a233011c9784d83894600cc042835306a2011c412883d241a0a7c0088d551b0657041538d691ac2350c28787d528093576140807e999b035c88d41f58952148c2829136802333340088d690a4200cc251808506a60d4488c8d5d2762353c025882927ba21340a1815702a644b40fa5119999a00446b48521094602142d291191a56514430f8187107a43fc46d88a301521bd637a85fea23335c430e926a9baf0f54a1b81389b431bac0544d83810a0d4c1a8804725a620a44264ccd802235a42908033094602141a98351196a011c41493dd109a050c0ab815325a607d6052817b1a5634ec6a1863501b2124c0fa48778c3a5122392c63501b51c8e69d910d1a650dee15895c2802300441bd92fe8d57035c88c437b8022128c042804b27ba054c695821b81aa53ca008c6e50066128c042835306a2086c025851b104a4f7441e808d0022136c65a401186a2128c1a9801111a62094462882d0e460dec39284b3096a132c2e3867911c2246c36286aa8437473401984a3010a0d4c1a8821b1b063334023882527ba20f40a1815702a602346eb8da1053e18d4a1d95968437021486c95c70a4e00cc251835306960d44022882527ba21dc0a9821b26ee1a048d884f10a7218d4695421b86a20d34340878f0d2a1a74322825704fe086c69955c78f022e52886c039221956fe15395bea5ff50846a751cd829a50cc8e692feab8b0be492252ff86a60d3c97f53dd86a60d4401993dd286146c68d88702ab870d441a6803104391396a6084e52861250e2518942a3d700fc8f5421586a20d3410a55bf869e0d340a895beab830d4c1a893dd0bf956fe23b840aaa53140ca9455bb832656eaadec2bb07a60bd414a55bb8b76057409d55b98d660f4c14c496181862582886c0d72219252e281894aab6f14940c455b58e5a1d7c3458698ab674e3c03e55b180764462ad7c52309a556b64a088aeab570b2ca7854b7819a52da88bd3c1222e2292ad4c2e32329569e282853eab4b15dc5ca55a3808e4dd2993c763264d568687a80b906860d1402a846304e5567e2d285d4ab3b1414acdc2d10d664bcaaccc0c9125148f6255923cab2f149c29c5595a68a20d29cec4a709fe495c9ce51458d724512ac9c669251156462c184d0ab1f12942d2851711454ae62da815f2571563697586d8a8471984a11558b8a16)))) (q (q (ReplayFast.packedGroup 6 0x590eb0a8f18aa4745e41ea85b505e604fc00a80e32a460e7a90dc2f924350f7e1ef929eac83585449b8e4eac7f051471a91791c59585e0a1961722f23692b1ec6c926d958ee49b96151ee558e63fe81b0a677231c99d56378c8a08cc20b914287bf0c0c908890b05761ea41ef563586ae0d6414e54a9876652a2b19c2f70685064e0c991b6ac63147c451562f908e4832b16c68121b214b45ca93630d3a15d4333878f249646c49bb562b85764a7ab14c6730d35589e00e801700f1589639e87d6a6b3195c9ac56238eca1f5ab10c42305354d6633f9358a58309e4960561f85d6022a918c0d92461587631985030bd14f8602393e0ac371df438252318a4e48c2b0cc1130b3e1e3c9bb543d906e212ca1e561783fe456c14a84f1084617aab0ac0d929e5584e1aa8357087d23b601988eca66716bc97c52bfa6664afab08c6451afe56eab07c1571e4923b628d88ecac1b4834948936eac170bac9065609832605741ea9242ac0f148403142eb8a42011c41e884121fe20e4052912305d601a2b02d3772745580e0ca8140ac0325343b2869ea3a300cc29091950d9247424a6c69f0d3a18fc33942eb81d6116c175894ca28b14b43409144abff20fc46384e4abfb13cc276853eabf7178c8dac565236957e60a99274abef05140bf9198a4eb1edc93a55f58b6a05942f455f388ea0742936c29d248249b2af8d0ed12a157be0a9959f8c3e567a65ec5bb197957b626d929a8827145c20946a98d5216ac45155eb8b6a0502374c6e90bf157a63b2867288171684205869eabcf05ac2f355e58d7a0a5aaf1c3b5073d5786322882aa21300e488454e9807a53a2aefcd6d07aa57760ae84fd0279576e3c7869ca9d30b64a7455d98f021df430955d7861a574a0fcc419084a07e2ae6c449051a110aae1c76d06e15706ab883710ed2179a479c77b0b3d1466351938c84331a8c28c88a4801300bc89d8649054a097c467821910760022088c8f3022156fe23287f8aae715cc3a3553382fe16b42ff48f5a2323ed2321c8a911e9080610086428e4f151c39394a2a3ef00f416191f691bb18e446e867886cf09fc1b39523046600a499d49019202246c490470d8a6a1df43bf830d0e1951c61fd81b0a33b46743c35463800653421b6c223076e10dc1b6543584fa09bc1cf53f981e60e7a9e3c17f25fd4cbe1609214a653008411852ff828e4922941c53303464a0c0a052f18eca463c339522f847635fa8d4c5112a65466623f8621039d1a0e13a86830d3945e60ff9178847709c411d517987aa446e1608294a2330b1c1ea81612876518c917809e8827021c2094dd388d206ba6e8c1550c3e533c47c92489b97370c2f287d30b61370e2f494710bcd36de0a881ce9b6b188c6d7c47b039d0d1617f80b908c60d126d2c85d22f23da26c9c23323560d226bfc015265135f6022932f24b935ee0a891989af345040484d2b80aa4f1a663c5a9029a175265ec1a324be43aa65ac151195932be27784fd0dbd0bee02b82fa995b3df40ab8f7686a30b541a844d98efe1362655c2d52a85305e0a992fc916f13acae147cf8a3250d2209c5ad1145102e081825700d90d2e2d6817f025108561aa8357088d06461ad8357027d04962a0859500fd00460088d030a52064409280c724610496092829f006602344228215082604941a5840a882706442948d3b0c664bc21a5c12505920d2c0a8841288170afc6c9434b857e372a141c6b30db1064614181910066049414f808d108a085645c840b042a0b146564215824a0a7c019808d108a21ec10a8cbd0696572c663440f8f9e1c220c8c529081e102c06388b70321103e092840b081e32ac209c125053e00cc0468845117214141a7834d0d660afc6e584130f62446436c48b7857e04923e7c7e30bfd103e15f8dd088170b24092434b806622da092d5d7024a0a0e282812a8323128c0418dcb1ba235f40ab819127f24f72095c6352a4104961a7834d00660494207812b0506022c42288b90696191488d92fe850735ec695412b881e305c09285050a520d3c1a680330506022c42288b902560d2e15395bf081504ae019808b107a21841a9834b069e32bc35986e10f921f3c91e84ff0b4616d40958d7e85070a0c0928c170936103c2948cb51b4a35e46cb8daf0b6a0a9c23c89d523dd36960928d7b82a2350a207c125050600cc6e58d9302a2022c42288b90d6644642074c17824a0a0c1a780331b4a305c655808b108a22e46aa864522364bfc15395bf082236ba6aac5050d661b72668c6290c2932b66db95bf1b1932ae0ab95cd1b2d305e14181251b4a372c6c9815728a2211445c95731b6a1acc331840f8a0a0d3c1a686e10f62103c6e941258a0a14a41418033182e19146aa87d51a76446c66881250cda196c656808b107a210443088c9097215546bd87d50a0a0d2c65585b1230935ee2aa8353069e04ac2d19184995b141432287d522363344092865b0cda0d2c6bd8145195a16c4a6991ef07ae12aca6e4d7b8cb619b41a58cab0b62534c8f783d709565702092c0331b1a35ec0a28125011605fc4208dc3119218942d791a909713346322911b19a136fe31785e89aab305c32282831a76446c6df82831a76537c60b8645223634ca60bc3511aaa305c668d4df1a65305eaec834f069a0a8ca98884510f6085436d8cd1197a) (ReplayFast.packedGroup 6 0xab435992f31c612a7628791d11e3e0ab4acd8f1a8223044414280d7153a15048c1807e9577023442088c9096a19142ca869e953b0a1406b829f06860d24230807f077e39640718a9d01ae358c953910d1f26083c1058ad922e62aea56bc3d529f104460718e3f2c2a4944071803315ae5834906946b107a210487f88d11072155408180471f02358408893751f8e348c7ea4ad7853e038c18a8f811aca054c56b8fce9acb35946b0803326da4e1c0458645041e095c41f961f287a3f6c28d93631f8d2b5e02380e3006605440a28fb11eda16d4a3f8069038a070c3178ad7031231b419a84f7248951fe2818837106a20fc46390ff09ca4dd43128fd4a4a3038c79447d38b6a05ac1ea947f027e1f343e9802101ce494414d55e1829a437a999d2af25dd116e2918538870314943129332822300cca3283b1008e146ca228855277e442c3bc80ed0482116c8bd838126ea04428bdc3b1008e4654052823f22f5574603f95bd8a82568672c80510b2a4a12abcc2bf0dbd559e16a86db0fa24d2aa5cc525297135e601981571af2552e3dd9234aa6f141499653df811a210446493deaa5f0bf4383552389fa17aaa7bc6452555535e31491b6a9a34e54a6b8826a2f703ac22d917aa893080c14e543b903231b26cbd4691b2d09de2d2827681471acc99686df0c8a12d446288cf21fe20ec05182e31b260d029efc4b50c8a4cb29eec5052a964cb299dc0d92acd4c0e0be94d0a57f4fbc2de91baa4031f5428786e0a3a31acc65551458a4216b40c5944884ef1f942fc40e384ee038cb0a828501ae150403f9145053e460e2ca95e10d3d45161a19303069140a68c195749b2f0e7c17e834708ca1c2217ec2fd1b2d09de07180d704ee0aec5564e5b89164a9a72cc77f0ef61a726dfc35506b208c26dbc533034602d213bc29f01c636dc13c803901ae3334355834904ee150403f823100a2013c2458355073e16543bf869c9b6f038c06b86bf095e0a1403f85411b321654b004d998d962b726cbc301073d364e20e8298998b054471a4c2f82ca54ba32bd10b0dde17b2071cc2f01c515f60a881531cd50d9e317959681c7331413d80330572038c0488841119212d4322925d0af9038e66280e32c2a356432b836702a258fa6accd8d1c5d0d9e0a18cc5057209ec071865702a205144158d591c6a0cd41b34c2f985e58540718cc5053e0acc717827b068207fc14a845f2c7e58dc9b64c2f8cae038c617963d1b1b054c71d4c2f998a038c6c6963d0566051461784f71c6a35b47164d8d998a038c19a963d05660a7c0a181451c6a0d9eb098cb906ce38b232bd61501c638ba1b3c3671ada16d41ea86670cae1af409f80e70e8d33166c98d8d01c600cc6628d992276233c423809102a2054c29480c905ee43d400e8055185e33546698d971cd536660718e309b2f0aecade8d9184e60d0a662c52901920a7c1588cc519860bdcad04d8d9b26364407180331b1a024441e8841119244ec70f8d991b2e149c8a286b9268a396a6ccc0e30066024442088c922761c3c72f4d97926e39726c6c0e32c2a054449b8e59057636326c9c0e32c8136460719615053e0ac41598e592c7a36366cb8e4e9afb0f54922829509fa53da051c04726de06dc0514c2f8a06244a2d9c4ad0c8213fa071c5b301c630ba6acc6451b261b1c55b4c2f8066023442088391056191415c8d7d0afb191413d82b904660d540ff941f27be1a6434f876307761b1ca9b8c2f2b7a46ac211834105360bcc27b86bb0d7a0e7c87187470afa134a6a1c1531f1d18f6281863c9a4718a4abc45b38066038c046884310e6210441c882b0c8a24dcb0a85b3019214a417b90f50172011402b805502f6480412b8343068e0aec23a84631a463e246db8d338c361502693c3552bc5348e9ef8d8f073e0f0434f45b381c616ca476c2f9242116ceb0a8937006602342d988ed062a020c2518f1b008e4f7469b82eb1b3123b60a888ed05763e22476c1511b2e3e222d9d615062a00cc6c68d911e62582c80888ed228a4032071c0e31a650d9e28185b504f608cc6bf813f084636fa071c29f04f6038c064963281c758f413d941f0b660acc14f89370d7e00cc0a1814502a640a40718fb31a8e350c6bd8fad0a4250f42da8503118e12d425986450aaa08cc6bf92bf0bd5038e14f85b304f6054c0a28143283e038c0318fd11a4e3dba071c1ff2b7a0a7c2d9827b02a6050c49b96150a42348c6d295d11aae35646ad91791ada0f54a1e82f309fa04fc46380e306ce0e7a691c521053e16cc0a281432c2a348c693c03322f20f542da82e3027e46546bf933b1095348e29086a3053e24dc01980830946349c691943d118e229425a84b30b4619142aa82332c2e0b8c8e8502983fe3c7c6848f171e4a3414ade95229a670a7c699852901920bdc87a801d052e13c429e4d338b660acc14f89372c2a0c540198f1b1f1234cc69b8d970116587c6ccc8ed1f2a45147c64d979a7234d40a1814502a63d7c7c783d5287647fc2da813f0042038c07395bd053606cc35d8625274d16ce14f963b0b66032413d96328b67585449b82b32c760c54019941f2c8658f4b2290291b2e3664656852105d6140c2d9943d118e18bc2725645ac76507c13d96151f06050cb1d81ff053e58548e882e322f20d0496282951b4a13c427e841d1b7d)) (q (ReplayFast.packedGroup 6 0x382b62c84b107e54c2945c52525155b0e2dd939cad831eb43a353fba32650c29dbd3b729fa20f49fd56bf8aaa59fa90fd17d243d4716384870305c619d48e256bd8a3e021487f88a300164dd2958c14d0a4205f4958883d27c600040019380ad77129c28092189b2300b412f806a91f712d447d85d4868b480c02a8303068a3642973c53525cd5ae616e86dcad6f033429e56b58e0646c494056b38b064b7ab58c47f1f695abe27b86d8abb7136c9a242fda1b21a04923805b0666576c17e56ad87ba1f6ab55c03f224d54562809514ad530f24a6952e7a3e61ae4186801d003e13fc05c92e724214ed629093b4ad4f11fc5c856a5819243d287cc6a3056243e49ff55c585765712b51c03b00f15a863db87bd1f695a7e7e387151f39499e16092669acb35943fb569d9e263bac3888f14ad3712c4557549582ae5242963c4ef09d651bc9639494ad3310c4b4bc41b05355a5623787f4ad27438c1288743073d416600a801b00f5414e8299058ad23007400b807aad1f0a8c155906aad1b119c14d5687903e5a1ab45c805101a1ffc643568988da0c4ab43c819194d4bee23695ce98531ff44038c7e957720144068c288c8300cc97d84b8852312a40b185b50c5e2aec27f8291274e190426a517b80d645ec9b756858c421f94548948915f95a0e2da95fead03030ca94567f982e054c9cc88ff000259f642393e2acf705e4921548785be521ab3cc05309aa1a3c03d56778066128c04185a9114620f49f042eb907a43fc96982eaaceb068c30a567381a64412453c63b0d861e54453567180560242b37c1612a2d59b60be93bea59b023c4228843124e44fc96686cea8e32054a385483837a114282ac3a706c924063bb86391201307660e82a70546417260ed079055a41525c0cc1d29062e045bd83e516f92e061fb83eb170159aeb35966d18fa2034651566d9016208c644566b903e20744028c8081eb03cc07a80b4acd31ff45695667816e11b405a56658f320f32303c6070c0613fa9f0c14d011515460a582a7012103ee023817d2702000c9f040e98aa203ec074555b808e556ab31c4652cc3117c3d75393808209ec9c9565f80b214bc26a563b8d021a72a63c167298d057e0af963aacbb1a84b1a565b86b20d5c99e4ce799c205f46735659a1ca1a72b2bc50b0cc21b62b2ac2c928830d641ab9440aca711dc4b656518dae19cab27c47713a92c6e1618b1aa4d3026c278926896370e3c1c6835906ae0a5414d86b906252c3658681bf036e2e4a586cb1b03762c32a21c35906ae510ab26d1012861592e1ab835b2bd534969e98d24a86f0e3c1c68383072250da476c35906ae23b2673c17b06ae0d6c6708ce7030e05042dd8cf8a7a70e341c8835706b604e49e98190ac9320640e753d5a7aa20f2914d22919ad591e1ac8357057e51026dfc2b91b7d4e4e1ac8355272536fe13c8dbea1f343e436752d986b20d6c25492d8ac8b058cb1d52838b764a0a8bfc3a307c645fc487522982f648a2b21cb9907de2e02b20c0ad2c6958fe1bb83ccac7b047c0b851f185be47c2b1dc5b5032158de1c38393093158ce3b68746ac531f947e04ad785762b5a55dc57515750da61b486670465175e8a085d6ab8305147f74abb81ce2aea99fc3b92b81460e2879182a5d34de499f92e8ac3f0f54220561792821b8ab09c83f27c9488e1ea9245052a13dc911560f8a1619849bc85612acd4de62859378a73f144c9cf52758b52052493a560d8e1e3a9ab05c2bb2489581e16981612801578e1ea8178ab5f0324a9455a98766099a56bc5b502ca2b5aacdc8f72b3d44860649120aa5b211c48451f5894e00ec8fa549180625242a7cd38f00f1535e4e8821113b9534615982b120b951fe0188f8aa87b1f8c30754379ace358c1cf4d2b8a6634aa24ac2f7092936fe01c8dbea7bf164403f4ff9828a3fe28c6d18d0296055c7b45387828a3db299dc15302a23eb295ed3052ab21b6a953d173088149460a98fcca46303cc0d751838faa57d23e6c7cd2a5945de3bd877f0e521cd4b1450999ef605147b3502785760a5a6b2c73322ed351e1fd8b60998b33147174d459b1e054c6e04d3794e220345414d23a7a604fa65ac279007207fc95e92c09577157c2a94a9d82f6535a41dc83b02a2055c821483ba04e054c84c454580a656ba21fc62f0223035c2a040a38066044405182850a0a035c6b48123220e150403f843f053e2aea21fc343260e194c2ca90e30d390826073813e81470444282803327be08240888505053e028c6918e3b2a6e19149b681431b1a0534717843f1c59028e14f8209153a044401985450c8a12d49b688c5119e43fc41d946504ae028cb0a8cad196a20b60a98fac8147141499d8da50d66571401986b3014649147c182e3286d1516a9b811084130444282803327be0444282820923a2348a104c033022214149968645096a233c41d936d118e198c54e801128ca4dbc8e88209055a054469b8f73287a48c4b034209853e141499686630d661b7c3e483b1008e00cc32284b5118a43fc467865f0ca6004425180831a92351c6a28f892c2a1d1c2d8923d041209647bb854523de20b4082851529a12a76088850500664f7c54e95370c8a4db4b078143053e3c9478f8153029a3c6478b843fa676124c1ea954d087d358687f95a8910b083c4424d239c6a) (q (ReplayFast.packedGroup 6 0x25645414b57973e2ebc5d88bb30eae1e1449e91db23cd2cb65e08ba9176225645de495f87721d8c1b8477596d62cb45b28b7916ee2dc45b787570bea20043ba895912be2dd447795750b1a2db2570cc0323ca078454b918d08c65d048ce8cb5245e2d7476e8bb715c255c45ab87570bce2d6c99f85c92e4e2cac5b18b530bea25649828b5eae4f1b3410b908aa67f2e2c5e08ba912b24c145de4bb7a45e5d0454b8c0323ca078465a919d1dba55c45ab933f05520a9c57085e716b65c9c2e48bb7150125664038958ae4f085c784533f952e300c8f281e1196a4cfa76ed3051dba2d845b18b5f0ffa3ed276ec21724723b72a0bca8115061ff453f533f94d22ede0f5849a96bb300c8f281e1152e5d0465a922f176e2d72982d2392a8d2d767cc83b9260a2dc418c8b5c976f300c8f281e1152e5d0491783b9260a2eda934c74d0ea62ef20f0c1e102dd4796a0b8511267e07848f297270eda543c01c926884d70ecc11f826aa9530c5ca54533fa82e5d140f7933eae8b32d424d574387665232a0bc3b9282e5024aac9361093d505e54b918d08c6467465a849b03c207acab88a75093607840f581ef0772543c1b8803d0ec602642fb8a7915021724a0b971d902620045df5417a45a43325d4cbb1167217d45e04b85977a2ce45a68ba9282e2e925adcb8516b62ec2601d18d08c632d49178c0309fa04f40f0849aa4d347dc11194b3013548b653c8a650bea2a0a4acc78512b2553a601d741245e47eca874a97952e2bce65a8ae183de126a54bccb50936050c8c684632e8248bc0f58a97027204f4010922c952f050c99f950f029e00f49344a8f82862b84b8e46159806173c60445f789d613bc30a45f18bee2bcc54b85f1151d2bce2f985f515e546361dc918cae830ee4230918da31a349ab9fc1d92e7b118c0d7573b88c2093c693572983b25ca25adc3f316b55ce63fe8bb2ae6f2044b98572787725c9a982d239260907f60fe8234a31b1ca41b8414fa31a053c74c5723ae463ea2a54c23f2951529e11f95a907661d34a53552389e2548a65accb52a1d2d5e5ab8b8307e62e92b9ac2730d3d32d68f287632e6a0ee40f5833b196a0472b9ac27b0d3e1a74116972b068517de57e8aeb0bee2a42b99d733212e3ec2b99c7bb0f724292b98cbbd100a2f02b97d72f102e1ffc5d9572f977a20745d8572d8c46496ab94c4632e5146763be84651a4d09961d9919d04c95cae230877f04a2349ab94cd2303555c9e0f0811cae4b47a408e55eb82f257ac0b7414fa31a3a440a78e9e98171ff4605572382ae3ee2b90cb851712201c5c64d239a4604e25dbcbb7170e0fcc5ae52638b9e1734519522fa45e543a570c5cf0b9a2b82917c45f245e526a5d3c2b30f7a4b32599cb3317562e9c2fb8bb2975717d42f98baa96672cd459985f1167548be0f081d903d607bc22f922f0572498ab8fd71d14f2172453a571d95022b9c2e58afaa82f03bc1d988eaa45f117c1dc83710e521db41aa922f282d5c6637788dca82f07640f083b906e2117c3948d270e56505c3b1872f03de55c409d84f509fa16ec8ad8251049e5c642cb571b96b62d842e48b56ae3313542c05513878652cc03a9512ae2f00f4a8e46fd89fa186437e9694acfb59f447f46c1ab1e1b04acf57159f6a58663db9234833715dc9d1819b236d0e0626d83808337066cb0c5713808e53f2a2ec08521fe228c05285a328b95c4642995a2a69f00cc9a79374ad0718bcb4146e78dce2152b87d1b12805196e35982c529a607fc36e86df0cda196c99987a3247a1d1c2de84feae1b16d4b7e5351805e4d4490651c58096146c8e2525ba7ca054c92d5619a6ba5862b85c18727690be617c9264ae131d2c3c35269858649a2b83c7a50fe55c161238312a26b14d489a53e989e24fa2b81d17d08e206b40d9928101f204fa10fc5e1086a127a10bc6b30531001610f8005042d5c063d692ee97c31cac39d867297a32f443788be0adff18240d756fd8952148c27f56fb898e39d2b7cc393070a0a22b7bc4a90a461a0435c96b524315bd621186e0ade715ac9dbc51f02a64edaa1fc0c7287d5bc6ac1883d27c95bbe2919588addb051486f883d293907360bf8145039a5272b75c8ab2cc95ba62dd91b6832718ac2dd8192adcf1404a4c56e58a4a14e2b71c52903115b8635d87cc913b0edc111889cada31414b6856df80420502959c07f00f601449c750eb862243aa60dc5bf0b7a4aca60cd3e1029a52c2201cc1b183210242018c609833306c61584071831306e1fe840107f2306ab6ec7970f7e51b48ef52fb876e55623e3c24725f51f0e3e1871d0f8d4c2e1aa83b7073d122623181df03651216237930a86ef12241bb848498bb2034652440598ba0fac202840317153176b6e8b7b08123172b6ec3f307e22dfa62dc40507e6316ab6dc5290a715b661ee926cadaf1d3c8dc93aaadab0f941ff83f718b93b767d88ecf20a63b72b69c03b00a601f2b5bc5072d6d531628094c4985320246145483875a520ab68c5270a7d104e25284129baf0b246eb56bb8a4e5aeab39c5072ce541563ad9054accb1164b32436984fe0da231ec5250c7951fe019947eab8b1ae4ae256cf85a2137aab0c3b32ac1029e28d80a6a74f13f49d356cd8f4a13fab65d48b2aaa02e213bc51d04ed50eea1d8c92ad9320f4a1856c781ae) (ReplayFast.packedGroup 6 0x1852435c86b006621b447288ef109620fc046866315c63e7c2fe8fce91df442c171923891cb3f0c0a98f7a90db3c640a98f2490d750c441e884321fe21cc4358f751e323dec8798f8290d707440e5817b1756184c7d08f271f8a43cc7eb47e18ef6122c19a8d270d1a1f823a5c6171d351c866d28aa91d3d1b8e117954d0ef610ac20b807b2e7648e22b7c59503d615020fec7a7226101d66cc8aac80e701d42c9807520c2078421583b900e6124c245811d03fa09e4693877f0d3501ce03a9061040e2b840f0842b085a105c21783e1077201cc3718aaf023a16442c381b503b215ba325ceeb0f6e3b9a0c7c0ef0be6063a2b7ca7b0c962bec5648a9515e217cc090845701de063e0c7886d10d623bc456856f0e420f3a325c5cd15ea2a445588aeb15862be43a586cd0242115c3bc80ef069e1e5c5cf91df233a22bc11e88e510ae192c1d986391542092457b4a7b94f629a45408a7f14f21b344098fdc955f0784215807500e61dbc61d41fd807207f204bc03d012d1b8e039807520c22ea457081e1085a3e7c7e786e305564b5474f46e383c210ac55a8ab3085e2adc03a841707c21644371485d90262ac2260cf7902923d9203ac1e1085a10ac03983b90982047442e8ba900ea3a7c1dc84c100e604740f0842d08562174b928aaf00ea10bc5768bb51d352bb63db8ea695533a4c0a48e90898301cc0f0842d085e07bc54781e1092607bc039807517522b84215842d082e130457f8ee31772150c93344c183c207640398075175210ac216841715da2cdc77984c1097600542778aa914d22a1c09f81211d612cde556969b15652bb68ac8b36955f01cc03a8ba915c2078455781ef15d92cde04b809d002a13bc09f8d8895db10ac2168417085e2bb457fc09723ca0272576ca8f1e112abe039807515c20784215842d07720474751885d806e025a039c3b903d6047403994b303c221743b191f906e529ce4ac94150f26309230bcfb902a63de203ac0750c2e21760f594b30d3d185e1dc861703de04740f0842f085a10ac42e8aaf0c2e07bc30d8ae108ea040c8f48b8714e52b8e0a98f7505563e02539d47f14e6054c7b982b11f0129ce5408a7b14e6022c366884324b240c2557cab714d2173c55740b388c61184059485d8c2e07bc03a8ba903c210b420b842f07c22cdc53d8aff15c62b1458087490f2e162c42e8aed07a222bc45d94a2966f07841f0842f082e10ac03a8b370d9241fa59bcab515662adc4088c148c2f01d40f0842b085a105c21783e10c2e2d1c55a8ab3156e1b8e55888130dc62ec230bc1e1085a10bc54786168dc74ff4371461797522b840f0842b082e463491682b10c2e130476e906325822dba30bc1e1082e10ac5708ba9231a48b415882ab21de01d4216842f0772005409c86171fde2cdc5ae90a88c2f185cb92849320ad48b685284c10976479600b950aa1df463403a8ba915c207842168417085e0f841dc81d921de5c9485250ef8d9229ec57a8aff15c62b148778b00a31b01d40f0842d082e10bc1f0948f14e62ed483f86cd15fe2b8c56290ef90261d243cb895912aa253c4a088ab2c7e523283fcba915c23f3a65ac797079e51b44ac407597522b840f0842b085a105c21783b90ef61d8c03a85950b1a32d4547811d06e6124c0ec848d0c2e349c138935d1afe04e46c48edd176a3f3c15586cd1cca421456cc4db15b13b7685282ab20fd36265568ab3155229a45578a87096204847f74cb580ea0ee461fc1eb023901d63b181e107720dcc01c8c3f00ea47e261fc76303c210ac61dc3b9170e0dca5b7c1e109262dba619c3930939305655b8ab517621d443c2c95512821e12604c5070139301660a972b187d300e030811c976f141c04f4b499692080c1278294968f5c6c5a38bb718752d1e2e785cd1865185660186150b9a17245a34c03980a30242e58b4c97735a3c78482a51da52d2610195090535185630a8b48976f172c61b4bb1956e2aa455a87490f812c0e5d8869e95d32c0c57484b115bd2ed65738b0109622b725d4c1e108562ea40f78595082e10bc21685912a462ecc5da8bb70d352ed61dc828517692edeb9582988913118c24480c109392ed624e846105312ece5d481ef16dd2ec68778694975b5be424e4ba983c210b421785e720c210b4217841704de17a45d0c4f124cd09be27e926683fb09bc0fe4b9f973e2a4422b8ac2973f2a4457d8af915862bf409087490ffa5b725c3c28124ba44222f8c77b0f0217c46c48dfb16e32d7459b4b6f8772047217dc39b05f52db6ae0902c951f2a3cb8f4b6b9fa605347534b5d96ae2d6c0908a7910262a025adcac910262b0a5abca9110262a5259bca7f158e04845494b2d94f22bce4098a7e95c30784217842b0db52a5e0f7849c879f115c1e7499992aa25043c3495987ea1f020f0ccb503c20ee48a747759332009a0f0d1ab03c117d653a874d14fd02ce02680b283c355c4917919d231a118c54b8c0323ca07841dc8ae127722bcc4af8775170e2cdc5dc8ba1176a2eb42fa926912b11dd64af8af3180647940f08a97231a118c8ce922f2ae22d5c3ba9721165a5c74b9c8bae8eeb55c454b8c0323ca07844af877516af1d2c3ab8ba28eeb32d424d9571245e46748c6844b08c62a5c60191e503c22b84579974107724ee43ba895f16ae07ac537922d14fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce94895ec80e722fc4a0878a80e3183423880fd0fee1cf42c040518772014461f80510772047403981e1077201c4a74917280e307840ec822f041a01c403983b922e6045c2c3954d085a105c21783e10166063c5b8842f0856105c21684932a9a0f84059818f04ca2a3c13795df1d6109be54783e104de577c7f4426f855609bc5828ac9154a2b9c54a845707960ecc3a695ad0f1109be1378b5b10261d243cb83d10cd22a82137cac715ca1e5c1e8875328da1f12132cab710ba2ad20c7ca8f16d6577c7fd40b381662cb4540411780e60ee48b982072a9a07840ec81b5045e0834038842b085a105c21783e1022e2a0453f8a6f14ce29dc5328a690e921dcc1d9834f01de115c3c494a9127a29ac44f972b048229f208bc11715862b1c5648ac115162d6c2e685f316d63fec92190cc822f045c5488a8515262a545ab83b30b9a1f8208bc12108ae09940c7811715f5099657881178f2e045a117c0511765045e09083cf115e250408b8af915f65584550411788ae063c54f8aef15e20ecc409878a80a3045c02840b3951e29d45338a810bea29fc53787c127fa5d0a028c45500a1025e01991d3097101460f083cd0856105c24483b901660784216842b079a025c0288073045e21ac20b835504ca348c00d910884cb4acc1378ce480a30ee40f083cd00e608bc435820d085610b420b842f06aa09942c38455016601ec82c972900a204e48ce86130dc6122c2f892b28dc71274244c461247111561dc81e108aa0f3222cc4ab094e13b42f4856888ab105c215845484cb0ee40f083cd0856105c22a83cd00e608bc435820d00e20d5413284610b2e1e04959426583c20f34103886b00c20834038842b085a10bc13240b3818202cc24e426594d6299c54085f514fe29e45348317047e204c13243cd877245cc039420d80e65534106426f9a520514698420d879a0ee40f0841700e645cc13783b903c210b421581ef00e645cc08e94b7041a1c8420b813f20b211563c99238879b078420b842d077201cc8b98591085e548c93342b78ffa2a9a134c4a709da1b7c339420d841a09a40f0842d00e20ee40f7879314fd09a603881e1085a09a42c88417085e0f8415b83cd169a2d04408878513310f360f0842f085a01c42c882b707720834134841707c20f345c584552e6e2f04ab58799127911560f78461093a162c24491710bde2e121e6c1e1085e10b403881ef0b220ee4230849d0856105c1f083cd05e646721e6c2b72e6e55ac472893f11be2662106c1e1085a083459f81e1085e10b45bb841716ca1e5c0388b750e9207bc1f083b908b224f44558455062a127422583cc88ab07bc0f0842d00e22dd42178b770e920ee453d842f085a2ddc11e8241233a2dcc5bc877f0ffa349c2458fa6841b09a42c8807103c210ac2168417085e0ee410642b7a4d21d245d2420d83de083424e846506323e9c15ad7372e621ffc5df420d87c20c54245820d177a2e2c5d28b4d24d208fc15a893d08b10ad622a88ab111221b4b3282ef0f221b8c5e0420d8d961c5c5d189a513462e245a592690f2e11548b3823f116222d4446888712ae0bbc15a82b70f8a1bcc375820d0b8a228c97b471790221c5c5a0916728da266238bd5610e9224f44a2893f115624bc46f916710221b2c47287bf0e2e1e44371c6e50fe909a60f7807103c210ac2168417085e0ee41348b5f16c22d4c59e8773076629a43c98b4f11de1b8c49e479388c20cd424e46e3a3b60d3c8f38455047e2d8c44f858b09122d640778b2a8cd322bc4a0845987661e22134c59100e20784215842d082e0f841dc87e714e609a45f38c35183e55843a4881127fa2562134c3b903c20f8420b842d085601c40f785910fce29cc039875308b211948ce849d047a0c542448269102219a4ab083b3128a220c133820722e519a65f18cb5178509a622c919d047a01c403981e10856105c1f083b917d230843cb8bcf079e22bc4409173023a081c0308268891307bc3048489023911663a9807103c210ac20b83e10cd2308462187ff08b2257437886ed180919a6408866912aa253c4a088ab23b655845f68be30f261b8c1e78bc28fcf164403881e10856105c2178beb188230dc61183b30e9a2abc62288050fce24f43c34aaf83c210bc0f78591085630dc0388c410e9a0ee4232919d093a08f418a8a7b9806467a539c1ef0b9e2f9c61a8c1f2ac220443cb893d1156476c1e78bcd08c612743718c390c1245c4b8180c9068521aeaa680728fcf22ac8ed886a8f331e6422c88ab23b621b43f38b770dda5cac5dd49998f2e1b2c3df92690e922e8a477cb5f2ac22d82472cb5317162e345c18b890d961e4c93487850f7d21b622a83cc90d7078421783e108b21e641e794192a9e1f9c08f85ef2e7e2f44b9586ed17bd1f863a489990f811b8ea0c954f023e17bcb9f46698ea629ca30acb6d1de515be5db80da80e301cc0f0842b085a105c1dc9173045e01c45d0809e80e30ee42b781e100e645ccaa685930b2a163408e86e300e21f848c4842d085e179c30a918922e6127423186630cd2184c3a58b33215642bc38a90808c2b01ccaa683b922e608bc2b7811d10d607842c985950b1a1b8c06180710fc210ac2168417085e040c30a85270a7213c4384972b0e0521ae291942c8c2b179c23a886b0bce3a5c74f8b470646) (ReplayFast.packedGroup 6 0x1e043bf84d09587148c9e74ac18bfa4404896419b8c6216bc0cd4abd9946329440a8c8095670e241c281b29563058c05e81ac8dab1b4436a84fe955f148cb3c4aa189f6009454fc45f08c20a7254aca7d0dbd2a4e163809a9523108414d4a8f87525b5a545c6630db129f63e587d1247929ee2d287b726c929de10183052b09238612f802d11c123ee36f86dd0f62191447d4a758c424512539c23f063a56a237bc2430dee470a537c23f0636099a535c501097529a690e88a527ee17523f3c5a50fcd26962ff82e30fc61c224d1d3330dbd2666359851309fd1e5e3cb83ce92bf091c144495d886212624adc5611fd9255615589551f011af635e83d724cd255e29285b709fd25564aa82a30cc63dca42ec5050cbe217436f49558d66253614f89418a0a1b72497c76906e1249e3a888a6924b1acca69915d0a264d8433184670bea1b82125c24b0625239601988e49247599c0d748ef8a0a44ba344c05d0d121352476c2250d2923969a2946091c3011ca3288492259232e06688bf8a0e44121a2c535068922d6158920c910f14141e8486b8092565403547bd8f7a52fa42ec7cb0e8d1f9e04296308fc3117c20e84988f8b06e422847998932552422f813c8f1311b49fc455d8a8e15723c2d513040e06c23b9c1e7012a05e23a2d6871f691d0e3b183bb06e51c5e216895e8dc7241c44c437981d606fc1bc46cf81da151c2b89161021917d621493ca8b8b5c1c8d686de89d3005409d44418186512a1e5c11700ea352a1adc7b1297d025e32280968657136c051426589b62152106c0d328a901d603a8d3d2c8e50da03ac20d0a0e34f406981251ad201d465b84db1aa101d669e820d01a61cc435f873f0a8218bc3eb82bd00e908360928d3d041a0cac13280e3196233a4017835b09d212d446290ff0796110496f43cb99c2339c02395a3014a33e429083ca89d30d543228649295633b21adc32b1a7a09940718ce9024a32c4106835519ea0d6c6708ce70b8a4f3432294aa86b714a469e80c90a7a08341ac83572a150996195820d024a34f41ac835704ca13a42fa8ccf06b6542c1e8435b997e00cc1c6839106ae0d6c6599373009632ec6918143286220f487f937524524efa2fac4db1b461b3c6d180c92a5217d46f488ff108e4f92367c35906ae1b3c6f493b303111b3e689835906ae4f9441e90ff2b4637aca85928a89d332c426d8cf484cb0994671444186f633dc2b5857719f25c4cacc8ce084cb148c39f838d04ca56942bb928b0c5213bc3fa860e84cb0dec041832b041a128c09282651196233c464913f108e355c36785a5088257e49f28cdc8883110437184e88d9f335c9f28da884cb357c10686bf022e34f43a1873106b20d54132867304f608c400990d91ad61c3c6b9426586f600cc195820d024a34f41aa94ab0d9e09946698cc302a616941588091108644fcafc8cdc8d9f00cc04184a31b4e363c2d2864905624f0422086e311c2228c42389230122173c36746e38a3e147468594e31b5911061ac8357256d099601982651b8219241588ab3011a032441e8d1721fe568a132c0330a46054c9f285a50c3e5bc442194bf10e644fc3d887bd0f6e4bf4258844104ca343c0648ab288830d5c1aa844108ea073c68f817b01923f82195d6151a79083669e81170e861cc435f820d057219ca106cd3d057234f4b0a829f1a7a0cac0648339065e08341c787430d3223b434545c5996233b46748cf519c2192467393cc841b049469e852326c6062437180e32cba17141068d1c8b8b00cc0468843227e171432484b11b8235146e393ad1b1d1716019808d108a249c42380830946025c36785c51bde1c3c6f945c58f6e171470086f38d46148447046e3894632c46768ce919ee338467e864919ce02143518521240a212c49288c7222d0cae14f86bf024a34f439f8731071a0cac3718033011a21044218541119244fc2fa8cc30c924f042aa80e10c5e1fdc3eb8cdd15d21ffc58045f581c6150431785f48dc732c46768cf50c922b622fac4db1b4637a407081531bda58646f5432b9a7a35a4278832b1ad2140c278829f0d7e049469e873f0e620d641ab835526c61b8c3ef8929053a0b8c19685f50de619245628abd159e2c04387875522fd1bce6768cc31a1a4834290895a8beb17d43248dc48dc70aec69e4669808e44f2092c6691a7a591c09246699b7e34f2092c1170e6234f406b8285024a25322fac8ed0e7e1cc435f87df1bde376c3de8b008be3035c88241179a7a17c408b432b865658d22f8c03b1fda035c2a0828527bd045e69e8117272634d208bccb71a7a585408b8d2d1a7a0f34244866907220e342c081b30bea17c2334c143028a34922fac3911a7a12241c683cd0b0206cc280835706b6186c29c851509ea05042fa93e50c3e20f468c8d8521fe4e522f8c5f10beb355c3a283910c5e06242b18c830b3117c628093e5107a210c87f913f0be2155425d86450cc217d46fa8df905621edc96645f5ab46346cb0c8d1e8be3054c1ab835b182e174c2d185a9028236122c0c5012515122628083d088ab4404aad43d1819244aa1e6d6ab19c50f2ead28cfc87675a2cb438c8a84df1c3c7d3426584ca0ac41598db884cb33b41578cee845f256c906420d8e1e347a0f0c47f17ed063e3f2862117b902ce01580b30119045e1c183910239)) (q (ReplayFast.packedGroup 6 0x43c2ca8c9501e2318c38b8051173a03cc07b8bdb0c26323c2f981bb0b2632348d585cb0bce4102078c0f103c630041d28595192a0f042c984990b1a32341f08c8f0eb60d8c44d88e729b2528c5ce85c9086a327a078c1e318020e942ca8c9508c2118c22f8c5917b631a411f85930b1a03c46468c8f2aea1de432141e38b2a32541e085930d261a442c68c8d192e326464781e3111612720f1c46108c631645ed90292add075e19e833b1802082c61841d386c21b8c86e410f83d62b7a078c0eb01de2c8c2c68c8e80e7043c0eb8073193e10f40e9407380e6318c0eb80f1193a31dc3d881e318d210943a241e3902a4eac49e88ab08d101ce0eb843701e2327463b83af0e8a207c44e940918022c8c1938073290612045ed844d28a631a20ebc0f1193a31dc1d78b9d03ae327c3a4881503c6318c3a2841f18d211343c3893d127e252445588df1182555c4ac81490905078e64e80f103ae327c63b88150e924eac1d791b883af2e74078810f193a31dc0f181d71919078e40f83af0e9a1e1c49f8949112e23041b18c63113a10e46008327169e1e2c7cc41d7903e0ebc2c88b230386075c631889d18021144193894911820dda0ebc5910b062c8c64780ed165503c60878c77193a03c464f81d7173a078c2ee8c8d0e9a0f9c634828d18b20fe4631889d18020c6c22783af103e55ac4a28949110623041fe848703862c8a0f1c0f1193e0f9c634828d18b20fe4631889d18020c6c22787a307c20ebc40f81e3192e5c2445989450386220c1fe8b2283c71b5c94c41d7993a31dc1f0810f01e2327c0e9c5e10ee62b7a078c3e1075e205420083fb07d22e746318c6901e22c8c0e9871d1801074e1f081d3192e1db4116837483a70ebcab6893d1292222446081d307120e14446844f063608fc24381b5037a2f6c09781ab01420bb20e9d56d129223044a2888307c20ebc1468c59089e0c6c5378487040e06f41b78bdb0e56501a078c355145e078c1dc950f27721c74103822b0442325c60080f12ada04744a28061110650ac1358c9918b2119c57b410f993a31dc1d781d318c61e144a28883021e075c618837f07c20ff464f840107d22e74634836d2a1e30041038a6f11190ff61dc83e1075e502444e9559173a300410383e711610dfe0eb8c3103a6318c64e8c77192a20841bf84391f690dfe0eb8c31193a074c6318785127e237c63b8c951042327c3a48fb5083e10dc6348b9d0b9a1f020ebc10f193a074c63187851292230449f88df127a22ac63b8c9510420ebc1bf81d7193e3ed41fe8b9d084231a4234c44d22c90ff60e385cd06ee1f0c19086cd1802553464b41d786fe0ee41aa9409173a071c3e2848306ee2f6c227844d064231646348c0115be2b8421181d71b350dfe1ff83fd193e50245ce410f993a1e144a488c118ee325441083af021e30041bf87c718620c8423490e717b51f1e0878c01192a31dc59181c9193a1e144a488c110420ebc19384871f4e113c3c5cc59065e2b7a1bfc10f1802325463b8b23039232743c28949118220841d7848306ee113c2268321169a3162087cc9518ee2c8c0e48c9d03a6318c3c2894911820d5441083af076e043c1118c3106fe120ca41844f17b631643e3859e86ff0f841ff892f193d043e0e98c63076e325463b8b23039232743c289491182251c4178821075e043c1f0836f0ede1682087c48306ee0dfc2278315021e3164030895e8f0b31dc64a882108a30ebc3c541d3993a325463b88212756327463b8c9516ba2c8c5ad874f10420ebc49f8949112e23041b081d3173a071c3e2848317b6113c2268c5918d22b7c07981d7296630041058b0083a725244608c9d16ba2c8c5ad8821075e074c5a790e706ee12044878c5917b606d42258c6901e62d7a0e9cc9d075e2d6c4a488c116ba2c8c410831503a606d456f8785064e30020e9c45109062f6c225844f089a074c0798c5918d22d7e09781ab015a2b7a5aecb5b10420ebc9d581c9129223041bb8483089e113462c8c69051a0c946184b5b90420ebc1f083f707f20fec1f18c31173a327c634828d28a631645ed93ab1292230418f90e688d30ffc64f83e507fa31a45ce812f08d217d238ec22329d50f3e1b1871d079d2d66a4b8ade96af1a4c6004b4f889e12025a6cc6916030a3461848b3875e121c8d29708916329bc634888d851a3162177c2ef1802222e19e8ade85df118422f844b18b208fc6188c691f6a0c5417787b122ce1b2c40888b11f62327444686db0d1a438464c42ef986231646348fb5062a327c10b8fb10e1e1b241778c9711161d9445687d90f2221b218bc3172abd05660ac955690d32c045a34159916621a40ac4b4ba52e02ea5a3c3a72ab92d062e78f6886f3260491f899313520e9c1bc91812ab92cf609081bb1eb92cde05e8720966700849084b2d83d6444a595c74f126522a607588a89603559444a4affa372506a57cc3b50856125a57bc77f04a20e7a57ac1551d312bc601882ad011901be9cb806e95df142c25e4aedaa7e17fa575c6ad0e051c7e2d085990f1a55ca328c84928c91936326871f0ca122861d388a095d30fbc5a84ae780763fb2479c78111e52b9627a84ef0a752b8e02d91b104752b86123878895b300cc2fe46878d0e53fa04bc555012d2b3e27a961c9593370c6e5855f0f992b1e359926a958b) (q (ReplayFast.packedGroup 6 0x3ec24d8fa708ee25b44218873108a224c0618e770ea20c342548483207e11dc0048f0502a213ec00f84f301761c1c38489e702f601c418e9249039626f430d81030d22167a3a8c4ad095243243a889e7063a1bbc4de8a1b0ee7092434547518952432438890c709f613b425682e321c60ca450d825f0dda419c510866308de457c36c40fb895a007c27984a901f6032487a80b5240657f4871948b21921c5e4bc86ed12fd03ee25484ed09e63d4c07d840781ae14f207dc4a9090640fc2768e772516568c8614009890613ec27680190012101c07d871701a6126c16f91f1086a1b7a38bc4ed0032026c04c939f2a79101e00482cb001213ec276802500322edc20386df0dc710a414d440789da006404d80d31f4e120c3c28fb481f7002427d84ed003212ac07d8fb50dc6101c1ab8717013627544a086df01a61e8c7d391bb0542372238bc2cb0011101e0048a090596002437180fb1f6a13ec27680190136275436f874d01a64bec38b8fa681f7002427d84ed00320b7c8f880fb08521b7a07dc00905be101a004c4830ee603ec3a88fa71fba00243c58fb505520b0c4ea478b89061dcc07d87511fba002427d84ed2a2e0b644ea926708521b2c50f475189f613e427680250032126ca8b82d9085a106c21a945b04720ef424e8397071a11943d78667247903ee3b9848309f6009400c80fb09360b1c14d841b176d12861de8bac81f703ec23487510ee63e9c7ee8009095212848338e5f0c8f136c50844a188d213e427684ad094e0a9432489d51432025433989970eca1dac50f8a130bd6173c7e940fb8ee6002424184ed0032026c04c953d12d900267ee8009040e1d4423484ed0f163ed4a8b82d92cde54d40a1922b0f82390c25084a91f96136c0248f2d1ae235d47b88fd3010a146cb36817d0b5203ec9c0884b279a072406f921d114a191c45385d48f83120c7c2478b859e3e9c23b82a9090612a481f87511cae11a426d82c313ad0026241877300121e2c7da40098ee63e9c3a8846909523f740048fcb0f2f136c72140098ea211a424184ed003212a40048e571cee397c89d82c72232231404d8e4d21fe02f4b368e2a80133e5c00484688f173e9c3c2c4771f091d463c287508f0f4e2c5094785a96e120ca7887732a7a3e9c06696531f091dce00c91268ea3532c7da474d8e9a27541f589f88e9b0f941f189d0880f13ec203474987d60fbc4f0474589da006404d843101311c7600c951e8e370c8c4ea4717864626f2371c4fb09da198cb5c46cd89f613b401284ab0c871b7436f92af2375179e27d84ed004a0064b7a82388a6713ec27682d515290ebe27c83ae890f12a47e544838c6a120627684f30a7111a62538fc088a30e248eb444fac860f8c1fd8b8a883f2d446a38b5488131acc1ea82c92dbe0a6a203c02505350ff6011813b084a05021fac3d5059250e21e7c6ad0773149c38443af8a1e1f24971437f8a2e012c0c380a506ef4dec924426ba3823ee20acc26b02b205440aa8e9e86eb1dec2cb436d9f6a0a9c7d3435f850a1a7219bc535061a2d2a18dc30b0d720a7414b83d305c10c5e1708505050509f61e18ae084d732b4749422b8f461f7a0ebc27d007201fcb4883b9046105660ac882d15ea3bba0acccad1d79043e2dd85332ce9042e2318461017101461e0810b02b2014462c8461065a1272028c159021e042c0288b23078208ac600823f063a2d641d88433086210642158c9f173a31a46318b47112a226445588830f2e099c5ed846315be075c24e422b82b2042c0288b2307820cdc34986910936127464b8c99083210ac2318777048655bc6348c6317b6247c1d388a882b3043c085805116460f04618815904561a4c3488c9719320bbc62c956f04d6246c64f8897085e10746318c69074e3ab2177c46106621272135c7510d92090cab797191236084c4568c6322ce09aa115c051164630041d883c10216043c0ac8c3106462b7c3c9822b18b212747d3823f05de112c231845f193e2f6c634881701d60d3c8b38c95115e162442b8779191d08ae0288b2318020ec41e0810b021e0564618879318b20bbc64f822b05da318c2168417173a31a40e29167192a22bc2c785891176323464787530b9e528a176c75504160bb41b042ef876210bc631820b06be0bb69f88316845730041e0810b0f26316411f8c310646014459183b1021e327c365822b110a325a135c41718d108ae6188c9f0d960f04085879318b21e343468c990e0a1bbc82696cf2022075c1b98c6282b3126c1778498821f0f8413583c107c2042c24c845f18d20fac5ac8c3082170f043c6877b15be07940f8815902160f840878c6906ae117c3d184970fb21f6c110c6b3057e143c99186dc821f2e741f6810e82170564085810fa356318a085c051164606d456f81e5173a076c5ed8159044203ac1e0834d074e042c42c885b112e0d8c1af95690e36075c64b810f16ad0886075842f083a318c63483a70216216442d88ab112e0f3a0acc05116462b7c0ed8bdb01d607c464a81e5173a06d41e08c9f0b9a0884631822b05da105c634845702420562176cadf03ca2e7464f8051164606d40ed8bdb01d60884135d32718c508ae1f0840907ea30c4634833b08be125a110c3a70eaa101c49941e384865c62087c49726a6112c62c823f113d03c6216919a80a3) (ReplayFast.packedGroup 6 0x22142f3800907160e0c1c283c114fa271c24d8805103a272c4e1862b280522162f38009139220443ff8817138e272c4e183c1110a4622417c82f1391215e9a98857092d22261648496910b07c44b3485b89f60094164829690af117c14e482f9022271a416c387229d20563be879d24791f7e60e8eed1dbe0a8476847c78d2608c23e2c9f1102227ca3e1c33b01c5179e00485e70f86595429947c389f613b416a86df0ef61df4243841d0cad1f06004918b2a8e1e74243479782f64dc2366c4fb09da12ac36e86cd0f3a46ea3c5c4fb09f20f04b3184988f0b007c279832d067602da3a8c751148220445214775935220444d34751902e207452846c1944a205c51645e780121b04b2385e68d83006436084fb09da4bcc253877b0efa33cc6de8dd5055a0afc366c9e3100a277a360c0d3273d195e27d8025057e0a6a243c4870c87203440f8a528bcf0afc36645df901a206452a44879442201450e448380ca2632234c407143e204450e4407903e206452843fd903e29021b6c00901c725ec408897c80e301c44088819134e07a450e4071935229440f4881f143d002623480e31fba00240198487080e01c424184fb09da12b425586dd0c8a177c1b68841119212d426d8e5719be337442e83fc86db00242ef8fa709f601c427686dd0cc61b7c0199531011a371c6e48a7d06d9177e0048487004a179c26d85de8bcf0c5403a84fb00e213b436e86630dbe002424384070906395c66f8e5f14fa0f447da8e2b055a012c9a7928b1d09177e24a80a28013038c038800909f613b401284ab19fe34043218f1281c7129c7e085e70bbe121c203848309da13cc01980e309b6395c0c483d1251639fc7158e8502a6146c0258647830e4dc22f3c5df00e20024253802500323bec2f386450c924aec76d45e7894e002477d8487080e385c26d802f096a177c46284a700123bec24384071c2e136c27683d10cae3a3a2efc0091d4e129c7e0840709063e9c1558083090e13b4019808d0bbe20f442184db227e395c3888e8b2b2e18bc3148e7f1d0a054c36045df9f4e0aac03889d6880f12a47e58407003e00643554407880e01c424184fb094e009414b829b05c60f242ef85e7206a3d341fe851b07aa54e47f945e789f60094038829705c63e9c24180330bce25549ab8f388bcf13ec0128071052e0a6c1e4835705c63e9c27683fd07ae0f54323923d0bce3cbc0a2949d107a21841a5928b1eb5179e019807126e64d5c15182ab1fce400c33685e68c8f00cc69093731b15177e27d8071004a0a6c1ab80191aee2582203c0090032120c6808cff12c23a3c765807109f613e427684ad004a12ac14b829b05c6119c1e484072216177c42583d707aa218c75b94f51e1a1f3431795fa8bbf3e9c00480191a0233fc4b08e8f0f863ed2203c019003e035c17994f887fb0db47d3807109063ed424d964e85df0ef4177407180123a9c038840709da13cc061853c80e3390c03884070bbe0ff4243829f08d251ec42088c9107220f4468803309b657b425a82570c8a3f6428b92ab10a9177e7b88469090e0a7ca3d88411192191c2aa94c109b61f040a284070012120c2ef85c302e21d4472145df8c8e1f040a284ed09e63f4c3ba89630bbe14ea3bac407018611a4243829f28f6210446485550f2e5302323c7c1028a121c20384690c8e3f4c27c84ed230e01c427c84ed087a46123a8c0c312c5191e0048483004a006400f80230b8605c44b180c31c86136c3ba43fd83460ff2203c4a91f9601c415d8fa71e5a1f0414f846928f620f487f803300e213b4025934f26e64efc879817b07fa3ffc3a8900487fb13e41fe432fa3761b62038c4ed09e61e1419787850032007c355801f0f0a5a9420380711f6a0a7c24184ed09e614e4323878b0145191e27984ed0a72120c25386468f17136c3148e571c563a1438bc04b269d191e81a8e711e9a1e2c024883d21fe18a49ba90ae865f0cbc29e44078f0a13b4279840700121e14256801f09e612a470b86471d1e0324b5280b5240657f4871948b0e2e3c52323c7c50c8e01c425380091df6136c01784831d961e1427d84f30cae20d49b780fb037a0cbc9df884d11aa17b433a87071e2a1bbc4f44657801213ec27990ff11a24d1432b8f148f8b1e1427684f3067614f2323c4a700123bec32380708f0b01c47da80090906129c7d3849b0f0a3bec76584770f8a191c70b47c58012120c765847712da030c74787c38012120c76584ed09e614e430d818925163c34787815506fd1e16241849b1f4e01c47da829f001213cc3c2847702a2265c0c481788f175324a3d8e708f0b120c25390350f0a395c26d80b3064e28423c2c0fb0906129c81a803309f613b401284f301863c649ab82e905c64144384829d22fa1d46314959681f713b4279853c80e30a7c25480091e0a129c8518033090640fc7da8151012220f487f84f9004603ec7d3849b08ee01c47a9875121920ba49da89e702f605f414681411fed1d46241829f0952002478284a7214600cc81f8fb502a2024441e90ff01f6126c7d3847712da01c406d884310e6211445c889309f600942798751137a0ca417187070d1e0a741408317079249e23a8c4a9090640fc2768019003e095cacb807d0c365432038c483053e12a40048f05094e428c019903f1f6a0544048883d21fe)))) (q (q (ReplayFast.packedGroup 6 0x4a7c19890e30f464a8c34b436d81aa13ec012888c84ab10bc8a140d581aa0ed41aa88ad09f613e42768025003e13cc011836d0ef61d8c91e80fb25161e2c29c83d10f260cf42458417085a16542c4813f0f5e06b43ba810104a90db606a83b5115a13ec012864306d903564568071001203543cc84dd121a1c3c46c87c310b52366253802500320a7c46c9127253e534477c490d8032129c7d887c310b623648329127055a3bda46cc27b28b522ee27981888f330f0445684fb004a03ec321c33b0c851dd694595be81ab22b44598071001213e427684a70eea03548df89a9102e267c2c785eb03233ee43db8fbc81ab0f043bd84fb09f213b427981910f320f6406a4775915a22cc038800909f213b425684a70956008c3ba91bf0e963ef409f85eb1176216c36486cb149229443b5880522d6295245dc7c3001122ce276801901320cec04f48ad80e200242538f9b11131c547de485b93c220444ef485793b6270c4f689ff05da290a418c1f112d120b6276801910611f7e304917c8d9b129c1358631237d190e3c9829684d709ac74d45e7883a0a6a26ec4fb004a5a621d7c4fb004a0b2414d4365882e0a6a06ac78d247901c626e85e709e601c41e080d5071a562424e40d589f613b41b286d90cbe01c426e83c10ef61b7c2f384f909e648f406a84190f5e56248c4437986f2267a06ac3c109f613e48f09661092d01c627d84ed06ca1b6432f86630dbe13742f3800909561d441d780d500e246ec1cb888880e3190c03840d589ba216c12b85e7094e006400f838d1176127406a81ef00ed190e27d84ed0dbe1064004875109f21ebc232849d03e2038a1d7c4fb09da1b7c26e85e70012129c279838b070648f4038843105be12441ec91bf0ee901c6004875109f213b400c8023093647540f881df027602641d7814f00e10d9626e885b04ae179c00484ed094e00641b287c10c8620b41c5838314fa1b3424d87df1063027c0f2809a905b1374456885b00120c8c18e89df139e25a440e879303e2276a321c4fb09da0d9436e885b04ae1f0426e88ad0bce006400f84f307821a34191831d0c86273c4b491b126a62cb403e88b28c8713741e0877b115a216c2f38009094e0c8c18e8713139e379453e935286cb13742f384fb004a10cc1b283c110ad0d962f384dd086620b442d82570dae1afc00484ad09e612a434b86430d164f44230935315f20e8441883651496201452348a98ece15a2418ca03100a281a321c85b04ae1b5c26e88ad0bce12b4254846521ca2be4454831d094e27bc4f282111f15137626e82c90c85137626e86438c86275442d832311591f06012801925e91936234800889bb002426e8831058a551c23444dd906222b4321885b0d7e002425684a90dae286418e87130f82279c103864d121a245448c88d91242286c87284871442202c5088a1709ba165403289829063190c42d86bf13f20e9448786d714320d9610887590c9a245c4188364921f13ec27686d90c86287c42d82570012129c00c801f095211a440b8a170b2a28444c188df00fa019473747c1801213ec25684f306aa551c23484870dae1f043be93248417535c105820f1401237e50f800908d21a3440b8a1b1163285c2638589142922b625385e71f35190e2f384a7115a190c42d82570012006400f88b100fa398440c8483890628b2458c0090c8611d423484f30b2a4f3a456c32710b5190e2f38009094e22c445683550ed2237c487923d0f3a190a487cdcf08f2375246fc4fb004a230621c9620915b216c12b85e70012129c45488ad1166230446f8a7d1b9a11fc6ce48df9b9e11fc6cf48c184ae2302459c4a7117629f46e78ccb04be36f2456c85b04ae22a42f38009094e22cc456907908fe4084460c019003e45ba459c5e711660022458c77b11820d5453e88b129a6551a460c85b04ae22a400485e70ef6129c00c801f110a165403e88b3115a29f445dcdcd1992097c6dd48b3894e22ca456d0791cd2097c82e48a9804a00643318236910b13cc9e7485b8bce002445488ad10b61dec2538885116711e47cd4885894e3ea46a58a7c90b7216c25684a9116622148728694910b2214243800891672214004848711521b5c32f84fb095a0094255916b053522b644289bd0012129c27984a9115a121c5108691101628445758a1b142e1bb42c490a1098e2852456c8a910b611bca5c94029153221400488ad115211a2456c885001222cc4de485b910a22b44de800909f60094b1a829d10b622ec458881f138d22ee00488b390322722458c77b09f613b425684f30f464a3499a48ad89f612b401284f32c6a0a7442d88ad0ef61a4c45493250f464cd2456c85b09f6009414e915d110a002425684ab1162287424390ed22fa45ac9be85ef115a4bec3b3881d13f2284c50b83a9220618144d89213142922c644288b10bce129c18f8f9a9163216c27d8025053a002427989e7101a27d4876937d0e0e207c34889f0915313ec27686930db1229e453907908fe4082453c47908f64052442c5e709f6009444283bd10ae229c16488a8915b13ec27684f30e0e1a3c36c48a989f613b436f48a7910a0ef42f384fb004a2a8424b888d883a222e219829a910b22144e5888b001213ec012880b13862a7c2f3849d03e253ca442c88b110a179c3be8465092e29f421994409117) (ReplayFast.packedGroup 6 0x129c03880e30286077420083e709163ef406a833114a903560ee800907ce064425380e30286122c21180d5100628141fc8fa908860f5422c419181c6050c0ee83e7091603540388009094e064450f421187fa08421f3c8bb07cd10e61fe8a16884701c427d802509ba108c2ae8439093d157626e81dd06aa1dec25684ab0f9a4c9a26ec0090802177c0ee877b06aa1d8c91e840101c6050c06a8071001213ec27c84ed094e13cc5108a1f1002285c26e858f1f7a0f642f587b9212d10060ee80e30286035400484f9095a12ac011855d0802287c2f3876322d604fc26e8631902e285a2f3c0d50aba100450f81dd01c6050c0388009095a129c255848b2e66110c8b587611426173c7dc455d83ba129c3ae8d4b102910060ee80e3028601c427c84ed094e179c2c985eb0802038c0a1855d03ba179c2c984ed09f217ac2538a05146e0fe47d48fb90b96290c1f684588bcf179c071814303ba122c03884a7080310047de448b89f213b42f4858f0bd5100600487b701c610042ae814301aa01c42539097091611243a5902d05a611fc8b445e781c6050c2ae802301aa13b4253898d140a070c1fc8fa91ef2110c8be95bb23c611622aec1dd01c6050c27c84ed095a129c25580230ec645ac09f84dd0bd209ac0ee80e3028613b42ae92212a8d157627680e302861c72116c819045913760ee80e3028613b43a193272a2e1b3211bc237250d077606a800903ba11a21f6c4f9004604fc3ef813a83bb035400481dd07da0d543b48815090d07b60f6896c87db035403881eb13f20ea43a783ed093e0f8457f43ed8012035407184dd07da121a26ec4a71a950fb63ce877d028613e427684ad094e12ac01187cd247a1d9c2f291031f5204ec1f690ed1411122e071814309f2008c22c813f2b7645f21f3c071093e038c0a184ed094e00641f38071093e038c0a184f9004650ba22cc4a7028613b400c83e7aa3e09aa0eec0e301aa12b425384ab143a07741f38a0307f235346a5845887cf038c06a8a1d00e212b425384ab06aa108c50583e71a9a11663e68fa888471da43d184230fb10776038849f0012038c06a8a1d08b2050c27c84ed094e00640118487220604ec0ee826b084e027a21cc439053507762538fb9028613e42768019004604fc505826b1eca130404c812103ba26d222cc82314810ff6411880d14890de601280190f8e08e2133c82307f908de11b8a451012290211bc821101e294a071c8bb01c508b64118a428423202c51040e381c608b427d80d504220de450f4211894e0024038823709161164b9980d504ce10c450c855d137a084410784dc8abb1a4450d8a11102e22c226ec9d5086e27e211bc0090f620354234800900e2116425397330f62035427d8025102e285c2c48a15046e10dc548423781aa2844012801911be131c11b8691143508b6203822c84cf00243d88266891741943db906288b3129c254909f0f6e4272203c819001108b627d822d01c60de6038849f087a0094371422d845a101c004426781aa11a2116c0e306f2099c1168459086e551a22cc22d0012129c25484590d22293451688231486162451d84c71f6d11665028071086229244e48211094e3e2a218c4ad094e122a116c009095a129c00c84ab003e10c411686930ebe28144e485df22d6208c1938a0d14860f8c2ca848300fa39a41668e608863081c5248431140a1d6422c8a430b1e28dc2ca898d20aa226c47385890aba28ea22cc823001110c621b932684cf0de403884a7004a00644f0843104ce292411a827b064a1b248414267840e278400484ad09561a4c346875f139229342ef83ab064209043bb916b1046099c5068a4310fa0d3c22685950b12227c4c680ed147510c60718071095a129c22c843109171d7c339445989f60094548954688630de452489e100e2129c50282130d9241921bcc0e300e213ec012849f0eba1f5c3d1843d05350d9625684a70ce61a4ca2d42158eba5072071c0e3132608544d393270ef60d543b1923d0d7a1d0a071c215134e038c06a899700e2129c25583a306ca26a424f875d07c215a43eb941d13361e8c4d5875b06c62654b75889486cb038c0388009094e0642198c7b71f71085606a899703d7207c00440e381aa265c004862f1046267a06ac0d5042a07ac03880e30c62127a071c0d5042a07a401184f903be04ec276801903e202640f580710012129c0719733029e26a2071c1e909da07c427c80e2842b13b427980d5042a079429f421583d601c427982150312127a10ac4ed09e614fc01184f901aa076c09d80090032547419841eb81aa11d4038800909f213b401183e1092608542158431083210cc09f83650e8a076c0f581f10ea217a41b6837908b2283452189b7234e28da22cc4a722d2498c38a90a486db13e43b0845886cb13e4276833103e20d94071c5eb0b1e038a1b2c4a704d626a44449168866313e427684a70bd209ac4d4832d902e267a10ac4fb004a5a5c27d80250bce0cb406a882d092601c4004821513c2205c41889da842b085422384a707ae0cc438a8f9a8663129c01280191bc6420c77b923d054641943338238865b13ec012836481ab22b403884fb004a03543cc836d093e0cc419d832d0f0a57f431e821f053a13e4011845f0f4649cc3f08ab302750cc603884fb095a009425482970536)) (q (ReplayFast.packedGroup 6 0x1274215833d04d227244368207115e22045394689876a03ec004875103e2127419e869c8d0f465c4e4467b933612c44d0464d81e6167a225c76510290d361a6848081d703ac07d420b866a082a075c33501d603ea1a6c34d1456112c5178643900a0022225c643069a28ac07d8009103e284419e81f1077a46221a6c34d145e01443268a2c869b190c3488a290eee0f1407d8051145a16544c280090d2616244068a2714462844076833d03e20bbc8d5849d13d227ec22582430dee0d3445046438c86014451646438c8628ac07d84fb004a00243268a2f101a28440f883c10f261f8414e464d8eba13b440a838d2516500a321c7830d3e03ec0048051103e20145168a11145e1d940f88465102a0e0c31ec075062a1272318ca35145612c45234453844a59421aac3550ed21d1a1fbc3f713a510e6229844d141d099e1338a17103a2872108c211087117ae21e86e28bcf0aa47c045df894e12ac2b445cf901620145204571894e12ac2aec5dd1151156e3b388148a8f201440e8a448a6712b425583552c6513767d8905328e65202263c4ad09521dca246c46729a5122e12396888907091cb7c831283bb07740288a1e866301441988a548423186c10843658ebe0d921fac6b307e911a601794ac88b3054c57a44238eb60d8a20bc4ab12ad101e161892487fb0efc54b41fd8efa07f21f3c3ff18b50eae4069686874f00cc25a43a58a5a1a1a1d0c52309a90de61e0918886db14a4a1f432d8a4e4f3a176c52d0d110bae232915e80a31ec4028426d802e2332053c02b014d08fe01582ea847b3964b16421982be1f4a109c4f1274d083e72c928483df1dfcb4941ed8a3a1aa20f4c4a5043106de0aa8db4820304fc39040f1836e04847ae40eb89f60094105405180a204040758331001212b425481e908ca105c51581ed093a0ef41df882f13160194078965913e103c6028810100120cc40f4846501d612741da8a03077e262c1de882f0742126c1f0831d047e09b4078887e83db014420b810109da13cc0f689c7067a14f20f6c051082e002419881e9020213ec012825703da07bc105c33b052d07be028897a83db12b4254965883d3204452940f1912e2d1a028c0f10b1e04041e0877b01d60cc403880510f1612641c68465247a1d7c0c841e7841627144dd821313710146078858f02020cc403881e7075601440c88a39140e1a4c34685890b2a272c5278a3d131e0e941fe41e787c203c42c7810107821dec075807108ca462418a80750a6607a40f688b30e8a0254a09879306f210c40f341ed81d6040407883c1231207a43bd8071062a01d429983e109f613b4279853d01921e4c19d87752596163c0388025003208d43a18019004a08d410741e783da07bc25889d713d226fc0f389fa841f07b40f784b113ae028c4df86c7041e3b5a0f7c9ef138a27740f38a0083db27044f589d903ce27f20f4c58f00e21a4c19e897712de12c44b840f182020f0407583310012009400c801f0046108c8c480f1067a1162078c10101e21d842c980eb07820024198842323121dec232849900e20c5403a853307c212b425481ed03d20db44ae83650d32439440b8989074e215a0f6c4ab095a1d848b584fb004a10ac14d40f180121b04075810107820cc421191890ef6119424c8071062a01d429984f909da178c0f68431059a0de43af84f9095a12ac011916b01e204fc4598721065907b60388009102e035606a8a3283d3205c4ff41e7874a0bb2084c18b1eb9040632681dd00e2002440b8a170b1e16242ca8a13142a260c50884b10a8e03b450c86930d1a237c4de8a1b0ae20ec412088f1123a220c33d87132ac503ae0ee800901d618c40ee80eb03ce03ac0ee83e70b1e284c3a98589142a06d403884f909da265c2f585cf03da284c2a384a913063f0c2ad88e910be284426d810881d70f9c27c84ed0902163c0f481f10bd6101c08080eb0e7e18ac8ab4101866225fa075c493091a0f840f480230b1e00640f781f103be0f043bd8025003e12a42c48101073e08f4234896b01d62be43a182710f8208d4346896912c625c44b9896f12f21b2c2e784c7217111a627d80250832516423540eb804613e409d80eb135a264c4fe8121168103ae1a7802309f204ec23484830b9e261c4d980eb1461120e7b4812112c911a61a7899113022674075c457074e03ac5a387792221101e0f48023003213b40f8809909f2077c09d861b029e101a22cc81712e9108e40b8a4483cf079c4b643e787ce105e4088008880f101c0f481f112c5101e0128019003e008c4cf81e512e910063a8800887cf00240ee8a1d08021d42198c00906620f9a200c1f112f50fe60f8849c87cf20143ff8a5086631f8c004833107ce163c1fc83ab0802281403885890b2a28ec516898d09620e9c52486930d1a27241fe8a4c87570d541d544018ffe00221fec065098e1b3a1fcc7ff146d0f9e3ff880b14850eae3bd84fb09f21d8c91e87af082e4c9a198c1dd00121ffc50f41dd801207743f185de83bb002423a81dd08d108b68b58a0c83bb101c52a8009095a12ac0ee86930ebe1a344e4916b149a08b41d58327048228343bb85890b2a0d3c2268a3b131a03b444f887d090609b20eec40700e20024524822d145a12c42c78a36832328bc52584b11471038e23890f081ab12c451f40718012) (q (ReplayFast.packedGroup 6 0x492c1ef456f8792085a2aec1ff04cd156e16586b304da268a2a5c2a505423ec22a3c5a307bd14ce35c8d6c89ff0f5494144fba1fe23449df910b02f60b8c308856b2682133a27cc5b502ca0fd2279c5b507f913b62d783fc89bf129c7d3847b1f31131e9f385e2895b0aec1ea94ee89572ccc0a043f987f23eba254d38f2c4d129e23b96b0836f4dec0db4499a62e3ee224bc08727b1121e16593ef260e112a242c3f70b8112062d883fc88a74c5c7c0400980121b52225c009133110e6004913488630024894442f8012181a200c0090e010ff6004921887f300249b543f78012509a1f8c009272d0fb600491ee87bf002427f40278012009a1d7c14d1eb90eb61e9830905310dd630580ea86df0b6c26f436585964072116c4b3045a12d21aec715207d0d56534884a869f11b48e38312869b5c0414d433190ca4b3a125c29b08da092a177c3030a6a02e4901801d281e1ae414e805504e6486c1ef83470f52068c8ab4269858e4b9a133c6b31345094eb878aea846f1dfcb0d422d8eae237210fc02b005e3afa108c1572539082eb1788fe832316840c8859e83e31bfc24241eb8ede0edc1b941e588de1bfc8af41dd8316147c0a6937083b72554a3d41b9961a07040de81b9161d06463b5854a82431514a8092c915ce1a3c2c396d281f7200c4048b0481e317bc0c396848007012c28d938100064dca077c00908d64dac8be40ed80120934129802681d7002494096cd0fed027e0a2809e80df002429285bb00dd035600485030a4a189427f92572412084a04fd3112cd901c61ea815d1bb20a72028c60b25010096015886a804720f48ec401f82a6191a00cc78106e90026038801903ba1204004858f01a9002600c80fb003e119401180eb004a07c404f83f90936002402889e1076a0ef441783e114a2465c502402584ce008e00f801901f613ec012820b00a228dc1e0846501f613e425684ab00460de48f080ef03ca076caf38a43135204ec4db85cb1ed21e34090822c813f03c424d407da23206b200fc331003303540f5875d0032007c1aa84f909da13cc01181890a72127ca6d821f0c6a46ac1b2813f013d007e279801e80331d740f584f30032007e3ce81890fad00661aa81eb09f6006400f84f30952002410885950b1e16241a681910d1a1a4c218870300fa081c076880d137a260c50a8a1b00ca1bb4b7d40ed9442283c51e898f1396293c21c834f0ef201941d680ed0482443ca1541eb89f6009444280d50eba0d54004858f06ba20540f583c103221b5c14d41eb910a03541ae863504d2221407d80d50c6a1dec1ae8a7d095a13ec27984ed251a1d7440a858f00120d540c886930dae198c95e81eb046e3e64069817902b20bba11bc237139620344de435d910a03541aa875d0e7e18bc1d787da86ab0d5c3d1877b0eba48f219ec433292d07ae3a68a0907ee27da04fc00901aa027c108858f0321027e06a875d069a13b400c8433013e177c0f54191869a1e1c406819085df265c40689aa84d31dec3ae84ad09561d1c3d18a7d0cae126a11bc3270e35038e13d867281ab038c06a80fb095a129c00c801f09e600241988765090e08dc0f8826906aa0cf417783bd07f2126c1cb8463086a10cc53e80bb0ade0a04339435581aa0024243823701f607c413480e3001208dc07d848703e20cc427d84f3095239641aa849b066a1c24b1b820e86ab1d9425684a7004a0064219842f14fa45b2134c383071a18f2113c2e903cf00cc9ab40e381aa079c071822683cf035407d84fb09e6099c0f8869f03ce0bbc384426781aa002411bc5cf0a8e294a113c2370011038e071857101aa0cc20f3c69f098e1a52071c63101aa190c0c840d5844e038c06a869f01f607740f38465067a0fe2113c0d50801079e0ee83bd0d3d03be07d83f903b9035625384ab01de157400480d501c6207c31840ef81aa11d4133800881ab1df43ce822701c60d3407780d5140212c44fe857103ce0022113c4ad09560d520f3c81d13fd03be07180fb09da13cc3188a1d0ab611941c18075062a0fe429c40d58f3a038c1a680ef0ab61e1c2328009103a0354a1481e683d71c8433d41e781f607c41ae859d29360ff41f08433067a079c49c40ef875201d418a8731071a0e0c1ab84fb004a0024077888b092d038e11381eb04d2089c071844b0efa1e74299876513f20ea400480ef871a1e7425384ab04ce1fdc88186050bde26c450a80ef11d6284c2ee856884d3038c2258075062a0e341c1826901f5089e071844b00ea0c541c6838301f6089c50e826987f21202113c765095a129c1938325138e114c4ef40e3844e10040ee80fb08ca07c40288a5107520dbc50680e3292e48cc4f087490d0d038e02880fb03e211941ae84fb09da0f8407886df07da455c0718269136d0fb62538be128b609fc13d849c84d30ea427d84ad0bde181451d80ef127223ac1038a370ed609a21b7c051095a12ac3d4916b22fa1f7ca14876b0bde26dc51d9213146d03c602880fb03e2119419d953d08322cb422889a907da28344c680f12dfe26da113c051140a07743be85330f5228343b68a51095a12a41da849907c20dbc9dc8207044e27844e4869d07e20c8c87289a913e65514a538a3689330ed4232877d0a661ea450687910eda294407d84fb095a12a400486890ea243940f887c50932) (ReplayFast.packedGroup 6 0x4b92374c5a50dd24e32313d3a30aee25120cdc6270b5e14ac904819a898715dc30c444b83fe1af416089692a4d0d3601f94870d660b2c22583ed098651dc1a6497b828a49da4bcc369073d1e068ff8c2f05ea03e226bc78109ad03e607c81b292ef0424aad47dd80421f72225c03f26be0b2c359844b09864bb24bac72d231d25ce41f886328c64f8a4b7c5c31ab11f1e3e38e34928b0114a2e47ab82122512370c6b32af11b4e3d586e087d32e0436983e88cd7142c335896e92e305640bc8a8092df4d343a2496d8fc6486a4b5d5c51f69248615989208603569418049678a56259a382c5a52d790c062968ac50d0214b486c879900360c0444191b10e0a13f4a5a496986d21d1a4b3d3a127451eb615f82168e470b8c34446e18f5a0f7a204d65505921acc34483d505360084101820506261c8c1cb838508da1024b0184ef0fa24a9c370437782aa187c0c383772e15254e4a983db01d125963dc87bb2115258e15382ab1f611dd689d92f911891cde88093b48b371dd49aa45698e521cdc2b4859a84331acc164936884270b040b585b52bbe0f541048d6d04321aec0ef8212915322a43b3962492c31234aa0495f8b5216947fa485d90ba46ba4acd3d5011d255e86f8f5c929323dc60b44d78efe135a43fd43510fd251e15282ab1da1251670e817f1c351a76340869c92730424052493381660c740f348f1894623c4969492f8a3e1e460158790924b0e1c1894923aa623e3a490c15729c2084248ec1871ba1246e2d281530c3e1fa23b9c6950ee61a7a48bc02b2985245692a83de8fb31c1c3ec9174921f05f497f490d89ee35b2480d369242d1a7635c869c91e3214c37946078d5e1ac430348eb862a045c330960f0efe1dec34a444f889e317463f414d829a3a92287c5212729131e28787d505aa32ac65784c691d357dc8c9949c91cf061cad1937b0edd237e01994c28f4f5c1c3f987a707bd2366287803328f650c414f81430db632bcaa848cdac0600843b848bb8f6605449fd45498a920d4a456c2c91159115622a920c911b1eec44648b3a612555410b48b195e2450431248af963e01945fd48ad82ba0fd2450d4930eeb54fc8a243f58eea0fd242fc4d910bd08260ae820889a315d4268489f98da203464a414d9fa205347b748698d662a2a42ed15d105b1234b82478589d65aba2efc5350622177a3afc81f19210dd627a83748e9f13d4b5a45a78b4e1d7a386c7830f091576162855c81ab16bc06a42ef8e1a0bba083c74f020d1dc639e88688cdb19b43b84827902e20b2227c819089d056ea63815a8e03198c380434d89fa0d3219bd65b066d0bee1c782fa8e3f166c38f47798ca62172393c7790e4d0d4e1a988268523148c14841d38eb2074a083c107294121a639996d8866f1c3419b43ef87de21a244dc0d115611bce04286f285f70e6417d46fd89ee1bf2129c6ad04a522360ab94be91171cb439d87da9113207463948858a265ae2441d17d08ce1c123fecab5156e1ff455c4881876a08ca3f6c7ed15b91dc61b587d10ee121fe296805309b20bb4ad94857902e215a43ec41d29a521b660688011026303a435ca8114f2206c538476d90d6208c3b6486b975e207c5c9486595e62a0242fd377277a0e7a1ffc3f307fe2afa42dc01526511f7e3ef881f101a2c1a42bc81d1046321a424c81d193520c6418831f063a2d0a418cb3f064e2d9a417c82f1942207c63f482f9032205c4088c7c905b208c4058c8a889f1ffc40b8c8087d3113c5bd8b7f07d22df207dd5a701f659a456842b7954a0adc5514815981a302c60347f188e203aa3f6cadb0ffa2b7a3f0cabd185232844018c7c89b31e0426c47df95a2201456a47d988e211b4384440587ee468a1f3c40516c22ba45a943b38fb251f41f38c6107d6319a1d5d68b07660eac4088c888fb311d4b6a947c88931f641c2845f22e611223ecc447088a0ed48b947d3808e147ca32884922451f3629686ad0d025ad23e3c1551c5d1f1623894028f871f440ca47c1a962023a3d9c18702a21dba3d7c4791f5d1ea6ae28fae8f33436402d937704e61e3cb1d406784ae019a3c8c047003d1e2e49180b48f0f21c4437886321fe436a1d8c095166104361d8810c8f0b3e1c1538f888adf0b8c2b74783855a0a8c7cc47778076158457747758b7e4afa0adc5130596156c0ad809c8ab7144c2ad44b78c8a12da3b7c6211b5d1db640e8b968ed72f2404a8a8c8ec70b7caa14109830e042204bc50f0db2025c2f14761853e1c5a3afc6230f6617523adc90109991d4e23f8623039d1d462de85bf23751d360c583308e931cf439585688e8b4e6c1ef473187ee1f6a38ec02f279212d238dce3502ae38ea380c2db225d1bfe15982ab1f3103b6076868a8def199c92a46eda9be4252373c1531f9d1b560a98fd08d9f35b47b646cd85b64802360c7bb1f611aa63f691c48d131acc344469da36203ac381468985924912343c2c91f5d19ee77191cf1dbd195e72e80c11e85191e23890ea8c8715542cb45d78f62175a062c303046e0312318c4a50c6118f6af8890a8c63228c46886e6890314d4240462582ae552a303d30126f117762ee96568c0b5c14189921723ee0e1cae145df8fe21c222e7ce330b971c5472143f9a2320fe22cec31507c211dc24d8bf28b0f1444165935f002e1accaa182668ae3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41f438a90a285cf06d4173861706a63e6c15585f1011d0d4e0da82e70c2e3e6c1558959030e1c5485742e78a06149c2768089036a3e6c1558fbb09e61f02172c8cb1d35097624d849f17310636029852d0762255c0c6821b1ef50636025851b0a4e00cc251808504363dd47c08d2f15b20aac41e81e721fe234417182e705ca1ae49df84d90e0e1c247bf8675263a0634267856d22fa48448fd81fb1ee62094324887904ba0d4a4abc3b112ae27667e3898193023e724d2c51f030e187c2d289a527ad255e01993730096146c4ab8f6d09e63f3ca28801f107a13647ea495786ce255c3418f9f0be251424abc36700661c6c155871710ff1c547ec471b8096146c7cf801f1f411a0e56c85f189b220f22ecd0b7061642f226cc6290a4e4a2c27784f109b10d1e03f8347020657ca296c8cb07623a8c27dce970e2a3a9a26cc04b0a3613ea1d8c0d70a4e17c42a084f1062a04941428081023604542ca86831b2d0d9e281836685f30ec45e44053a84238dca108e3f2842173c02982f928420dec29696151c6238bc71d89d9239220f42aa95831c7a15dc31493a3294a166402d83c7023912a64ab8f7e8617061c8cc42f994425084702427fac560be42544053a83e28740298e371c7e569413f8ad9108644fc41e8e3d061638ecaf08e2d0a661c6cb0c8e4286170224050894b0bb2036a13fcd3d0a5a2b1486c924f04fe08f2029c5450af614b402984d900720c2c96c887e94473e849db8f74943b508450e8a218a0e5bdc50fc507251528762968ac519621ae486c868115c608f24a9c5070c6a0344a7d430b8d720c2c4a991fa9437423438a90d294330a348be83ce80e701cc4068a17900a31ca129c52704a5285628095969427146c252808511461a849a2472f8e5e589226ac5270a0214e434084d48adf20f4468883f09e215bc9a185ec942342fc98f9070941f3f14a498f66941b4be427e95da8e831cbc3a04a0b85da1a049b191150d2909fe13f805b060d176631985032b2d12ae1ea84aa8b0f17645028586941352bc9864a07894644f2502c5b507bd280e054883c94031ab42939469237527fe293850507f9176e06d8a648bb31ab4282852707be17642ed96d1012a272a4fec2d7280127c60dc8b0b13e22cc2242c48507bd177633186d726922e021c8c5270d5a4de42ee93ce83670e441c681b32c9502a628f90ff11b602a42ff82e30fc60f3a4fdc6ad0a4e51a428282d52ace1d3c4e58765278527e6356852728d21d1496449f79e1627cc4ac90ba93eb27d40a481531d6927d67fc8f0a93e7433c1558f0a93e3040c0e489e88d835a8436049ef82ea3aa453849ed830e560c43794e693d705f447cc14924ea23e43a949e9962a2f540e18b348f833a6c8df87c11ec9123ea658172859b0b3424746b78a06149c27646a98d6e1aa2279c5270a0613ca4f3d1412a7508c6a69915d03fe08c449249e5ae1643cc7e249e39ec25bb47d04145828a3d824f0c1531d2d135e16496550d66014c2a284d703ea153c3bc424b8d660b241ea86890496375a4efc7111f792776a658fb08c0318040fa497f8a4a25fa4edc2c30d552766a288e3693af10a40a049d58112054c30a49d385c605ec25640d582ca30bc3c080e701a91e063c08ad693a30654b7e499d81ce5b82355c5bd0b7e53749f746718ce24a22093c0d726b609e401c86aa8157218409380aa87e314941f84999892e212c9ed46ab8d5656f46ae493993322672135c08901421b94b91840904d5056e068815a924b1acc16294d322ba07fc9b4846712490b4e3888f9a82cf059c1699400915b198c359931a8cb7141429286b3058a510432d882d882e1de23ecc61f105908de11b87d887eb0b241fa441facaa22b2201c51f12710d36a21834c8427100c20f415f82be084a148d6450521259ead28966939f0c54778474f89fa1d3a177d65b05dd1dc639f87709333035c4cc42098b7a0822380c5050e010bee1c382fa93971414a0249c98b7a52f221cc505087110c62828430832323cc0c840f18dca03c23bcc77912811d1628587448e9b147c3a6459d836a1672148c5110521271e37f920c938b0fdc3eb49c39eee12b6b0584fd095927068dd8940937f3f544dec70f1fb126ee9068e308adf212c46992c6815743fc43080ab0ade04a24dcd6c525a526deb6290f2936b398c3888e72936718cca5d49b19f0e1c447c942a188ee0a8419449ad81a6511a4d5c02d008e097c99549a9830e05f47f544d58a461354ac880131fd90ece1d583b31f69269e5f783271895268e0c3817d1d65268638890d0933f1c4c81a420d8a4608324cec0d30a8200dc14286ab2b4201fa4cdc28501ae5744ad849998a0e35a21f6c5af0a4a0fb2416c4a301065144374883c846310844168230932f11b4b014995907a4f8a4c9c78f041d264635d8d6c931714444c549659f3225947d3498b8b6a262a247c48f069125a62d68968931f44647b3498d9d9e3b322f3c5e7054a40224c5c1630bd126269d88fd485f30aec1e982f8891f123c72d4987812a22da4c2cf2905d23e8a4c1c1a90612451a4c0c7151f9525fe2dd83de924b24949a344e982c616d427493ae8e6f52740be873692fb0b2c4be4409a9be10224bec6b3003a017414d93672b09194618c83230ca24652374c8db0dd125a604286a3267245124a2c17b008a) (ReplayFast.packedGroup 6 0x3f2c0a49198880700bc356852728d214141ef84d908063dec74e8f9d1aa2521412f89db1f19100e35685050a4e0f7c2d1840289b31ab4282852707be16fc2de946909b63a746a884ab85962702254c51f06ce029c02380230d5a149cb398e931d3e568c0c3861f0b4a53f4426884f0ad6235448285ff0fc61c0c33a8265172a3a721fec0db220d0f6617e8d688763028419540a7814e079ea5c8022814f008c0298023014e0d9c0f38e3b1c7a38bc30f81870b4a280ca2841e78046149c196812303ce3694a18883d09520cbc6d29431108621cc41e89e3004a3dac7ec817d0ea50cbe7e68f7d2dda3da20f3c023065a186c29381230d5a14141ef85bf0b7a079c19783b128423dea1d8c5a30c3600cc356852728d214140a99451297e20f43d880250db2357c8dd432f8046149c091832d0c36079c356850507be168ca348d571f9a3df47cf8fd31f86061c45d8545074a02a47d685830b12065441e866d1245079e01186ad0a0a149c1ef85a3006651a41d8832f1eea3e144aa888d03ce1c8c7bb432f8096146c01186ad0a0a149c1ef85bd0b7e168ca348153003e52fc6af87b1065d0ec66ab8fcd1efa3e7c38b829f05461aac7c742e79c7a38bcb768e2c814f0d9c0538e051c76008c35685050a4e0f7c71e82e70f9a38e2173ce2f030e187c2d280a910de1ab4282852707be147c65b9469277e213c48285ff0fc60f3c17196731c8638cc23f919929da1f1c71682df0b7a1de2053c0230d5a149c282832d02465adc30d8e971d423a4c74f8ea7030e1694054886f2332050c22c872107b20f7c3a785bd19c61ab429394690a0a280433e87c30db1014e31a832c804b186c28285270d5a061c2a380a8804700947de83b100a600941738e9b014e5854ad28f9b1f6e136401143b180a600941738e9b0056029c7bc95a506ce3edc26c89951f710b9e50f80a7804a014c0238d4d1a963eec29383670a3e3ee42d280a71ef25854a79863509da3e6c06885391f6e3a6c27784f1005607742fe82ab1eca20f4421822f21fe234489f82e32ab61c1c0bd86750956133cb918fa90be64a72053c02506ce3ee428f80532b461e444258e9b243a59cca678f9b1f523f044f591191ec900961d88527014e014c03080a10c520d9cad2928b1f9e3f1c278850709b60b9c2b78ea3014620d4462920d2866009427d8fa3224a0e9c14f89631eda095cb088f928763149c0538053005e011c6b38d631faa0d9c7e783b10c6a5854a7995971f4613b406884f11f8e3a8c26d88e5263e07744b186cf1f250ec61b38fcf0b4a147c293802f008e3e0400f97131d4615ac2838b9508063f1a173c53109b62832053c56d0762014cad296150d0626041fe961525160d9c31685310a361364173856f118a4764a608f9f0b8e029a341c4db13b115b61d88053014215b4017806106ce569427d80a309b63dec7e18fcb02a64f8c3db8623108652fc89f85a9275a3d9c2588ba72b8a3eaa2b6c3b100a60ff63148531005e5694945850719c63a7426d84d90d520ff44628103227612cc74a855523961c7a0cfc19f2aed13ee070928b0a0e036a1fec53109b611a4506883487630d9c1d88fcd00a6028427d8ea107fa357c017961501463dfc26d93e31f8a210c180913f1ed63f642d495f889f759cc1fec87f1f410ec6029836707fa13ec023851f005e007c0ee856d0d06169404485270c6a565c27880a70bfa0aac41e8455045e43fcaed817b05c6491c38483b1141d029e29386352b2e13c4a3484a3010a01d469d8d3f09da3e7426d95db126e029c41e88c5114a483436283a68d07011c017851f003e185e7ba85f18e2a3e122b6c0a1062a585405180751eba136c1808f7a89f7014c1fe852706ce00bc0238d571ab613ec7cf85fd055620f49a78f7d0d7213b4aed8fc289f7355c050961501463df426d96ed1f860c047b443fd86ce014c1fe85f10ada53cc06884fa8be315b42d285270be2141cacb861b0c2e100c5108f7b1f96061c48e88f9131e3eaa201c51f005e128c023808509b6284c41a88c528ca12d412b86451cb21a6434f86750cfa1e3442a88d311ae229442986a12b46100c1ef8d2d0329185e2d2851f094602147ba95a3030e5c4c425884f0ad622944828b950d4217fc7ce87e309b647122f8c4fb0adb585429396730b4a147c749861f2b46061c427890512da17fa1fec51f0a4e3a7c283910501a23df4ad196f707fa21347e1874f11aa14b633a826489db18d4acb84f10a4e1a04176924709a243f48d8830702261e3c34a82e5a5c216820b4c1692e2d08461bd8e9c831b0dec77f4053831a38dc0c68e3f031a014c172821109da1a0c71c44ed831a014c71c821105ca063435b8e3b1c6658544b782e789b25b22108c2e5031a014c1738e390a4e00cc2fe8843227e20f446890ff0556146c02581e7277e0b8c0bd8e3d0e2e4c741b386b91c5e38b471d870700e2169433a8e3525ba08421d8c071243d0b9e172818d00a638e4719804b0a36149c01996151c7a38bc0c481871b1a4dc2172c2e5143e0b9a172c18d00a638e417382e5031a1b941b383b106a638ba1d8ce3d1c761694719851b0c3e24740c393bf1c6a212c427911910c6241471694f50bfe23e4385435381a253ca173c18d1c090b960c696731c0906360c68fbd0762014c0c682e504363de2172c2e505ce)) (q (ReplayFast.packedGroup 6 0x52fc3db896a84bb029c29381891ef9029e01185010a4e14e430d95c7007e0be4053825d1fb238f49f2884310e644fc7b5817d2c92331a17cc0230a4e0c5408b80a704ba0be424b8fd50a5b1ab4a348744892f140429385390c360c5408b84bf14d600a42aa85610ace4f8c421913f0ba6168c1ef86ad1bee492a17cc023014e097428085270a72186c18a811705f24f94421913f07f229ac3228ba70f510fe62aa85610ace174c9d685a31bf615c217cd5c71c79097601185272cfe125c2aa883d1fda00a49f140a78a4e06247e680230a4e0624ae3851f030e517c71d40958cc2185c7c0404f8a4e59cc12e81890a6100fe01f8023009e029c04a901b20961c5498c9046812b3e1401180951eba55fc4658f7d05f223dc286855514f64c647c042f9a1fe524c71741478e2a411a04ac0230a1a15842b390e90a02149c04a8db11b6617ca04ac0a1004655fc293814705f205847c086ad220e4cdc04a85bf01510be628690e927a6198429385670ac214046d585f2828f008c28685610ace1c5487485010a4e045c6ca85f2814f00fc749404f807e59cc749403f8046149c050804f014e050c12e82f92afe00fc0a3814902aa3d847b88f630e2a47c47b64147828647ac7b48147058e3eb217cc5010b061c8212ec5272ce6062439040a7809e008c280852707f2170c053825d0a1a15842998fa11fb20be40b9852d1faa27ac7b542f9a3d60a7c8ac8fa1007e02840d687151ed63f540be91f105f114ce01188cb0a4e15ba296c6ad05be12144e5425d809e0fe405385c3014206b44d181710a5a0974750452d8142176a12ec0230a4e2b9c2aa825c814f008c28085272b8e59cc29c861b1d42147c2d285331d46029c70295a3109e3a447538905101a54ca1fcc04f0046149c1fc85472afe232c7e6852d1cfe399422c8e488a8f140405085471e0e160e8e7862f01b614ea2a3c5010142151c06d89131d3d151e25791cf0cf63ac478684598616437c43743f98a4e59cc0c48e9e809f008c2808367009e11647e6815507f23a8222cc0a1009e050c9e980230a4e151c0aa84590b0652dc28690e90aaa15842e791191f62352433545cf8b9e568c425921d14f623d22c1c0a102864f4c22c80231d2e15b4753802313f21c547514459ace6571422c454780460d9c2a38e9f21d2160c2e3c6611f9d160e7e987151f3d151e02783672ce614c6ae28158809f0d9c02785310a8e160c2e380230a1a159c2b083670bda14342b3856121d24c6428085271bea37dc2f945ed804643a428085270bda37e46fd85f3a496306c1ef45ed8d7e1edc88c8faf0936137c24f926105523e822e3c023014215b22c1c53106ce013c2a396731d41151e01185270a8e59cc2b7c50d0aaa061c97e939911ee23fc023804b2b0621d473b875328cd151e01180a10a8e15b606d944e8a8f008c2808527079a14cc75186ad266e51a42de85bf0cd627ecac68a6a8a67125c47b96191d4d125e87f88db092e1c12298c023259214c4465802319f633e460d96ba8a63008c57385552b8e013c29388cb04bb187c2d281872732174c02588f711fe560c43a8ee10ea63c12027c367009e3f3401185271d3e59cc28690e90ac2446426f852d19aa334c12e866b1cf514b62968fd284bb1afc24f849b1cfe399473587b905520972296d5a3109e21cc1858f9e809f008c29391cf009e5adc783404f830e008c57395c7239e149c050852d298a0334a5b85310b22475426f96a32c4e2a34027949e8a5b008cae384af284214b2298c161296d14b60c38f0d0cf63bf48cc937b277d13ee042851f2e22037a276c7d511b106de0db93be89bb0aac15886ff0a66415a26cc83b1f62552c82744c1a4f63ed2254d45103b5125e35089a488071edc31192cc875f022430a89d5075d0ff64c684dc800b097c00242f98936137c17c43d9893e126c7d384df24dd0976907825c83cf240c90e954a8247136c28d802f240a4f34a3c884d0c8a095c46a852d0d31037e25192d0815323bc8d189ca814f0cb430d818701524a52029c67d0329009638a8fb48047079c0118053004a029c06f8fbb1ef2147c3c883671f71037e01280a700461ab429394690a0a352c7dd8f791d36147cad181872ce6213c1ef8f9b10e624142d183671f72187ca7385ff1f521f8c16f870311de272c7e0863f0eca46640ca84c0804b008ca5c80a70046149c71b8fbb0436062409196b71ef21d2c7e0832d1f36009406f422d8c3e2bb206fc86f0615029e01194b90046014c05380df0112018401180a107fa0d9c05380df00461ab429394690a0a0c5403a822d1f9a3dfca28883d2bb60f647e2422d862a01d41b380230d5a149ca34850507b2029c06f80a10656147c7e187911ef5037e0118053014e008c28285270d5a037c7508f7f2ce60f7c7d0822d1ed605f420187cd1f89100e017851b09b64f34a3c864504be22147c8422d8d5a141429383df1abe51a42de85bf0955037e1b380a70046149c28284a90d3a147c01780470946100c4bb810910962134427921d10c6231c41c887309b208b46a78fc31ef63e746a98f671b224c0c0a48497096a037c120c9272b3d08b628f802f021251e44bb884f120a213446a88391096231c29386ad0d7e1b948e285ed0fc609042769125045913b67ba8f611f3e187ca9944d989b63f0c7bd8f9d1ece) (q (ReplayFast.packedGroup 6 0xd460b2807102d620f487f949325a63e820b5c16b2c2a0e94317816b062a059403883dd07963dfc69894930b5a214c26e8f7325423de425194310de6050c7c0819706a1137645a91d11f010f764bd8164874b05ac0b2802b27c2047c1978fb92b2623ac7c788b51f9d0cbeb0a832e82d7059401593e1008e01c40b58f9f15823f3c2829531115a3e3a0b5c089014218bc0b580db07ba0e942b18fed15ca150c95a80170bd6173a1eec0a10112036c03883dd1f763de40788fc087bb52740ed8f7482d70f7495084dd0c5e01c40b58fa30bb71c4c7ee44dd82ca00ac02380710d462b047d08a071f350f760b280710c5e0f740b59531136105ae0b587d5159e4f3a1eecf87116a2b1c7d142e7855a052cb3841e98b4a21da0b2c2e703d200cc0b280711c7e38f41ee8e3885cf07a40198071014232dc71e87111c6658541738e2f0bb238ec06a8e351176390a0f4c4dd02ca01c471e8e371c72148c0f48e2f2a2a03643888e3283d307a4718804125423fb4b5f8e3a83d300c40f444dd82ca01c471f8e3d1c6e38e43378e3100620f76b778e2f03d30dec2ec8e3a82cb059471f807107ba38f471b81e91c5e1c44b0a8e3283d3012c0429375109620fc0f493ff0b4a38c49508e3a87bb012c0388521014200cc1ee84dd1c7a0b9c7178187003e4dc471d8781198913760b28e3f00e200cc0258ac11c650f760198165009601c4b0a8e33158238fa0b2c165009601c471e8e3707ba38cc26e93750a63585471744dd87ba38cc0198cb9196e012c290884b107e5854717801f286238ec66284558c5e131a1eec505044e0a8c4568e3082cb012c03885210cde38f47188165136e38ca0b2c66f1c6200c465c8cb72c2a38bc00f93751c76213c31784c710e6390c3d98e3480e305942ed803f00e23f5c7e88fbf07ba3e9422a8f6f09ba061c0ee44dd8b6a18bc2818d6f1ad6018c902945f1096050caff85e90bca136c3b3855f09ba3f2222ad6ed03b90f763178d6f1ad6018c1ee82ab05460a9c7ed8f951f6613e435986cd1ede065c0c5814328bd0f7631785031ade35ac0158047241a11549a7884103163e0c4648f6f19524fb43b385550abe12cc92a84db2e1a3f22038c1650bb600fc015804700c63f5c7df801f1832128c7c18f6f07ba3f6cb0a8fa50bfa0aac41e8455045e1f9c0bd82e30d4201c42988fb287bb00ac60c8f6f01420f747d284091f660a9c298cd791fbd0f7602380630056007c0eed6151f0505962ed803f0056011c0b283dd03ba3f5a1eec5db007e05947eb8fd129264a842b1884b1f2a20fc9ff93791fb505967b783dd1fae3f4428092b90c5e4a842b185b51f063e542f295a302ca212c7d9883f09b30ab4a6443dd8056011c0318fd7003e3e0c2f6951501b23e941ee884b107e54c42fe8f950cde3f6a1eec04700c600ac00f8f831ade35acaad933102f60b8c1ee84d90a623ecc2f98f948bdb011c01580631fae007c7c185ed1096556c99886152b263e5230ac2e302f6011c01580631fae007c7c184d91f6617ce4588fde8bdb00ac41f808b02ae3ecc4868f952a6258547d245db807e39022ecd3e30ade20f22e9d08f25a64352040c0d7010204422c5cbc517fa07045f940818a8a162c040456d89de2a749b8434982f643fc1a4435f929641121a4c56d23290d0e01f903c850b10247cc41ef8a0a22b208ac28501020d0c1a481150236165423081ef06bd173e28185e28b8f255411344ad8b7612b22b7c8db21fe14842b744ad895a55f22c1c62f239e036c2a0430b86164dec9ba434781ae0a14088861b068d15c6a189371107a05ec87f92db095915be30f85a5030e1c1437a93d68adb0b8c25643dd8e561cec1ee88cc8a9b1cac3b84547ae2a3eba299c46b053914c6020895b0ce1137692a970c89b30f54aee8070892f00fc7364459807e3a1a1fcd28900821af432e93011fd90f5eb2690f285f3168c1ad8cae84ff1094941817084bb1bac194422d88fe11dc3df42038a3e061c11695a2807f008c04a803e814f1ae414b921105c20f5c1ea854c812b18d450a408f8d7251d4b6091fa80cf040c033403f8046160401f404fac56080c13f403f8046028401f8089009e023c7ba856d1f0a4b2433087151f01023e01f80890046023c0508527009e0e942b6815300463f4c7cf92c90cc21c54373404f809e023e01f80a100460224053856d011e008c05380952591023e17c825d007e029c0448023014215b401192c90cc23f541fc808f05563e821fcc02315ce15542808527108644fc9d68df907f2186c50a42f984ba00fc05080230a4e022405383a51f99097601f80a70046149c28f825d125e59fc2aa8ae71fda00a400f93e3009620f4421958310e6519c1858e7684bb02840118527007e022405383a504ba0be21d2c5010b050be67e98f6908b23e7a12ec0a7007e0224050836704ba0be406d91071f9d0be612e80230b8e4b2212ec1870a3e008c26e945f011e256441e884321fe21cc9ba804504ba0be473f830b1cc90be62938ac50a022b9c8fa85610ace0e940ca924c84bb176484240a7807e008cae380a704ba3dfc28f810928be38ba12ec0a71efe00fc12e80a70046140429385390c36062418a81172b8e169417c8e2f0056022c421913f0ba61554535852d2b8a136217cc5a50046140429385390c36571c4908e2f0056) (ReplayFast.packedGroup 6 0x3ee47c58fa92e16537c42589731ec9047e03380f9007e047c0af967f2a76155441e8ae70ade3efa0afc4991f9d047e01f8089239e3efc7de82e9023e13e47b291bf2625047e01f91cf1f7e5c2c42788731f521ecc7e040f980ce01c407886bf007e03e44ef8fbe81f3061c35f803f00ce02240908ae7239e1554388967f0daa27da078c03f01bf1c447c140719eea3e6c57391cf0aaa59fc7cf406782d6047c07880672c2a3e8a033c0f12c2a059403886a3023e03c41e586350302019c29086e5010a02847b08d411f423e1c07c8f9f02ba271c0af88470a02037c7cd415d82ba577c8bc83d5058235b4245820909fa495409f836b10b5057e35189c7107a211cac780df2b26116c83e40f99a820f2c31a850325724fb40af8f9b0aaa15942af86ff28d6495426d970d1f3903c608f816500e2022405080f91f423dd406d892f1f3e18bc07840f9830205ac0b280a101f23f547c08f93125e3f3c9508fbd06560dec7e340f98302019c0b280710a42028412580f91ebe3d74084892f28be3da49508f6506560dec84c40f984960594038804701f207ec90640f9849605940388181023e00ac29080a1053e0acc12c884b107e022c0a183cb04c20bd41338f731eee35b41ea80f884cf060414f82b302ca00ac038852104960964425883f0116047c1e5826105ea050c050892f04ce0f543c08f8f1ada03e627e813d01f204fa133c1431f12352499d862f0a0616d495085e51f5215942af832b24aa5c347d54261828635f47c48f771a924cec0ff915b0c5e153435d91b527d109660239195240a4dd4171817b1385092e4de8070830305ac03889bf00e205940c09615008e092c0b2806702d60604b0a80a11eda3e0449795a31f9e212c3c0883f09b23ec2125c8b503f720f487f9375030b1c3c7c2418180e205ac08f826f1f4505ae08f806700e21b9404480a102d619bc0c08f611f423e1c1258f9f08123e644588fa683034c540b5c16b030a0602078c0f11f4d06060c0811f02ca01c42908fa103f63dd449795a3030e3e7c425945f0c5e460c41f88c704c107ee282863503f6136c5618f9c83f706d469f80110056148437280a103f620fc463808b298215549f68f9f02ae0a120fdc02b008e20dc425917a830b58540b5818102ca01c4290818503f6568c0c3884b28be20fc463825904c30544282933b0c5e16d41bd84e509b63eaa12cc18502ca07ec497816b0302047c03a802b008e01c429084f91ab609620fdc16b0302047c03a816500e207ec01580470a4234c412cc57102860fd20fdc16b030214140b280a10d6607ecb86832b1ef507ee0b5818102ca01c4290808902b207ea0c2c1851efd07eea18826b1ac220f20c2c16b030206140b2802b008e01c429084f924a215c20c2c16b0302059403885211f5e0544a18883d108243fc41c919505c60614af685050d6609acb868fc4830b0afc12b816500e214840b58faf02a250c441e90ff232a0b8c4218873068211d49ee850509b601940e8861b08b63f120c0c4a30a0a019c0b2802b008e01c4290808505320b9cb0a8f5d065e3ebc6c381512862517ca9b82bf0aba099c41e8185030219147f281fb0c820ab443c882504b209842a4432f9eba04246bd945e85cf047c0338f608533047c0338f6100ce3dacb0a806702ca3d744bb892f109620fc46384ed065d05ae0338f65023e059401580710a4205ac046822f107a0b8c87f8299240909ae15f826a85331a240bd8f9b1f760afc0c3958504d61f747bc416b82ca00ac038852102d6022c41e90ff232a0b8c3448fa9055a45747c5426b8a0a1acca9b82990dc21d94b56416b82d602246a684f9083e1d2a0b5c16b1f520ab47c5416b823e0f2c0a185051f363534b91932d0c5e065a0a5c6ed20c5047e038816500ce047c0a5816b25a6212c41f831500560b9c135862f23063ea4153808c84d709ac04542e780e2059408f814b25a6212c41f89b90cde34e469a8607137619844a6424ba572160a0b5cf650cde26e47af414ba5a6212c41f804700562b0418a8fbd1ace358c906953112c60fe44d8411f82ca01c4033811e8253009c1278312823f4b4c425883f2a624834023802b15820c5429086e50142052c08f8f5f1eda45744b0848d0626093c1d081291ecd052e969884b107e4834153802b062a148437280a10e1a258c8ae892512c2004c1d08fab0253136c328411fa5a6212c41f94310286011c0158ac10dca02842ed83150495019e0b2802b00e2019c08f8faf02524b4c88085508253047c0b58fa0823f05ac03381650056524c425883f138e047c7d885511f45047e0b29493109620fc015806702d6062c2d68863023e306419f81290aa2508c7d441299f32052c17381290792534c7c3433f80563eb40a5855105ce04a4b549056823f524c425883f138e231c0158c19023e011c251949d241a50c489e87830286052c3508f991f622554282833f0aba417a19fc635053e141436e86450972155495a853882d7019c08f816500e214840509615035a05ac7d78f7f029605f4a2f416b823e02240b79493109e24140b58f7714ea3ed20b5d4931096218c2d6818b0056052c504812907e60fac1f28b39165e4684598406782ca00ac02380710a4205ac41e884121fe20e48ca9493240a143c171817b06a23dfc15d863501b2124c19f806703ed)))) (q (q (ReplayFast.packedGroup 6 0x1149d189b4813f0534019807100de000c0238ac11f3e000c03886a3029a1484b3b8033008e2b04037800100ce3d8404f815f0326054c7ba409f80de000c0a6803300e2011c560800100ce1b94292862902ca3e1c69d8d3f1a8234f4050809f1f3a057426d823f138d05960018033008e2b0425186a327fe24dc41e84db03023e720a6c00100ce16040008e37000601c4037804700562b047cd407180e2000403385250c523ef4280853880e33f3c03780030a42000403380a11c7e26147d19195045e212c4b1883f095250ccb048f6c80df01bc0388fce81cf01d46ee40718002019c001806f00e216040da86a30c5214940508e3b1f72128c1958fc3251615dc9d1818109de13c4308860f00b620f423888b5286206ac7c78d6d267501c603796151ef901be0738003029a1a8c290800100ce1494314807102ca05ac9588e450946514441e90ff11a20604723804b00dd060600185210002189c033416bac2a000c0a686a300e2059429080011eba59dc72941658006000403396e71c5a03649588e2e82bf00040338629000614849d196e9008a1e5a038c00100ce053400185212c2a16044b7816500e2022c0af883d274625144b34165806638da038c04b094a000c00080670c521494351852100e2022a0afc0011c7105360008e3e81cf039c00185210dca000403380890a4a18a4b0a8f8102a64f94a2f883d02f605f487f8f6d232a0b8c25640e7ac2a000403386290a4a00ac18a814d07c20aec0af85bb033e0f549048165079605ac425883f011622d40a182611ee604fc17a82f31ada039c1cf836924a905ae0018521232a274c9024165800614840a993e528be0d2441e415f80061a8c0b292b102bd0596000806700061a8c290816b1eb9053600186a300561484000806701120564045883d21fe05340b2850f02d759dc2c08f7882cb000c0afc70f1ee105360018521005602240ac808b107a43fc8ca82e328be05ec00080670c52149437284ac800700fc0014081a7ca018e8c98752803f01d46f240038002019c00f80030c520204015804700c63f241bd845b0daa15b2001c00100ce160404080a100060cac7df4003810205347d280031f7d05360008067024f52e47ed40818002390200fc0011c82007c00080670b023efa00fc01f0002019c7c18193014202042e193a3003a15dc015808900c63dbc0a6967728be4f84350817b107a244487f919505c614ca040c08903ba020406d835e81033f446b5819a803f007c1d896150685007e00080671f4a35bc7e4931f00063e5432d8fda80070aac4994001800610fc10d803f0002020400f93b10a4615147eb96f31f05007e040800102be086c01f80031f7e018c7c18fc90066012c00f96c71fad0206000803f1fa100060018001024e02047e141278002049c262815f0006035c01f81111f72038408a87611f99049e10d8f7c8003000c0af96c70006000409381531f76514441e884321fe21cc040834727d63f12093c21b1efd000600180d7043600fc0008081024e04447c28f73022a22c43878f7705aa3e02000c5d9000200cc7e08521030e4dd4a9f81e882bf000c06b803f00764b24557899a81f34ea40f4400381f2000c01984af0046086c0af850502ca05ac0c08f831f2a4dcc15186b31ede1c5c4bf8fd6830312bc01180a10b8e089c39b82a30e1a10247af416b806612bc01180a11eea4dcc7b0840929721c3438b8fa082cb086c07c800302d605947ba8f9d27623e847d388bb09ae3e620b5c21b01f2000c25780231f063f249d885230a8a3f5c7ef856b2dda4edc45d8f6f1fa213e47d9416582be086c07c800302ca3dcc7c693b109ae3e447cb88bb1f11059610d80f92a6220f487f81651ef652e44f24165aa6220f487f821b276205943898f8482cb5c2c3898fd882bf03e400184af0046028408fc50500721acc0ff82c5124a086491b88c110d103e600184af0046086c07c85230a8a4ec42b5811f1f063f5c9db837b1fa1047e001821b01f215142b593b10a46047c0af8a231f3d057e019871113123e042ec8fce823f086c1bd80f9800600cc07c862f0a06047c0928d411eea3e8c7ce937300963d840af82b10dfe3e1c61795f5133a35b20afd34f2b6e3e8208fc5030c5e057c08f80330096089c1eb85c715820a8c4b18143270e359c6b18f9313222b220afc4af00463f6c7c18fc905561c5cadb8fd681f3000c2578023013e138c07c811f8e223f1a07cc03300960f5c2e38ac10dcd027e01984af0046128c7d28f9f1eea3e8c7ce852102a61a8c025871b286214943148071907a43fc468806fa8ba442c2b586ef099d000e038821b01f2473c573850100de04947d08f751f3e350429293b11f3a000cb618f6080df03e457385670ac214048e7821b013e01c4388815f023e26247e78fd51ace358c7e3800300de3db208fd31701f3027c0388f9b1f7652e44ef409f807e01c404f850501f24b243bb8fd71ade35ac1f8865881f3027c282803f00e24a2c856409f807e3efc10d803f00e22b9c2808fd71f4a3e0c6b78d6b1fb614949d882ab273a3f2404f85bb1edd01c610d80710bde086c07c811f02bf114c7bc411f8bde086c07c803f0142047c14f82a3054e057c8e7862f1a9635347de8f8b007208c40cb885c82bf00fc0af8ae70aaa59fc7e7866f1f1d057e0c38fbf1f7a) (ReplayFast.packedGroup 6 0x3c23f8623062a06d405585c30d7e1edc4f581971edd009601f81ab1fae05f40fd8025008e003c01f80ab2e260c2c7ed8fc90ad6050c0aa85231f66134c00991f083f700fc7ef402583f6148c0d5800f007e02ac7eb8fdf13d63dbc88c861f13da0092102c03f1f7d07ee01f8fc88357287c0554197a232126c24f8c7e82fb003c01f80ab035607ec0be940d24a656ac86290d521ae061c0db417d801e07ec0aa81ab007e02ac28384591d161acc311817d1c9625fc741837f1cea148c4f6417d801e188c0aa85a902fa243c43881970f0d07ee0d5803f015639040eed5ab13b906ae05581ab2232077400780ab019a07d635f8315036a170c24f849b09be4a3c26041dd815606ac88c803f001e141c24b891d25163a0a0d5c00f007e06d405585c30356392c4f58e8a8357123ca5b4197a43a24d20c2c25f054104ce2dc87a507bd003e0078353015504a67e492c31f7d03feb5580aa801f003c0ee81851f010396069806e801f003c05580dd01a63dd206ec5c300df535427b8507059601bc13686df013a1b8c2ad400f801e0c5401f80ab0a0e170c05082cb28861acc24391190dbe197c00587db05361ccc10b8021002e04fa037c4870cbe0b2c28386b30dbe09b4005829a801f077417485211eba003c08493551096213c463890503d20c54a5c81ab007e02ac28385c301420b2c35984870dbe017c72b864501564c6481a802f02ca40fa02fc6b30a0e148c4be84d30aea1212007c315297202ac98c800f03ba06ac01f85070b860284807902f1caa238426d90390a4625f426982cb0d6607d42ba86df0f421702022c8a11f4d003e055803d059e00fc28380a1058648840ff800f223208c402285a30b4a017c302968d0156141c01f82cf058648840079119014200f411880450b46169402f860508da11bc27b8cd11efd017e0ff82972bca48e427b812f07b61fd4668904720361c54825404581560b3c16181ff03ba017c14b804505d23dd202fc00f03fe02ac2839221058600f4167803f01420b8c022829b026604a2022c0ab0a0e488401f82cf0586028401e82312b2607740d586a1008a128c7c08521010a22944259123008e1c3c72b4045933e4052007c0ab0a0e48840a181ff05860b3c0508b1b2b2600f40ee8521035600fc2e18f5d080e16a40fd8173032e13f4102827101ba542402280e524720b8c1a7970522460e54237885300be01bc10485a9001e1bcc7c040e5808a028405582cf0a0e48840cb84fd09ee050c1618b1b07920f4c210841b085211ac3a68331047650940bd80ff0d2618641d5904a81bb1af4ac981fb028607fc06e80e9043248e41e98421047608e407286f684333d7405082e3069e0862104c9310411081605080ab007e0b3c28392210b8606ac0ee9593080e3d742d48173032e1af40a181ff058600f490b842124720b8c1a78205004e0374074821992621bf4104d047205e406c4788e54840b02ac16185072442170c050803f035607741679593080e3d742d481fb02e6485c21092391636065c1b59255085a10ec0ff803d046a13dc1278313072a11bc02f84d10d1a0eac7c2419783fe0b0c0cb926683f7367c6608d9511e236aa0eec03f1f0506ae01f80ab29e2086c0d581dd059641320eec0ab043606aca78803f127202ac1b280ab05961c4c82741ab843600fc05581ab20a21c5449c901e835702ac388870f12723e9a0d2c7111d2d02ae055803f00023a94b068ea2833f1494314928b09de067c9058577236e529430781a50fea5cd439e92e0833f15e4326957680b70e241ca805b10bd017602e8685074102ae01f80aa83374f3c33193068327000470b8edb11c2136c5618f04815702ac0c0c0011d4d02ae03387130156027a09fc12905362d241028997062504a61ed8293025102ae03896150a0a1b843d882bf0d6654dc3b296470a4200040c985a503361eb414d82e300420814055813f19d63b2c4e896030fca1874760817b0bfe54fca37413f80421694290861f030e04fc0c081e8827f141400080851a0227440ca8f05027e1294a37814306a902ae2d28521000204240cf818103d23adc0a480ab2b3506060c08908833f00047658f5d0c3a166a0cdc1930dca0afca9b85050dc25854a5c88b30eca170c00080a10f46002c3ed8109035a10a40cd8ecb0fca2aa459d419b8a0a1b84a9b87650b861e8c3ed842900160284b0a82bf297206b40c981090dca22cc000866103363abc77d81490fca2cea0cdc0011d4e128c2d28521010a07a44818909114a214c6d04193aa6e0afc28286e12c2a52e43d887650a42170c0008f0f1d8a188c0c9800b13463acc2d48149015651320c9c0012b3a3b54a9b86611dea00d43298cfb0a0a1b843b28645057e1accb2385c30f5a0a6c171801d199a384402391231096231c0b28eff0a4607d426989d10a9e1212005c7a307aa1f6a003c007001614840c980078b521a8c29089990de6001c4339302832f10844804193801e4e020c0c85327ad05ae8ee815c82cb136c25a415f85ba45449b0803d0d6648eca69823108420ccc90b415d8a562b14b02414d89ce168ca1e86f8813f000474b4071807e019e0008ea48007036431585408003000c00094b900cd01be29584c28007000c00095b700cd000e0378001013e38cc04f814d006601c403780030002019c1558ac1044e)) (q (ReplayFast.packedGroup 6 0x2c440e289e881bb13d44c385e8819700b403893ce8047003c00c8023005901c63178018808b003c00c80712afe027c06880cb133e0114007809f01a20064317802d15863dea022c0cb001e027c068800b00e20114879884d1072449471740cb801e027c06980d1003218bcabf8045005a0f2c7288d95202a0fb416586b320362b0c4a090172646012c0b18976813f01f400c4071803218bc2a0800f007e03447c140238046149c35694690699006601f8019000e011473e80711cca1c4c73f4071805a03940074045805a56ac0074019807e032c04f804500e200b400780070bde141c7cf8fb901a60b5c6b485c51fa600647e140cb808a001c3898fd2813f00b4a5c80071f9901c60079319005901160038fd0805b001c7e7837b005a18bc00780451c7d00b67e3802d00e23e8a016c00f2afe002c04f8525005a238426d8fbc805b002c12f851b005a003cabf803f2162435426d948528f241340bd818b01a213a4800409f8016097c28d802d0c5e003cabf803f00e2141c29d8fbd01a2449426d883511c251e487f8381209a061c2e94071800e3f3c007805f81a601f2007c001001e3a8a00cc7e509b62b7a007c00f000e000474f400f801e58541bd80011d3a52e40008ea10c5e508c000800f087e0dec70680191d96385c0389374803318bc007843f0032019c05094b90366508c27c800106f63834702805f02860882033c39d07160474479405f80023a4c000937511ce012c77640198002003c00c843f0c5e00fc28280a12c2a52e49e781ad0a2a13d427b8cab02de019c2f491ad00be032c1bd862f0002268c9028071031e3bd4025818c80e3000477d804b1e09017e05081ad000238247088e171346063a00cc62f079a158cb0a93cf00324ad4263816e801f027c01f80070002017c0078f0a80bf027c02f803f00ce18d410d94230e26002c103800103263bea02fd4b900e2000402f8ebb0e263b2a02fc07100be00fc0038001019e3b8c772862f030e126c26f8fa70c421f945ea94891901033e03887130301017e01f800100be3a92065c0011d25017e0008e97000e0004563800f8e263c32005c00b001e017c28388ac80bf003c1678fa3007e003c01e82cf0142032c16181ff1636017c31791a9019e03748fb92170cce4734993837103220e1430295e481bb07fc9b484f70311033e39d86bb25dd017e003803f00be433a065c00f000e54d47e740ab8522024e2918ac480bf1c4c868404b909a2354025851b09b6132ca2286750ad600bc425884d118e20e49b7806b0206024a007c00103de3a8a005c00b29723e4a005c00b00023a52005c00b1f264c640038f8f00463e54007805f02b6401a02fc00f00be148431782e900fa0344805900f1c9e00bc969884b109a2b0c463883911aa40342348265288a136c08186750ad61f4c049c59904ae155425b869880fb18bc2a0405f8c5e01160668540801f3e440da80230c5e003c4c584f9235a3e1c7cb84a7093600963f286211901003e7c38f5f2e16213c4828a751f2d002e7c989fd0286032c0038d391a6a3e447c78e310c5e131c0678f971f12239c7b940078156001c06985072932003c00589bf0049003e0058025001e169402f82030fca01f47ee86a30089017e02f807d81fe001a02fc00f030e002c0558007004a148428380852722169471f8e370d46128c452890303d2390a022c5a5004a003c10184fb2c51002e055800701a60372003c07d2972011401f800f036a02ac28385c301420b2c359806f2886121c36f865f000e44640058faf0936468c2ee829b042e1ccc0498021027d001e03e80ab0596141c35986df115a001c01280a1007e56ac0af92d3109a20e4a5c9319008a170c02f817d215e41d489290c282fb001c389802482bf01f4a5c8025000e01143898e8480fb01f40038711004901f60d580451fa9001e0af800f004a01f40038fa280fb003c0da85c300fa18a40af817d0156065e88c8f6082bf52e403ecfa1008b0114055807d001e061c30f85ef004a148401f81b501420ba49da8377109e24140f48fb5032e027488c81b71ee2001c16380cd1fba390c0af84831f2e097c1928bc2836f003ca768f70832f009400783770a42061c03e93b5109e24140f48fb505d202ac066861f032e53b488c8f70832f009400783770a42061c9da884f120a07a47da82e90bde06d40558507014206dc0cb8711064a3f7416f89cc836f59bc16c81ad064a2f1a0cbc025001e061c9da88530b4a1bcc290884f120a07a44258fdd1c86009400783771f6a02ac16f861f0b4a148428380851f2e26ac0e18a68813b11b49dd831280fb003c0c3861f0bde0094290803f0156141c050804505d24ed41bb884f10e624140f48197036a3ed4a8c807d09060b1c88c809d035a050c5438a850642073a03ec1b500fa2a220cbc00f008a00941bb80ab0e220772022c00f0c3e009405581971f32532c88c8e33008a3d820cbc00f02aa061c01285211f4e079c0f4417d92ca0f62012c0ab004a065c069914d04090096012803f1f4a05f401f80ab127239020bec17d032e02ac01f820d02463f220cbc025007e3e920bec025007e02ac283817d0a4a3e94069853c82fb003c0c38127807e3f5a012c1fb004a05f4023800f007e02ac0938187061606dc0a48fb322323dba093c03f1fae049c01f8fd70c52) (q (ReplayFast.packedGroup 6 0x47a940d580023862068c0011e85033e0008f40819b000479840cb80023cf2060c0011e7d02ae0008e2a814b000468f40a18002347204fcc8518ee12c463d409d82a2524204bc11903ee07cc2488176810b155c2ac883280e3007499e40458a82035c2e18061008a012e389804780023cb2022c0032d02006201fc4f709ea22dc14f80968033000478e4003800600647cf403d85aa0452016c0d7221a09e401c82d1003a0b340eb934680330064060800a804703242a040199cfe00643878e7a803300040018e651c46006400e8494803300040018e652242388a001c7110005003e0988170801700047924003800638ea003c5050881000e38980032b964342001c0010e263d62000c001000e00fc0018fd0800356dc000800b0e2200640934003801e000600c80231f42000402f8002800300640008ea1004756dc001c019007e001c0008003211a3c2c01190ca8007001c000802d1dc600f477e800700020064783803f000615dc314852519ee0284b72858109de46dc307847102ba05ac3c7819e807b001c00080451da600f470780191e0e18a4292800b2dca16042778ef309b61dd2022c007000200f470780191e0e18a4292800b0d46148404282b92b265b9477984f10946456c17191951096214402588a512563bf496b85770cea053201ec00700020064b638f06805b00640038a1f1f99008e06980e08033147c005803f0002028400c8023005a338c752803d008e3a6c25180cb036a3a9c23d862112d20112023c001005a3a9c01680010046027c8e78e052b46213c482803f1d4a00f44d98ce30032028423d8a75008b039474c403d8002002c01f802d034a3a92016c023003200b401e82cf2a6a137c052403d805a008c005803f007a3e1c7d286a32afe3e6c251807d0c92011201ec05f004500b6011803f005a003c7c1816901563e52016c01908fe003c0fd4023800e002c01f8fd1007a001c00580011d3e0b3c069802d1f1e38ecb0a8f7d2b46212c463914d1f7244ec26d820d1f850066003800100323a7c0118f9f01a600b471d96151efa061cad1884f10e60af4a0081431a66073a016c0070002447c74f4023800e0064038800a8033008c0008019005a000406e80010a0618bc005803f1d4a158c25e8711002e3a5c2a0853906760cd48a940198046006416781692a6a126a00cd57f007e00647ca805f001e3e1a00cc05f008e008c01f809d1f4a02ac0da80191c8253c4a9e94b6813b002c32484a30d46003c03e804581a203347ba8e33030e0112023c00b007e3efc02f82d2807b1c447cf402d819e3a5a011c5ef001600fc0038001014200b40118e9f19c63a94351803d1d2e027470280471366027c0c380d5035a3a444d7913c81cb0354748409d8046000401e809d1d2d00f6000803f00463a943898ea6804700b4005803f007a0394a9a80230e223e52011c02301550396005800700e300fc3888fd0807b00b42f78007014200f47cf80d302ce581c0d68109151900f6016800b135a55fc7cd84a302da52dc7198047007e3e94351913d032d00b60038001005a3a647d6862f007a01c47cc403d807e003c7d9402d807e0004016803d1d4a3a54072800f1d2d039600080071d3e4a8406ece9b0196061c06e80d71c0a048c10840dd8002001c03e8e9e81970004b0a8e92814b0b3c0b48f74807b00b406580a5007a017c7c3403d8586002c167957f1f36128c01f8fa50d4600f4a7891a91c6619a47b040cb814a00fc06580dd02d2003c7ca40dd81e2002a065c00b0552029428885ef007e02840da8187001e3e549108163035a1daa052c03f000e3f447c782cf001e3e7a016c00b007e001c01680a51efa3f4438896151f3d029605280ab813e002c01f800f1f06086c4a9957f02523902052c09f014a0d4c7ba40a580be027e005803f00023a4c75287112c2a3a5a016c0070002008c0168e971d3e140c317809f1c0a568c29c821109ea012c74d92250286239c753409f80020276003843f1d3d00b6011802d000e3e7c069800b055e0af4555402d804655fc317802d1f3601c60698540805b002c011802d0d46061c251864900fa034c0668e33008b011c9e6913d1f3a02ac7b0402d807e001c0008ea51f4a017c7e84023807e00040078ea5007e061c00780071fa206d42f780a12afe3efc00c8e41019a4a940d68a8c8033002c01f800f000e3f44961837b1f91003e388800b8016003c0168019008a027c06680cb09ee1d8c04e802305d201c4b85871310a23ed444981851c8501c6011800b013e032c00c800f2afe02742928523019a38f47e28fbb09b62382011c0cb0a4a008c7eb80231fbe01140c3809f01960064016800f09ee1d8c283807101ba13d406681b500ce034c24d84df004614948d687c9014203fc44d81ad0bca59142af84aa813b027c0658019005a003c27b876301a6141c03880dd0a4a13d40118045036a02847d384df093646b4b35811d02c6039404e80a50c42313464086f11f49029602281b5001e027c06980cb003200b427b876309ea126c0388fa70046149428380dd235a59ac26f811d02c6039428a8523019a519c0bd80a52afe4204733804b210d047601180cb0a4a003c283802d0032027c03880dd235a01140da80d309ee1d8c24d84df1f4e02840d689a901ff2f5c4058bd481cb17942c981b913e2) (ReplayFast.packedGroup 6 0x42406a83d109e214a4064803505de0bdc88e92c500de3a2c741801d0002409c4588e6c82a3035408480c9091238dc1e884f12c2a38bc0cc8083094614a401a800302a60bdc88e801d052e0a7c048883d0e1e14647ec4109ab5e035201ac0d501920382014c0292b3a00d2055c6b1053100d601a828502cd02763dd82a703ad00d60148531013a0a140b68e37015601bc01494b9021200d4282861f02ba054c13540ab805214141e880290d6632ac282809d02ba05ac15695b71366042471781510dc20afc45980ab04da2d8c31085e1187905b698a8028813b0a14055815d006200a4356910701b238bc04e816b19560b54154816c813b00a4142910701b238bc0ae80ab0a4e141435682a102a202740b688432b6e281443981090f561dba154c9cb0f6259f43118153246a331c08484311c590a86a4a88b10c461eec4218109227e10c46638e2c850b221c01442618a3a07a2127c49b02ea2e4a0ebc62302a6279c2ea40a987ee44e2014d4b904f200a470881e72dc6383c7198e170a0a04ac71796db0c36075c21c824f1c160554aa588ff10ea1d4c9e3817b1c0e16fc0548a1912a1093e0eb827903ce09c421c41d79c6609e470b87131c2900a60148e2f0a0a04ac06a4029850a52e401185051c6609e40da81ef0c3618bc0eb94d501b600a473c806f1cfe1ab421c824f0e9e19f423f8e3704c239240ca85bf0b7a197c4e086d9067a014c50c87670afa2e440988950805352e401180291c6e1acc01981530a0a0a841ef87b105f21b6432f86530552065471641d78a4e14a40eb871301550aa6a28884310e60aa447493c705923ed2154ce850f761a1a150d451108644fc0a9959f11be04242d182998a520f7a014c1530046562c9bc860700521554b2b85d727c50a4e359841685230b246aa4285873a0e2c1cb839b0e721dec72c8b030cc60a22134c30d23e61ae413493c484f3029406a427192160c3416495b906ea49c400e8fe2812f52e413880972c2a0062138c0970356025c0fd422f89b602cc9569502833300cc0158e36812f0a1406381990c5a5764ae98d2b04e208841178279012e49fa142c0c72a2109e61388199071a1cfc3fa862b0bee5482138c0c72bad09be3ae87d684db02ac08487e503ad09ae2d2826786b61b82130ce0f1cfe23a473242598a52142c9bc86610ace1cc4141424f8722093c129c6ad0a52142c33086d914d61584242424f849e004cac5424f8a52092c00f852c8497142c25f8439002e0c34a2b8fe2847f242c2dd860b0c7908f616487788477157c92a4221a50611ac08741ef8a0a5b6c0d6c5410096036a0aec04b02b9014e21887d100a6094a092c7f50352088208bd3390bf1039e29496cb0a6e1e9a052c52902490286a9d91412b3d01d694884a88047007c945801f0b02038403a8d3d01420294b2d8022814b0284282835906ae4cf40f740a1803e160407080751a7a141427785250e7e0e343fa8cd1014208f46fe40a19a7a029438880a0814b13c4b204075862a032403a81ac80471c54052401f834a596c00f80e7022e34f403a80230359039e00f80e70a524f3c11d8711047b1c4c6ff423b9bfa1c5470040e7814a1c4c050401f803e0284052823b035a1c4c08b401f8c5e18d430d838d0e7e1fec294823f1abe007c6f38df31b62169407388df19fe049605e945481cf08fc1c6873f0ff6357c00f8de71c021ec431a80750c5e37cc2518db10a52039c6ff850529aa572c05e8cdd19fe020c0a99431108a20f4449938d10d259543758dc7030a3ed2073c71100e9007e31a801f07961c4c6d6401f8a5218bc31a861b071a0e0c11e801f1a7a01d409280e70fca032466485a528aa33c40a9802b049652fc54187b712ba51046f0424b82a600aca5f881915a908fe08b8d73047b1c4c6b5423b8e2601d211cc23b047908c61188529008d08c6292861d0a52067a117c52924f9089e23780ea844311bc05c415b809602f429481498a2614f2037c0031cf9012e02594b9033d012e110806f0096149c35685130b0e002a025c04b025101be025812900de056c0c9406f8a4e17bc0a4806f2d6e03520a4c1550292064435685130a4e0f7ca3482df139623bc0d281970e9e1d9431f819480df00bc30f86ad0a26149c1ef85a50bde01bc16f88fb09b61f340c0406f8096144c16585c30252149c4e5840511dd012e02580d30a261b844fe939f002e0b5c359829b08520a5c17a85f50f46501c274806e837f2c6463681bf17a5084626d82108097012c00c4221a63204fa10cc70f008d085e10b805f0015085e38880188423012438e420d8ece2712104c6311189081631a845a840700640fdc715008d07de27884eb2a5d07ceb3e8c168003000432b41ef8002346a0f3c0011d1907760008e2683af000471441c380023d520dbc00105e106ce0008f36835b000468841ab80023ca20d2c0011a09067e0008f26832f000478b419380023c620c8c0011e3d063e0008d02831b0004683418b800234220c3c0011ea106060008f2282fb00046894177800234520b6c0011c4505ae0008e2082d3000479d41678002387a0b1c0011e35057e0008f3282bb0004701414d80023d6209fc0011e4104a60008f2a824f00047ab412380023d2208ec0011e8904560008f4e8213000471240ff80023d1a078c0011e9503960008f3481bb))))) (q (q (q (ReplayFast.packedGroup 6 0x18a41104047801614a4a664045801601540ce80b48083002c28285bf015500fe28e80f9246900f600580c90a520bfc0d080b88063221c005402d8016025c94195e31185007e5e58c27037a2c5a00cd05307f900364f881b913d207140e38b108017002c3148a1f03ce003409f8a1502bd003600594b90356080c0058629034a062c94596c70a82028c278800102be136c17e8180801700c409f80410016007c01e81e70066067c0068001005a441c10d85a50316064c0d580470c3e054c3de87150322013c00c402d801a000410d80d7007e00b40d5403f801a000406b8202801b00f4006800b007e011406c80190c6a149c9e7805e808b01840f3804501b500fe01e81e7001a00fc022c32b030100fe005852729aa080c0d5403d8016012c0d588bf01a6080a016c0410096079c023819f003203740c9400d805a0104005967303ce0bb42938ac50062007c01f94210d02016c00696150f320c040cc84d1070a46c444181711b4a07dc35a924b220a1e34b1d8695011609ec19c954d0152210c22483e7227e151c7d8402d80160bb42938ac50062007c01e94210d022e5402d800d005a036c35c85410e0646c42c482390fee2f8434a403d9442002a016c5270d021344176805b284200fc31a820509e2493c8d883070472044c3c782e514150036a10852700961ab4a6a82fd0059002e01f800d001500b629193cf0e4a5352006c00d033e007c094802d008a079a016c0ff008e04a40c580d700ce00b499081630a8222c401e819080cf1c3c0d5400d82a2067c01880670096079c04180ff00c216940c7818d027e04a400c84a30066147410d81930c3e054c46f943103e6211441e8843023e224c43d8861114607b443981630d4e0a8c042800d10b2065c08484090321019e02581e70a0a03fc0cf85a50062191409f821b0326187c46f87b1050500c60cf803f001600c403380ff02420602033c4d500620602020c03f001500c601f800b006201042aa8067012a03040f396730031030606095c700310306000802b03e6064a033c55500ce02540238715032606ac48d866f0546058a033c1e70096017e0fd81aa80630104018815d03cd01160258140806300fc018821b008900c62aa805f2b26064c01f800b007e1294033803103e5019e04180c101a2033c06685191291017e2809587007e00ec022c0ff0015010601f8ae7008203fc093937903861c3c0a640418a0200fc0058047097614347f681e7002e01043308163035622c40c8962b0e2a006201fc367008a04a402f803f0a06008c31792a12afe158c03381e70a1219149bc86650caa16c42f187b102c643e40d5405f8252585401f856300324de438881aa807f035408a805f023a0dec01f80e509b610fc00040e58096028c0f340d581e2017e1b3811d022a017c2e180d503ce04a410b92a9036503561bd862f29760394088832b01a9047608a805f0239045609f8019022a06ac1b387110251045602f81930436017c0c986330032012c0f3850300022b0c0c0931f115a058a02fc1b50c5e017c0228115035a06aa08ac0450c5e06d42e183670252150410b80da808b18bc1b380450251017e3178111000204fc1bd818109b6028c02f81e681e318bc19640dd8b4a027438a862311be23a40c581a5035606443d881970a0a037429386ad07be1d4436c40dd8e2a10240d540cb81d60eaa01fc0f102fa05dc0c3804b03ce140c317845502be048c08a94bb0312150407284f7007e037423d862125e646b43f28c8101960cec1568c3c82bf059c10c812881ff04a410c80fe823b58540af40ff82d616940d5800102ba079c015850502da03fc29e93cf0c6a036c37087b1297e054c0c940ff82ba06ac0b585a50bde007c0bf816d0a0a079c000802b0a4603fcb0a8169023a057a0b4c5a500560cac072811d82a6099a07fc001025205740f381ab02d616942f7801f02fe148c28e802b0106073498386450cc6060c08e80470e2603fc0b284db0411047608e82a302d1060e0e693070c8a148c0158183241907362d2852302da0a7c9068843227e07343c287b10baa055c1648190839b00ac3228183827e21044648165030105fe0b681e7000219849bc855502fe1e1498387b1053e082c2e8417fa6f2198428293cf0a7a56242c780db0d3e1a5419c877f25d105b630d8231279d05ae0cf8167a97206aa0aec04b02a304a40a0c219035500360bf9383069607340e7800d089a0fbc10e4119ad760c3435c85010a5212f438480130c8e4a02086d32f061a14a48f9830f0172007402a9271267a0c6c1ea839f035e046431a81f8821311dc924825d03a2060c08640c5a4e2109c99e40a787160e6c1448e58811f0c3401185270ac2159cb5d80a72512197404740a7ad76140418686b90a4e029c00e8fe30fe21c22048ca79159a10d457d4029834e55da000c0011c66172c014406f8282006c9034029805238fa01ac387077a083a000c02900020774064803501c23a0201ac0290002077417b80290002042473d82791c26077406494f31c5e054c01a8e871d1214a429e84f10a3a12240cc96a5017200740bd81e9120620fcac08090806b00a400081091cf6169413c8e1303ba12240cc85290192336c66c80c50606541c1a28e2f017239cc14f81530c3e05ec28b8091107a14f446d84f1081d000613c8e0502a2) (ReplayFast.packedGroup 6 0x1ae09082d102ee00bc26d804905a620dc469806900d6041412b804902ee136c2e180bd0192058c317823b02a20514a4e894326da20f42aa86450eae21840b785af02d2145c209834b099218ec3cd872682df02f40648503018e05dc2f285e302de10f421d87d50466064c49b811c847718bc0b381770a0603641e585b5140a0b5446788472862050c2f485e50ece08ea16ac0d90a06281435085b50c5e05dc041816309b6170c25194c1074e13943ab883d05aa238c27987cf02bd0b563ab80490a2e215426488a30c7216ac39342d382ee136c1688503017a20fc064949d2d060542168c0c702d50b3ea449555017105de00a8176831303640c442719032207c5de42038a0a1acc14c41d781b25352092c001026e075a08cc7e5013d039e06c853c811f080c309403b84e227fa00ac0150a021984052803b01ce3f743888fdf06ce4a2c04740e781b2062401d8715002a029433087130b023f6c047c08f0231002e073800a821b04940054031801600c408642cd89fe002a047c00b0062023a127c031049d07be01881ee85330a6400540298052002a038c07100150b2e01891fc847f08fc00541198232002a138c27100150316062800a858b546c0054007800e002a13fc27f00150b0e01891b2857f00c450d42bd806227820a2c03102890aee4c1800a8573452c00542b380622592157c44b00150ab699e800a8553177c00542a18c8e002a14ec78b00150a5e915800a851300c426f4285a65e002a13dc3ad001509a6134800a84f300c4453410f821e002a139d293001509b619b800a84d73f8c005426780620c5a12ec03108a1096653b800a84a72cdc005424b9696002a085c10b001508e60188378846300c4325422786da002a110c0312a2508760188f98843700c47d3421980625a7a10bd6db001503d607a800a8427597c005420bacce002a104d223001508166db800a84074e2400541fba5be002a0fcd3a5001507de8f9800a83db47b400541eba2c6002a0f4ccbd0015079e8a3800a83bb481c00541d7a44e002a0e8d41100150736a71800a838b549c00541c3a42a002a0dcc0312a7906ce018907a835b3f8400541ab861e002a0d4c90b0015069e461800a834b254400540b7816e002a0d0c1a10015068e0189092817702ec005419f806236520cec0311a7d015e02b800a80ab015400541998a6a002a0cbc0311dcd064e0188fa2832300c4845418f806240720c6c031211d062e0189088830f00c4846418380623b8a0c0c0311f3d05fe018901882fb00c4848417780623e6a0b5c0311ee905a60188fa082cf00c46a04163806234ea0afc0311f490576018901e82a300c47b0414d80623aaa0a0c311001504fe182800a816302c40054137861a002a095c031093504a6018849c824f00c417041238612002a090c0311f39047e01882888187030c005404d809a002a08ec0311f0d0456018905a817f02fc00540c7818e002a05cc0b9001502d605a800a822343d400541098346002a07fc1a9001503e60d3800a815b02b400540af815e002a078c0311dc903960188eba817b02f400540e38a5e002a06cc5290015016602c800a807700c47d38031002a19847d18031001600ec07180a5002a1984ac980d90c8a029c2c0808f0231029e018905b1dd242341588153080500ee01880e31f4a002c0188d3d002a199432a959300761404053848081c700c400a86610e1e3e8a06ec0310e1e422a052c0a50015036e52e8acb00ca2a6a06cc00b0a0203640958f810016140409585f1001600c4280812b1ee90366330801481af0a7cae4801881ab49fc00540d38062126c25389ee803300c400c40cd8016015c12390f4819700c41c38c328183002c3f8822701710056280928b0029011e938800a802b002c0188a6b0ac6005402390e9011d011e005801514d6158c28084bf00264a2c1258252802b002c018801514d6158c2b085670a024a2401192c9014e0964164934a802b002c53585010a5214e42c7869f001600c428084bf002614a406980bb14d6158c2b38539138a4a2c073858f008e158400a90fb251243a40958023259207ac25080a70d2a030412482890116032c06682e10765034e005850114d614a429c928b01ce163c34f800b0062140453585630a52159c29c89c50b1e4a24874812b259207ac2508695075603047d395cd1f6a0b844e7821281a31f840688813100e208464540d181a2203c40d8ca681a3321c4008c888197002c06580bb019a49b2067c031088a103422340cd8da604dc2d987468197002c0569524819300c474b40c194d6163c34f8031001614040958a6b0ac643a40b88179028614a42b389c50efe18a42c7861b0aaa43ec944802325921284b7c81eb01963e9cb0f829f084a4cf49ce85a301561fa44d090d2815700c4b4e403b801600ec026850101862b9ca25859100f1028e018901512aa3afa018d6150061025681884db207500c600580c90a52038429e84f100160324294803105ee447405c801d00aa374c14e408b87124e12037c5a5122d019eb59800a80bf002c2dd81a308d601bc8af405b8f6e245a027c04f193e201464d404f8ffe204464e403d90ae20ba018c00b019224a400580c90a520114018803d05de002c0648047004614a417d804f07161ca439a877b1cb2038c581404f873e09cc4c9404b8016)) (q (ReplayFast.packedGroup 6 0x6dc06881b11032413c0f1c0c301a2031c00a86c70e22078c906882b108240cc41c81cd253640aa0f1c0c3017a031c00a8ebf1d9208440e68ec0836f03440d8821f065231d4448883f118e48347638ebf0d8e12d20d8c3251f021b2c63a412784ae14dc281850509e2030c05e80c7002a06c46368c4b024e31cc40e81b7044e31d418c81d30d8e1c44637868f029a084c05590b5016643220e9d0b321a23c4c0e3c5c928d506de29b81b118da005406380bd018613c42828503024e31cc40e8c4b036e31c43478c6f038e309c18c86c90e32585c49641c78362031c05e80c309e21414281853718da049c639881d113a317c0e381d307c22a3a0e9c22b0595071e0d8876718d606c400a80c7017a030c27885050a0614dc636812718e6227462f83a9103a312c0db8c710d1e31bcb84893f112e127c1f08422836f19d437782430426016c18c8c27113a317c9d5893d123255bc33c8c6f0c6e0894af4412798961a440a68c710dde090c0938c75042a31dc0db956f0d2631ba0dbc45d123e223c0db41278d22084c02d8319184e31c43778127040e088c1128c5f18de1d6436381e2824f0f1409380790d26044c637842507aa1b1c5c789f5209906c629b85030a0a13c406180bd018e005411b8c4f036205341098c5300b60c946098221078a074c09380790d26044c6288427084a315c5b486c7038e173482141d3864a304c4118257040e088c1128c4718a20e8c3ac86390476074c1b086c70e22225444c889718ae24648ed8907117a08548e186770c9e31641be80b328161fac30f8f0a84770f841f183fb1892315c3ae822a8443084c02d8325182623b434a874104420b920d8c537046e313c41185030a0a030c05e82490d22315410d8325182606c403c8127076e0f845478c468363086c1928c13040e088c62394710362315c1f0849e846f14dc061831f00b6084c348821b0463208c3af4227807a086a0f7c9a7063a0c7c5f941ab9046205c63a416f963a01945fc411f808a06ac1cf40b7821205ba03dc039018607bc03d406181b2013406180b6800301ec13e800080870184021407980c2047a000c079000101ee03d800080ef01dc000407f80fe000210ec2870001083e13a800083df0a04000411b8236000201bc0370001030e0618000807300e400040bf817e0002026c04d000100c6011803083ab14743ec41d18a3a1ba2069c1b501a506e6754824e8347284402d419d833208da0c7d5b5041d014e02989fe831b09fc0bc40e381c6217a01ac3c1006902860a980a0830327cc0c3417d8bce3e020b7c0972cf501f603e87a680d714940354007800e07ba0b5c52519a105a64a3817682c71f344ff405f80be46b2014c5250051057606394f282ab06648d8414f81b24f3a0a6c1990e0d04ce0cc87028243036429f4079809a01e203dc04d00f501de0268076822f149430841158a4a04ca089c13f2891043609b9264820b048cadc40fd817a43da078c04708320ab2072c0e51d8e0a9475c40a988ca02961de8128810f03449f28843227e20f446d815300b607ec0fc856b00b24364033808704ee1c3c0c64087834658640be406780b6016403390d902bd019e02d80d9279e07ec300805b03f603649e78505007e02f404983cb0aea019c2c480a9014a020c043821d029a01048dd81508153016c0fd856b02da03649e786e50a0a05dc01f80bd0126128c1e5857500ce162410d87a7014a087405480f10a3a16943f281170d4208f2054c05b01b24f3c0fd85890aea1414068815302a2086c02d82130cfe141401f80c7012603641e5865f01524d341d582b503721de2052c6e501b21e9c10d85c301a200fc06380bd02ee0f840aa847b025602941fb91a301d305e45c840d185a200fa052c3ab043500fe02d82b900b600fc31a895300b2036410580930796074410982510226089c08281fb0af60e7c4a581f901fa06b40308177095e03a402180270f1e0a2c10d94890b4222a406887fd0922006201fc0a501fa016c4a581050436029c0c0805b03f200fc15e816a807f016c0d6817b007e05a2053c17702ba068c08a8649014d00fe10d803f04c21edc11889032c26063a082c82900b503f602d882900b6016406c820b03a2436409f83cb035a07ecae780fd26b2455404981f9129615d43c7821b29120abc24f810501a204ac11381d5029e5cba082c05b12960f2c0e8813f035a07ec07e9359012615d4157849f22aa18d402d894b056625c203ec133021901ae3018609080202e202dc05b0192141c0bb812109b601ac06c821b220a54440af81690182541202dc21b02de060403e81690c3a169403580d929aa53cc0c9805b02d501f6035810500fa0602082c09702d60484024817709b6058c044802f057a4f944a1936d107a210442185550aae15644688839227e01a4af68103020905be035807c82a31acc16486dc820b01240bb84db0c52166410d856b0b4e1f3c3ad406b82de041403580c7017a05dc0908163033a05ac0c0819309b6012415e93e5126e250c9b6883d1082210c2aa855711a220e489f815108d205a408186290b32086c2b595f909c213220b7c177020a020c03580c7017a1414090816b0302136c15e93e526da20f44218645227e52e40b4958f2b3e1a849874151a7ca210c89f883d01060904ac741458d6644da082c0bd0191) (q (ReplayFast.packedGroup 6 0x46643a99068801f0624038801502ee028c0b4874b08fe080c0078a708237075c03880c91d2a0a9475140e790da2052035c0d900d50336219812a818306c405283bf00fd01f606c804d016a0184011801500fe046c8bb878880e3039c03e8071058e0364060877d0481030606680c102ba036407d81b1014a0efc03f80c1019a03640ae80fb014a0adc0d883bf00e201f43f68065037a298a066c189018201f403882c702ba03643bd81110f1e03340c68223084a05c408f81a1024611ca08fc18901b20b1c0b88045004604cc1cf40cd83121e3c3bd80e700fa01c4163815d0046036439080cd059e050408f40cd8312036403e8071058e0574390804502221dec0608023044e1654066804d00fe082c0dd40cd8312036403e8071058e0574390804502861e3c088877b0182008c10e80cd044207ac1cf844308ce02e210ec03f01b2057408880c1034f08dc11d418d81b21dec073807d00e20b1c1204111878206c2073c189018201f403882c702ba0364314818d034e1c841288a7903620f0443240c1831201f403882c702ba10cc21e80c10c52069c3908a7114f2203c4108a8314fe087410a40c180e201f4213843d08660b1c0ae80d90456039c2778505046234dc3ef8101003604440c480d90e420114011878f01a901c60c4807103ae127a038c0d9049e01c42838a1f018101c60c4824f02ba04ac06c815902f201c4128c62910d5093e0c4815d0256093c0ac81790445093e28380e6848703341628078848303041678505006108f611b8ad284772a941938ad2846f20643ff8ad48463062439487330fad05062388141017101c6167917d00e108aeaa987c50171089e1138ad515a620045664227844e2c2440d8afc844f200c4078afa84472a0c5388803150104060c481430201087e095825d02c25cf2090c7ff101a30aa03ec07d157204844068aaa824301f455c815d01b206c41e08805156901f606c807d00d701ac060407d8312141403e8aab103e206455a8215156d01f60ae80d9015206c41df8a5915322ab4032807e80d7036403e806b0241087606c850500fa01acb68402d83121494016817101a629c41f081b1014a0ed41e08a6714da465c53f41f7808e00740fb407180e207da0c6c189012e0632107c6910d1a4dfa0f8c38b072e04a20f2cef9237a2e420f1c4350255074e00a8fc082d305dc0b48ef7054641920e4c7111fbd071e33f8212838306fc0d4418f8d16063c3398698837f1fc48be81a4837b0f8401f80a503620f04215843314ae297c52d8a6104be58e2072c95501c906ee107821d073d06de4088b248363042c09440a5821602920d5c15d1d250646070813f8c52025c749809701a2076c420883912aa005410b850503f204f426d809503f2025c1ae413d812e0034a3593510aaa1914205878f04720b0c2fb413ba08a1c44821413380ae04fc088412787060e3409440f781b62a9c4018809154a2a8c055c3f704dd000606c804d0186018401c8001016901b64eb813a801b14dc28184ef018602f4063800d00da03440f780ad024e03dc0998bf317a60c8c61380ab051a2e3c632813d167904ce193832517ca2f14055828d168a04f459e8bf0824f2ff41938c6c81ef031c28280c300da03440d8800d03de02b428180bd002a03dc131832704be309c63a8127171e173481690431d861b1c9a84127824e2f4a07bc5030a0a02f4063801517fe078c8218ec7038e40c2036c00d0a6e140c28280bd018e0054036813301ee07bc0c880ad0356162c193832318da074c63a419183de02b42c58327064631b45e98c27037602ac5c741338a0a140c29b806d036e227c0998623032106de03685051fb901b600685370a06030c05e80c7036e016c0fd81bd00da1634111821a837b031c05e80c30a0614dc00681b701ee13c405683b904361c3c44f8623030d03de061805b03f614dc07b860d08e206f40d5821a837b030c02d879d039a1fea07bc0c300b6084c0fd8093079614dc27781e700da094423780f7073e0f1c11391b703e106de0f780ad0b16098c193825f064631b45e98c2703762e3c0558c75024f0a340bc8c6507c210dc22b8c5f0eaa0d8444a88ab2c7a555a055c43d02f101b603681bf16260704590406d820606fc0e481bd17b100360db8015017a030c28285030a6e049c0568257093e02ac0f2821f001a040c0368837107e088c85990d11e2600bc9f1422384622224636421f815614140638f8083cb140c28281b7093e030c0938247078a09bc35e8078826711fc44f880b18ed02ae0db80c309e214142818257003e07943488215042604cc02d87150155079612b80c30a0a140c29b8127015a007c0db849f001a0f0c10f805b0436084c0f2966a843f030c081806d106e231c41f801f0a6e02f400a871523b202ac77d8d0119fe0c1c01784b301ee190a00fc0c3017a031c00a80d10e2a1c4481a8ecb044a0aac059400d801a06fc21e8231003e0c9410d41b7824e14dc0d581b70a0a087c7ee41ab835650ea10fc257026e02ae10d87110a06141406180bd002a02ac15f90b5055648349a880b310861b1c864913f03f257bc7ec41b78186049c0638537002a02f4282825705c606dc10f8c931046034482787110445089682881cd207d088e09b905084430edc1118078843f005406380bd0186141412b812705c6) (ReplayFast.packedGroup 6 0xf041614007807e00040638023000e00a41e08239004e0b0c3c9845f0bee184c92083f10b0a163438f4029831200a4022826b003a011c02a81a5026e1ae400080c3000e07e402d80bd018e008c06c877b029a0aa434682730776083c13383d5084a094c4184029807e010c2358045000e008c10b84ef09e200a408b81130ae61dec3c7878d073e0354936801d03b9011600381f9007e000405680ff008a005406c8043005a1fd423584f10a0a1cec8fd806d8226063a022c00701f2000405680230d721e3c0ce4007831200fc00080bd018e030c011801501b2001c013806d0d7206a40df917d2502141400681a5021a044c14f804b0f1e07346b295cf01e616642aa8715012a01148528ef712360302036c001018e001c013803f0ff2010a035c1ff05820712034c1bf0f4d001e0918393007e000405e80c7002a001c10b84f100d245f423892410596069493381e7031d01a60918385072606a4021812b0586117ca7281e72482063a01fc00100d21a6429b80c701b21e3c3148589038207ec01f80cb0256009c3c9868b07a64902034c0010a6e031c00a80d90d1a084c3c78629038200fc065812b004e0b0c3c983d3020a02ec920801d2236063a028c2a100a202ea024c189217242947849043009200bca35947b263e02cc9a8883d1082096c3ab88d11072237442a8069099a145c9fa4063a172136c8524045831200040618015018e025423f80bd09b642e478086230089012e00080c3039a016a022c04b24b654ac5fa403f8002030c06c86290b2a16243d3803e8087209c227403f83f6016c01f8819064e2034608403f8002030c01c88af0ffe05ba01ccc750ffe31da016c0eb022a1fd2013c3c10251003e0908c2d10323112000c18900e2003c000815d053e036401380fd181205240098037016a00fc50f821f005a0584097817d0a960a2456986c107fe417a016c18900e200040ae829f004e302406c80fd002602d450f821f006e00fc105850700d60524099808b246201e406d832101ed009e038800f053e00e40c48071000200640138063053e07dc007815d01b205c43908045005a013410580cf08d6010a016c07102ba00fc0c8847f00590116038829f03ee003c0ae80d9059e010ea0b81110445009e031813300e20a7c0fb800101b2075c00c820907aa0b3409182cf00da0a6c27e802724be02d2013c0710002075c00c83d5053e04cc0318209024607dc06c82cd059e003c0ae80cf00da0054058812d008a009c021807c80db06240388001001e057406c801d002e02d40bd804500da06c408883bf00ee00fc0728bb900960adc12f8e9480db01c4007800101ae1d0c3ef4045808a029406b83b726161ca41b94063800200540388169001e0a7c01cc5051b0500060ae803900e20a7c00780d90002018c00b806d01f606c4052888080c7000401c8071053e003c06c81ff00da08d405280fa800301c414f800f004603643bd811103fe01b4000803f064a08f201cc071053e018c01c81ff00da003c01187df0ef600040d3803e80c700e4038829f03fe01b4007869301f500e606c803900c60574052406381b201c414f9237076a05740d8403980e20a7c0ff806d0266003c0098039045200fc03183c106460ada036c1f700d611aca8540638312036405a810b004600540d881df03b215a40f6400f80c601c414f800f02ba01b414b8e9280db008c038829f0266003c0ff80b900c60a5c03680c8817306241ca8397070a048c0e29585093d01b60c4847f00e20a7c007829702ba01b405c812b093e534c1018141026a29c205cc18901b201140998071053e003c01194df0d7a08c44bc87d680db0624038829f08fe003c14b815d01b2034c35e81710e4229c408e80a504aa534cb11823280c70624038829f02ba1ec406c8063007e0aac4aa811b023e012c311891702f6168c2d285a9016a02e400d81f70406048c24f915f00da05ac7fe411f831205740388063007e2554155829f001e0a5c08f872103121b9c0a0c18929be056208fc18902ba01c4031803f12aa11fc14f800f052e047c095849f01a629c4a6981350405047e0c48063007e0574038829f03ee255423f800f052e0474a6987130301046e0c4807100c600fc153815d12aa11fc155800f040e005408d9095214a052ca6983af023b10a420e8a70823701c4031803f02ba255423f82ab001e1ec43118153122e168c2d280c1053e0a5c016803e8183005410190aa80c701c414f800f052e05743d8801501b2013405a817b00c605dc05180c102a61d4c438921d12e657bc08d8d81040a377a08dc023000103060c4800303ee429a031c00f00c606240018023000208c48838df0812306244aa817e80c7003c038815d0046018c4aa819f0001018e06c804d016a05ec007804b0046059c000404b82a6018ca18400f83120574038829f01b204cc00780fd18120524009803703c6127c05a820b007e287c88c9231011601e40258f81054a3dca025c03f08fe036a007c18902ba1ec403880150236003c01f82ab12aa11fc0eb801902d22ee402581530c4605ec48b8091035a169431481a2809706240388955002a05a45dc84a902a6018a007c11b00e20a7c0fb815d01b2013405a80c102f6003c02581d700e2064c158811c8097062403882a312aa350c23f943114e2210c0b888730096)))) (q (q (ReplayFast.packedGroup 6 0x149400485b7138100b6011802c802f06240058007002a008c00b842700861d74a5c81f90e5e01a492a806c8087001c00b8097019a003c02440178312008c00a800f0016001c0218021002e013c978804500c601a434b8017004203b412682bb073d01a60c48975000d018e0c4800704de1cec0fc80ed0d31013e02180070f961f4401191330a0a0a4a022c18901f2001c027804504dd013e0c48015000e4bc401186290312149407c805501760e6400385f7011e27142bf869b0e5a438a022c5b902d5010e0c480450086001c02792af04dd013e00a80070086002cb0040458312010c00580070f3e09bc02240498c5259aa022c0152c02001a021c6b30a0a008c4164041858600e63c980ba801f06240008007235a025c8af81dd017a016402d879d2d2a0bac02f800b001e10f43908830801f001c8af8393235a07743be8395071a0e1400e81c48017001c00591ad22be07741c9838500f20132005c035001e0f141c1838b04ae00fc005800700821f2c3e8802d00b60e2c1c180070f961f440a7802d0c3600e43898001017a00fc00387b1008640f4781891700ca168c2d2817b02d64302021c001017a005401f80431d263be423f84db142e31da021c015007e001c3d8803d2066245c03285a30b4a05ec0b590ac807b01d4af6403983120e2c1c18001000e1f2c3e8802d017a005401f871320da3c2c853931f217500b60e395d503f5007e0c4813a8037079c0bd81fb0ad601944aa808d107a236c38a904d04ee411a007c03f00f20914123818907360e4c1c780150732001c00782c9084e1cbc978926d0eba2c0a007c189000e0e4c1c7801507320964af292f104de2c0a005c3bd0016032c03c803e8017001c20e8433077a000405f8079048a091c14a40078002031c00581f1019604ac00383bd04ba049c01f806b00f1002e024801b001e002c0a2801e8037000406180390035007e00f8001018600e402d80bd1e21007e00080c30072016c01e801f000e095c38a93e5108220e402195ed1f8e01240078001018603640058007008a0eac0168393070a0dbc03c4049801e036494581c08087000406180430072016c38a80151f7a01160038693078a1dec00f8001018600f49f28845112600e402d806502f6095c23f802301b2002c36d829f05b60ca403c82e3009d010e1d5800f01b24a2c034403d803e0004061803900b6003c05e80c7002a036400382571d262554041920d107a210441c803d20564a6c02183ab008a4a2c0df4045802a000406380c301b21e9c81994b90e1e0252021c01520561a4c348928b205e563c35082990db21d3c04a86a3206500f601c8001018e030c05e8e9300b62554003825701663dea00fc1890002030c01c805b017a031c00a800704ae007c7498955206e02cc8164039801e0364003805900720eac0e687a703ba00b201cc6910425007e0c480010186016c23f801f007202f406380150e2a1c4c8678049053e070c5dc4039801e000406180d90016001c01e83c50d261b6c9f982db00f20e4c0168038807b31d44088c72803f005400080c300b61c54021800f028a002a007c0010186001c29b803d0d22084c02d83c50a0a003427880bd002a095c007801f00e205ec389804521620554136404589b60862021c18900c5007e00080c3000e14dc01e86910426006e38a805a801f000406180c7002a007c04a400b8312001c12b80010016031c05e800f02ea3aa429b8505003606cc144801e801f0624005800704ae000400a80c3018e02f40ba8ea9001e006c13c828904e23a4c06889550d2202cc23c82132045006e5c988171731003e314800f01b201a400080c3075616240fd805b003611e403b401b8312002c00080bd018e3aa40ba8b990ffe2e6a007c869001d002e00080430a6e010c0058045003501de38a8fb0801701dc0218001018e02f4005801b87561e3400d404f8726092a00dc04300ee0eac2c785891392001c34886930ef6003c01180d9122a13f41008194801703648be800b01d60a843f7801b2bd6013a007c00101860364003800f01d600661c9838500f1003e00080bd000e0eac34982670506006400740778c52010e0c4807709e2010c0878007000202f405b803d08d61a4409b814c80ef0624021810f000202f407780b6808700d40218007000202f401e8189004645f43be83c50d22085c27784f100ee07acabd40778726091c0a687f8809f45f43f987f70272006c1504035818e0002003c001018e001c01a803d0c5200d40008537000e0eac06c8068806b00d42828145025500d601a812b008209ac00e80f08083000405e803f0082057c0688047808e188c3878087032d011e0c480dc80831c543898fda807f030c0004035800202b40308007007e01141618463000202b40bd825d024e07c40278047035e01dc1e780410d3e00d48dd857503f501de03b805b039a057c387819280ef000405e80150e2a1c4c03b8071012901de0e68fda80e30624038806500c501c677b84db1e0101960a98080808f000429b928a808b000405786090a6e1fc201fc2c3077e001c01f804500ca011c40b8848808f0b0c1df8045008e0194649404785860efc022806510223242022c045036e2c9a022c817103a2ca201fc00701ce062423182c3077e097400a803f02121fdc3a485a0807f167c30681ae8053) (ReplayFast.packedGroup 6 0x1c00480c70f6257bc3128f76802f062400d80070012036424f8505002a007400b87130382429a00bc189000e002406c849f0a0a0fdc3ed875d2346222c00f80170ee5007e0c4800b003a006c003800901b2127c28283f70fb61d7497591a30002031c09581cd235a027c389909b054e2aec4028c7900e500760c4801b0012001c06c849f0a0a0fdc97591a30002031c09580c302ee016c0c5805902c6007408c81868037062400480072972127a00cc1890016000406180070012127c033802b018e0054044920d27c612a4051400b8312005c0038009093e002c30d814e802f0624003800901b2127c28289ff047e0702005c1890012000406380bd1d260a24003800b235a017c31481b88017002400080c7017a3a4c144812b002e002c6364017831200240008007093e030c05e80170312019c0c140178312001c00480d9093e14141fb87db0eba4bac8d18001018e02f47498289025600543898ef9013e201463c400b8312002400080bd0c52002c00380d9093e14141fb87db0eba031c0618e93051204ac639880518ee005c03394032aa600640f740178312000400480c70256030c05e8e930512001c06c849f0a0a0fdc3ed875d18e6201463b800b23463bbc769818304be1674389869500323c2c37d842f2805002e0c480070012036424f850507ee4bac8d18001018e02f474982890256005400b800b01d23bca005c0090002031c05e800b002f06240ac400b800202f40048e990312000405e80c701863a4c0038009093e019c06c850507ee4bac8d1828902560054389800b01d23be2005c1890002030c0038009093e031c05e8e930c46081c06c850507ee1f6c3ae91a3051204ac3d889ff11de168c14f85d5232223f445c8179082a041c5cb400980120b040c4800b0012001c00d8769002d006e0c480070016002435e826f00360a14011823300d208c43978773042607ec2bd8249055d007600391ad03ba457a00dc189001600240038765002f1af43eb400b8012001c43e94b90312000406180070f961f44063801700b6002433182db12821abc9f7850500460054380815b0f62066c30d87730ef6163c2c4934b1392154c3908d7f04ae002c00d802b297e16942d4895f007a3fc200dc1890002031c0b880151d2611fc38981e48017062400080c702b6002433182db03361c044a086af000e1f2c3e880170ee6163c01185050ef64d2c2c489c902e21c84061805b002a002c74996a71de5005e049802c8017062400482db0336198c4a086af0a0a000406380c30046005438080070fa2056c3b9877b0b1e16249a589c90e4205c47dc818900b650c45c8883d08fe23448229037012208ba004c00b03520022005c009009604dc0c4877d0016000405e80c70046002401f8199000e006c4ff805100aa015c00e9403070a005c0298170803b1ab40a687d113fe008c33e81fc803706240058001017a031c00a8009007e001c9788215003602a400c9403003a1db429b842f0df61a5200ec189085207a40b8401b831200240038215002a4bc4005869700361bec2198d92803720c421e84290219005e3be839f00f21194418400b800e002c2138001017a031c0048199018a04dc0d48021003a0144080400b800202f4063800900160432007c5050075002e1ea81890e41002600080c30016001c72c80170f961f44004802d00b5002600780170a0a001c3e887cb0016000472c80bd002a00243d88713029e186c00f801b004a00b478181510c8a084477c402583120a8c839806f20d9007e0c48713000202f406380151d264114819803d005a40f200dc18900021c4c05e8015000e1ec423f801b003e3be485380a12159007e00387d10f96136c0168fc880372fcc2198be4801f062400380170fa21f2c00580011cb202f400487b1005a016c12f800f0e260c8c76c9073014241b2007c001018e002c0078e59002e001c3e587d1005a016c12f80bd002a00247499011201a403c805895505921f9426d8c30802f06240348015000e4bc40058001018e396405e8023002e13bc27886992c02011413787a30036007c089868a803f0624003960104de1e8c3ae92f10d321cbc34281fb0af61e3c00f80d504f649b421e8021020220c200fc0590f1e038a00dc0cb0052009c0c7846103cd005e0c480010016005400392f101b227143ae820d002e003c0638e59004600240128045007200ac020801f008e010c00d861d028d011e0c480070e5e24ea020c1890016003c0048039002a001c9788017008a009406c89c50eba08343978e591276062400a800725e203644e2875d002e008c02c804103c2097c02181e702f6019438a906a808707ec2bd80d48083000406380d9008100e60c48015000e4bc400b8045004a03644e2875d041a1cbc00080c71cb202f40118e93008624ec2cb857b00ba097c02c839f03c2118c01c40458312000405e80c7008900960c48001002a001c97880d9138a1d741068017017a031c2d08103077e0094022c0d1008e029a012c001018e00947c1870f1f0100960c4800701b227143ae847f03c2097c02180252e5a41b2012c47f004a1c448384043800202f476b870f1db1005e0c480d9000e000429b80ab0d3d00260c48015000e00240058e59002e4bc40fc8069070e1a2c3c786968013001c14886d7001639643e580230da2)) (q (ReplayFast.packedGroup 5 0xaac01584db02ca003e007801d0c52038409e928a80230b14006400f800e016c00091d9107a0aac041800f0049001e00b80010e22073401d40018042011c0068001005e005c02480c7002252e400e8517000e12a401e883d1082095c46888c904ca53dc0b240078022005c98f8505004d000600b80110a0a000401881f9039a053c0fd801d007e186c2b58007006e009e4568026806f097c15195310053452401b40078a3a005c28282e303ce05ec10188ad0b46009c2fd952d2a6100060198049018e005c254883d0106128c00881fb03f215ac00e800702da0744000400780221414456801102a6012406380170952210c43981f9003a187c020817b03ce0b8c89f95ef0f6221144498505005205140034029839a07e400e81fb0ad6005c0c281d5005101260eb8010808f056c0084005800a036a000c0010449000e0c48002808b036414e404381b203d2020c005039d00fe000818921a500ee0008fde807300140e54037800a0ca201ac0011e0900ce0008fca806300040c490bc805b000476d4029800241da013c189000241ba011c0011f2d007e06c80b4802b00540008efa802300047ee400f81421b0cac7400d80023a9a002c001000a086c75380bd0a0e056c7ee826903910016002800d000252e47ec400d801a000410d81c91fb900360008021000a3f6423a812503f23f2c070800d251500160c480010042007c10d847708fa0a240078fd3000217bc019821b0112020c25194510c3e16940f98fdd108a20f446f82ab0a3221ec7ef80052b1e07347e5400580023f743da85591ae235dc6ba821b0d4a1b0c0428031050a22540618f9706c60012007c001004200cc10d801f05121afc008802528a2187c2d281f31aea20f446f8559001e008c7ef87950d4e02144a7822c804b00040c48fd28047000404184a3271a3f7a010c00103a5007e0ae800a803b00047ec400d89b6003200dc001202500660618507006e2a4a00bc0010435002e0008f84801306240618507006e02640b980c3009a036405a80610a0e00dc04d8099051e04c41ef40079f6a00060c48001000e1ec4004800b0112005c1448019006a0054061827901a2076c23c8843204a44fc0ac92348033002400b82890002006404b80bf1f5e11e406840198012005c144800b0112000400a80c304f2034409f87ae802f06240058089000e002424f800101b2030c063850502560fdc8c5801b002e019c00c8845117200747d78157054e10441e4801f013a168c14c817907d1007e0c4800b0002030c0038009093e005c033801b003a3ebc063802b02da22342d1871313fe412200ec0170032210c89f800b0002) (q (ReplayFast.packedGroup 3 0x3400380010006005c1518005020601fc12b8011002e00a400940038002000c01f4005802e0a8c0ae800b000a004c0a991930071002600080190011004ea3d8020800b05ec002401185c6003a002c005000e007a007c00100c1001e00080c2800b0134000c021000e00cc002800102ba001c02d91d91082232441c82ab0056004498f84db02ca003c00d40058022001c02d8001000a00b400a92c30069001600e81b5000e016c0128001017a07d41639119143e03f400980450712010c12e8243000900760d580bd0a0e09a4003805b0002057406f401182ba002c0038011004200cc003805b0002476442088c91072) (ReplayFast.packedGroup 0 0x6008c000807a8007003c09b815d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35174 : (runProg 6 (evenMask 217) (s35174,get4 s35174 0) p35174).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,Z7395,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4448,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1516,(R Z5381 u100 100),Z1516,Z1516⟩,⟨Z2409,(R Z6710 u128 128),Z2409,Z2409⟩⟩,⟨⟨(R Z193 u100 100),Z3510,Z7647,(R Z193 u100 100)⟩,⟨(R u116 Z1031 116),(R Z4766 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1628,Z5737,Z1628,Z1628⟩,⟨(R u116 Z2626 116),Z6875,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z560,Z3750,Z560,Z560⟩,⟨Z1183,(R Z4892 u8 8),Z1183,Z1183⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z6100 u128 128),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2852,Z7006,Z2852,Z2852⟩⟩,⟨⟨Z729,Z4052,Z729,Z729⟩,⟨(R u27 Z1377 27),Z5127,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z6256,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7199 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3283,Z7434,(R u65 Z31 65)⟩,⟨Z914,Z4552,Z914,Z914⟩,⟨Z1532,Z5451,Z1532,Z1532⟩,⟨Z2445,Z6737,Z2445,Z2445⟩⟩,⟨⟨Z300,Z3574,Z7739,Z300⟩,⟨Z1106,(R Z4792 u8 8),Z1106,Z1106⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,⟨Z2700,(R (R Z6912 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨Z621,Z3803,Z621,Z621⟩,⟨Z1212,(R Z5014 u100 100),Z1212,Z1212⟩,⟨(R u37 Z1974 37),(R Z6168 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2924 57),(R (R Z7043 u10 10) u74 74),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z764,Z4168,Z764,Z764⟩,⟨Z1394,Z5159,Z1394,Z1394⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6313,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z3137 121),(R (R Z7233 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7474,(R u65 Z71 65)⟩,⟨(R u27 Z945 27),Z4664,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1548,Z5506,Z1548,Z1548⟩,⟨(R u121 Z2525 121),(R (R Z6762 u10 10) u74 74),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z385,Z3619,Z7789,Z385⟩,⟨(R u85 Z1126 85),(R Z4841 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1762 u100 100),Z5972,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u56 Z2755 56),Z6937,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R Z670 u69 69),Z3860,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1249 u120 120),Z5076,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R Z6188 u10 10) u74 74),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,⟨(R u121 Z2942 121),Z7092,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z787,Z4280,Z787,Z787⟩,⟨(R u91 Z1427 91),Z5192,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,Z6378,Z2325,Z2325⟩,⟨Z3181,(R (R (R Z7256 u10 10) u74 74) u128 128),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z141,Z3441,Z7519,Z141⟩,⟨Z1003,(R Z4749 u8 8),Z1003,Z1003⟩,⟨(R u91 Z1584 91),Z5606,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2579 116),Z6819,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3670,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1147,(R Z4869 u8 8),Z1147,Z1147⟩,⟨(R u37 Z1879 37),Z6030,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,Z6973,Z2804,Z2804⟩⟩,⟨⟨Z705,Z3886,Z705,Z705⟩,⟨Z1329,Z5100,Z1329,Z1329⟩,⟨(R u108 Z2145 108),(R (R Z6221 u10 10) u74 74),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,Z4364,Z815,Z815⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨Z2371,Z6558,Z2371,Z2371⟩,⟨(R Z3210 u128 128),Z7296,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3271,Z7400,(R u1 Z10 1)⟩,⟨Z884,Z4472,Z884,Z884⟩,⟨Z1520,Z5401,Z1520,Z1520⟩,⟨Z2418,Z6716,Z2418,Z2418⟩⟩,⟨⟨Z247,Z3536,Z7673,Z247⟩,⟨Z1036,(R Z4770 u8 8),Z1036,Z1036⟩,⟨Z1632,Z5751,Z1632,Z1632⟩,⟨Z2639,(R Z6882 u128 128),Z2639,Z2639⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3757,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u85 Z1188 85),(R Z4903 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1936 101),(R (R Z6104 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2856 u120 120),Z7024,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z734,Z4096,Z734,Z734⟩,⟨(R u91 Z1381 91),Z5135,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2255 108),Z6276,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7204 u10 10) u74 74),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z35,Z3321,Z7442,Z35⟩,⟨Z925,(R Z4572 u100 100),Z925,Z925⟩,⟨Z1536,Z5461,Z1536,Z1536⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6746,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩⟩,⟨⟨(R Z324 u8 8),Z3579,(R Z7758 u128 128),(R Z324 u8 8)⟩,⟨Z1110,(R Z4801 u8 8),Z1110,Z1110⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5886 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2714 37),Z6917,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z642,Z3823,Z642,Z642⟩,⟨(R Z1222 u8 8),Z5054,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6172 u10 10) u74 74),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2930 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z770,Z4184,Z770,Z770⟩,⟨(R u27 Z1398 27),Z5170,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2285 37),Z6330,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),(R (R Z7238 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3382,Z7481,(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1552,(R Z5522 u100 100),Z1552,Z1552⟩,⟨Z2560,Z6773,Z2560,Z2560⟩⟩,⟨⟨(R u104 Z389 104),Z3635,(R Z7796 u128 128),(R u104 Z389 104)⟩,⟨(R u85 Z1130 85),(R Z4847 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1787,Z5990,Z1787,Z1787⟩,⟨(R u56 Z2766 56),Z6944,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z675,Z3864,Z675,Z675⟩,⟨(R Z1253 u120 120),Z5081,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u57 Z2074 57),(R (R Z6192 u10 10) u74 74),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2947 57),Z7119,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z796,Z4308,Z796,Z796⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨Z2341,(R Z6400 u128 128),Z2341,Z2341⟩,⟨Z3192,(R (R Z7263 u10 10) u74 74),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3456,Z7552,(R Z163 u8 8)⟩,⟨(R Z1012 u52 52),(R Z4753 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u91 Z1591 91),(R Z5671 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),Z6829,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z455 u74 74),Z3715,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1158,(R Z4875 u8 8),Z1158,Z1158⟩,⟨(R (R u37 Z1888 37) u38 38),Z6042,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u56 Z2808 56),Z6980,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z712,(R Z3992 u8 8),Z712,Z712⟩,⟨Z1348,(R Z5105 u100 100),Z1348,Z1348⟩,⟨(R Z2168 u74 74),(R (R Z6225 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2979 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z819,(R Z4384 u100 100),Z819,Z819⟩,⟨Z1504,Z5324,Z1504,Z1504⟩,⟨Z2379,Z6578,Z2379,Z2379⟩,⟨Z3234,Z7337,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3275 56),Z7409,(R u1 Z18 1)⟩,⟨Z898,(R Z4516 u100 100),Z898,Z898⟩,⟨Z1524,Z5417,Z1524,Z1524⟩,⟨Z2430,Z6726,Z2430,Z2430⟩⟩,⟨⟨(R Z272 u38 38),Z3546,Z7680,(R Z272 u38 38)⟩,⟨(R u85 Z1077 85),(R Z4777 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1644,(R Z5771 u100 100),Z1644,Z1644⟩,⟨(R u116 Z2682 116),(R (R Z6901 u10 10) u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3778,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1194,Z4926,Z1194,Z1194⟩,⟨(R u101 Z1940 101),Z6130,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2863 56),Z7034,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,⟨(R u91 Z1385 91),Z5139,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z6295,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3105,(R (R Z7210 u10 10) u74 74),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3339,Z7450,(R u1 Z41 1)⟩,⟨Z930,Z4592,Z930,Z930⟩,⟨Z1540,(R Z5472 u100 100),Z1540,Z1540⟩,⟨(R u108 Z2474 108),(R (R Z6750 u10 10) u74 74),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z343,Z3594,Z7766,Z343⟩,⟨Z1114,(R Z4806 u8 8),Z1114,Z1114⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨(R u101 Z2734 101),Z6926,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z648,Z3830,Z648,Z648⟩,⟨Z1232,Z5062,Z1232,Z1232⟩,⟨(R u101 Z1998 101),(R (R Z6176 u10 10) u74 74),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2934 121),Z7068,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z774,Z4212,Z774,Z774⟩,⟨(R u27 Z1402 27),Z5176,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6346 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R (R Z7245 u10 10) u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3388,(R Z7488 u128 128),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z4724,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1559 27),(R Z5545 u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2567 u52 52),Z6781,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u104 Z394 104),Z3642,(R Z7841 u128 128),(R u104 Z394 104)⟩,⟨Z1134,(R Z4856 u8 8),Z1134,Z1134⟩,⟨(R Z1812 u100 100),Z6005,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2784,Z6949,Z2784,Z2784⟩⟩,⟨⟨Z685,Z3874,Z685,Z685⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5089,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6198 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7143,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4320,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R Z1472 u21 21),Z5233,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2350 u38 38),Z6469,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3202,(R (R Z7281 u10 10) u74 74),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z172,Z3470,Z7558,Z172⟩,⟨(R u116 Z1019 116),(R Z4757 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u91 Z1598 91),(R Z5712 u100 100),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,(R Z6847 u128 128),Z2587,Z2587⟩⟩,⟨⟨(R u91 Z541 91),Z3721,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1174 u21 21),(R Z4881 u8 8),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1892 101),Z6062,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2815 56),Z6989,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4016 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1356 u74 74),Z5109,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2194 u44 44),(R (R (R Z6229 u10 10) u74 74) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2998,(R (R (R Z7187 u10 10) u74 74) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z823,Z4412,Z823,Z823⟩,⟨Z1508,(R Z5353 u100 100),Z1508,Z1508⟩,⟨Z2388,Z6668,Z2388,Z2388⟩,⟨Z3257,Z7357,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3279 56),Z7428,(R u65 Z23 65)⟩,⟨Z906,Z4532,Z906,Z906⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨Z2434,(R (R Z6731 u10 10) u74 74),Z2434,Z2434⟩⟩,⟨⟨(R Z295 u69 69),Z3568,Z7720,(R Z295 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4784 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1655 u128 128),(R Z5782 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R Z6906 u10 10) u74 74),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3784,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u56 Z1205 56),(R Z5002 u100 100),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u37 Z1970 37),Z6150,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R (R Z2885 u40 40) u52 52) 56),(R (R Z7038 u10 10) u74 74),(R u56 (R (R Z2885 u40 40) u52 52) 56),(R u56 (R (R Z2885 u40 40) u52 52) 56)⟩⟩,⟨⟨Z759,(R Z4152 u100 100),Z759,Z759⟩,⟨(R u91 Z1390 91),Z5146,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6307,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u57 Z3118 57),(R (R Z7227 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7456,(R u65 Z64 65)⟩,⟨Z934,Z4620,Z934,Z934⟩,⟨Z1544,Z5480,Z1544,Z1544⟩,⟨(R u57 Z2490 57),(R (R Z6755 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3603,Z7784,(R Z350 u69 69)⟩,⟨(R u85 Z1122 85),(R Z4812 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1737 u38 38),(R (R Z5964 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6932,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z665 u69 69),Z3840,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1239,Z5071,Z1239,Z1239⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R Z6180 u10 10) u74 74),(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,⟨(R u121 Z2938 121),(R Z7081 u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z780,Z4256,Z780,Z780⟩,⟨(R u91 Z1423 91),Z5182,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z6358,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3173,(R (R Z7251 u10 10) u74 74),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3432,Z7509,(R u65 Z127 65)⟩,⟨Z992,(R Z4736 u8 8),Z992,Z992⟩,⟨(R u27 Z1566 27),(R Z5550 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z6795,Z2573,Z2573⟩⟩,⟨⟨(R u104 Z399 104),Z3658,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1138,(R (R Z4862 u8 8) u100 100),Z1138,Z1138⟩,⟨Z1817,Z6018,Z1817,Z1817⟩,⟨(R Z2800 u120 120),Z6957,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z694 u10 10),Z3880,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5094,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,(R (R Z6211 u10 10) u74 74),Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R Z7162 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z809,Z4336,Z809,Z809⟩,⟨Z1483,(R Z5270 u100 100),Z1483,Z1483⟩,⟨Z2359,Z6509,Z2359,Z2359⟩,⟨(R Z3206 u128 128),(R (R (R Z7286 u10 10) u74 74) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3491,Z7633,(R Z189 u100 100)⟩,⟨Z1027,(R Z4761 u8 8),Z1027,Z1027⟩,⟨Z1621,Z5722,Z1621,Z1621⟩,⟨(R Z2616 u52 52),Z6869,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3743,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1178 85),(R Z4886 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1898 101),Z6082,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,Z6999,Z2832,Z2832⟩⟩,⟨⟨(R Z723 u74 74),(R Z4032 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1365 27),Z5114,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2203 108),Z6233,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7192 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z829,Z4428,Z829,Z829⟩,⟨Z1512,Z5371,Z1512,Z1512⟩,⟨Z2403,(R Z6686 u128 128),Z2403,Z2403⟩,⟨(R Z3262 u128 128),Z7386,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,(R Z7396 u128 128),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4460,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1517,Z5383,Z1517,Z1517⟩,⟨Z2411,Z6713,Z2411,Z2411⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3512,Z7649,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1033 116),(R Z4767 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1629,Z5740,Z1629,Z1629⟩,⟨(R u116 Z2627 116),Z6876,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z565,Z3752,Z565,Z565⟩,⟨Z1184,(R Z4893 u8 8),Z1184,Z1184⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6101 u10 10) u74 74),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2853 u120 120),Z7007,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z731,Z4080,Z731,Z731⟩,⟨(R u91 Z1378 91),Z5129,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2250 108),Z6257,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,(R (R Z7200 u10 10) u74 74),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z3284 56),Z7435,(R u65 Z32 65)⟩,⟨Z920,(R Z4560 u100 100),Z920,Z920⟩,⟨Z1533,Z5452,Z1533,Z1533⟩,⟨Z2451,Z6742,Z2451,Z2451⟩⟩,⟨⟨(R Z321 u8 8),Z3575,(R Z7740 u128 128),(R Z321 u8 8)⟩,⟨Z1107,(R Z4796 u8 8),Z1107,Z1107⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5851,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2703 37),(R (R Z6914 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,⟨(R u56 Z1214 56),(R Z5020 u100 100),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6169 u10 10) u74 74),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u57 Z2925 57),(R (R Z7044 u10 10) u74 74),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z765,Z4177,Z765,Z765⟩,⟨(R u27 Z1395 27),Z5162,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6314,Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R (R Z7235 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3376,Z7476,(R Z87 u74 74)⟩,⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1549,Z5507,Z1549,Z1549⟩,⟨Z2537,(R (R (R Z6763 u10 10) u74 74) u128 128),Z2537,Z2537⟩⟩,⟨⟨(R u104 Z386 104),Z3620,(R Z7790 u128 128),(R u104 Z386 104)⟩,⟨(R u85 Z1127 85),(R Z4842 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨Z2758,Z6940,Z2758,Z2758⟩⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨(R Z1250 u120 120),Z5077,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R Z6189 u10 10) u74 74),(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,⟨(R u121 Z2943 121),Z7093,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z789,Z4288,Z789,Z789⟩,⟨(R u91 Z1428 91),Z5193,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z6381,Z2329,Z2329⟩,⟨Z3182,(R (R Z7259 u10 10) u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z149,Z3443,Z7525,Z149⟩,⟨Z1006,(R Z4750 u8 8),Z1006,Z1006⟩,⟨(R u91 Z1585 91),(R Z5616 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2580 116),Z6820,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3708,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,(R Z4870 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1880 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2805 u120 120),Z6976,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z706,(R Z3980 u8 8),Z706,Z706⟩,⟨(R Z1330 u10 10),Z5101,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2154 108),(R (R Z6222 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2976 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z816,Z4368,Z816,Z816⟩,⟨Z1501,Z5315,Z1501,Z1501⟩,⟨Z2376,Z6560,Z2376,Z2376⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z3272 56),Z7401,(R u1 Z11 1)⟩,⟨Z894,Z4504,Z894,Z894⟩,⟨Z1521,Z5402,Z1521,Z1521⟩,⟨Z2424,Z6720,Z2424,Z2424⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3538,Z7675,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),(R Z4772 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1634,Z5752,Z1634,Z1634⟩,⟨Z2646,(R Z6883 u128 128),Z2646,Z2646⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3763,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u85 Z1189 85),Z4904,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),Z6110,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2857 u120 120),Z7025,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,⟨(R u91 Z1382 91),Z5136,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2256 108),(R Z6292 u128 128),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7205 u10 10) u74 74),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,Z7444,(R u1 Z36 1)⟩,⟨Z926,(R Z4580 u100 100),Z926,Z926⟩,⟨Z1537,Z5462,Z1537,Z1537⟩,⟨(R u108 Z2468 108),(R Z6747 u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z326,Z3589,Z7760,Z326⟩,⟨Z1111,(R Z4802 u8 8),Z1111,Z1111⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5890,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2722 u21 21),Z6920,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z643,Z3824,Z643,Z643⟩,⟨Z1228,Z5058,Z1228,Z1228⟩,⟨(R u101 Z1995 101),(R (R Z6173 u10 10) u74 74),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2931 121),(R (R Z7051 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z771,Z4188,Z771,Z771⟩,⟨(R u27 Z1399 27),Z5171,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),Z6340,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3149 121),(R (R Z7239 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3384,(R Z7482 u128 128),(R u1 Z101 1)⟩,⟨(R u91 Z973 91),Z4692,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1553,(R Z5532 u100 100),Z1553,Z1553⟩,⟨(R Z2563 u52 52),Z6777,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z391,Z3637,Z7835,Z391⟩,⟨(R u85 Z1131 85),(R (R Z4849 u8 8) u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1788,Z5992,Z1788,Z1788⟩,⟨(R u56 Z2768 56),(R Z6945 u128 128),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z679,Z3866,Z679,Z679⟩,⟨Z1254,Z5085,Z1254,Z1254⟩,⟨(R u121 Z2093 121),(R (R Z6194 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7128,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4312,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1468 u21 21),(R Z5212 u100 100),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2342,Z6449,Z2342,Z2342⟩,⟨Z3193,(R (R (R Z7264 u10 10) u74 74) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3462,Z7554,(R Z164 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4754 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u91 Z1592 91),(R Z5708 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2584,Z6833,Z2584,Z2584⟩⟩,⟨⟨(R u27 Z518 27),Z3716,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1167,(R Z4876 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1889 101),Z6044,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2810 56),(R Z6981 u128 128),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z713,(R Z4004 u8 8),Z713,Z713⟩,⟨Z1351,Z5106,Z1351,Z1351⟩,⟨Z2170,(R (R Z6226 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u121 Z2980 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z820,Z4388,Z820,Z820⟩,⟨Z1505,Z5325,Z1505,Z1505⟩,⟨Z2380,Z6582,Z2380,Z2380⟩,⟨Z3236,Z7338,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3276,(R Z7410 u128 128),(R u65 Z19 65)⟩,⟨Z901,Z4520,Z901,Z901⟩,⟨Z1525,(R Z5421 u100 100),Z1525,Z1525⟩,⟨Z2431,Z6728,Z2431,Z2431⟩⟩,⟨⟨Z284,Z3550,Z7685,Z284⟩,⟨(R u85 Z1079 85),(R Z4781 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1646,(R Z5772 u100 100),Z1646,Z1646⟩,⟨(R u116 Z2688 116),(R (R Z6902 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3780,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1199,(R Z4927 u100 100),Z1199,Z1199⟩,⟨(R u101 Z1941 101),Z6134,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2868 56),(R Z7035 u128 128),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z754,Z4140,Z754,Z754⟩,⟨(R u91 Z1387 91),Z5141,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2265 108),Z6301,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R (R Z7212 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,Z7451,(R u1 Z42 1)⟩,⟨Z931,Z4596,Z931,Z931⟩,⟨Z1541,Z5474,Z1541,Z1541⟩,⟨(R u104 Z2476 104),(R (R Z6752 u10 10) u74 74),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R Z347 u69 69),Z3595,(R Z7767 u128 128),(R Z347 u69 69)⟩,⟨Z1115,(R Z4807 u8 8),Z1115,Z1115⟩,⟨(R Z1734 u38 38),Z5958,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6927,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z650,Z3833,Z650,Z650⟩,⟨Z1233,Z5065,Z1233,Z1233⟩,⟨(R u101 Z1999 101),(R (R Z6177 u10 10) u74 74),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2935 121),Z7072,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z775,Z4220,Z775,Z775⟩,⟨(R u27 Z1403 27),Z5177,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R Z6348 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3161,(R (R Z7246 u10 10) u74 74),Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3390,Z7501,(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z4728,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1560 27),(R Z5546 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2568 116),Z6783,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u104 Z395 104),Z3644,(R Z7842 u128 128),(R u104 Z395 104)⟩,⟨Z1135,(R Z4857 u8 8),Z1135,Z1135⟩,⟨(R Z1813 u100 100),Z6006,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2788,Z6953,Z2788,Z2788⟩⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5090,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2112,(R (R Z6199 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u57 Z2952 57),(R Z7144 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z804,Z4324,Z804,Z804⟩,⟨(R u85 Z1475 85),(R Z5258 u100 100),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2351 u38 38),(R Z6489 u128 128),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3203,(R (R (R Z7282 u10 10) u74 74) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z178,Z3472,Z7559,Z178⟩,⟨(R u116 Z1022 116),(R (R Z4758 u8 8) u100 100),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1603,(R Z5714 u100 100),Z1603,Z1603⟩,⟨Z2592,Z6853,Z2592,Z2592⟩⟩,⟨⟨(R u91 Z544 91),Z3722,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1175 85),(R Z4882 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1894 101),Z6064,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2816 56),Z6995,(R u56 Z2816 56),(R u56 Z2816 56)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4020 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1357 u74 74),Z5110,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2197 108),(R (R (R Z6230 u10 10) u74 74) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7188 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z825,Z4416,Z825,Z825⟩,⟨Z1509,(R Z5363 u100 100),Z1509,Z1509⟩,⟨Z2389,(R Z6670 u128 128),Z2389,Z2389⟩,⟨(R Z3258 u128 128),(R Z7361 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3280,Z7429,(R u65 Z25 65)⟩,⟨Z907,Z4536,Z907,Z907⟩,⟨Z1529,Z5441,Z1529,Z1529⟩,⟨Z2435,Z6732,Z2435,Z2435⟩⟩,⟨⟨(R Z296 u69 69),Z3569,Z7721,(R Z296 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4788 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1656 u128 128),(R Z5786 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z6907 u10 10) u74 74),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u108 Z611 108),Z3786,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1206,Z5005,Z1206,Z1206⟩,⟨(R u37 Z1971 37),Z6158,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2914 57),(R (R Z7039 u10 10) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z760,Z4156,Z760,Z760⟩,⟨(R u91 Z1391 91),Z5147,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2272 108),Z6308,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3123 57),(R (R Z7228 u10 10) u74 74),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7458,(R u65 Z65 65)⟩,⟨Z935,Z4644,Z935,Z935⟩,⟨Z1545,Z5492,Z1545,Z1545⟩,⟨(R u57 Z2493 57),(R (R Z6758 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z352 u69 69),Z3613,Z7785,(R Z352 u69 69)⟩,⟨(R u85 Z1123 85),(R (R Z4828 u8 8) u100 100),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1759 u100 100),Z5966,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6934,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z666 u69 69),Z3854,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1241,Z5072,Z1241,Z1241⟩,⟨(R u104 (R Z2059 u100 100) 104),(R (R Z6185 u10 10) u74 74),(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z781,Z4264,Z781,Z781⟩,⟨(R u91 Z1424 91),Z5185,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z6362,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3174,(R (R Z7252 u10 10) u74 74),Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3433,Z7510,(R u65 Z129 65)⟩,⟨Z995,(R Z4738 u8 8),Z995,Z995⟩,⟨(R u27 Z1570 27),Z5587,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,Z6797,Z2574,Z2574⟩⟩,⟨⟨Z400,Z3661,Z400,Z400⟩,⟨Z1139,(R (R Z4865 u8 8) u100 100),Z1139,Z1139⟩,⟨Z1822,Z6020,Z1822,Z1822⟩,⟨(R Z2801 u120 120),(R Z6958 u128 128),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z699,Z3881,Z699,Z699⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5095,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6212 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2956 57),(R Z7166 u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z811,Z4344,Z811,Z811⟩,⟨(R u85 Z1487 85),(R Z5276 u100 100),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2365,Z6526,Z2365,Z2365⟩,⟨(R Z3207 u128 128),(R (R Z7290 u10 10) u74 74),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3495,Z7640,(R Z190 u100 100)⟩,⟨(R u116 Z1028 116),(R Z4762 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1622,Z5724,Z1622,Z1622⟩,⟨(R Z2619 u52 52),Z6871,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3746,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1180,(R Z4887 u8 8),Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z6084,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,(R Z7000 u128 128),Z2843,Z2843⟩⟩,⟨⟨Z724,(R Z4040 u8 8),Z724,Z724⟩,⟨(R u27 Z1368 27),Z5115,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2205 108),Z6237,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7193 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z830,(R Z4432 u100 100),Z830,Z830⟩,⟨Z1513,Z5372,Z1513,Z1513⟩,⟨Z2404,(R Z6688 u128 128),Z2404,Z2404⟩,⟨Z3263,(R Z7387 u128 128),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z3269 56),(R Z7397 u128 128),(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4464,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1518,Z5388,Z1518,Z1518⟩,⟨Z2414,(R (R Z6714 u10 10) u74 74),Z2414,Z2414⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3528,Z7654,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1034 116),(R Z4768 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨(R u116 Z2630 116),(R Z6877 u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z570,Z3754,Z570,Z570⟩,⟨(R u85 Z1186 85),(R Z4901 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6102 u10 10) u74 74),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2854 u120 120),(R Z7008 u128 128),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z732,(R Z4084 u100 100),Z732,Z732⟩,⟨(R u91 Z1379 91),Z5131,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2252 108),Z6274,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z7201 u10 10) u74 74) u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,Z7438,(R u65 Z33 65)⟩,⟨Z922,(R Z4564 u100 100),Z922,Z922⟩,⟨Z1534,Z5453,Z1534,Z1534⟩,⟨(R u104 Z2463 104),Z6743,(R u104 Z2463 104),(R u104 Z2463 104)⟩⟩,⟨⟨(R Z322 u8 8),Z3577,Z7756,(R Z322 u8 8)⟩,⟨Z1108,(R Z4797 u8 8),Z1108,Z1108⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5852,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 Z2706 37),(R (R Z6915 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z639,Z3811,Z639,Z639⟩,⟨(R u56 Z1216 56),Z5039,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6170 u10 10) u74 74),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2927 57),(R (R Z7047 u10 10) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z766,Z4179,Z766,Z766⟩,⟨(R u27 Z1396 27),Z5163,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6325,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),(R (R Z7236 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3378,Z7477,Z88⟩,⟨(R u91 Z964 91),Z4672,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1550,Z5508,Z1550,Z1550⟩,⟨Z2541,Z6769,Z2541,Z2541⟩⟩,⟨⟨Z387,Z3632,Z7794,Z387⟩,⟨(R u85 Z1128 85),(R Z4843 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨Z2760,Z6941,Z2760,Z2760⟩⟩,⟨⟨Z673,Z3862,Z673,Z673⟩,⟨(R Z1251 u120 120),(R Z5078 u100 100),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2064,(R (R Z6190 u10 10) u74 74),Z2064,Z2064⟩,⟨(R u121 Z2944 121),Z7108,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z790,Z4292,Z790,Z790⟩,⟨(R u91 Z1429 91),(R Z5198 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,Z6394,Z2335,Z2335⟩,⟨Z3183,(R (R Z7260 u10 10) u74 74),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z161,Z3446,Z7528,Z161⟩,⟨Z1010,(R Z4751 u8 8),Z1010,Z1010⟩,⟨(R u91 Z1586 91),(R Z5653 u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z6823,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3710,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1154,(R Z4873 u8 8),Z1154,Z1154⟩,⟨(R u37 Z1881 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2806,Z6977,Z2806,Z2806⟩⟩,⟨⟨Z707,(R Z3984 u8 8),Z707,Z707⟩,⟨(R Z1331 u10 10),Z5103,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2155 108),(R (R Z6223 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2977 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z817,Z4372,Z817,Z817⟩,⟨Z1502,(R Z5317 u100 100),Z1502,Z1502⟩,⟨Z2377,Z6562,Z2377,Z2377⟩,⟨Z3219,Z7315,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z3273 56),Z7402,(R u1 Z15 1)⟩,⟨Z895,Z4508,Z895,Z895⟩,⟨Z1522,Z5415,Z1522,Z1522⟩,⟨Z2427,Z6722,Z2427,Z2427⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3540,Z7676,(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),(R Z4773 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1635,(R Z5760 u100 100),Z1635,Z1635⟩,⟨(R u116 Z2675 116),(R (R Z6884 u10 10) u74 74),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3775,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1190 85),Z4910,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),Z6114,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2858,(R Z7026 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z742,Z4116,Z742,Z742⟩,⟨(R u91 Z1383 91),Z5137,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),Z6293,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7206 u10 10) u74 74),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,Z7447,(R u1 Z38 1)⟩,⟨Z927,(R Z4584 u100 100),Z927,Z927⟩,⟨Z1538,Z5463,Z1538,Z1538⟩,⟨(R u104 Z2470 104),(R (R Z6748 u10 10) u74 74),(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨Z334,Z3591,Z7761,Z334⟩,⟨Z1112,(R (R Z4803 u8 8) u100 100),Z1112,Z1112⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5894,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z2729 101),Z6921,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z645,Z3828,Z645,Z645⟩,⟨Z1229,Z5059,Z1229,Z1229⟩,⟨(R u101 Z1996 101),(R (R Z6174 u10 10) u74 74),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7052 u10 10) u74 74) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z772,Z4204,Z772,Z772⟩,⟨(R u27 Z1400 27),Z5172,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),Z6342,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),(R (R Z7242 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3385,Z7486,(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1554 27),Z5535,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2564 u52 52),(R Z6778 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R u104 Z392 104),Z3639,(R Z7836 u128 128),(R u104 Z392 104)⟩,⟨Z1132,(R Z4852 u8 8),Z1132,Z1132⟩,⟨Z1789,Z5993,Z1789,Z1789⟩,⟨Z2771,Z6947,Z2771,Z2771⟩⟩,⟨⟨Z680,Z3868,Z680,Z680⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5086,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),(R (R Z6196 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),(R Z7136 u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4315,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1469 u21 21),Z5213,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,Z6454,Z2345,Z2345⟩,⟨Z3194,(R (R Z7278 u10 10) u74 74),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3463,Z7555,(R Z166 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4755 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u91 Z1596 91),(R Z5710 u100 100),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2585,Z6837,Z2585,Z2585⟩⟩,⟨⟨(R u27 Z522 27),Z3718,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1169 u21 21),(R Z4877 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1890 101),Z6046,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2811 56),Z6982,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z717,(R Z4008 u8 8),Z717,Z717⟩,⟨(R Z1354 u74 74),Z5107,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2181,(R (R Z6227 u10 10) u74 74),Z2181,Z2181⟩,⟨(R u121 Z2981 121),(R (R Z7185 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z821,Z4396,Z821,Z821⟩,⟨Z1506,Z5326,Z1506,Z1506⟩,⟨Z2381,(R Z6598 u128 128),Z2381,Z2381⟩,⟨Z3251,Z7347,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3277,Z7424,(R u65 Z21 65)⟩,⟨Z904,Z4524,Z904,Z904⟩,⟨Z1526,Z5428,Z1526,Z1526⟩,⟨Z2432,Z6729,Z2432,Z2432⟩⟩,⟨⟨Z287,Z3563,Z7691,Z287⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4782 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1649,(R Z5773 u100 100),Z1649,Z1649⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R Z6903 u10 10) u74 74),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u108 Z600 108),Z3782,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1201,Z4930,Z1201,Z1201⟩,⟨Z1958,Z6136,Z1958,Z1958⟩,⟨(R u56 Z2874 56),(R Z7036 u128 128),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z755,Z4144,Z755,Z755⟩,⟨(R u91 Z1388 91),Z5142,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),Z6304,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),(R (R Z7213 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7452 u128 128),(R u1 Z45 1)⟩,⟨Z932,Z4612,Z932,Z932⟩,⟨Z1542,Z5478,Z1542,Z1542⟩,⟨(R u108 (R u104 Z2479 104) 108),(R (R Z6753 u10 10) u74 74),(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩⟩,⟨⟨(R Z348 u69 69),Z3596,(R Z7768 u128 128),(R Z348 u69 69)⟩,⟨(R Z1117 u21 21),(R Z4810 u8 8),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1735 u38 38),(R (R Z5961 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2738 101),Z6930,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z654,Z3835,Z654,Z654⟩,⟨Z1235,Z5066,Z1235,Z1235⟩,⟨(R u101 Z2000 101),(R (R Z6178 u10 10) u74 74),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2936 121),Z7073,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z777,Z4244,Z777,Z777⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6353,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3166,(R (R (R Z7247 u10 10) u74 74) u128 128),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3403,Z7502,(R u65 Z125 65)⟩,⟨Z985,Z4732,Z985,Z985⟩,⟨(R u27 Z1564 27),(R Z5548 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),Z6788,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u104 Z397 104),Z3645,Z7846,(R u104 Z397 104)⟩,⟨Z1136,(R Z4858 u8 8),Z1136,Z1136⟩,⟨(R Z1814 u100 100),Z6008,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2796,Z6954,Z2796,Z2796⟩⟩,⟨⟨Z687,Z3876,Z687,Z687⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5091,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2117,(R (R Z6209 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u57 Z2953 57),Z7160,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z806,Z4328,Z806,Z806⟩,⟨(R u85 Z1481 85),Z5261,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2353 u38 38),Z6496,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3204,(R (R Z7284 u10 10) u74 74),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z184,Z3475,(R Z7560 u128 128),Z184⟩,⟨(R u116 Z1025 116),(R Z4759 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1606,(R Z5715 u100 100),Z1606,Z1606⟩,⟨Z2594,Z6854,Z2594,Z2594⟩⟩,⟨⟨(R u91 Z546 91),Z3724,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u85 Z1176 85),(R Z4883 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1895 101),Z6066,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2821,Z6996,Z2821,Z2821⟩⟩,⟨⟨Z721,(R Z4024 u8 8),Z721,Z721⟩,⟨(R Z1358 u74 74),Z5112,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2198 108),(R (R (R Z6231 u10 10) u74 74) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7190 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z827,Z4420,Z827,Z827⟩,⟨Z1510,Z5366,Z1510,Z1510⟩,⟨Z2392,Z6678,Z2392,Z2392⟩,⟨(R Z3259 u128 128),Z7365,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z3281 56),Z7431,(R u65 Z26 65)⟩,⟨Z908,Z4544,Z908,Z908⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨Z2438,Z6733,Z2438,Z2438⟩⟩,⟨⟨(R Z297 u69 69),Z3570,Z7735,(R Z297 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4789 u8 8) u100 100),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1657 u128 128),(R Z5787 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R Z6908 u10 10) u74 74),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩⟩,⟨⟨(R Z612 u74 74),Z3789,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u56 Z1208 56),Z5010,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u37 Z1972 37),Z6162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2915 57),(R (R Z7041 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,⟨(R u91 Z1392 91),(R Z5156 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6310,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z3132 121),(R (R Z7229 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7459,(R u65 Z67 65)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1546,Z5493,Z1546,Z1546⟩,⟨(R u57 Z2497 57),(R (R Z6759 u10 10) u74 74),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u104 Z383 104),Z3615,(R Z7786 u128 128),(R u104 Z383 104)⟩,⟨(R u85 Z1124 85),(R Z4832 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1760 u100 100),Z5969,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6935,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z668 u69 69),Z3858,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1244,Z5073,Z1244,Z1244⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R Z6186 u10 10) u74 74),(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,⟨(R u121 Z2940 121),Z7086,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z783,Z4272,Z783,Z783⟩,⟨(R u91 Z1425 91),Z5190,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6364,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3178,(R (R Z7254 u10 10) u74 74),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,Z7512,(R u65 Z130 65)⟩,⟨Z1000,(R Z4740 u8 8),Z1000,Z1000⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2577,Z6804,Z2577,Z2577⟩⟩,⟨⟨Z406,Z3663,Z406,Z406⟩,⟨Z1140,(R (R Z4866 u8 8) u100 100),Z1140,Z1140⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6026 u128 128),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R Z2802 u120 120),Z6971,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z700,Z3882,Z700,Z700⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z6213 u10 10) u74 74),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2973 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z812,Z4348,Z812,Z812⟩,⟨(R u85 Z1493 85),Z5297,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,Z6546,Z2367,Z2367⟩,⟨(R Z3208 u128 128),(R (R (R Z7291 u10 10) u74 74) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3508,Z7643,(R Z191 u100 100)⟩,⟨Z1029,(R Z4763 u8 8),Z1029,Z1029⟩,⟨Z1623,Z5735,Z1623,Z1623⟩,⟨(R u116 Z2621 116),Z6872,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3747,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1181,(R Z4888 u8 8),Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z6094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7003,Z2847,Z2847⟩⟩,⟨⟨Z726,(R Z4044 u8 8),Z726,Z726⟩,⟨(R u27 Z1371 27),Z5116,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2211,Z6245,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7196 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4436,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1514,(R Z5375 u100 100),Z1514,Z1514⟩,⟨Z2405,Z6702,Z2405,Z2405⟩,⟨Z3265,Z7389,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3270,Z7399,(R u1 Z9 1)⟩,⟨Z883,Z4468,Z883,Z883⟩,⟨Z1519,Z5400,Z1519,Z1519⟩,⟨Z2416,Z6715,Z2416,Z2416⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3531,Z7655,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1035 116),(R Z4769 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1631,Z5750,Z1631,Z1631⟩,⟨Z2632,Z6881,Z2632,Z2632⟩⟩,⟨⟨Z582,Z3756,Z582,Z582⟩,⟨(R u85 Z1187 85),(R Z4902 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6103 u10 10) u74 74),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2855 u120 120),Z7022,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z733,Z4088,Z733,Z733⟩,⟨(R u91 Z1380 91),Z5132,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2253 108),Z6275,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R Z3074 u52 52),(R (R Z7203 u10 10) u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,Z7441,(R (R u65 Z34 65) u69 69)⟩,⟨Z924,(R Z4568 u100 100),Z924,Z924⟩,⟨Z1535,(R Z5454 u100 100),Z1535,Z1535⟩,⟨Z2465,Z6745,Z2465,Z2465⟩⟩,⟨⟨(R Z323 u8 8),Z3578,Z7757,(R Z323 u8 8)⟩,⟨Z1109,(R Z4798 u8 8),Z1109,Z1109⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5872,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2712 37),(R (R (R Z6916 u10 10) u74 74) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z640,Z3816,Z640,Z640⟩,⟨(R u56 Z1219 56),Z5040,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6171 u10 10) u74 74),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2929 57),(R (R Z7048 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z768,Z4180,Z768,Z768⟩,⟨(R u27 Z1397 27),Z5165,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2284 37),Z6326,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3143 121),(R (R (R Z7237 u10 10) u74 74) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3380,Z7480,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),Z4684,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1551,(R Z5511 u100 100),Z1551,Z1551⟩,⟨Z2558,Z6770,Z2558,Z2558⟩⟩,⟨⟨(R u104 Z388 104),Z3633,(R Z7795 u128 128),(R u104 Z388 104)⟩,⟨(R u85 Z1129 85),(R Z4846 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1773,Z5985,Z1773,Z1773⟩,⟨(R u56 Z2764 56),Z6943,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z674,Z3863,Z674,Z674⟩,⟨(R Z1252 u120 120),Z5079,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u57 Z2067 57),(R (R Z6191 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z7109,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z793,Z4304,Z793,Z793⟩,⟨(R u91 Z1430 91),Z5208,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2336,(R Z6398 u128 128),Z2336,Z2336⟩,⟨Z3184,(R (R Z7262 u10 10) u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3449,(R Z7538 u128 128),(R Z162 u8 8)⟩,⟨(R Z1011 u52 52),(R Z4752 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1590 91),Z5661,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),Z6824,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3713,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1156,(R Z4874 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1885 37),Z6038,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2807 56),Z6979,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z711,(R Z3988 u8 8),Z711,Z711⟩,⟨Z1344,Z5104,Z1344,Z1344⟩,⟨(R u108 Z2157 108),(R (R Z6224 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2978 121),(R (R Z7179 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z818,Z4380,Z818,Z818⟩,⟨Z1503,Z5318,Z1503,Z1503⟩,⟨Z2378,(R Z6566 u128 128),Z2378,Z2378⟩,⟨Z3233,(R Z7319 u128 128),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3274,Z7406,(R u1 Z16 1)⟩,⟨Z896,Z4512,Z896,Z896⟩,⟨Z1523,Z5416,Z1523,Z1523⟩,⟨Z2429,Z6725,Z2429,Z2429⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3543,Z7679,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1072 85),(R Z4776 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1643,(R Z5767 u100 100),Z1643,Z1643⟩,⟨(R u116 Z2677 116),(R Z6900 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3776,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1193,Z4914,Z1193,Z1193⟩,⟨(R u101 Z1939 101),Z6126,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2861 56),(R Z7030 u128 128),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z747,Z4120,Z747,Z747⟩,⟨(R u91 Z1384 91),(R Z5138 u100 100),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2261 108),Z6294,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z7209 u10 10) u74 74),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7448,(R u1 Z39 1)⟩,⟨Z929,(R Z4588 u100 100),Z929,Z929⟩,⟨Z1539,(R Z5471 u100 100),Z1539,Z1539⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z6749 u10 10) u74 74),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨Z335,Z3593,(R Z7762 u128 128),Z335⟩,⟨Z1113,(R Z4804 u8 8),Z1113,Z1113⟩,⟨Z1712,Z5910,Z1712,Z1712⟩,⟨(R u101 Z2732 101),Z6922,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z647,Z3829,Z647,Z647⟩,⟨Z1230,Z5060,Z1230,Z1230⟩,⟨(R u101 Z1997 101),(R (R Z6175 u10 10) u74 74),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),(R Z7067 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,Z4211,Z773,Z773⟩,⟨(R u27 Z1401 27),Z5175,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R Z6345 u128 128),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R (R Z7243 u10 10) u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3386,(R Z7487 u128 128),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1558 27),(R Z5544 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2565 u52 52),Z6779,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z393,Z3641,Z7840,Z393⟩,⟨Z1133,(R Z4853 u8 8),Z1133,Z1133⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z6948,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z681,Z3873,Z681,Z681⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5088,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6197 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7140,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4316,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨Z2348,Z6456,Z2348,Z2348⟩,⟨Z3201,(R (R Z7280 u10 10) u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3469,(R Z7556 u128 128),(R Z167 u8 8)⟩,⟨Z1018,(R Z4756 u8 8),Z1018,Z1018⟩,⟨(R u91 Z1597 91),(R Z5711 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2586,Z6839,Z2586,Z2586⟩⟩,⟨⟨(R u27 Z531 27),Z3719,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1170 u21 21),(R Z4880 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1891 101),Z6058,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2813 56),Z6986,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4012 u8 8) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨(R Z2193 u44 44),(R (R Z6228 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z822,Z4400,Z822,Z822⟩,⟨Z1507,(R Z5330 u100 100),Z1507,Z1507⟩,⟨Z2382,Z6666,Z2382,Z2382⟩,⟨Z3252,Z7356,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z3278 56),Z7425,(R u65 Z22 65)⟩,⟨Z905,Z4528,Z905,Z905⟩,⟨Z1527,Z5431,Z1527,Z1527⟩,⟨Z2433,(R Z6730 u128 128),Z2433,Z2433⟩⟩,⟨⟨(R Z294 u69 69),Z3564,(R Z7696 u128 128),(R Z294 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4783 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1654 u128 128),(R Z5778 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z6905 u10 10) u74 74),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u108 Z609 108),Z3783,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1202,(R Z4956 u100 100),Z1202,Z1202⟩,⟨(R u37 Z1969 37),Z6146,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 (R Z2881 u52 52) 56),(R (R Z7037 u10 10) u74 74),(R u56 (R Z2881 u52 52) 56),(R u56 (R Z2881 u52 52) 56)⟩⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,⟨(R u91 Z1389 91),Z5145,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6305,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7214 u10 10) u74 74) u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7455,(R u65 Z62 65)⟩,⟨Z933,Z4616,Z933,Z933⟩,⟨Z1543,Z5479,Z1543,Z1543⟩,⟨Z2488,(R (R Z6754 u10 10) u74 74),Z2488,Z2488⟩⟩,⟨⟨(R Z349 u69 69),Z3602,Z7782,(R Z349 u69 69)⟩,⟨(R Z1119 u21 21),(R Z4811 u8 8),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1736,(R (R Z5962 u10 10) u74 74),Z1736,Z1736⟩,⟨(R u101 Z2740 101),(R Z6931 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z660,Z3839,Z660,Z660⟩,⟨Z1238,Z5067,Z1238,Z1238⟩,⟨(R u104 Z2052 104),(R (R Z6179 u10 10) u74 74),(R u104 Z2052 104),(R u104 Z2052 104)⟩,⟨(R u121 Z2937 121),Z7079,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z778,Z4248,Z778,Z778⟩,⟨(R u91 Z1422 91),Z5181,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z6357,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3172,(R (R Z7248 u10 10) u74 74),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3408,Z7506,(R u65 Z126 65)⟩,⟨Z989,(R Z4735 u8 8),Z989,Z989⟩,⟨(R u27 Z1565 27),(R Z5549 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2571 116),(R Z6792 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u104 Z398 104),Z3651,(R Z7852 u128 128),(R u104 Z398 104)⟩,⟨Z1137,(R (R Z4861 u8 8) u100 100),Z1137,Z1137⟩,⟨(R Z1815 u100 100),Z6010,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2797,Z6956,Z2797,Z2797⟩⟩,⟨⟨Z691,Z3879,Z691,Z691⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5093,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2122,(R (R Z6210 u10 10) u74 74),Z2122,Z2122⟩,⟨(R u57 Z2954 57),Z7161,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z808,(R Z4332 u100 100),Z808,Z808⟩,⟨(R u85 Z1482 85),Z5267,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2355 u38 38),Z6497,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3205 u128 128),(R (R Z7285 u10 10) u74 74),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z188,Z3488,(R Z7566 u128 128),Z188⟩,⟨Z1026,(R Z4760 u8 8),Z1026,Z1026⟩,⟨Z1620,(R Z5716 u100 100),Z1620,Z1620⟩,⟨(R Z2615 u52 52),(R Z6855 u128 128),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3742,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1177 85),(R Z4884 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1896 101),Z6078,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,Z6998,Z2824,Z2824⟩⟩,⟨⟨(R Z722 u74 74),(R Z4028 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1363 27),Z5113,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2201 108),(R (R (R Z6232 u10 10) u74 74) u128 128),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7191 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z828,Z4424,Z828,Z828⟩,⟨Z1511,Z5370,Z1511,Z1511⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨(R Z3260 u128 128),(R Z7369 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z3282 56),Z7432,(R u65 Z27 65)⟩,⟨Z909,Z4548,Z909,Z909⟩,⟨Z1531,Z5445,Z1531,Z1531⟩,⟨Z2439,Z6734,Z2439,Z2439⟩⟩,⟨⟨(R Z298 u69 69),Z3572,Z7738,(R Z298 u69 69)⟩,⟨Z1095,(R Z4791 u8 8),Z1095,Z1095⟩,⟨(R Z1658 u128 128),(R Z5788 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R Z6911 u10 10) u74 74),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩⟩,⟨⟨Z618,Z3792,Z618,Z618⟩,⟨(R u56 Z1210 56),Z5011,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u37 Z1973 37),(R Z6166 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2916 57),(R (R Z7042 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z763,Z4164,Z763,Z763⟩,⟨(R u91 Z1393 91),Z5158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6312,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z3136 121),(R (R Z7232 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R Z7460 u128 128),(R u65 Z68 65)⟩,⟨(R u27 Z941 27),Z4652,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1547,Z5500,Z1547,Z1547⟩,⟨(R u121 Z2516 121),(R (R Z6761 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z384,Z3616,Z7788,Z384⟩,⟨(R u85 Z1125 85),(R Z4838 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1761 u100 100),Z5970,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2753,Z6936,Z2753,Z2753⟩⟩,⟨⟨(R Z669 u69 69),Z3859,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1248,Z5074,Z1248,Z1248⟩,⟨(R (R u104 Z2061 104) u120 120),(R (R Z6187 u10 10) u74 74),(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,⟨(R u121 Z2941 121),Z7089,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z784,(R Z4276 u100 100),Z784,Z784⟩,⟨(R u91 Z1426 91),Z5191,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6377,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3180,(R (R Z7255 u10 10) u74 74),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z139,Z3439,Z7516,Z139⟩,⟨Z1001,(R Z4748 u8 8),Z1001,Z1001⟩,⟨(R u91 Z1580 91),(R Z5598 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2578 116),(R Z6805 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3665,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1141,(R (R Z4867 u8 8) u100 100),Z1141,Z1141⟩,⟨(R u37 Z1878 37),(R Z6028 u128 128),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2803 u120 120),Z6972,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z701,Z3883,Z701,Z701⟩,⟨(R Z1328 u10 10),Z5099,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u108 Z2144 108),(R (R Z6214 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z813,Z4360,Z813,Z813⟩,⟨Z1496,Z5305,Z1496,Z1496⟩,⟨Z2368,Z6552,Z2368,Z2368⟩,⟨Z3209,(R (R (R Z7292 u10 10) u74 74) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3509,Z7646,(R Z192 u100 100)⟩,⟨(R u116 Z1030 116),(R Z4765 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1626,Z5736,Z1626,Z1626⟩,⟨(R u116 Z2623 116),(R Z6873 u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3749,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1182,(R Z4891 u8 8),Z1182,Z1182⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6098 u128 128),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2850,Z7004,Z2850,Z2850⟩⟩,⟨⟨Z728,(R Z4048 u8 8),Z728,Z728⟩,⟨(R u27 Z1372 27),Z5125,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2214,Z6249,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7197 u10 10) u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4444,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1515,(R Z5380 u100 100),Z1515,Z1515⟩,⟨Z2406,(R Z6706 u128 128),Z2406,Z2406⟩,⟨(R u56 Z3266 56),(R Z7391 u128 128),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35174 ok35174)
