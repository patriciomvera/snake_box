import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923977362178134) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 1153057305031344160) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 7231844330904412749838) (lf 16040845519) (lf 16040845519)) (node (lf 8121032761) (lf 8560289170271767347292) (lf 8121032761) (lf 8121032761))) (node (node (lf 7379454313395251101828) (lf 9371954879332323426328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 434227) (lf 8781280757807751200776) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 140748226822176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8657838145)) (node (node (lf 87971199107208) (lf 1144052852273938476) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738222026781) (lf 8191246156226359771144) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345474209) (lf 8117459189826991996954) (lf 141302345474209) (lf 141302345474209)) (lf 3408183)) (node (node (lf 105014032031887) (lf 16577036300) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 6936714439023520940044) (lf 1614019) (lf 1614019)) (node (lf 1867980) (lf 1044925280483409956) (lf 1867980) (lf 1867980)) (lf 107212988088350))) (node (node (node (lf 1597587) (lf 837755302262030364) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 1071960072789655603) (lf 92919941079177) (lf 92919941079177)) (node (lf 121510330785989) (lf 8560136005003482988558) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 87970057289736) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 130854501072956) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 981886983952621714) (lf 954873085050912832) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187765) (lf 8781695088973470040072) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443580645) (lf 8781695098869074690074) (lf 16443580645) (lf 16443580645)) (lf 3293509)) (node (node (lf 53328528777241) (lf 738668407637180430) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 8560172032700990390284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407076245678) (lf 8560280145480326545468) (lf 131407076245678) (lf 131407076245678)) (lf 109964250251288))) (node (node (node (lf 1105927) (lf 1144019868133081152) (lf 1105927) (lf 1105927)) (node (lf 12483674274) (lf 135804450734160) (lf 12483674274) (lf 12483674274)) (node (lf 1108007568553951382) (lf 1071934784022380558) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549821)) (node (node (lf 9731956877) (lf 8486529180390187106332) (lf 9731956877) (lf 9731956877)) (node (lf 2023575) (lf 8191047997842755108872) (lf 2023575) (lf 2023575)) (node (lf 140202699579599) (lf 14898937936) (lf 140202699579599) (lf 140202699579599)) (lf 3162383)) (node (node (lf 121506572230797) (lf 1117015866312949856) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 84671790792716) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 8781532972581023940640) (lf 131407277777063) (lf 131407277777063)) (lf 3277145)) (node (node (lf 8265006124671624773776) (lf 14764703795) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044945627757707400) (lf 8781641047976964751372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023635) (lf 8781641078763290329156) (lf 2023635) (lf 2023635)) (lf 1026927928699289640))) (node (node (node (lf 13356032135) (lf 900805697581842456) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 1153049056546455603) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 108861986488346) (lf 1794139) (lf 1794139)) (lf 2105473)) (node (node (lf 10268893331) (lf 837768490630152236) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 8191093033839028895752) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 8560009910810986151962) (lf 70925010329681) (lf 70925010329681)) (lf 3277089)) (node (node (lf 34636831121423) (lf 135800423866400) (lf 34636831121423) (lf 34636831121423)) (node (lf 11806492703664571351072) (lf 693631313797922828) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 8121032805) (lf 9445804910420125663264) (lf 8121032805) (lf 8121032805)) (lf 3375473)) (node (node (lf 88255274378863047984037892) (lf 1112479278651703328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832738445) (lf 122055320911886) (lf 14832738445) (lf 14832738445)) (node (lf 16980549861) (lf 9445723866517553774662) (lf 16980549861) (lf 16980549861)) (lf 109964250579008)))) (node (node (node (node (lf 286727) (lf 1117018065000661092) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 135800692539428) (lf 11745419427) (lf 11745419427)) (node (lf 6510223439) (lf 8560009904213916385294) (lf 6510223439) (lf 6510223439)) (node (lf 1153058410315284712) (lf 9445777921807710224476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 106507) (lf 8412471988117571960860) (lf 106507) (lf 106507)) (node (lf 1482931) (lf 5903597689503081414664) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 11006509092) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929)) (node (node (lf 17044376608787) (lf 9297996781644673400884) (lf 17044376608787) (lf 17044376608787)) (node (lf 68723570860085) (lf 990866690986868744) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589668512) (lf 9445624763136495632410) (lf 140752589668512) (lf 140752589668512)) (lf 3309881)) (node (node (lf 7010483411371519295630) (lf 882782500765073420) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 8117306059743079727116) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 8781641061171104284708) (lf 1957999) (lf 1957999)) (lf 107214464483380))) (node (node (node (lf 872488965) (lf 1134992877669023772) (lf 872488965) (lf 872488965)) (node (lf 11342749833) (lf 1112511166905303108) (lf 11342749833) (lf 11342749833)) (node (lf 134155184283858) (lf 8117450176030667472910) (lf 134155184283858) (lf 134155184283858)) (lf 17249050875)) (node (node (lf 9961593105864873598986) (lf 9297969746852769595420) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93696104730989123072213014) (lf 108860778528776) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 120959433146436) (lf 69825498701855) (lf 69825498701855)) (lf 3178761)) (node (node (lf 51129505521691) (lf 9298167925027583557696) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021021) (lf 5682236762817187397644) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474179749) (lf 8117306070738196004896) (lf 128108474179749) (lf 128108474179749)) (lf 3227975)) (node (node (lf 10625756967207516209176) (lf 10737836064) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127008023109831) (lf 8117459182130410602508) (lf 127008023109831) (lf 127008023109831)) (node (lf 8657952873) (lf 8117459212916736180292) (lf 8657952873) (lf 8657952873)) (lf 878288799225069596))) (node (node (node (lf 4764803079) (lf 126457260146790) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 130849266335795) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510272597) (lf 8781641049076476379150) (lf 6510272597) (lf 6510272597)) (lf 70927023726687)) (node (node (lf 88520417976457) (lf 9372062967922403770396) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120639541) (lf 6936696422425988169736) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 122060555403356) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326223)) (node (node (lf 121508719763613) (lf 8265105231896812109908) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114341567) (lf 107761535320076) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 990879885126402080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277149)) (node (node (lf 11208532131) (lf 16577790056) (lf 11208532131) (lf 11208532131)) (node (lf 12175328519692063621130) (lf 9445732841830971326476) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1859795) (lf 9445732872617296904260) (lf 1859795) (lf 1859795)) (lf 107214866432044))) (node (node (node (lf 1188972292462395396) (lf 900818891721572376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458745999) (lf 5239505895649074839560) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 127553684439066) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 10671546503) (lf 864793387331960876) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 7305757404690416893960) (lf 16711622825) (lf 16711622825)) (node (lf 8657838173) (lf 8117306067439661121562) (lf 8657838173) (lf 8657838173)) (lf 3375401)) (node (node (lf 52228882882575) (lf 9127223304) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744801) (lf 8781343810401557757964) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608659657) (lf 882795692287361060) (lf 128108608659657) (lf 128108608659657)) (lf 3375481)) (node (node (lf 125906229436579) (lf 1112496870838009888) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 6051225688587089690638) (lf 6376005711) (lf 6376005711)) (node (lf 16443547829) (lf 8781695123058330501190) (lf 16443547829) (lf 16443547829)) (lf 1144021520621748288)))) (node (node (node (node (lf 1106053) (lf 1144050657881211000) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1071946878650048548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 738668409583337486) (lf 14295916691) (lf 14295916691)) (lf 1153058410315186360)) (node (node (lf 1206980094170578948) (lf 837755296490553372) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1482805) (lf 7305550239107557474312) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 130852890460196) (lf 139103322218709) (lf 139103322218709)) (lf 141303956119745)) (node (node (lf 85232590957988797898440714) (lf 954873084245606452) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738221977629) (lf 1152996279988125704) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 1071941381092147226) (lf 15504023779) (lf 15504023779)) (lf 3375425)) (node (node (lf 8191210140627843072142) (lf 1112516660705427468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940565910645915652) (lf 7231970430594467725324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8523735143) (lf 9445804912619148918820) (lf 8523735143) (lf 8523735143)) (lf 117660831580246))) (node (node (node (lf 4630618117) (lf 92368640770088) (lf 4630618117) (lf 4630618117)) (node (lf 12416524425) (lf 1071964471440556100) (lf 12416524425) (lf 12416524425)) (node (lf 1761367) (lf 9445615749340171108366) (lf 1761367) (lf 1761367)) (lf 16980598973)) (node (node (lf 113811198713999) (lf 8265006121918684200988) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515671) (lf 127552476479496) (lf 1515671) (lf 1515671)) (node (lf 140202833862875) (lf 140750642741316) (lf 140202833862875) (lf 140202833862875)) (lf 3293449)) (node (node (lf 33537319477261) (lf 9372081002112122585152) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971869) (lf 7231763265011608305676) (lf 139100905971869) (lf 139100905971869)) (node (lf 9003056068993060733092) (lf 7231970441589584003104) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195211)) (node (node (lf 123705863954577) (lf 12616958003) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466154191170060422) (lf 9445624755439914237964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 202318730346600) (lf 9445624786226239815748) (lf 202318730346600) (lf 202318730346600)) (lf 878307490923020316))) (node (node (node (lf 9597689991) (lf 1008922874427998292) (lf 9597689991) (lf 9597689991)) (node (lf 1564847) (lf 1044956067815817308) (lf 1564847) (lf 1564847)) (node (lf 6510272537) (lf 9445732842930482954254) (lf 6510272537) (lf 6510272537)) (lf 141304358887647)) (node (node (lf 720655664502898824) (lf 1008916278297755678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825541145) (lf 8117288043145546956808) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 127558247841886) (lf 1843297) (lf 1843297)) (lf 3162395)) (node (node (lf 8117414157133615939724) (lf 9371954913417183887446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226783) (lf 122055186694156) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8191345248612301635616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244383)) (node (node (lf 1859747) (lf 16577839214) (lf 1859747) (lf 1859747)) (node (lf 1695939) (lf 84671925010446) (lf 1695939) (lf 1695939)) (node (lf 8121131093) (lf 990900775847329862) (lf 8121131093) (lf 8121131093)) (lf 109964250431534))) (node (node (node (lf 110511187370119) (lf 1008916277895102488) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953395345) (lf 6051162634893771505672) (lf 12953395345) (lf 12953395345)) (node (lf 14967070931) (lf 103364830920736) (lf 14967070931) (lf 14967070931)) (lf 8658083937)) (node (node (lf 1253401) (lf 1144019866924613676) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 7305793433487435923464) (lf 12685107355) (lf 12685107355)) (node (lf 70925010313249) (lf 8560136011600552755226) (lf 70925010313249) (lf 70925010313249)) (lf 3440943)) (node (node (lf 88521357615247) (lf 738665109102297096) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197728417) (lf 7231844329804901122060) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835899561) (lf 9445615761434799013924) (lf 136904835899561) (lf 136904835899561)) (lf 3539321)) (node (node (lf 810740302977712260) (lf 990879885126164512) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449731143) (lf 693632413309550606) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 1044956066809086032) (lf 974951) (lf 974951)) (lf 123158725681248)))) (node (node (node (node (lf 1204359) (lf 1008889889079164952) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 891816088298897468) (lf 57728185999397) (lf 57728185999397)) (node (lf 8043744303020015894674) (lf 9445471634152094990350) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599003)) (node (node (lf 918820095555379332) (lf 1144000075715149852) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 846777897163571364) (lf 8559928836122088685576) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298167940976811344076) (lf 12617121852) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1157563659344150720)) (node (node (lf 837756402579759250) (lf 8265006138411358617658) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661785629) (lf 9445723832432693313544) (lf 33538661785629) (lf 33538661785629)) (node (lf 57731139018789) (lf 8781641055673546145818) (lf 57731139018789) (lf 57731139018789)) (lf 3178821)) (node (node (lf 53328528793629) (lf 1153019920293822476) (lf 53328528793629) (lf 53328528793629)) (node (lf 8412634141899923931268) (lf 7305793435686459179020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203773452463) (lf 8781532987974186729532) (lf 140203773452463) (lf 140203773452463)) (lf 136352529252472))) (node (node (node (lf 13221568645) (lf 109963243552820) (lf 13221568645) (lf 13221568645)) (node (lf 12483674274) (lf 135802974240838) (lf 12483674274) (lf 12483674274)) (node (lf 122609976631495) (lf 9445624756539425865742) (lf 122609976631495) (lf 122609976631495)) (lf 17249050845)) (node (node (lf 927837191354318991) (lf 8486511165991677591580) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564839) (lf 7231817306008113594376) (lf 1564839) (lf 1564839)) (node (lf 123710025097375) (lf 127556637229126) (lf 123710025097375) (lf 123710025097375)) (lf 3244301)) (node (node (lf 88521223397517) (lf 1144030867007455316) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 8190993956846249820172) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 882793493264105504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753)) (node (node (lf 123708011454621) (lf 16577511494) (lf 123708011454621) (lf 123708011454621)) (node (lf 128106595147913) (lf 1071933684510752780) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 1071964470836330564) (lf 2007267) (lf 2007267)) (lf 1116999920441557020))) (node (node (node (lf 10134610055) (lf 1144037460319125600) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 1112516666208354398) (lf 16040452263) (lf 16040452263)) (node (lf 8120868889) (lf 87971265249306) (lf 8120868889) (lf 8120868889)) (lf 9445881521099734106302)) (node (node (lf 945853788618670227) (lf 1026930677478359080) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953526453) (lf 9445453616455050592264) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 140753461313646) (lf 53332690051105) (lf 53332690051105)) (lf 3490079)) (node (node (lf 18144022454287) (lf 9372081019704308629600) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738356260897) (lf 5903651734897633214476) (lf 35738356260897) (lf 35738356260897)) (node (lf 57731273498665) (lf 8560289137286418513952) (lf 57731273498665) (lf 57731273498665)) (lf 3514795)) (node (node (lf 29140078370853) (lf 990876586591281178) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738501) (lf 107761669537806) (lf 14832738501) (lf 14832738501)) (node (lf 16980582645) (lf 1153030364848586822) (lf 16980582645) (lf 16980582645)) (lf 1026927929504596020))) (node (node (node (lf 110512261177481) (lf 9150539907251877609496) (lf 110512261177481) (lf 110512261177481)) (node (lf 12886327440) (lf 630578719991365640) (lf 12886327440) (lf 12886327440)) (node (lf 16846119067) (lf 120957017227296) (lf 16846119067) (lf 16846119067)) (lf 8658067553)) (node (node (lf 10330428900450345598984) (lf 1035945568885194796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029082) (lf 8560172030501967134728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010214945) (lf 8191237158922709663770) (lf 70925010214945) (lf 70925010214945)) (lf 3424565)) (node (node (lf 105014166282383) (lf 1112516660436992008) (lf 105014166282383) (lf 105014166282383)) (node (lf 17248559265) (lf 8191075021639542636556) (lf 17248559265) (lf 17248559265)) (node (lf 1117020815994978472) (lf 8781541981979301953572) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539325)) (node (node (lf 1026919682161262724) (lf 1112516662047604768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731087) (lf 8781343811501069385742) (lf 7449731087) (lf 7449731087)) (node (lf 2023655) (lf 1071978764487606352) (lf 2023655) (lf 2023655)) (lf 138551888470140))))) (node (node (node (node (node (lf 155653) (lf 1144037459110920203) (lf 155653) (lf 155653)) (node (lf 11342766243) (lf 846766893926080548) (lf 11342766243) (lf 11342766243)) (node (lf 14966972559) (lf 720654011073822734) (lf 14966972559) (lf 14966972559)) (node (lf 113643749955258445950943288) (lf 8781650099156684619868) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7379454317793297612932) (lf 8264852999531353325596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 483379) (lf 9445363544462503018504) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 103365099356196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304359002361)) (node (node (lf 101165808427158) (lf 9371954891426951331886) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311931) (lf 8560181037701221892104) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 8191246166121964421146) (lf 140752589668572) (lf 140752589668572)) (lf 3424567)) (node (node (lf 122606218076303) (lf 1112477078286237708) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 7231862344203410636812) (lf 1630403) (lf 1630403)) (node (lf 2064588) (lf 1071946878650286116) (lf 2064588) (lf 2064588)) (lf 107213659177000))) (node (node (node (lf 1597603) (lf 1008892088102420508) (lf 1597603) (lf 1597603)) (node (lf 11342766217) (lf 1112519962461585468) (lf 11342766217) (lf 11342766217)) (node (lf 134705007206597) (lf 8781496933888400261134) (lf 134705007206597) (lf 134705007206597)) (lf 2072701)) (node (node (lf 9961448981879698046982) (lf 900818891990007836) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516153) (lf 90169080578056) (lf 516153) (lf 516153)) (node (lf 53332690034719) (lf 140750105870396) (lf 53332690034719) (lf 53332690034719)) (lf 3514795)) (node (node (lf 1286173) (lf 1008916280579457088) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 9445777875628221857800) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 6936714450018637217824) (lf 15638241477) (lf 15638241477)) (lf 3342661)) (node (node (lf 10625756950164884652056) (lf 846754799298174990) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736546106338197510) (lf 8781532961585907662860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139654017433774) (lf 8781641074365243818044) (lf 139654017433774) (lf 139654017433774)) (lf 954870333587488792))) (node (node (node (lf 1006706695) (lf 116561655496788) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 135804584968272) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108003719927611542) (lf 1152999578523009038) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980353213)) (node (node (lf 88520417992841) (lf 9150611967044938924060) (lf 88520417992841) (lf 88520417992841)) (node (lf 9076653869361316282518) (lf 8559982879317617229832) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699579551) (lf 15570108496) (lf 140202699579551) (lf 140202699579551)) (lf 3211535)) (node (node (lf 121508719730843) (lf 1135030264822464608) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 87970325725196) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 9445615759235775758368) (lf 128108608413863) (lf 128108608413863)) (lf 3178845)) (node (node (lf 8265006124671624741008) (lf 14764925020) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127556839325832) (lf 9445723834631716569100) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056419) (lf 9445723865418042146884) (lf 2056419) (lf 2056419)) (lf 1035935127954047016))) (node (node (node (lf 7305658333200028598407) (lf 8264843990133075312664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226767) (lf 1153057309863182440) (lf 12819226767) (lf 12819226767)) (node (lf 6376104027) (lf 10335420442) (lf 6376104027) (lf 6376104027)) (lf 70927023841401)) (node (node (lf 10671562903) (lf 864790088797028396) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 8781388844198808289288) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 6936714446720102334490) (lf 53332689952801) (lf 53332689952801)) (lf 3326241)) (node (node (lf 52229017165839) (lf 135804450734131) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575613) (lf 8117261023746805940236) (lf 12953575613) (lf 12953575613)) (node (lf 7047258153) (lf 7231970443788607258660) (lf 7047258153) (lf 7047258153)) (lf 3441009)) (node (node (lf 88255274414891845003001860) (lf 846764694902824992) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679501) (lf 127552879132686) (lf 1679501) (lf 1679501)) (node (lf 16980549845) (lf 8560289158177139441734) (lf 16980549845) (lf 16980549845)) (lf 1008913531800387648)))) (node (node (node (node (lf 548871) (lf 1117019164512288870) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 990882084149420068) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 8781370833098833657870) (lf 184724396580942) (lf 184724396580942)) (node (lf 9445854497302812360888) (lf 9445804943405474496604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122891) (lf 8486258964412544385052) (lf 122891) (lf 122891)) (node (lf 1532083) (lf 6051171642093026263048) (lf 1532083) (lf 1532083)) (node (lf 123709890978005) (lf 120957285662756) (lf 123709890978005) (lf 123709890978005)) (lf 141304224751841)) (node (node (lf 85231410240267290920763402) (lf 8265006135112823734324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064438813) (lf 999873890375827464) (lf 33539064438813) (lf 33539064438813)) (node (lf 140752589652128) (lf 990876586591518746) (lf 140752589652128) (lf 140752589652128)) (lf 3326265)) (node (node (lf 8191075032088930599054) (lf 1112496869495832588) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459221260487139394) (lf 8191093036038052151308) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960551) (lf 9445723847825856102436) (lf 7449960551) (lf 7449960551)) (lf 107215269789760))) (node (node (node (lf 2483101701) (lf 86871082631198) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 1112516664463523908) (lf 15637749925) (lf 15637749925)) (node (lf 134154714497220) (lf 8191237152325639897102) (lf 134154714497220) (lf 134154714497220)) (lf 141304224768221)) (node (node (lf 87420906365063) (lf 9371756723147742019612) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515699) (lf 9127460872) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 122058944790596) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211529)) (node (node (lf 33537051025421) (lf 9371954901322555981888) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 5903597691702104670220) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547845) (lf 8191093047033168429088) (lf 16443547845) (lf 16443547845)) (lf 3260743)) (node (node (lf 106113677910173) (lf 10738393120) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489772093634) (lf 8191246158425383026700) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449944145) (lf 8191246189211708604484) (lf 7449944145) (lf 7449944145)) (lf 878294296783290396))) (node (node (node (lf 1543626759) (lf 136352864796792) (lf 1543626759) (lf 1543626759)) (node (lf 1360121175480778766) (lf 135805658841168) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8120885333) (lf 9445723835731228196878) (lf 8120885333) (lf 8120885333)) (lf 115457138711704186634747966)) (node (node (lf 9731940489) (lf 9372080982320913285148) (lf 9731940489) (lf 9731940489)) (node (lf 4362543145) (lf 7231844327605877866504) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 127558113624156) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391763)) (node (node (lf 121508719730829) (lf 9150548947436481200212) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 108861046964236) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 999887084515360800) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342685)) (node (node (lf 1351843) (lf 15972810803) (lf 1351843) (lf 1351843)) (node (lf 1695949) (lf 8781695091172493295628) (lf 1695949) (lf 1695949)) (node (lf 9224480056518695862450) (lf 8781695121958818873412) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 107215269134380))) (node (node (node (lf 9740061028098481635332) (lf 8265006119719660945432) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953444521) (lf 76974940848136) (lf 12953444521) (lf 12953444521)) (node (lf 14832853203) (lf 130852219371546) (lf 14832853203) (lf 14832853203)) (lf 8658083961)) (node (node (lf 14429708439) (lf 1135009369000722476) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 8117414143935113560072) (lf 16711622809) (lf 16711622809)) (node (lf 6510321697) (lf 8191093043734633545754) (lf 6510321697) (lf 6510321697)) (lf 3408169)) (node (node (lf 52231030431759) (lf 1112473779482869768) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953559225) (lf 9445426597056309575692) (lf 12953559225) (lf 12953559225)) (node (lf 128108608659625) (lf 8117450188125295378468) (lf 128108608659625) (lf 128108608659625)) (lf 3408249)) (node (node (lf 125906229469349) (lf 1112497970349654048) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449747535) (lf 6936669404126758780942) (lf 7449747535) (lf 7449747535)) (node (lf 16443416757) (lf 9445777909713082318918) (lf 16443416757) (lf 16443416757)) (lf 116561655914580)))) (node (node (node (node (lf 1204357) (lf 702645114417414168) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1071946879254511652) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 8117306060842591354894) (lf 14698602707) (lf 14698602707)) (lf 2056315)) (node (node (lf 1206988890263601156) (lf 864776894657429532) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 639585919246123016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218701) (lf 140748495257636) (lf 139103322218701) (lf 139103322218701)) (lf 1157564759124410560)) (node (node (lf 102815008792731) (lf 1008916279774150708) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 8191345235418162102280) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1153006175592775706) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 1318945) (lf 1071933684510515212) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8117414146134136815628) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927727) (lf 7305793462074738245692) (lf 7449927727) (lf 7449927727)) (lf 123158389719136))) (node (node (node (lf 4630814725) (lf 109962438246440) (lf 4630814725) (lf 4630814725)) (node (lf 15637881001) (lf 1112519962998456388) (lf 15637881001) (lf 15637881001)) (node (lf 5839151175) (lf 8117459183229922230286) (lf 5839151175) (lf 5839151175)) (lf 17249050869)) (node (node (lf 783713206245908614) (lf 9371810766343270563868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2023609) (lf 130851011411976) (lf 2023609) (lf 2023609)) (node (lf 140202833862871) (lf 13288210502) (lf 140202833862871) (lf 140202833862871)) (lf 3326217)) (node (node (lf 51129505521677) (lf 1008922878186094676) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730676) (lf 7305550241306580729868) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 8117414157129253093408) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 106113677893785) (lf 13154803780) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486466157489704943750) (lf 990868890010124300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007733) (lf 990899676335702084) (lf 1007733) (lf 1007733)) (lf 954870333855924252))) (node (node (node (lf 10134560903) (lf 1035945571703898198) (lf 10134560903) (lf 10134560903)) (node (lf 1433743) (lf 1112516666074136668) (lf 1433743) (lf 1433743)) (node (lf 8120885273) (lf 8781695092272004923406) (lf 8120885273) (lf 8120885273)) (lf 141304358887615)) (node (node (lf 10109185075051814371347) (lf 9371954882630858309662) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 8120639529) (lf 8191075019440519381000) (lf 8120639529) (lf 8120639529)) (node (lf 6510338141) (lf 130856782774366) (lf 6510338141) (lf 6510338141)) (lf 3195163)) (node (node (lf 990895282651873420) (lf 9150621006130030886998) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 127552744914956) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8560280130087163756576) (lf 1908841) (lf 1908841)) (lf 3277151)) (node (node (lf 1351717) (lf 720660606197432346) (lf 1351717) (lf 1351717)) (node (lf 1794255) (lf 87970459942926) (lf 1794255) (lf 1794255)) (node (lf 8121131061) (lf 999907975236288582) (lf 8121131061) (lf 8121131061)) (lf 878304193998700596))) (node (node (node (lf 110511187370117) (lf 1117002668952191000) (lf 110511187370117) (lf 110511187370117)) (node (lf 105564794585232) (lf 6936606350433440595976) (lf 105564794585232) (lf 105564794585232)) (node (lf 16846151899) (lf 107762877497376) (lf 16846151899) (lf 16846151899)) (lf 8658083905)) (node (node (lf 1677910025) (lf 116561655005228) (lf 1677910025) (lf 1677910025)) (node (lf 16845873339) (lf 882780299124572168) (lf 16845873339) (lf 16845873339)) (node (lf 8657838161) (lf 7305793443383040573466) (lf 8657838161) (lf 8657838161)) (lf 3457327)) (node (node (lf 122606352326811) (lf 1112479277041090568) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526433) (lf 7305631306099873546252) (lf 12953526433) (lf 12953526433)) (node (lf 1117020816129425576) (lf 891802891542118436) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3187075)) (node (node (lf 1026919682362613922) (lf 1112510064977739808) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302181903) (lf 8117261024846317568014) (lf 5302181903) (lf 5302181903)) (node (lf 974935) (lf 1071977664975962192) (lf 974935) (lf 974935)) (lf 125357748936804)))) (node (node (node (node (lf 1335431) (lf 711654512695427100) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 990895278289027123) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 7231970431693979353102) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 112159850864772) (lf 6641611578635998052380) (lf 112159850864772) (lf 112159850864772)) (node (lf 9002857885867424759972) (lf 8781289765007005958152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8265136760400524181660) (lf 120958896275516) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162371)) (node (node (lf 981871590655615122) (lf 9298023806540972556346) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570810925) (lf 8560289124092278980616) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241507) (lf 9445723842328297963546) (lf 15638241507) (lf 15638241507)) (lf 3195205)) (node (node (lf 35736342749209) (lf 1153057303689166860) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670172895966150788) (lf 882782498147827724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773255855) (lf 8117459208518689669180) (lf 140203773255855) (lf 140203773255855)) (lf 138551552508028))) (node (node (node (lf 11074117765) (lf 109964048859200) (lf 11074117765) (lf 11074117765)) (node (lf 1425570) (lf 1112510067527876678) (lf 1425570) (lf 1425570)) (node (lf 122609976631447) (lf 990869989521752078) (lf 122609976631447) (lf 122609976631447)) (lf 17249050813)) (node (node (lf 927837191354310790) (lf 9150593952646429409308) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564823) (lf 7305604282303086018568) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 130855172161606) (lf 140202699612375) (lf 140202699612375)) (lf 3260685)) (node (node (lf 103914654638235) (lf 1008923977697722454) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592303) (lf 8559928838321111941132) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777123) (lf 8117450185926272122912) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)) (node (node (lf 123708011454609) (lf 655411) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595131529) (lf 1152998479011381260) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007251) (lf 1153029265336959044) (lf 2007251) (lf 2007251)) (lf 107213658357800))) (node (node (node (lf 11208351879) (lf 1144039659342381156) (lf 11208351879) (lf 11208351879)) (node (lf 12819226767) (lf 1112519964743286878) (lf 12819226767) (lf 12819226767)) (node (lf 8120967193) (lf 90170288537626) (lf 8120967193) (lf 8120967193)) (lf 9445881521099733975230)) (node (node (lf 2080579607) (lf 1035937876733116456) (lf 2080579607) (lf 2080579607)) (node (lf 12416622761) (lf 7231862342004387381256) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 6051252716781923729434) (lf 6510338129) (lf 6510338129)) (lf 3178785)) (node (node (lf 52229017165851) (lf 9372081032898448162936) (lf 52229017165851) (lf 52229017165851)) (node (lf 70922862567457) (lf 6051225687487578062860) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121032807) (lf 9445732852826087604256) (lf 8121032807) (lf 8121032807)) (lf 3359079)) (node (node (lf 55528357437477) (lf 1112516661644951578) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679557) (lf 108861181181966) (lf 1679557) (lf 1679557)) (node (lf 16712114405) (lf 8191345269503022563398) (lf 16712114405) (lf 16712114405)) (lf 878307492936286266))) (node (node (node (lf 110512261243017) (lf 8265105198911463276568) (lf 110512261243017) (lf 110512261243017)) (node (lf 105564794585232) (lf 8117197971152999383048) (lf 105564794585232) (lf 105564794585232)) (node (lf 9224371956933029675162) (lf 122056528871456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067521)) (node (node (lf 88520954929289) (lf 1117015860944044076) (lf 88520954929289) (lf 88520954929289)) (node (lf 1548349) (lf 8781532959386884407304) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 8560172040397571784730) (lf 141302345490653) (lf 141302345490653)) (lf 3506485)) (node (node (lf 122606352326799) (lf 1071931485487259656) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933595545760) (lf 8560009903114404757516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980418765) (lf 9445624768634053771300) (lf 16980418765) (lf 16980418765)) (lf 3359103)) (node (node (lf 1026919682362613892) (lf 1071944679626792992) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14966972615) (lf 9445426598155821203470) (lf 14966972615) (lf 14966972615)) (node (lf 2023639) (lf 1153043558988234832) (lf 2023639) (lf 2023639)) (lf 139651400097918))))) (node (node (node (node (node (lf 548869) (lf 1144037463741677664) (lf 548869) (lf 548869)) (node (lf 11745435815) (lf 1112496871106445348) (lf 11745435815) (lf 11745435815)) (node (lf 16040714383) (lf 8117288046444081840142) (lf 16040714383) (lf 16040714383)) (node (lf 141303956283625) (lf 9445732885811436437596) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7379454317793767399558) (lf 9371657643955939688476) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 417827) (lf 78074452492296) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 107763145932836) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304359002337)) (node (node (lf 101165338640520) (lf 7084387492795500675124) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504365) (lf 8781541966586139164680) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709958095008) (lf 8560181047596826542106) (lf 123709958095008) (lf 123709958095008)) (lf 3473719)) (node (node (lf 122606218043535) (lf 1112479277309526028) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728707) (lf 7305649320498383061004) (lf 1728707) (lf 1728707)) (node (lf 16913301708) (lf 1153011673150914596) (lf 16913301708) (lf 16913301708)) (lf 13087408172))) (node (node (node (lf 873787397950718084) (lf 1026906486611935260) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637749927) (lf 1112497972765573188) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269653364932) (lf 7305793436785970806798) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70926889361469)) (node (node (lf 9961593097067773902854) (lf 8412526031313100505116) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 974905) (lf 103363220307976) (lf 974905) (lf 974905)) (node (lf 69825498701911) (lf 108864805060676) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 18143888236557) (lf 8265096213702441074752) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472891) (lf 9445804897225986129928) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638241445) (lf 7231862355198526914592) (lf 15638241445) (lf 15638241445)) (lf 3162439)) (node (node (lf 10625756967207516225564) (lf 1153057303823384590) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98531217821735768159698950) (lf 9445615748240659480588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712428351662) (lf 8781695117560772362300) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 963877532842246168))) (node (node (node (lf 1543577607) (lf 117661167124566) (lf 1543577607) (lf 1543577607)) (node (lf 164930771066916) (lf 127550328799283) (lf 164930771066916) (lf 164930771066916)) (node (lf 1108007568553853078) (lf 8191345238716696985614) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513900345000124)) (node (node (lf 9731956873) (lf 9150620974244193681436) (lf 9731956873) (lf 9731956873)) (node (lf 4362543157) (lf 8781343808202534502408) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 15972810832) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244303)) (node (node (lf 103914654638221) (lf 1117018065336205412) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 90169349013516) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 8560181050895361425440) (lf 131407143526599) (lf 131407143526599)) (lf 3195229)) (node (node (lf 8265006124671490523280) (lf 15570108467) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127556839309448) (lf 8560289126291302236172) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056403) (lf 8560289157077627813956) (lf 2056403) (lf 2056403)) (lf 1116999921246863400))) (node (node (node (lf 1122313) (lf 8412417942723020161048) (lf 1122313) (lf 1122313)) (node (lf 16040452239) (lf 1153052355081388083) (lf 16040452239) (lf 16040452239)) (node (lf 6241869851) (lf 120956614574106) (lf 6241869851) (lf 6241869851)) (lf 8658083965)) (node (node (lf 14429659287) (lf 1135006070465789996) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 9445471630853560107016) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 7231862351899992031258) (lf 70925010329633) (lf 70925010329633)) (lf 3227941)) (node (node (lf 52231030448159) (lf 1112466082901360648) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953575585) (lf 8191048000041778364428) (lf 12953575585) (lf 12953575585)) (node (lf 66527500738601) (lf 8117414159328276348964) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 882793492458659872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695823) (lf 130851414065166) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 8781650087062056714310) (lf 16980549813) (lf 16980549813)) (lf 1035935129564659776)))) (node (node (node (node (lf 548883) (lf 1135033563021803622) (lf 548883) (lf 548883)) (node (lf 11745419399) (lf 1044925280483172388) (lf 11745419399) (lf 11745419399)) (node (lf 14430150867) (lf 9445453619753585475598) (lf 14430150867) (lf 14430150867)) (node (lf 1153058410315284664) (lf 9445777922907221852254) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 221195) (lf 9150341751067296202780) (lf 221195) (lf 221195)) (node (lf 1466531) (lf 6936615357632695353352) (lf 1466531) (lf 1466531)) (node (lf 139103322218715) (lf 122056797306916) (lf 139103322218715) (lf 139103322218715)) (lf 141304224751809)) (node (node (lf 85232590831888008332066826) (lf 9298023803242437673012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860077) (lf 1044909887320621064) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 999883785980477466) (lf 6913040483) (lf 6913040483)) (lf 3309885)) (node (node (lf 8191210140627843104918) (lf 135799081926668) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463387459588) (lf 8781388846397831544844) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8523735147) (lf 8781650068370359042084) (lf 8523735147) (lf 8523735147)) (lf 13423370384))) (node (node (node (lf 4630585349) (lf 1008893187614048286) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1071964470836232243) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364932) (lf 8560172033800502018062) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224768189)) (node (node (lf 96216999387271) (lf 7084387479601361141788) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564857) (lf 120955406614536) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 127556503011396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227913)) (node (node (lf 51129237069837) (lf 9298276011418640646208) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 6051171644292049518604) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547813) (lf 8781388857392947822624) (lf 16443547813) (lf 16443547813)) (lf 3342663)) (node (node (lf 106113677910169) (lf 16577200160) (lf 106113677910169) (lf 106113677910169)) (node (lf 7896134315035445444742) (lf 8560181039900245147660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8657952849) (lf 8560181070686570725444) (lf 8657952849) (lf 8657952849)) (lf 878300893853155356))) (node (node (node (lf 2617368583) (lf 138551888052348) (lf 2617368583) (lf 2617368583)) (node (lf 1360147564766552102) (lf 140746078945331) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 5839167513) (lf 8560289127390813863950) (lf 5839167513) (lf 5839167513)) (lf 115457138711704186634616894)) (node (node (lf 10805715085) (lf 1144001175226777630) (lf 10805715085) (lf 10805715085)) (node (lf 4362543129) (lf 7305631303900850290696) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 130856648556636) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3424531)) (node (node (lf 990879889489084556) (lf 9150593983432754987092) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325087) (lf 9395896332) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 1044923081460154400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162463)) (node (node (lf 15235063971) (lf 15973376110) (lf 15235063971) (lf 15235063971)) (node (lf 1679555) (lf 9445777877827245113356) (lf 1679555) (lf 1679555)) (node (lf 8389599349) (lf 9445777908613570691140) (lf 8389599349) (lf 8389599349)) (lf 13423370284))) (node (node (node (lf 1188972293469052934) (lf 954873082366558232) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745435793) (lf 5682227753418909384712) (lf 11745435793) (lf 11745435793)) (node (lf 16846135515) (lf 140747824168986) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 14429642887) (lf 1144016568389681196) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 8560136001704948105224) (lf 1531963) (lf 1531963)) (node (lf 70925010313297) (lf 7231970438291049119770) (lf 70925010313297) (lf 70925010313297)) (lf 3391789)) (node (node (lf 86441664369572614550798358) (lf 720650710592782344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953559201) (lf 6051252709085342334988) (lf 12953559201) (lf 12953559201)) (node (lf 128108608430249) (lf 8191237164420267802660) (lf 128108608430249) (lf 128108608430249)) (lf 3424633)) (node (node (lf 125905424130181) (lf 87966299349024) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436465167) (lf 7231817309306648477710) (lf 5436465167) (lf 5436465167)) (node (lf 991351) (lf 9445804931310846591046) (lf 991351) (lf 991351)) (lf 117661167542358)))) (node (node (node (node (lf 1335429) (lf 83572547747864) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1112519960850972708) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 8191093037137563779086) (lf 14430134419) (lf 14430134419)) (lf 8523849851)) (node (node (lf 9887652997285959254020) (lf 1008892084880769052) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11363716799950966136882) (lf 8117206978352254140424) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218653) (lf 107764756545596) (lf 139103322218653) (lf 139103322218653)) (lf 1157564759124213952)) (node (node (lf 120409073885339) (lf 9298167918430513791028) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738221912093) (lf 8560280116893024223240) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504007331) (lf 8191345245313766752282) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 18144022470681) (lf 1071933685114978316) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670172896167502018) (lf 8560136003903971360780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523735087) (lf 8117450201319434911804) (lf 8523735087) (lf 8523735087)) (lf 125357412974692))) (node (node (node (lf 9463472261) (lf 98965710602284) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 1153057307447263300) (lf 15637749897) (lf 15637749897)) (node (lf 6376054855) (lf 8191246159524894654478) (lf 6376054855) (lf 6376054855)) (lf 141304224719069)) (node (node (lf 927828394321764486) (lf 1117002669220626460) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1466535) (lf 140746616209416) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 120959567364166) (lf 123710025162911) (lf 123710025162911)) (lf 3178765)) (node (node (lf 51131384602653) (lf 1035944475950366804) (lf 51131384602653) (lf 51131384602653)) (node (lf 1135012671898730652) (lf 639588118269378572) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 61029942616135) (lf 8560136014899087638560) (lf 61029942616135) (lf 61029942616135)) (lf 3211601)) (node (node (lf 106113677893777) (lf 16577495108) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147973) (lf 999876089399083020) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023669) (lf 999906875724660804) (lf 2023669) (lf 2023669)) (lf 963877533110681628))) (node (node (node (lf 11208302727) (lf 1035951069262037088) (lf 11208302727) (lf 11208302727)) (node (lf 1958063) (lf 1071977664975962163) (lf 1958063) (lf 1958063)) (node (lf 8120967253) (lf 9445777878926756741134) (lf 8120967253) (lf 8120967253)) (lf 140203773386943)) (node (node (lf 10403111059) (lf 954873083440300072) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 8560009900915381501960) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 130857453863016) (lf 53332690051153) (lf 53332690051153)) (lf 3277083)) (node (node (lf 990895282853224588) (lf 9298276029010826690656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 130851279847436) (lf 17114325151) (lf 17114325151)) (node (lf 7047274597) (lf 8781641058972081029152) (lf 7047274597) (lf 7047274597)) (lf 3318163)) (node (node (lf 55528088969251) (lf 738675004706947098) (lf 55528088969251) (lf 55528088969251)) (node (lf 1794243) (lf 90169483231246) (lf 1794243) (lf 1794243)) (node (lf 8389566517) (lf 1044943972181082182) (lf 8389566517) (lf 8389566517)) (lf 878307492533633076))) (node (node (node (lf 92919001391241) (lf 7896161310237346398232) (lf 92919001391241) (lf 92919001391241)) (node (lf 12886327464) (lf 7231754255613330292744) (lf 12886327464) (lf 12886327464)) (node (lf 14967070875) (lf 108862389141536) (lf 14967070875) (lf 14967070875)) (lf 8658067577)) (node (node (lf 2214797321) (lf 123158724870188) (lf 2214797321) (lf 2214797321)) (node (lf 12819325083) (lf 8117450172732132589576) (lf 12819325083) (lf 12819325083)) (node (lf 6510223393) (lf 882790194729222170) (lf 6510223393) (lf 6510223393)) (lf 3506479)) (node (node (lf 88521357582479) (lf 1112496869227397128) (lf 88521357582479) (lf 88521357582479)) (node (lf 17248559289) (lf 720652911562194956) (lf 17248559289) (lf 17248559289)) (node (lf 1049465172316979368) (lf 8117459195324550135844) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 1044923081459916832) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7449862223) (lf 8191048001141289992206) (lf 7449862223) (lf 7449862223)) (node (lf 2040055) (lf 1153042459476590672) (lf 2040055) (lf 2040055)) (lf 126457260564582)))) (node (node (node (node (lf 1597575) (lf 85771571003420) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440740) (lf 1112510066856788028) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 51132995625029) (lf 7305757407988951777294) (lf 51132995625029) (lf 51132995625029)) (lf 17114816731)) (node (node (lf 112160656195725) (lf 8264925057125391384604) (lf 112160656195725) (lf 112160656195725)) (node (lf 1098981675520925874) (lf 9445372551661757775880) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9298167940976811278492) (lf 122058407919676) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3195139)) (node (node (lf 981886983952629915) (lf 9298167921729048674362) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899919622172) (lf 8781650052977196253192) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789637) (lf 8560289133987883630618) (lf 15369789637) (lf 15369789637)) (lf 3227973)) (node (node (lf 53328528793625) (lf 9529876494) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 8117450174931155845132) (lf 1630279) (lf 1630279)) (node (lf 139654017630414) (lf 8560181066288524214332) (lf 139654017630414) (lf 139654017630414)) (lf 139651064135806))) (node (node (node (lf 13221601413) (lf 1008911879311720512) (lf 13221601413) (lf 13221601413)) (node (lf 1523886) (lf 1112516664597741638) (lf 1523886) (lf 1523886)) (node (lf 122609976533143) (lf 999877188910710798) (lf 122609976533143) (lf 122609976533143)) (lf 141304224522429)) (node (node (lf 79724190736521) (lf 9298167905236374257692) (lf 79724190736521) (lf 79724190736521)) (node (lf 2023615) (lf 693629114774667272) (lf 2023615) (lf 2023615)) (node (lf 122610245099679) (lf 140750776959046) (lf 122610245099679) (lf 122610245099679)) (lf 3293453)) (node (node (lf 121506840682651) (lf 1117010368754810966) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592287) (lf 8781289767206029213708) (lf 4362592287) (lf 4362592287)) (node (lf 128108608643271) (lf 8191237162221244547104) (lf 128108608643271) (lf 128108608643271)) (lf 3211609)) (node (node (lf 7084274890716363292816) (lf 974928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 127556839325892) (lf 8191345237617185357836) (lf 127556839325892) (lf 127556839325892)) (node (lf 2056439) (lf 8191345268403510935620) (lf 2056439) (lf 2056439)) (lf 878300894658461736))) (node (node (node (lf 13355835527) (lf 1144050654458658936) (lf 13355835527) (lf 13355835527)) (node (lf 16040583343) (lf 1071984262045827123) (lf 16040583343) (lf 16040583343)) (node (lf 1549291054145634328) (lf 103364428267546) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445881518900173848766)) (node (node (lf 5838675991) (lf 1117002670025932840) (lf 5838675991) (lf 5838675991)) (node (lf 12416622745) (lf 738665111048454152) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 6936696432321592819738) (lf 8657838175) (lf 8657838175)) (lf 3211553)) (node (node (lf 18144022421519) (lf 135798813253640) (lf 18144022421519) (lf 18144022421519)) (node (lf 11806492703664705601592) (lf 6936669403027247153164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274537) (lf 8781695102167609573408) (lf 7047274537) (lf 7047274537)) (lf 3539303)) (node (node (lf 55528894308389) (lf 1071941381091909658) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931085) (lf 9530114062) (lf 13758931085) (lf 13758931085)) (node (lf 16712114389) (lf 8560280150977884684358) (lf 16712114389) (lf 16712114389)) (lf 109964250529850))) (node (node (node (lf 6198790635083801870468) (lf 9150548914451132366872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12886278288) (lf 8190984947447971807240) (lf 12886278288) (lf 12886278288)) (node (lf 1810525) (lf 127554087092256) (lf 1810525) (lf 1810525)) (lf 8658034785)) (node (node (lf 101715631349897) (lf 1144037459110920236) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738222026805) (lf 9445615746041636225032) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 8781532969282489057306) (lf 123710025212065) (lf 123710025212065)) (lf 3522869)) (node (node (lf 122608365609119) (lf 1153057303420731400) (lf 122608365609119) (lf 122608365609119)) (node (lf 565315) (lf 8781370831999322030092) (lf 565315) (lf 565315)) (node (lf 16913301708) (lf 990882084149657636) (lf 16913301708) (lf 16913301708)) (lf 3383707)) (node (node (lf 3154452519) (lf 1071944680231256096) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 6051252710184853962766) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 1153049056546455632) (lf 2039929) (lf 2039929)) (lf 963886881576763476))))) (node (node (node (node (node (lf 155655) (lf 1035953271707844708) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 90165322604580) (lf 15503532199) (lf 15503532199)) (node (lf 1071978770998018190) (lf 8191075022739054264334) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303956185273) (lf 8781695135152958406748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7379454317793767399556) (lf 6641584557038233780252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 417811) (lf 5682236760618164142088) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 108862657576996) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304359002305)) (node (node (lf 101165808427144) (lf 8264979113515059462196) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064504349) (lf 9445624753240890982408) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 8781541976481743814682) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522871)) (node (node (lf 122608365592719) (lf 882782497342382092) (lf 122608365592719) (lf 122608365592719)) (node (lf 1859779) (lf 738667310071709708) (lf 1859779) (lf 1859779)) (node (lf 16913301708) (lf 8191345250811324891172) (lf 16913301708) (lf 16913301708)) (lf 107214061830190))) (node (node (node (lf 1089541) (lf 1116978479159509020) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 135802840023108) (lf 12416524453) (lf 12416524453)) (node (lf 120960574963908) (lf 882783597659455502) (lf 120960574963908) (lf 120960574963908)) (lf 14020102025499227619388)) (node (node (lf 9961593105863866925062) (lf 9150395794262824747036) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 974887) (lf 107761266884616) (lf 974887) (lf 974887)) (node (lf 53332690001951) (lf 13153992772) (lf 53332690001951) (lf 53332690001951)) (lf 3383707)) (node (node (lf 33537319477275) (lf 9150593972437638709312) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021045) (lf 78074720927756) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 738678305187987488) (lf 134705812644005) (lf 134705812644005)) (lf 3211591)) (node (node (lf 10625756967207516225560) (lf 10335182874) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 118211393167559) (lf 891789697402585100) (lf 118211393167559) (lf 118211393167559)) (node (lf 1144045712428351662) (lf 891820483728162884) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1008913529116033048))) (node (node (node (lf 2617319431) (lf 123158725263456) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 135805256138832) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 8560280120191559106574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2089087)) (node (node (lf 10805715087) (lf 9298275991627431346204) (lf 10805715087) (lf 10805715087)) (node (lf 3825639449) (lf 6051252706886319079432) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 17180917840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260687)) (node (node (lf 121506840682637) (lf 1117019164847833190) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 103363488743436) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 9445624766435030515744) (lf 131407143297191) (lf 131407143297191)) (lf 3244381)) (node (node (lf 1335331) (lf 15570231400) (lf 1335331) (lf 1335331)) (node (lf 745551) (lf 8781650055176219508748) (lf 745551) (lf 745551)) (node (lf 2056371) (lf 8781650085962545086532) (lf 2056371) (lf 2056371)) (lf 107214463729708))) (node (node (node (lf 1188963496369373188) (lf 109961363685400) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 1153057310265835630) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 122056126218266) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 14429642899) (lf 1144013269854748716) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 7231970428395444469768) (lf 12416524441) (lf 12416524441)) (node (lf 6510321745) (lf 738675006653104154) (lf 6510321745) (lf 6510321745)) (lf 3309861)) (node (node (lf 52228882915343) (lf 1112467182413004808) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559295) (lf 8559982881516640485388) (lf 17248559295) (lf 17248559295)) (node (lf 8121032745) (lf 7305793448880598712356) (lf 8121032745) (lf 8121032745)) (lf 3252619)) (node (node (lf 125905424130211) (lf 882793495881351200) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465223) (lf 140747018862606) (lf 5436465223) (lf 5436465223)) (node (lf 16443547861) (lf 9445732873716808532038) (lf 16443547861) (lf 16443547861)) (lf 1116999922857476160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040762276560998) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 1112516662316040228) (lf 15503581351) (lf 15503581351)) (node (lf 14698586323) (lf 7231862345302922264590) (lf 14698586323) (lf 14698586323)) (node (lf 1121531563521933496) (lf 9445804944504986124382) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1155085) (lf 810733698323677212) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 7231763262812585050120) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 127554355527716) (lf 139103053766813) (lf 139103053766813)) (lf 141304224555201)) (node (node (lf 85232590957989897477251082) (lf 9371810779537410097204) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977645) (lf 1071931485487497224) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 1044919782925271066) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 8191210140627843104910) (lf 1112510063635562508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459221259480481796) (lf 9445471633052583362572) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960495) (lf 9445732855025110859812) (lf 7449960495) (lf 7449960495)) (lf 116561319952468))) (node (node (node (lf 2483134469) (lf 1134993977180651550) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 1071964475467087940) (lf 128104447385737) (lf 128104447385737)) (node (lf 134155184283844) (lf 8781532962685419290638) (lf 134155184283844) (lf 134155184283844)) (lf 16980599005)) (node (node (lf 96217938927759) (lf 900825489059872796) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515687) (lf 122054918258696) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 130855037943876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681)) (node (node (lf 51131384569883) (lf 9372062987713613070400) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 6936615359831718608908) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369543845) (lf 9445471644047699640352) (lf 15369543845) (lf 15369543845)) (lf 3162443)) (node (node (lf 123705863954585) (lf 11006271524) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 8781541968785162420236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657903697) (lf 8781541999571487998020) (lf 8657903697) (lf 8657903697)) (lf 878304192388087836))) (node (node (node (lf 4764852231) (lf 139651399680126) (lf 4764852231) (lf 4764852231)) (node (lf 1433767) (lf 140754065293392) (lf 1433767) (lf 1433767)) (node (lf 8120967255) (lf 8781650056275731136526) (lf 8120967255) (lf 8120967255)) (lf 141304358985951)) (node (node (lf 10805715081) (lf 8265006123018195828766) (lf 10805715081) (lf 10805715081)) (node (lf 8120705081) (lf 720650712538939400) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 140752253354076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490073)) (node (node (lf 990895282853224602) (lf 9150593984532266614870) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 17114325179) (lf 120955675049996) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 1153009474127659040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211615)) (node (node (lf 1368227) (lf 15972884590) (lf 1368227) (lf 1368227)) (node (lf 1794253) (lf 9445804899425009385484) (lf 1794253) (lf 1794253)) (node (lf 8121131109) (lf 9445804930211334963268) (lf 8121131109) (lf 8121131109)) (lf 125357412614188))) (node (node (node (lf 1188972293469052932) (lf 963880281621315608) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953444497) (lf 5903588682303826657288) (lf 12953444497) (lf 12953444497)) (node (lf 14832853147) (lf 90170691190816) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 7895918115861830975622) (lf 1135012667535654956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819341499) (lf 8781496930589865377800) (lf 12819341499) (lf 12819341499)) (node (lf 53332555735073) (lf 8117414153830718210074) (lf 53332555735073) (lf 53332555735073)) (lf 3359023)) (node (node (lf 88521357615255) (lf 1112477078017802248) (lf 88521357615255) (lf 88521357615255)) (node (lf 17248559293) (lf 6936696424625011425292) (lf 17248559293) (lf 17248559293)) (node (lf 136904835899593) (lf 8781532974780047196196) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)) (node (node (lf 125906229436549) (lf 135800424103968) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 7305604285601620901902) (lf 6375989319) (lf 6375989319)) (node (lf 1040503) (lf 999920069864292432) (lf 1040503) (lf 1040503)) (lf 123158724870211)))) (node (node (node (node (lf 1597573) (lf 109961364504600) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 891816085010481203) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698569875) (lf 8781388847497343172622) (lf 14698569875) (lf 14698569875)) (lf 17114833147)) (node (node (lf 85771571798148) (lf 1035913683047645212) (lf 85771571798148) (lf 85771571798148)) (node (lf 103916265447589) (lf 8190993954647226564616) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053717661) (lf 108864268189756) (lf 139103053717661) (lf 139103053717661)) (lf 1157564758855778496)) (node (node (lf 120409073901723) (lf 9371954894725486215220) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723839311917) (lf 8781641045777941495816) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 8560280126788628873242) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 35736342749213) (lf 1112519959240359948) (lf 35736342749213) (lf 35736342749213)) (node (lf 7822338331541218279556) (lf 8781496932788888633356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826438291503) (lf 8560172059089269456956) (lf 69826438291503) (lf 69826438291503)) (lf 126456924602470))) (node (node (node (lf 11074084997) (lf 139647641436204) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 108859637760070) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839052823) (lf 8560181040999756775438) (lf 5839052823) (lf 5839052823)) (lf 141304224719037)) (node (node (lf 927837190414786694) (lf 1144024266984898588) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466519) (lf 6936669400828223897608) (lf 1466519) (lf 1466519)) (node (lf 140202833862863) (lf 122059079008326) (lf 140202833862863) (lf 140202833862863)) (lf 3195149)) (node (node (lf 51131384569869) (lf 1117009269243183188) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898681500) (lf 8117206980551277395980) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 57731273252903) (lf 8781496943784004911136) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 123705863938193) (lf 13288128563) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514274869385) (lf 1044912086343876620) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 1044942872669454404) (lf 2056437) (lf 2056437)) (lf 1026927927893983260))) (node (node (node (lf 13355786375) (lf 1117015862554853472) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 1112519964609069148) (lf 11745419407) (lf 11745419407)) (node (lf 6510256153) (lf 9445804900524521013262) (lf 6510256153) (lf 6510256153)) (lf 9445881521099734106334)) (node (node (lf 14161240211) (lf 1008916278968844328) (lf 14161240211) (lf 14161240211)) (node (lf 94300641436780481642561560) (lf 8781370829800298774536) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 70925010329693) (lf 140753058660456) (lf 70925010329693) (lf 70925010329693)) (lf 3440927)) (node (node (lf 1302559) (lf 9372063005305799114848) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 140746884644876) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 9445723845626832846880) (lf 66527500755045) (lf 66527500755045)) (lf 3342687)) (node (node (lf 29140078338083) (lf 135800021450778) (lf 29140078338083) (lf 29140078338083)) (node (lf 119860593524930) (lf 103363622961166) (lf 119860593524930) (lf 119860593524930)) (node (lf 7852433461) (lf 1071965570347958342) (lf 7852433461) (lf 7852433461)) (lf 109964250480692))) (node (node (node (lf 110511187435657) (lf 8265096191712208519192) (lf 110511187435657) (lf 110511187435657)) (node (lf 11678318736) (lf 7305541231908302716936) (lf 11678318736) (lf 11678318736)) (node (lf 14698569883) (lf 10738073632) (lf 14698569883) (lf 14698569883)) (lf 70926889590881)) (node (node (lf 3825410057) (lf 126457259802668) (lf 3825410057) (lf 3825410057)) (node (lf 16845856923) (lf 8191237149027105013768) (lf 16845856923) (lf 16845856923)) (node (lf 8657838113) (lf 8117450182627737239578) (lf 8657838113) (lf 8657838113)) (lf 3391797)) (node (node (lf 122606352326807) (lf 1112510063367127048) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197695649) (lf 8117288045344570212364) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129196200) (lf 8191246171619522560036) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 1044923082466983968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989263) (lf 8559982882616152113166) (lf 6375989263) (lf 6375989263)) (node (lf 2089207) (lf 1044957166320730192) (lf 2089207) (lf 2089207)) (lf 136352865214584)))) (node (node (node (node (lf 1335443) (lf 810733704497758236) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 1112516663926652988) (lf 11342766245) (lf 11342766245)) (node (lf 6241820741) (lf 8117414147233648443406) (lf 6241820741) (lf 6241820741)) (lf 17114816699)) (node (node (lf 112160656171140) (lf 6862999529118679597084) (lf 112160656171140) (lf 112160656171140)) (node (lf 1098979476296319140) (lf 84671522357256) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298154428528259072156) (lf 127555966140476) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227907)) (node (node (lf 981886983818403986) (lf 9371954898024021098554) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714816837451367415836) (lf 9445732839631948070920) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15369789605) (lf 8781650062872800903194) (lf 15369789605) (lf 15369789605)) (lf 3260741)) (node (node (lf 53330676293663) (lf 1112477078420455438) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736550504854511682) (lf 8191237151226128269324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139654017630382) (lf 8781541995173441486908) (lf 139654017630382) (lf 139654017630382)) (lf 878287699444989976))) (node (node (node (lf 13221798021) (lf 1116998270368809024) (lf 13221798021) (lf 13221798021)) (node (lf 1523874) (lf 1071965570347876403) (lf 1523874) (lf 1523874)) (node (lf 1108007568553951430) (lf 1044913185855504398) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549853)) (node (node (lf 88520417992845) (lf 9371954881531346681884) (lf 88520417992845) (lf 88520417992845)) (node (lf 1368215) (lf 8117261021547782684680) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 14764703824) (lf 140202699612319) (lf 140202699612319)) (lf 3326221)) (node (node (lf 103914386186381) (lf 1035951073020133472) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523358271) (lf 9445372553860781031436) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777095) (lf 8560172043696106668064) (lf 131407277777095) (lf 131407277777095)) (lf 3227993)) (node (node (lf 8265006124671624773784) (lf 2023504) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 110514207752328) (lf 8560280119092047478796) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023651) (lf 8560280149878373056580) (lf 2023651) (lf 2023651)) (lf 109964250382376))) (node (node (node (lf 13355901063) (lf 7084252369413516525592) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 1112519965414375528) (lf 16040452239) (lf 16040452239)) (node (lf 1549304248956256280) (lf 107762474844186) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9408965512754617893054)) (node (node (lf 5838725143) (lf 9371954888128416448552) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 8117306057544056471560) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 8117288053041151606810) (lf 6510338081) (lf 6510338081)) (lf 3244321)) (node (node (lf 52229017165847) (lf 2023475) (lf 52229017165847) (lf 52229017165847)) (node (lf 11806492703664705601568) (lf 7231817308207136849932) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500754985) (lf 9445777888822361391136) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 55528894341157) (lf 738678303241830432) (lf 55528894341157) (lf 55528894341157)) (node (lf 1810637) (lf 120955809267726) (lf 1810637) (lf 1810637)) (node (lf 16712114357) (lf 8781641079862801956934) (lf 16712114357) (lf 16712114357)) (lf 1144021520219095098))) (node (node (node (lf 7379382255801213173892) (lf 9150593950447406153752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 8559919828922833928200) (lf 1466419) (lf 1466419)) (node (lf 53332555767837) (lf 130852622024736) (lf 53332555767837) (lf 53332555767837)) (lf 8658034753)) (node (node (lf 828750302635278472) (lf 1144050653250650156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222026797) (lf 8117459179931387346952) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490593) (lf 891797393983979546) (lf 141302345490593) (lf 141302345490593)) (lf 3359031)) (node (node (lf 87421577519247) (lf 1112467182681440268) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 9445453618654073847820) (lf 581699) (lf 581699)) (node (lf 2064612) (lf 999889283538616356) (lf 2064612) (lf 2064612)) (lf 107212853870620)) (node (node (lf 6912548903) (lf 1112519960582537248) (lf 6912548903) (lf 6912548903)) (node (lf 13893165199) (lf 6936696425724523053070) (lf 13893165199) (lf 13893165199)) (node (lf 8658034793) (lf 1153052355081388112) (lf 8658034793) (lf 8658034793)) (lf 1008922877850550356))))))
set_option maxRecDepth 524288 in
private def p29658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c1bf86ab0d861c9c0338069014a029c1d080dd068207f43744f4d8c3608fa7a2c0531e893d2e1b2825d04f53d2629985749e8f03341f0814701393d1602a82c29dcb03341f08ee48dd33b6403382d10dd1397e1ec80cd1cbd3d0e15487030ede1bc41264f41806a0262359c70f0d653cfe09e8e66810f08d4042c0850022021a79ac2550475375e0248ed8835303d427581a883f7012479341f383f600540f9426780b6099c05b4cef82fe0b0a38bc46b0b951a8601886a08e0f375c1f783f11bf11b8615487170e0d1b4e3ba86d28d5f1abc37045518af215dc28885508c0b181434c4cdd88ea060c79a4b5d99ba2dbc5ae81291725337666e8125026633ba66ecd33025a337279ec6ab1e771dd435b4f39870a0f5a79bc381007e0e6270ec28b1c391d263a4875f0e3d121e22b84869e6b046c00c80b49e67187432d46d180521b42798c6ab00cd0be6145834d05f12d665ac8131024e04d45b14cdf84ca38525acccdf026e04bc5ac4cdf96ee04ac66f4f2f878e189427884849e5b0a2c17c4f2b84ca08ea221c5fb08853ca635b87750d563c9e07a80669e4b072c11f4f23969a04dc65f4f21881a172a3acc01b03e91b663ac86d89e3f049c63146af8ebe1aba78ec4eb09053afe0718ebe9e3703d40364f1982b63c5e26f8f1581ea068a789c48300df1d1439a406d80de00040364f11883e3a7a787c051017a02da786c2650b453ade2348eb68dc71c3c3714e9d8bf63a726ebcf0b1bae0fd46e94f0b87d60fa46f24f0988e60f5a783c475023939a627f8e689e0b00dc07e822d010d3c0e32885a29e03178c2e54eff8076027a77ec3870b953bee26f80f503513be60e581f09deb04e477a80989def135c2424ef5879e046a779c013023d1afe38786be9de31d7c37047458eea1d12777c46909953bb6234865109f6132a775c2651cd53ba602880c301693b9e23a811a9dcb051c04c4ee38052024a267c5fb0bee133a770c5fb0bee131276fc1cb00493b7629f85a08da3024435a86b70ee61dd436886ab021a001c0344edb818e3b2a76cc02900d13b5e178811c8dab1d7c36a4ed589ce13d469d4e698ca2132a31bc62d0c6e172a2eec5dd1cd10dde0e581f486d30da41bb82c29da70a3c14680249da3139c27a8d509d9f139c5de4ecd8a7e0ed41d74ecb84ca02da764c4f31b853b1e0bd84c69bf73b1c6fd84db09ce38126fdcec71bea134c6fd4ec789ba13cc2748dee9d8b004c761c3e3013d080e1c18e1f05860ebc1d8820307f6009420a84409d830f7c1eb4ebf810201fc17381028a1b05d40bc82c283ff07fc28644cd87ba027a264c4cd07a6132275ec0e708811bfe2fb834f0dfd196e2fb865a9d7718542f786650b2a192a75cc28905ba0a72360c0670d821dcc3544eb789fa127275ac37d0062102c1c68eb38e361cd2758c0311d5f024c756c40b1d571afc387873a8d5b1d9c3564e378bea38da3bdc77d0ef53aa62fa82e90c153a9e233816702193a9674c80929d471b0c38dc7750e353a8671086b49d3f0df474dc0311d36024274ec40d08853a6e1c68e998d7e1c3c3914e978e521d9c3624e958e9a1dcc39946f98ede1be2749c12d18bd3a46103854c81ff0aec07f4e8f8a36172a739c5f505d239ca746c5f50ae2182a745c5f51ce538be1a985a08dd308741548e2f0dd11bf609b8c9e8d4b1a9437e429585020a52744c5f70c2e195a743c289065a0b642f2829c9d0b059c62c4e838e261db63b7876c9d03178432242a185120a8273fc28905b20a720c7c6f70ed5062e0c582bb031d39f635b87750db9317662e812d193539ee2f286448e2b1a9438a4e799a2e2efc0928d529cef17d42ef82df0c1539d6288854c8def1ddc37b46ff8c3e196a353c6a70dfe0aa23adc77d0eb539ce2ec860a9ce304cc62c46cf825a049463c46a38d461b3a737c28b0bee187c2e5429b85120a6a14fc289053d39b630b86589cd7072c11d4e69881a10aa733c46f02350a6614482989ccb17ec072840d0881398e2fa85db10f139862fc820b0a2a152a083c41f17bd040608382b10201397e0a3803d0131397634483490cb5396e1ba8367058539661f18e578076026a38ec7670e39184617286108e7b1c6c3ba873c9cab0aa4378876f0e050ebe1c183ae885f17d4217487f807a0f7404d442f85d21842213c4270b7610ba3b2c5b70b8a1092379c7650de521f6103854e90f30ba4307487790ee21e443e844910fd21ee175861090ef21d443d844b10ed21d6227845510e9394e10785110a9539462ed86089c9f03ac26183550882171432d4e4d816a02dc040807f01d60d441738e1e9c9709542d046a181261ae4350871d071d392616c837a9c8f1aec722c75f0e91390e015821b00d139060e885ca9c7f1c84373c7550dcd38f623885ca9c7711d41eb46e5805e1b94049c089012538e602480689c6f17643064e358116029a719c253016d38c611a80808e4b1dcc3924e2f8efa1bfa716c229010138ae02780a69c5308bc04048f78a6a23da713c6b51c4b1dcc3604e2381f60b0a710c7730da11b960f086b90ece1b922d2c4010b49387e2fc8207058538761a7861f05f1385620280ba80f70b9c07284431c2a04141fd805700f60eba70dc20f0aa138662c982010499385e103854a9c2b03942204e13846608941614e1180be0eca286c50d0a71) (ReplayFast.packedGroup 6 0x3932266c03d0999408e1f18efea0430f8c066809c9feb177c7fa501f87b6148c75d4087819e021a80ec24f047520ce049883903b220ca80dc41f0edd080e30d82f880f7080c03d4ee982f6100c77450198a02127276dc4051db5405e1f88535073d405674c838ea0271b0c808cf3b0125403e1ef8580a01b3a947d3500b8bd60a6a7d1c71b1f4540260e88530a00f07c40fa852d0539401631c8582a0070e8c12385330b414006067803907b614bc114839b03e607d42f5801b00fa03f414e4fff8e121d1a7fec71707ad3fee1c083db07ad3fe62a585c908813fde73185a09e6f0f6c79b4fd187ee3f422c3c52507be08ac2c3857903e618fc31c8ff585be18327f9c01f03e93fc61fc8fef9ee638d279bc52f1e6d3fb616f829c9fd738947f4cf731c553f9e1d18fe59d2e38aa7a5cf4b00cd3f8e7718f3d1db13f86123823a9fbf00243724fdd8052086c7d38f5d1db13f6e23b85ca9fb33cf40494fd7818e3b7c12f826702f205d42868e1306e609ea7eac3df0afa3ce631f862f0e2e3ce42e54fd39e7a3b8a7d2cfa51dc53f460b380a481930f8c01a80c901353f3e11a82769f2f00e47cb4fcd99ba01f27e5c6330b953f261ef86390af9080e1fe80cf00ae0f6c01c83b71f2e0e5c04083ad01fa03ec73282030caa09742d1407b819e015c1c183db00720edc7cb8ebb072e020428e85230446152c03d4f0187060f6c1da852307ae0ebc1d683950afa14f420686191e013f1e02180689f8b188c2be4fc3807e14bc1cd4fc1869e187c32f4e8f8a423a3a7dfcfb3071d3ef6288854a9f770f2c2c04fb9816a01641614fb7881a11027dacf2d0c36160a7d9c5170b013d2e7ae838c9e1700fc29781cb1efe07e40fa82db05390446232811084b300dc067822904ee3d2c13e82591c463c2a7d8c4630905388e07e8e2281df10f40774f8d88c63e320ebc1d70d353ebe3918fad8d7e02427d5c38d1f531c9438c4fa78a320e3a7d2c0311bae076c1c74fa38a2e0e3a03dc07b07613e861a58f2c9c831d4c3954115822a11dc23c8e41047d3dfe1ed852b0b0a178c1cd417786f213fc13c827d04a2337407d81771efd3e7e3938f3b01213e7639286a89f370f6c29185809f33161424b839a812f00ec04b4f97876e015c03f44c58ca213127cac62105f13e4e71280a48dab1b5436380a49f2314fc1d54e3b880238ea7c7c2471c693e3626984829f17015c0124f899eba0e3a7c3c4350d521c941d04f85819a21fa7c1cf4500f93e06067837903793dfe1bc80cf03853df62b180689ef709441614f79819e08d413d4f778a660e8a7bac41f07193dce1238e6a9ee311940874f6f802a08ea3a6c4750e993db632886949ed714d41d14f6980ae3d9601b8f649ecf084c0344f65845201f206ec36501b93cbe01480909e2300c41c64edd87fa3b72786c04301493c2e06e807c9ddb0ff41d64edf818e097c20280b89d9b010c0334ebd808638d2753c3ff00ba02ea74fc04f1d3710d41d0473182ce1cc4734c0070149393629f83ae99bb088c11882c290eb013c1d0477d87fe017405a477780ae0e0c76f477584a602ea374c0290dd11dce0288e4c8edf022474d407b881a01ea3b3c0891e211d7e0448e9e8eab04d4797474d880239a2398c08d1d4d07fe2f881fe8c9b17ac215460388b621d229cc5f10a710e361be838c87230df41c8438b86fa0e2a1c7c37d071d17b62f686028bdf17bc326464b8bde192a1d2c37f0749042e046810a82230234088410f811a043a1cfc37f073d0e8e1bf83a2821b023408640a9811602a2149c2810525028e04580a2814b022c05243a186fe0e82048c0890121025604480948e0f1cc43834741880a3c3239fc40319b91cc61f38f0a8e5f0ff4766470f88023bb2366c76f0d99034e3b780d28e031c3c38046c98e1e1b221e4c7750791003e3ba800e8d3b1ddc34e46ed8eee1bb2377c77d0ddd0b5e3aa82d68e1b1d5438647298ebe1d0234fc7670d3d1c2e3b3873e8e131d9c39447038ee61c0a34dc7730d351c163b9874c87931cc41e447038e5e0f2216bc70905ad1c0638582d685531c1415446cd8e060aa2365c7010551034e36680d28d3b1b2c069400f8d3a003a34fc69f001d1a6e34d800e9c570fcc0458e2a9d7700e41cc4e9186863aea746c5f91d21105620a8ebc9cdb17dc7364e7585d23a32731c5f91ce939762fb8e5c9c9f17dc727487b8bea21ea728c5f51ca118462fa861090f317d443c4e538bf2394a43ec5f910f90ece1c183b287570e0c1d54e118706384232bc5f70cad197e2fb865e8cb317dc32c4419870a1062307c5f50c1d182e2fa860a8c1317d4304439787020e5a32ec5f70cb9036614780d88c1b17d4306429d85120a722a6c5f90a99386e2fc8e1a8a9317e42a44e178bf2385a2a5c5f90a95153e2fc854e87630e0c1d843ad87060eb21cac38107290e6e1c0839a87330e041cc443f8bf610fa223c5fb088d11062fd8440888b17ec2224267880a099a2b8c5711cc53d8e20d849a9ec3031c7afc05d07fe38ca3a9c75f0ea53d7638d86aa9eb707c42f48e7e9e6308ac0fa46b781261adc3ba8f309eb30ff41eb471788da1c5a76fc0371dbd3d5e12b82c29eab0f641c083c307313d4e1298e6a9d8f100c23484fd1d8d3d46202825f0b413b2e2028eca9e9f03341f0809c81bb0dcc7a240a7809e)) (q (ReplayFast.packedGroup 6 0x31ac0948864a29b0fb45f283e719760fa48a0914b82f64526063877c9e030e0c4e689d11e0232bc752841f20b633328a3cea5228b107c66683df07d245041f38cbb083e3334234838307ca0f5a8a1caab07d62aca8a0ccc107d6334a89fc029225d40d602f9034a27b0f741cb513b8e621ad243bc10110ed1a9e01e839a808f011c35351398e72102a89bc347031a0ac41bd5135824a4382899c05d07fe0eb27c8c3fd1f2144c6171837aa25f010c1f690bd00cd1ade02186b681ff0b8c07f837aa25b0f641cd512b87ce44a627a840aa083410403e494788b2215a477c3f310e923ae1f6840a91c7059c78648938486025218ac3e10296027a185c31506320c2c482489191220c0444782fd11250c064488301060e238a46dc94711ba156c46d48e9808642ec03448e187d2441a448c89111c20c4447446058c6a1812472d12911de239417e88eaa25344a4474830911c544a6181831311c11ade01486b6a24f00b47c49122a24b3acc2055123805a019a890c0310125447e1f68e34a23b0fb4360c0430d8238d288dc2ab056e041288cc71907191cc67108e2507ee1cc2812c51710e524f628d871690e700c4812486f8ade21da073c0e70049114e2a283b28147010c051444f90de114c438844f10e5114e2298451128121be49d886f08b624f288bc3ed015141b61e7857c8ef3174c83646a58d4a1de24a3c5670aba251a752c0311d4a0e3288ac3d3129f17e42fb859c92970f3c04f8015047d252602f83ae80c70f5415b80631da521de43b8603128b2514228844d129925164a58457129d180e22c860308a6252246cc8d90ac6159c4a248d991ba158446c51138d6a024a7c9c0431f261ad2888c157098d443e734810ca21b118c1f483c8a217013c1d151098e6a441e26d840aa20b139c20550ef9e7638948778090a20700c486051019de2068a831c03520c543fe32484aea1fb0b9c11b50fb84a60db413c50f980720edc3b950f7883e43d61c68749090543ce01480431d7a029476c80670682036c0fe86e8a1e3033c7e650ef80020292876c3cf21d70bc408f90e9803e08fa873c04907414396273841f08163acc1c650e3825a4386018809080ff01fc04080e319b9418e1f190629e1f101478750df841e152a86ec2bf0a99397630b84b31cb908260128ed304120b0a86dc61907ad0d0e1a1864a84d309a40bc80b8a1b30ee402b8e4c90f31a5c34a85d910f11a861be86a09e5b0d1479641b983720cac1bd50d780ba0ffc05b4ef78bca186c79682ad069639ac14d46ed82260be2375c6170cb509162318ef6843b087412286ed0dd543562348f3188020f5a294c03f039614a47984f55807e3d52869d0a71c55169632885a4a1a3072c237846d1cd63e8411f509f8266427c85150cf86aa197a866c6230b0540c681883d6a197031c0bd81c2a19317b4741835ca18f13ec2624f99807a148c7cc50c5a1863aac85150c3805243060998090a17f1ab40fd50bd8d96102a7cccf99013d131620084c4a1773e4c35450b98bea15ca85bc041080605ec05a50b582f60702859cf3b21661cd420550b380921ad435c87250d5a0e842288066a1630de413e50af9f261cca856c4ef21570564854c3ed214a102a853c6c90e7542963998e251e19428e277840a8d971acc39d469d801e1a743655097a12e0e8a84dc3e72135428631c8498a13314bc0f94f558a5e3d520f0c6bd0d6a1b9c39283a30aba15540f0501187ce00a480890989fef1c2439b426784be10141338ff70b01427e7558090a13301243558727213142760378488a137012404886b50d721c943569099874615746eb4edf82f63b7a84bc5591c7110561c185130a2200941d883af07f6105271fce3f071d425623a81909eeb00b47ba50938e360e32848c02d07e63c34751cea3071d423e1c787210e461b9c35981e1001201a2846c61b1e5941be20f906ea11700ac7c3508987c6026a843ce3f03c1421620f8f1d9e3a1d241c6507d818241f2841c21304ed42067ab907f830a02d283ec253016e006c11d507b8a22172a83cc47308e2419a83bc04f07e6029283ace451e3941ce3649032a07b03d481e501f8776407a837d06f07191dce1ff8057075e1dcc1d65071806a418a837c7491f6141b616485eca0d7187c1a786588d5f1abc0d1503b82c6136481d506988f211dc833c51d0a56172a75fcebf00fd41960ac8f0ca07b010c81e50638196026a78ec41f1e39418628b86e4a0bf03ac222505180a2414239ec38d0e7a117282ec0c504a63f3a82dc4691d81416612d80b2a0af0494233815b095a1d3c3a886d30e12043400383a09eaf02d47ab80b6a02b405404a5055889a068a829c185030e0b0a7abc3511ead38b601b8051018a38b27d8c4d91f6141460628e329f0f07ec02483ef1f0d413e3558f3b1e5d41360ad84670219412e1ab8274a09339841d9504780b2016c161502b87b640aa7b5c3f11ed533be0c08ceea08b0ffc1c18ec0a087010c79446d588ca056436a810ca0370dfc80d5041803607da81fcf3d03f51bce379824c9eb30e0c7ac503d82c6137c81dd0332073068c363cef10d8d40de3548e25206540d603082c2a0670fdc0b180a4a0630e1c7ea502f809e0fcc0ac81251c4f02947138090a05b3a1c0f8502b8a5e1602814c21b1c71409e07a8ecca04b40540484e4d87fa) (ReplayFast.packedGroup 6 0x17e02f80ee81a70a1c06951ab868e46aa8b2c03722c93bd605f8ef4a2170fcc885445387fa114a77bc3271ded09a620282688e9b05cc3a641ff8ab207fa8cec32d233944f601e913c8d4f0f7435351eb81ca3a7273ac5db1ce9478e06790c986da09f27f8ceb3071d26ee1599006936f14644d349af87be26a62928580934f00c412191eb012525a61fd838320b50966237813d093907964dd81e5135247c44e0825912bf1cd434fc4f511d509661ef80311e761c6c870838d0262049420d89b1134e190c8f141e59fe225a434f89b700ae07944d7803712be09fc4dd822904b2033c04089cb077247ea7f4c6430b091a7e018837d01160a1c142804f0d3e1b140f28fe9135d07968f889c107be00c48ff89b1048643241218031050a0a047d981e4a3ff47c48fc89c0a3d71af437391eaa3fb26ec8fdc5ab13893fc68f889c100620df40458287050a010c34d86b51dc63fc44d78243136247e61ef91889fe30df4018808b050e0a14021869f0d8a3fc45ae89ca9fe3010c7f851f788c612b2874c2f121d204628fac595095d47ce74a84ae9d43163c71a4111825a438c7508110a3e300c48f689baa3df09548ac51ed87da4392088c28705060442717ce2f0b39465601b9194939b11a44e651eb850a0a0401781e4939b3c444e690e0a3d30f7472b4ebb876e3aea8f3c46d20cd448e0249122a3cb0f9c7b151e388de050c24f51e182e6478211cc2ef04a208e28f0c4750276046a8efc2ef0479477628c8872a3b7137c21a83ef0959476601b822f039614940fa4e3180720eec71851d787da44128eac03121c9474e1fd83d6a3a3046c1e980b49f1b107c7c6449b87be126a8e7c48d07ad473622b9146a3970fa426a840aa3670fa48d951c9808640ca8e3c46309093bf61c28efca2f745ec35c5037808640dc79351c5805a43928e1c3c7081547068c686a8a37f0f9c01490b30125420e1239082909314d442451bd87ce46ee3568737220946e60248e9aa36f120c1f491399c8a44e27e1c3db1f8546d601c83b7072d42961f690a521453e5608b8f94a10f421c1c751b389c6102a8d8c3ed214546be206843ea35b01440628ecaa35706b4898519f87f610042a4418fa33e063c3bc4e9b87de3a6a8d4c0cd1cb1469e1ed8530a34b197437f83490669468e2cd83d696bb09547354b5996b22d722e7c5cf0aca0b4c2f650c98dce1af404945d38596159c2e9867f219146862e685670bd9467e2e98292a33b0b648cdc5e50535466634682e51c6d465e24a850aa32b08a40fa51938bb21822827c3530cb93e4e1f68f931e5d183e0148043209e01a214fc2db0bd207ac14f404d8bbe183a025c04b009a1b328c8c34706f5183e16f860ea31f0b7c2ef829aa31b0fcc801518b8c76160a8c4c6430b05461e3c98024a30b1a0c71b4ef582e204e477a809900320f2c05a51838bfe215a171c2e30205460643d842f01091d5e36487569e1f0994787410b82b2049405486c31e761b4c0488003021545fe01b8297045a07c28bec141013d3b5e0b388e8808f11bc0a18ed6808b011402348e387ee238a8bdc6ad1e3545e616e8298a2ef013c7b5406f80de12128bac25f21ad45ce12980b282bb012c0ae80a4a17742ec033475980221d62814c02b205145c61f88f62a2df00dc1bb516d8a2215227cec5ff109501ae7ce806aa2d708e400f811ea2d3048400f82389c73012471c8f9d1ed5459e028823104461434059416f81aa05bc08d5165844207240f851638452033c13e51618a5a147c2e5515f87d60fa46e3515d879e16028adc16311d1425e01687350e661cdc38d87250d5a425c1c7515985e208f243ac3f310e9455e27a80f5225d455679983d6a2a7149483ec3e30b01400e0278e250e4a400c71a4f6f8182094c83e8f6f013541f61e5907c9f6b08ec11f82511f6945461f1809ca0e73a7c02790730e59453e2328129021945360988094a28f00b41c6511189e6102a43ac7251c4a013c43a80a5086244428a1c04321e6076c76c514180863f727d6c1cb05e208fa7b1c049074527360918f62834f069c6624369871a1d2424041c3816a070c02c805b06d1219607584408eeb14942bf47738266117e2428fad0e9510263a3871d07150e4e7508090834f0f9c65d83ed17ca01741f4914107ca10240d383ad10ca0314063914318fe040407a8871096a1dd20d3c3ed17ca0f9c65d83e922820f940d38b550ee6117c06289cd19aa16bc66c83931ea632421c9c243194218ec2bf858307260f124e6c05d139a27447a98c910486328412980bb047606140c381cf228b384c16190a186d609d27e6c63b0afd117e1f38cbb07da2f9402e83e51c65069e85081a710fe32ba0d3c3e71976428422f83ed17ca0fa48a0877d02f631fc0c3818500ba27344e881a701e203d455980351f99069e1f68be507d245041f38cbb0efa060c635817b18fe055c2049145034e1c7c1c6445f8066396464841a79de21ca40d181a708be049c09483570bfa19fc6508ccd19b218f427d8698a1430fb40608be49e0311a427d90a090cb1df425a88468ee70fb45f283e7197627344328ab3228e32bc01c83b7018a1dca432d147195e00a404986b90d5a019404783e719760fb45f2805d07060fa48a083e5139a27441ed914d020231fc07a806d1e020f5c66a846908ea41e42b18ccd029a))) (q (q (ReplayFast.packedGroup 6 0x470e1f387350e661cdc38d87250d5a470c8a351fd878a0eba39ec0f50e7947ee26a8ad2a387439c2269122a33b10142fb85f904ca169a78ec41f08ca04a478e473d883e1cf206ac0d5004945c601990e4a2cf3acc8f84221845a08841615145886a3bca85cc0e30585425e2718ed0a103007c0f8428187fe0a0283fc2ed1ee140262328129090502ae00c83e10282399c05580989ffb0f848be4ef382b6119c256494b85e204fc876894b1de6027a08ec46f02393fce17883349fd30d6c0d24e71826231da05cc25b01720d1c13c46cf8d9e39c46324fdb83e63a1c13e4fb980263fca7d0c4bd07653d5e09881371a913bde72380949d6f016483f4e3f88ca04b4242478d87060f043c64e1f86da0cda66dc3cf0b052996063805d0efa05d47ab42818bf217ec02e83b284d31494115828103e60a241344a618262326a52ecc79026e31c252acd37026e3552526c12b153d05e6063825b02f202ca524c46508c62b02522c3eb07d2380a51fc5ab144316b47044a1b89aa13b458f4a1186da0de46514269818e3eec134825704b60b84506c373046609f2134c0c7016e02e413b805902f2384a074c0c704be1bb413484050b4603a413c85c706f2196a505cad909da2b42503cad70b5a2b62501c4e718f127ee26a84ed1ab527c62fc83b293db0ef404049e387be3ff24efc3cb0b052756024909693a7100c12f8f02938b3fc48d949b787d2119c38149b188ca118c68649a7880601440629080821f119c0ad810e9343094c11e497ba38612124b8c25322b125b6147828b023d258e1f581a692c334a40968cda92bb138c27c8e04915708b403e48a98a6a45c2453c4791fb5229611f8fa10475226e0fc8ef70b09223e1f490e4910f0f7c7f441118222481a376c40302f602e2286c017004607c214dc5e905350c862db85c30a610b862868fb881d3097c2028f511d96168c13b8279017203a41aa82e11c3d0c7e39b91ca85b317ec07582c2850718ec37542818bf242e20f2c2d92321061629f8f5082230444129823b039e3d4c0f2818504ff09dc13c82e1046d06160c281111ea6031c13f89f513c626dc4ef427f830a0444129823b039e074400d823d1ea609fc1408389050609d418f85310b6a16dc2f085db0bd23cb42c183cb07be02ec45586ed02fe22a445388871cb6159c33a8a60863f0a042c0857f07960f7c30d919d017622ac37688a5111e221c2b181db14190a0e0c2811104a608ec0e781d1003608f47a981e5071208dc16d82e90506145c29885e10b060f7c455887285070a042c0857f07960f7c30d80bb11561bb445288a70ac227120c2c2530476006c0c2831f016d06160888f5303ca00c4063818512da27d44ef821b0a3225ea0c2c0c704a64564088823b039e08f47a9818504ea0c942bf85830a2e0f7c4d08872830b07941098271046e0b6c17481850a2e0c820c2c2810b0215fc1ef863b0652268445288a71142158433f8a608223094c11d801b047a3d4c13f8281030a162408880b3016e09dc13c83470796100c11991fb0b063f0430d919d1e5a1bb40b8817f11360dec709863911562582088c1851ea6094c0f280c702220a0c4b88a0713be280c1f58131218a21cc50582f98a2e403a141c2530476006c7a98185018e044411e828305f209d44ae8517134e26c24aec589050216042bf83cb07be186c8ce80bb1e5a1bb40c18fc1113622ac4f1813713e122ae098813314350a0e4f6828319310be6109803105f2145c4bd42f9830a0fac1298f53018e044411d801b047a079413f85810afe0f2c1ef861b01760d3417c817f1c2625744b090c512c5044611e915923be0bcc4558517022209d4109832193a62752088c58905020dbc1928323064219642c1889b07be04424eac9df13aa27660928872915716242bf88ab0c7639b24e9c03112f522ae14085810afe0f7c1938329113604464d089d3022227c244dc8ab0b2a226a4d0c133024a27624bdc285050226820c2c2530476006c0f28287050a00c41be8089030a3b2c7af827712f628fc10980491bae1a6c35441859ea609fc0638185148a28444fd8a21050704c41414a4584a608ec0e7801b047a10144a787411c2a38741aa818302fe1bfc4eece131cb609d20c2c25304fe45640c289dd022247e452a418584a6477c11d81cf003608f42028f51129e1d0470a9145030a1bfc31d836f0afe15ac13a49c1847e3c9480449a387be190c0a48eb6934338fc0f1499d8bc214c218fc3cb23f507960f2899d235a0c7c1ef905d0b0618e44d189a1149a16a452249a3949229742d78a64934316ac2d68a60863f270490081e522ce268c0f281370506268418f90252329459e4e0920122ce46b42c0851720ba47f4510813710e548068b39200a41304cc4395201a402481e0f2899ca40b0e3c901ceb32395480606291faa3ff038c08151fb84a6160c11e832504f10c7e09b81e50506072c4d042838062024435e870d05060a0412189a7063e145c8d2c6230afd459e0f283cb20a22672843c033210d030e0619166882b16fc20a46d582521b5282bc3ef20ad456e74491a4a0e70fcc839430b87ee456a180c30b060146861f390a2a13700a484d418f8592063a8a6c67523413a7e1f98e9e8c0700a48a642b581e2180a031c2b500c53e661f18f9883730b640dc51f180663e9a077c02b1f4d) (ReplayFast.packedGroup 6 0x3f6e1f3840a93872f745e98bdf137b13bc4d5c13322064b0c43946e9846a033c97b803117ba2f7c5eb841f247a139c1c6871f0e46391435f8489012a1ba43118774896700c48078517071e1c8c35f84b28dd309f49508379247e090c6089241183112ce0189301012508360038e9a8413082410682c2854b04cc64d40a3854a00c405180930d721c741c785171d4a16041ef8481883e32fa152c0a3054a4bb479e8031054f47b455642a581464bb40838ea4843b048c87686ce834f08ac2928fdb0ee9028e24081110062023c05180d1043a2aac4de8c77054e326473882430c1e0a9492982132542069a153d1f925b632fa10ec111043a12cc37483ed054e4a7c4d58a5d054912ce1f6803107be4b9c259421da3f20874374caa1253e2ab210ed1f905f60fb4088803121060e3c28b8fcd043a23ac153929f09da3202153c3ed138631e496382a580624b2210ec0310e6a1cdc492871b0d5a0a94153838f1f8e076c10e44b3954a090c4d48aa2814712cc05186e9193232fc09b87668dd30fb4088803123da2ab44e18c9b124a090c4758c8b248a39ac38d8247071a115c36040a3896600c41b686e9155632fc7ba87670e321c8c091812d1c4a1acc63180a302ae43a2374c3ed06da044401891ed155a270c4929111199e3f3428b838f10e6048c37449258062450c39a44b387be47e42598c99048626a464444b387da12cc88889249f470f7c2bf8cdb25be1272492c3df1352160c31c8ca30486324a259c3df00623e8a240ca8517ba4c045ef848125b62f4a240d30117be00c41c48427020e3dd43b390e509ce1c7c91e812d078e0f941f4896307ce39145eb8bd117c21d345ed848106da47845f3853f0cf600642ce892509660eca980c3df23f22f5c12189a917a94bfe178916a8dd3010c38c87230e3a389435987370dd14bf6712873322214bee0968730a5f33d344524a1b94362c4c2708b18a5ef08d48f152f5826604dc5ff4ef7806204dc77b82458c4a0912979c15b17e125463248950a5e3024c35c871d1f7d42ce1f390b2a5df212c22c8816a5db00c404986b90e3a0be41c7527387d6313a7a4c5171e913cf675280311e7a0fb493952eb87da4aa2974c67b12454b9e8418fbea5cb0de413a52e38c4a1222970c3f721754b7e0919024a5bb0bc42c1864113814b6e0998766a5b3076c78d52d78a2e271296ac3b907594b4e04892d19e761cd489452cf9e76257a966c25123bd4b2e75988eaa59321cc048860f1e76076c922497ba34a25ea963c3ed006249c40d0840a9f473e8c2c052c58d663c9a0d0c199034242ea961c5170d763cec2bf8e450e6a188c4bd52c1a2ba11dc74752bf8c52172a841c7190e4638943599082a57b1bbc12646e99d9a0fb447580a501e2134437450839f8e420c75e52bb80863f1c1f690831c694ae675e92b7a56e3f1a051c043014601a495bc247256b084c13a50ff87f2119c0b390fea567058c83b520b8a66482a958c44911dd4abe31586949ce339c464c500387e6100480152ad86ea09d2955c5f90bea15da954c4f51d614a9e1b7827ca54b100c0c180b4a5470dbc93252998452031494c436384a20d8c13952a184aa09da94fd1b1253b3aac881529b82622a9294cc25304ed164e715859322154a5e098813315d54a56550929382662ab2948ce1304ed4a3e0998c8aa51b055c07a90ba9e533ca4048528b8ca24a12944c0931e761cd435a8e2507da3cf47869287833a23aa942c2550b453e8e7d18734a5073cd400d8e14a5031c9435a527f84a63a9a93ecb5d18fd49ee3458ff4a4f33a1c13a527786de09d293ac2e506f549ce22b8eb0a4e30fb439a87330e6e3cec71286ad1e5e3c340ca8ecca4df0dbc13c4f79835a3de2936c3791ef149ae39290e6a4d30a2c1468240a4cf04dc0958d0aa4cb08ac13e5263818e094c13c526186da09ca92fc0c724bb094c376525b87ee1c0a92cc25504e93ae62f48eb8a4af015c1d85255864e08fa8b7c22922dd494e1248090a4a340d421e83b2a49f087c926c24f04e5492e9218ca28dfb1bf466550bb808642ea924c5f70b3d491e2318480a2871c6c3998737071e38943569142a48b1aac36190f2a48704dc66752418b5a305a91fcc99194616b4611523d826e2f7a91dc4011c9548e67d4910a9e7b3b8c79e8ecc8d2f17d42fb8696a4533b4c7114f0782e604ec1788f0684930fe402186b50d72389435680a51c6a09240334949826e2a32030c3fd0a7e01844a492291c2548de01891eca46b229c09052338d8a1c2474f52319c463e0a917c12d0c1d149e29385e503e548b639a871b020e0e32915c41f1d49393639a841b212501861fe853f1c9a15dc4a480610c0e0b0c914c25d0ca6167a913cf731d791ba60ab81be8493036c1a082490dd148961fe853f1c95488e20f8c78a44311bc0a1849c94770a0451d514589be451282ac44920a9471e26c91c69ddf13f4777521f87d2136c758504d99de3a9a1c9c12507260494826521d8e4a4792714c0371c513bd688a84ce817f02fc77a521b8e323dd290cc5990ae547461f590e4817f004400980bf02e204e48e852179fee3a6a90ac3eb163913262fd85f70991484e39a91caa4231a1c73648ab82e23cfa07ec03701fa22aa2e0c5c101b1483e0038f26a41b0d2432e520b848e167a903c4f5005a0f9c900d0bd03f5)) (q (ReplayFast.packedGroup 6 0x3dbc06180d9057a03140288e31112f16ac4c8481d8b5628f215ec2bd01b216ac062805100fe38c4061929b14b10af606c80c500a201fc71880c3057a16ac50742bd89420364062805101860af41608253016606342d58051018a094c059807f1c62030c4fc89a105e2044c50f81310486207206cc0c301b23dbc4c640d98186036494d8a4281b3030c1408a3900fe03140288e310186291c29a80c313de12840628051057a0b042fc8253016606344d082f10226249464c8131112d01fe061807f1369030e03f8051235a030c06c858b145d214e79d873511c11d467b78b7c81b3036406191ad095b3dbc5aa40d9895a03140288e3101b2030c8d68c91095a00e40618051018a46b4017875119a6331463f8403254a269c05a8c6b0462055c092807d012203c435d84f522011d4601780c3235a331463f91b30e6a3cec049809104860494650897118d512b6061807f235a32ba061c0c300a212b42c5c38100723b4a256c07f13650b8e09581ac801b119c0ad812501120fd41c98091001a1ad438289b70b1a12ba0bac4ad0e9e1d441e4870902e906b6017889282f314d421a885281870b8c82e807f01863d8406c8ca481870b8c82e80c5073a094c06c80c3077a06b404241758b160e7a06cc0c521f200e41c0805102f246b412980b3018605d40b8807d1c46073c012821101b217242a442e39ede23e406282e304a6435c5a542e391f241749658bb704a6031402880b708062ed4059815700fe2e6c01c8b7505c608c41118e4119de119c5b048f9818a23e44a8895321f2321a4a9c07f018a4a824a8c8f920ba4b241f888f920ba01fc02880c51ad23604693803904a602dc059840305c6254c6bf82310446326426f8cef041a339a47cc95111f216ac0628f5f196523e64a885ab12a223e4121807f1932094c653803912a7031402880b7080602cc29a839d20ba46b417191db0462088c6778d451a9649bc8ef84351a9e10bc16c85ff12a5351666084df086a415c631495191f2090c017905d00fe03144a88dd507d6094c7af8d451b3a45648ff4dd59b6e43e46ea495191f20314028905d07e2090c8288253016e100c059839d005e46b475f803905c608c41118cef23fe356469a89a109b610d493791df1f8214246af82d912a147fe9688091024a31a2828c0c519323534828825322b2100c9378d0f1bee37f421a84e520ad23e647c905d23fe4b2e2d58b52a3ff23e48ff905d259316ac64752c38b5632e28ffd05d11f20fac2d5802f18fa405e968809291f3405c47c80c521f232ca47cd0172586417412988f8a3b721f42a7807d055e47fa47cc0390a6a031402880b7080602cc8d68cc1134249a421a82e3069a398447c80eb19b9405e80b905d0b5601fc656501780fe329a720c43523b6390480b52c787964012171c2e300f94b0e82e8cc2a5433d7c6b347cf8f8e07743e741ad80a205e4711825703594a765a48ef3805e3212106c43502b63bcc23381270e9e1d443698709041a043275bc4031d6d4a6e2019050a4d3094c11d499d870e0f342c1899d0b01494e0aa811aa48b13bc26a8b78a4830e3420f8b4e9d7f0144062825320ba08ec05983bd002a3afa914c5af179d25865ca812716f509ee099896080e701cc91441ad80a2031405981ad04f5317662e812b026e3192911c0310e3612ca7bcc0eb076538b694e91a094c304cc5304d918b563242504c5ab18fd01fe0628f5f071201fc82e83bc8b7f16ac2dac5af1b2101fe1298f790712031402880b71c5a49a403f85b50b7e14c47dd4925924a2822910c64324413de61299223018a08d404280511ef202ca911c253018a08d4911808480ff014406280b3134208ec1a6801500fd2576277895ca47f13c46f7523d826632fa911c051018a02cc171c27b01c60b8a8a7d29b1541450e97a8c050262307a84aca4d1549420e36186c50e361ab47be838ea05b425408f4f5b845200dc0e58f5b22dd3cf62d78ca29cd30fe485d421f844e087c1614a0382b239a48a746e9a59647c2051c0a30dd22f8c661803123da332a492c24319311ba637480a3124a0e24807851710e60f7c63e8131024a327c96e8c68938f36942d68ca2924b0f7c018821d193e4bc41218c8f045200dc8b181cb205a160a374c0a30dd2330c1f681111562271c79e89252222102c4198cd68dd3028c5f144b3871e0a6628b857e843b05241b68643066e221c14f91e28147028c25982990dd2087475284811d4a4bac911421d86fa087465f8c7702661dbe240876e843b476410e89c3253e322c1218c9a938731bc41ac24318e10876018821d0a2e0e3c38e873711d613d4501421d80623f3441a929f199e13e447585810e6a3cec10e8090906b47b463c483389a220c631c8fa28dd30f7c4d78299096600c497883df0b02145c018838f0e3a1cdc1ef887323f220cc47585830c721ba41218c7109f2328a374cc83026231ba14cc4b301461ba406792f72106069c75284810062024c35c871d071e4bdc067823513862834418829903ba20d2841c1a7106600c44e1824323da326a4e1d1ed19151ba605184b325da0f7c4d792f7019e08d40188581141a09dc13e85170532091c1bc838f0e321c8c38e8e250d7e1cdc37448339932090c64446e99c561ba46448c9307da4442374c031048620cc1dc8c968967028c25986e91385) (ReplayFast.packedGroup 6 0x56468e53118b12386a987c1dd191d4c2e1c0907907ad457683c915c9c730fb471c406f89de01bc8d8475f8ebe3cec94c930aa61b41dc8538fdaa6171cd47ed530982461d7a7cfc0291f3e442a983c4011ff5484e79d9212a5630494958400d89c600c400652b18e621ad489a5299a5621ad2741c01f024124167e386ab0e3603ba1b0c20525310d7e2b48fbc86371a0c74442a386c20a8c1af430d86360c34482477986ba3a0c3bc490985fe0c5c1878908a60b1ccc8d95303a366429c81946af81ea1aba8a7c3db229d4ba601c83b700ae020a945c3e3251540661ef9018a507064c06c499d8702267284bc265250529960c9909693f713bc4fd49458502299215ac2b5128945361f1918a9de700c47794ef588023bd2055c011015540c6169914c814f0fcc05346d187be40c2046c08d0da1250e9748942a60339f4870406b805601aa821d04321854bfe79d8735220945260b89148a20f1ccc88352f5805242cc79748f987ce23e2958c72525614bc6027865108023f9e2d1859d048e14cc7f3528987da4a22935c4a724d5485e1f7804909b6485a005c3f701163894381800b20654bb675591d6a5d71ad435c87250e3a442c2aa838e9c53015c71452e7817a3962501c73514061cca96fd0751945278e28d89e28e930e3c3a48484876b00f41da52918c72336c80c40599d96016412f80b92521099e765805d04cd4b760159156a50f010c05292871d991cbe397801107694b4e2ce8e2f1e654b462e485b908514b160e592f8a55f00b4950c3e721c912ae32384aa9d273a4c654529b80360054040495b8cfe256a496c66b0ce61994496495b8cf6256a94cc35105b14a4e5cc804f16613ebe0188faf0721485e90b840aa517050401e809ea513136c2058ff71d3d406631c9018a17b13d485e8f26a4df00b48ab51d388ea0e0c8e94a038da6389450152218d861c9c2c94f3f82e63cfa900c40125153db627f8f6ca0f711c423984010ca2160c2c0859d0c6641ea8ffcf75005a010c9628722a3cf04b47974f0187d64412456c0290129228609f8efe8a2b0f7c780420b841614542a6489f82b241da348c0510145176e17285db0d221832448c9df0b450c064488301115a227c17f88a0915b0c3c18288aca3b7476c8f389270ce6255a8f3c6710d0224ba8edc67f0cfa19ac49551ad857e0abc082514fa0ce3aea4e3cca30b5e271a880c0b706a202d225bcc7d199604cc5a944b1896e12c41eb50f98a5e00fc0fa50ef806e07d416d82211e8a035283ac3df200929961ff8a64a0e304b4048505d87ce431282bc05d07fe0eba828c145204540fe1f68ebca01304e48104f0388023c0a7d4c22b0a4a07ca7d2c14522a13e2e1ef90d49ed738d47128f298e6644121dac3db0a460ed41cc4ee9883e4022458c3db0a4615f2435c3c721e9217e42f819d032a22c242fc86b0332217a769c73521de1cca75fc029251139061f090709c7338e439991b09c7338947108a029c6319ec0d24dd5805a47b26c0c45108150a36146828b047d353e8a080a29a8b3cec38d86b31f4905d61f3817494b30f7c7ac43938d76119483a400780520e4c09280071e5128f6146828f07063e2a517c46f12d9278e29089e2943f04946764a0f887a10e429e854313f11abe357806c9387430c09989c293f3396c27d86050b96193c95749ef9e2e36d24e1c4eb0d763bc44e181a293b717a42e549c382ae49fa4a9c1ad1c8e122249ec02f213d2496290893c90fb21f48b68e6103e9225e0928cf681b33dbc06c4603830602ea06ccf5301b10fc61e18f3682eb00a447c40d981b205d4644805107e229c49038b6c87e30fc40288c6f154600c447c417581b20e240ba88970c060364028920714d5225e5a1860381b20fc40288603112e4aa41218e2d155a47e4552489780662492301c0d900a22a840198603006626323b7c3df2441180e4e18253134249a44b882ed003647e462c86cf18f21dbc79740d981b232240288aa3168a0fc401488f918dd036644b80d912a6180a4d3c46b23cd254e4a980c51f3631f24c6d0b30125254e01589248c0731dc06c8603169a00ac0fd86ab197e3cec861460381b200ac07a806b112e180c7cd8bb68c0700ac1c0860312a63e1c4db8df68c0700ac64c8243207e180a06cc0d9131a0144550805114d60fc4028802f25264b4a4c6c98d00a229aa4c6c89701b226344d349b78806416a4d3c05115412636017898d12a601442d58ab0931b0fc4028914f25a5254e2918886912f225c0ba929d124a31ca4a8d1f91a6124961f888f989ea480244bc051154d20761f88435237219243958753095505d67b781748edf1ad435c8e210e3a3dc41c781570a2e3eec05d42bd89b205e60ad84ae82eb329c0ba8c77169a0dfc91e876e82eb329c8fc83df169a39c47d9887281b3014455540c58056086c71c40c39f5222a2035c049043601ac7b5407f88de050c97f4051a532030c02891ad13a10146061828100a2031403f8e311ede03647748179112e0314061828100a201fc71880d91dd205e440e80c501860a04028807f1c620364774817902ea16ac52c4175818a030c140805100fe38c406c8ee902f216ac1bf80c501860a04028807f1c6203647748179011246b4383843509b6094c059815702e2276c233817482f317e42fd8a39148e05e452140d980fe)))) (q (q (q (ReplayFast.packedGroup 6 0x194a18dc1ed063639b41a486f889831a0c74582ad1cd90c6e31c863b0af617dc009851f0a5e178418d828b1cde345499184c1084e106218dc52f0a4a17844e0418f8c2e17dc01d801303a6166418d8e89219e197c7e086610c7618e4343923505ce054c5b988db031d166601d801711ba198431d86390d0e1a0c45185991cd5228e0e988db1cd6468c23b81531c3a2dcc0c7c8b50602063c45148dd8c2e194c5a086f986a609d232cc01107fa0eb42098f588ca71bac00b85f70cb234547984399a60e0f6c1cc445591ba235422a88d68bdf19cc162835d0e261c4437c877b052a16cc2f742e78572194c2a5401984a60062102c2e704090b760e5917e845b29745a14085845a00dc042929b05ba07c2152cb6f054a2d1c5c94b6f94ba2dba06ac05301a9423633d835c869b044c1a6908ca73b15840ef818e86770cec1ae5047a06a0eca3dbd04701751eae3d587ad03ba1eda163c2c705294e6e2ce820f0b4524fe46b855d127d2d1e09a8b46a73300bc1218092a72f0f6c1cb51f5841615341c380248b1b118c1f6808b09de47d4886858f0b1a02a43ab84ae89e313c4971539587be10144a78efd0e2e4afa9c9c9e3257d0cae26b841f06d10816102832a9edb145c7e64a3d89ce0fb47574423a726406220ac3d9236a10842118ebb00ae0edc01c83d308da4e4451e84150b950dc61b88f6ca72724947e453918bf617e41d549a7934e41b24e6c71b1e760f7c27e89cca71f0ac41568190a71b15ec1eb49e387a6278a983d079260d4e269c48582a71718a43198efca71318c43208efca11f00b48474261839e098411d5387880a099411d823d0036008c05d8f9526c9219609f84cc8e93160c2c086230a2e1d2225ec4bd10c94e1647a8913061e248a00cc0c7115605c400c80b2a70704ec874538187da029485391b0a5771c8c35987191c4a4aea9bfc745219a1212857c3ed23da441400090ae91f300ac47c537d805a4dee02480690aba47928dbc4d508c646da9bcce450e72472a9bbc40126eb463438c537382362dca9b8c47524a54dbe257824726db191c2d1536b80ae0ee40415369a58e3b029b3c413097611ea9b2c3e307ad4d8e38c871d10ea1cdc2688fda9d473a8c71549eb933e0a044f553618e621d0a9afc5e50539395627d8e549137103c7fd403f87b63c940e5852f007e226a9aed10103193e260168f891f8d444e8c69112a6b70f8c98d535989ce3aba43fc0cb10fd016620280589fb300bc7ec9028a38301248e08068a6af00c4096846521e94d561e29132a4b71414781850aa39f022c92d50b9868a1a3c192837a8927124c8e74fed8d061baa2efc2e50c150d461a48f3286570d4485c42938baa0c4c14941e586560792076c5df1fd9039e07680e6a11b0ca484653539d12160a9a8c0c11cad4d3e81183e10a5e3f0c24b85848297052c8a8481d89ba20729a6c3ed07d62cf29a5c3791ed94d26311845ea68f154c0515345892210929a1c21b061548ce9199032a6833894832533f88c6135422f533d89ce117a7e9cfd31c854cee496895b126147f602e83ff23f947de060887e89b313648fb53399c4a447a99bc247223d3b3602183ed0d561c9c39a8ecd1b020e82893c043224d4cd627684f11a7148f625d8f32820b049468d4103820a0db40814fff879a160a73cc531234e0e5a44bc89717392d061a4865a8d9f1b3c5a08b4e9a2b187471e405b8806016a670cc730252317a5a0cb4302522d02667cca9026631ca464c3fb0781222e73c888b16ce04cc670488b911639e2461c0370eb2020244bc8971a75230691e8c76911704a40968b7a9113333c0968b568cef35445de81251a290e6e1ed839a80b7016c05a459588aa1e622b2c5651ffe230a2b2c5651112155c44545658abe159446043438b2a0d0a333c6770cce232224cc46f0931495e69d84e31b6545e61f1857c9da3136c76848cb957e29ec0958aea917b328c64e84e1193119b633688ca917722ec45e8663117d17a661880a3167d041616e810505ba0a742f4916f22f140b60288b3b0d2230b262ecb67172a04bc5df4b7398ba40b45a34acd81b22b324b0cb7d01b22dca462c12b026e345a446d257075a0ff47304347868e25845b34347868e33c40988ce0868f04ac0928d34831306242b3855b11150626446855d118904661a381190311040e16e8102a05b31745a0812f169d3ffe46285591119046681681189f1b016c12b80b29e5b186c7964e9b9f1a3ffc74d5167a2ce2382938c02924e1410e0149042a66700bc7575331806647b28fac16308c60fb427786c30e9e47d4054532fa3da4cb60009302a65713bc994c13310d5121e23284871c7d4c9e25d859ca10f146410d9086a5c3058c97050138062404c81953259c5e1baa991cf25039616042c1852d0a3e4be430d8efd0b9611dc1eb5321806204cc8374fe7809e0fcc7f3531f8c1239442ec857ca2fb0f848be931d802a3cd298dc035017a026a98cc3ed0e321c7471287250e6e41dc47784a708154c5e37f859ea62b0f9c9788f3ca627095411e53098922109a435c41f10d6439272ac3df08d218e428a849d08364c22125ce5504954afe20283d6a13b13bc84e90a2a0bf16042c185210a364afa48ac621114908361f7820c8b87245417e8928896b12d482f44898b92170c23d4409883e10242444d1d82c6) (ReplayFast.packedGroup 6 0x34ea061c28d018512de25b86730cfe204225bc7e90cd61f9a061c3cd00460e142f7409b896e026c0618553004649a405140c381361a0c1e68023070a26644cd85ee8137155c341809b150600b45e6899b13320e0c2a683cd070a0f442c08583133a145c8b08617035e030c5e7409b851a026c2ab80310a9a0f342c08517071e1c643928595115216ac5884595933a0f341e88594813715342ab809b079a0e1c1e88dfd1abe2c8c531905d0b063ce470445958b2a1664991465982c6389a2abc383197a331c1f384b701361be401890e5051a0e041ea83d1070601440518553077a1f1c3fb85571402355c5e98659071e145c368455787ce00c489584f50e6a1ccc75a871b0e4a112c1c78557073d1f1e00b801d10f610bc04147c59d2e227a3c6ce250e4a164a360c0290d811d7e0518dcc8e2f156c2ae87c48dfb1e5c2c8879c8df32d5c341ccc7070232c400b908901822f9c831801721120304341838307da1bf4583802d0df21c64391871d1c4a1acc39b92868dfb418c00b908901821a0c37e86f9005a2ad237ec04f26060f541e887190e461c749b18e250d661cdc58f90771fb6067489146f9879a3efa341c09b079a2b645e9802d1f7e196604d83831a8e0f541e8931926c6356a17fc2ff0f960c143ea42ff85fe0bf43e34653a31a1cca2f7c5810b063d34747459587a216522bdc3d1264514368f68bc28137143425b809b079a033406780c717762a0c59f85ef005a3efa286c4b701360e0c018857b0142033c0518cc707da143458380432282420c9138d7a8a1b331c1c083830136033c2bd80a1096e028c2a983c10b56194c2a9850d1339194e1c083830136033c2bd80a1096e028c2a983c1070e0f443df8e8d04da1fd42d085551f122c92286c5530062008c00b82130a1a07d473b85170fee0e3c2af92388ab3183c7cf855910e517a63af90e08af715ec04784b701360e041c180cf018e2a742f48c39183201247ee457b813615ec0638c428af7023c04d8381018e2d7430c85e889832d746e7409b896e026c1c08017003a0e0c2bd84c113d918662d58c568b330f349c4409b879a005c04d85988bdf0e0c5d883d507a24c649b18bc88b3316642a980a316ad166600e83d11c6516564a78a668af70e043c6454d870632f2260c229133912e62ca9186896f0e04658449387b64c2a248c21b120903e606d819b01f1123602b92d488e711bc52c445585e23a0c11f44458e3a1cdc7ed43a98a4a2d4a195c4ed25c5083626f820c854b04d4122428f805a4812116d37f0e6907be14780d722c106461bc80d082a7149429784c102a5063e231832a82a707b40a9819103de1a2c46d828d031d083e11682a5026204d45a741ef82a607b4292857b051a063c98f88da831f063c73541afa736398c2ce418f8a3e149486f820f035e398a0a9c19109a2063c013852f0a4a145c1d4815303de36fc700838f07d244920a9c3a9051a063c01d8027002614bc292851702a50ea62928cc2832314940c88cc30322063c01d8027002614bc2928517051a0ea40a9c153199611145d091d1179511166658cad10e612dc09686fd23c231a21d4cccb03df32b41c7920319a106be2bd8f59222a07ba0a9c153088a06ba0f7c57b0cb23d6430c9160835f10042ce40c381860e3a0c8c18f03de14bc292857b084e064498f91990c7606bc64c83a90833120465343a991e624441878920835f14942bd8191263e18ec0a991990a5e063c21381ef006e00ec0138517035e0e3c39186bf0752326c5568b4f270a136c27a8f2f0b56332463c8b730e9a33321d4c41f11e6244449989391242135419f830f0bdd06be6548c9509ce4e120c8c52f031e109c0f688db0a6617e40d7819107521062222c5f9002e147c292857b233e0f5c86d847122c110662138ca908aa139c2b38940875300dc146818f004e15ec28b838f0e321c743928737083e2ab42d591e511c2333465a8cc90cb23d642399160835f109c0d78ca68323064446a41af88aa12040c8c567126d063e0f68599031e0ea446d85f90a3e17842bd8525051a1c5c00b83d7233e06bc0f68599031e0ea446d85f9032200dc28f85250af617841468717088a3d6420c44458a9a46b42274419a1be39aa1d4c653007614bc2928cad01462d4a173c2e711fa19ac47d41af875243742224191892a005c2498643002a004c0c884b91cce4be20c8c643002a4be42488495091a194c2cc86390026149408d8191036206bc72892ef1085064624684951cd6047c1a5811b09221a0c0c880eb08311a0e24a848d0c5e28bc08f811b22c239ac1a582c10321194e31c85251ca2166401b81ed0ca6101420183ff22da236c6618cb91562485c66846538c721494728859903da005c28f857b0bc20f5c14687170bf2236c4e445998a4a14bc260c03707890c6e0518c2c85cf19c433e88fe831f18e4292857b263d054e146818f03de00dc0f680170a3e14bc292857b0bc2145c2cc815305ce0f4c18d86ff13810c6e2fb863b26450b9e7ac83c082a7185c2fb803b0026130474490cf0cbe3f0431d86390d0e48d4173815316e60c040c48d9706362e522ccc5f71a2a23241eb431b8c7218ec30b85f70076004c8678fc1246a2dcc439418f851a15ec18d86170bee07bc0f6851f0a4a17840c791608637185c28f857b0bc20c6c32a8651051a)) (q (ReplayFast.packedGroup 6 0x7fe1ea896d0042047c30d82cf0132046c0d883cd070e008c00b83850706027c16981ff1dfa18dc2f0863503f208ec79a820f04da386c2b287ab0ae6323a0ffc09907aa008408d81b1079a005c04f896d023e186c16780e50bf207fc06880790f02028c4c041ff81320f54010811b004607fa169c3d512da008408f861b059e06ec120866e859f17d42ec8efc85270a4c04c42cb85fe1f6c25c87d285930c4417e87ae84830f3414682410b010b0604c8381070601dc1df41198baa04643528626855704fc7614295870e0e141a14293836e465a071c0e3010509062f0829283ff02bc11d40e59ffe0a340dd87e101ca1fc4340809b0d2e4e2a0ddc09904de14d2072c1bb03fe1fdc14a8241059e0b5416487e10f421f5c32681030fd6039422587ec8483026412087f70ff619ac04d82ab01320d5c34982c10ee21c5416582fb05a61f5c16d919b065b09b473542d3861e1f32165c33f0cd60d7214ac1bb03fe1fdc15582950cc21a1434487f90fc2173416785ed0ee21c5404c826d0f9a1f4418b833a85570e1c1c185530ab63a343fa42958132026c33f824184e21f820ffc1bb05d21f1c3fc868b1c6d06ee0dd87c70ff106ee0ff87f70132008c345809b05561fec33987e103760b9413790b9048107fe3df80990046005c2fe8567052a15e43f982cb0ff207fc04d867f0cd61f843fd81bb06920cb43eb81f7261d07fe33086850b9e1fec2a4876903fe1fd2165c3cd1f890a5614a809b0f8e19ac3fc87fb0bc20a3414942958f7e0a543f0868f0d121fe43fd90310ed21dec74887d104de026214ac7bf0ace0a3414a87f90d0a1fec9c583d10bf2253c9558a5f0b221fd2160c5ed0ba216543f5429586ae0b4c2fe8387070a188c81887a30d261dac3b886f70e2a0b2c3ee861f1cde1e942f387d70fd60c4c14a40998582026c04c879b0f160ce433f87990557176414982ab23090ce6160809b01321e2c339879c8583111c04c879b07a219843458685094a0ce4299859d09960b3c2e982890bca0b043ce86fd067e16cc1ae82fb27160acc52f926523350b0629983870702154c38b82c103d614c22d9c7110ef61c4c3b684a5067e132c16783390cc217b42d985910c95174e223879b0d0a1e743c484a5067e132c16783390cc2156c2f787788997111c3cd868b0f310ce6223879b0d160ce43cc4343851217942e543398bc6132c3cb833906861294223879b0d0a1e743c48783067e174c2f7c30f0f090d0e19c84a50cc215ac3c487950f0a0c3c9ce4339888e1e6c34284a50bf217941c383850512172c30d83390c2619841c185ef0ed21dec3ce83430c964c443c345ef8f3617e42f28387070a0a242e5862b094a0b3c33083810bda17443b2878e8997111c3cd86850995178e223879b0d0a154c265c5490f2d12e618787c888870acc9af44258886109426544478132111c04d86970f360a349c54339867e0ce43ef4447888e1e4a254c5ef0d05129604c878a888f0264340878a885b2dcc3d94099879a005c216809909521e6c1ea838700460e1400e83d1004212e4343868f06f20dbc146878f230e1e743bf85e3088e1a342e585f9129e3b84252468d87aa008430d862b023e2d6225cc79b051a1a342f18293097116561c083850b291a36254878e885b1e6c2548381070a1e3c2f18497085915261c383830f4e1522254c79b070e008c00b8385003a0084254809b0d1a17dc30b875b230e0a3433e85cb0bb21e623adc79b0d1a39743c886170bee0e1c1c2828d0b96176422587988d1b12a425cc09b0f361e7433591990f3112a63cd8023002e0074010868f0d1a12e2252c6fd14b5111e25484a1094a111c3c841ff8eb616440ff479b8f8e1e6a3f1c7251ec51f0e01890148f031c5c3e18567101512a625487808f4f005c00e83d100420e0c9cd91f50b391e961c383850512276a3d1c5f50bee1a4a160c2c10aaa156c40444cb89961e943d387a28997132c3d384510ffd132e40084570ff9110e1ea838507a20e0c21f844301d6132a223c385070603ac22347a7889a11243d346f982c64242165c2cb06720c0c84642b7856e1be22f7c4d10bdd0a562eb82948fb3015c446430d862e0c323eac67312b51f3e1f7914483cb00c41c741ab8356079225ec41309791f2e1a492108f8f188c7ff47c1802a4222053c029014d1ef614490ee849300a4124407387e64bc2038c07100e51eee1e7907a8df30ac49284551a556154213dc3df2521077e23e827a83b307643e087bd03be1eea326c381070a1932331c6d90de917be33185ee8da3325462f812b16911a0e33187e28cdf12dc04d44258bc60e041c284248cc71a0433988048bdf19c43f4442b8bc610aa196c32d1c9116661c08383077d07663e781d903b61f622cac5e3268915ee1358e6a8a6b008c11d42c19016158440342938bee185c77e4119858a0a4a061c28d079a026c06182c1133a14d408c857a8a6b0e0451585a914650b061c180c302320a341e8894f1ffe14d416081ae8a6b0f342c042c1879a0e1c1e88f390c2e3a0208cc0c301360e041e88595145604644a78a3282330e041c18a250bee17d416085f907aa0f4401085351016203c331866f0c9220343f28a2906da0c9419784cf01b204622cac28d0b31030e04d838107a2030c513894f0b5a28ca2abcfe11c55153699a8db309f2) (ReplayFast.packedGroup 6 0xb2c2c185810c7e14c417fc5131e690b2e04c8c751ede0e1a14dc2c7002e0f8404c802b18ea0f9c14682cb0b0616047c590750bc218bc28b851b272a0a6c205831b05fe0c7e1c78f890e32084c160918d0b362d0413a431b980e1384606429b8b02145c2c1828d0e6a0c6c38d838f05350b2e1f08099005631d47b78bd318fe1e3438c85810a2e0e3c63942c78596026463a82c707ba00ac1f391f7079a160c2c08425063e0c6c882431f851a30244cf9029260e1ab418f8c06884b16042c1802b07ce0a346a989f3180a40a410d930706361aa44748d5124d6102a1eac4a721cd0f368fb83e705b60e1c19d83cc87a31e3439943cd85b600ac1f38d5d06a70a5488242c78596026401581d318ea0f9c1f183cd0b0616042f085310a223d441e882cf0636102c8e584ed058e0d4a167cc09059e30021e8c02b1aa634ec2488c04879b02640158c7507ce0b6c1988387079203148728d3e879300ac6ae84911a810e1e60480c518150e168828383811600ac02483e706fe1cd439987371c4a1c943568e2b20ee4794873806904020d0406f82170d9a1b8436b875d0a72143c1e4910d08ca05b2165cf9b05950cee3c68f28859731d404c82cb00560f9c14683e30b060cec163829b0636102c8e584ed06a734f41a1c0731a850c6e00b80490e661cdc8c682c10d5a0f4c20091a30c2e01a4109831a853727a414d8c0086770f8c2c08517051a34ec4f9838f053630149bb93191aa10b2e63a8099059602640158c7507ce0f8c7b785810a2e441439a87330e363894392838f1a82164c6004331852631fa165c02b1a7635541f180d9180a0b2c2c0431b84ea1a1c5a042958e661cdc39286ad26f5026618d8c6f052a026218dc0990a5231ba160c0491c4a1c9488f920b23c909269448d2a813309241988249067631d4160809901b216ac17dc0a316f5026617d8065051a02641ef83430b02160c28b852d0a3e18bc1c793950e321c8c06887250d664aec9be831b16550d0e1f38d5d16fa16bc4ea8d611066102a04cc04918fe0d0c04c85331ea2028c2ae85551db23d740f240998092479404c87270e5a3cec38d86b31e5e07941c68f7d08fe354a1a1c3e716ee2dec2d789d516fe102c92289d300e62caa160cc750492323c2d78d2f20ea0b02124c33b0686349463a89af16e234944f289e70aa6019469d83531a8203642d680d11802350c12492a31e5e04dc698434da0a61eda1a1c34d06760bec63a89af0aa60f9c0328353068603640518381a1ca2dda1a9c35306bb03440d343539f521dd4115825f24f10d362a9833b05f631d4024828d13c22db405182931a5a3d44299853b23ca026414e87271a523cec38d8f2f08fe0e32198c3311a490d0e1f390e51aa90cc61988d3e8677019419d8c6f06720cfe63e85ab24f90cee1f18c750582395c81191530182048c19d85ab0b5e0cfc69d8c011a82350c0398d3d08c6472c26a822c867f31d401685810a2e0e3c38c87230e4a1acc9be433b9a7e30240168e6b0b02091c28b8ea286730efc2c343318b562d746a0431188d2431a183cd8121cd0bfe69e84e11a850bf600b87251f1646e469e42fb805200b45b842db9aaa03146a942d598fe0b4e2d58c7c859f47c47ae90288597145c164c38f0f1a1c62163c3e700564392162c5ab1a7d0b0669492af1a49046600b83db0b02160c12f84051ea24afc98390db1cc6419c15f82af057211dc08c42b38d96472a14ec017080a0f7c9c98fd48537030402c429580ca0fc2149c0d918e90a1e0288acd15ad07d60fa81f3039a17ac2e54285850a0a1c34d4207840e15ac731428b802e4da20cfc16707ee04b4713419b90be067c0cd819710c50a262f38f208007013c1f986d5000640ba120c46f093508261848307105107fe00b906b1f161bfa0fbc2db03d60a6a0ecc01706a608220ddc8db1ca623620b0c01722a904861968376823f236473188da823306343db40f987e6057483b8e2b02c23d0a061c55d221501de1898118802f01dc00b8381079a030c4d989b5070a417a072c0292381026e0b1858c81330f9c7ed8ff7074501de1c08383077a0392011c64f1d1d00764a5818a802f3ffc120801703760074254809a803b005c12080e50132166403b86390849005e00e927b002d00864b08bb925062e9a00bc0e50482007401180210582005c2ca8e87079a027c2f283d5096e026c07c829d05660a5430d862b023e10b45b9879f08b21ee207cc01d0042008c07280171d0e090425b809b079a027c14483d5070e0e14193863d0c6e047c2fc82d50a2e0b4c36788731301008e149801d06620a24221938a803b03941c08383077e007424a8099036e0f541e880210a16141431d814f00460484267828b2715008e072809900f2007424a81b70a1618ec347812309a2188c1a682cb051a008c28b8409143a4e2a00ec0e505820e041c181bb03b2007430d93090f661eb43d8879f0bae0b2416282c70df61a8c2cc806501f211343d484b50f6900760ec81ff079a005c00e809b0c5a18ac04f8b72803b03940ec85b70b8e16f40dd82410cc20e041e68387002e00741e88383096e0efc30682b1055a43c479c850a83b30a340dd8241059e0bec33740238046005c0fb82cb03b2320a17dc63b03fe008c45242d581320e041c183bd077e01e42b942d381320e041c180cf077d))) (q (q (ReplayFast.packedGroup 6 0x166606c91f71b8116563c686a88b270e3c2c6c51720f915ae64788f914fd08365f6820d185514e69ad8bd88a6b323c47c8ab0884b45c45a24387a40e2b7a19fc401129e38f417742db8c46427216ac13502522ada143d35b17c5092620084b480d301a463a41f5807208a40fa40b188d20a2a034c0b1067e01a20fac3d91f8614bc21085850c5e07d2034c0b105aa01a411ec255047608f483a820b03fe167a034c28700d201441c380b105aa15ac16d842507b6092412a823b0b0208f42c181c70416145c2cf85a1069e100437f82830d0e09d410988350dc910961ed8bfd084a16bc83a8c0c884b00bc1f38c050a6a139c121840b0b062ffc39a862323de1d1421242db87ce302416d9289222214e46ac456b85aa2dec0288b2b0ad6161e2d7907516fd15ae5bb928923ae14e45bc45678c62160a2b2c3e726b115365be85ab16f501a6058806915aa15342b28a8925122b4c2d7807315b1159603480b1050e15344b7828d0231153603480b115aa16ac56b454989b63aba124cd29049214ee8eb85398802194a29ac3e726b2301206ac401222502c6058901f050d005e00b80d48a27005c9c640e7802e039a287c01726c913ee00b92be899f005c4db44b1802e12c2265c0170f7901c600b8070898b005c82d44b9802e436a25bc01721a912d600b8f088953005c71d43d7802e3b02177c01707ad009600b802484c70bbc131823c88b3005c8c58405257e09948ef823d04760bcc0e8820b0b96169c2388160850f0a1c639444b8c860b2a143c44b050e02c4348805108b22f4c2d78c811f9a18ec28b89df26ea0792252c9fb1aad116622584590161126e75590708597488c39a8fdb09a23e8a14cc29910e50a1e63982cb08962d74143447f8e4e1c6c0f24287850e11665048690850f2d74034828715ae11362d580a288970e1c5a1441782464dfa165cc73070e01a45a1841718de0b2c2238690882f01a420b4447a3e21c8c35f93990b5e4b7a165cac904860f9c14693991d623a9435c84d10e3a20c48f88a0725320b2c14a8ad48887005c7c544259c7e316220bc425082d10b628c82430f85109621280510d2216ac28c91f110e61c8c8a18a550d7e4c649bb9399193910961f3806915922b4412181371d6217a426a8a0b15122b4c4e98286882f2b1c6918d2900a204dc2f48bfc879b145c7dd918c87933d6c13e42fd883e0bf21c3c0b1006a422406580b086873fac399431fa14e472a18dce250e66475a17ec4e71e26475a17dc7310e650b6e6af928900e63562163c4711d1d0a7648a823e8537118c26a84848527107c27390f4816301a455040ad802e00ec7358f25039641f405880ad26ca0094310841722c1076e00b83e3257e10147c5829d13c614ec8bc8fc9264a1672072c04908d21c3c27d84c502ae10c40528e9721cd02662fc924880b31014060894f00b101a60ed8069053602640158c7507ce0a4c16380e523f20b6c17d8fd91dc63abc35a8e250e4a463483b90e70802129c6ac42fb848641d479e8d3485b730245ff8243202103960728387018a488479d939923f234d2163c3e716f62cac81480c50d522df439290e7231a100421a8b788527076c034829b013231d414982c705b60392167c20b24d103966ae80e520210b1e5bd8b7d20523d44354853324390b063938d450e59076e2a98069013231d414681db23f20a5416080a31f3634c49cc82fd0d690b0614d8b42852b10147a8894f0a760a720edc069053602640158c7506620b044c682950aa60b04051806501a2090c16381db0a462542163c5531f360b2a14ac2c100560a52160c06501a22cac5be802b2576076c28b8523071e2dc214ac98d01cb090c8fc8d3680d30a6c0348099005631d41f38065058e0bec068831b059e0c7c814821b0d52039447482950b5e1c94160840113be102c873859b094e09e43438d5a863f16241f389f713ea354c1c1840b239613b46ac80731abd0b3e60482cf21360f6c8a185af2316303218dc02b16f62ddc5959029052a16bc8e586a916fe2de432882c085f70b1c16dcf5104163cd2163c09918ea0b1c1c382fb07b60b6c0628b7b24423cec2d693991abe462c69a42db85b600ac1f38d5d16fa086c84d88e9024604b452a815721d2316217dc3870792031417d8d3e858f31d404c82db052625846ae909b025a29544b88c5880d33e6c14d809918ea0b1c2c4855300560f9c032831b01a20b2c95d80690a2e0e3c4f389e51a760e0c8e5840b1a7a15341a14069805601242bf8fbb231a3f9c3548069042609dc13e919924310c6e02483e704be10147a885a3129e14cc2a091e50e4e1cb43848f3b0e361acc39b80690816084c13a831b0afe145c1c78ed486370d24202825f051a1a1c30b865b069a0dac1078f2f16850b1e2a9829b013231d403282c701a20b2c18d802b2576076c28b838f16e2488479d8ccf1e5d076e01580490afe1e343548069042609dc13e82470f96447c362870923ca164441b81db10b50c6e5be80a31a810b2e59580a318010b1e04c802b18ea0f9c1498d5521ca350214dc2c705360b2c1f0803d1d8601942c18497078644f2165c29b1f320b1a14dc2c70536005c1f08099005631d4165831b0b0616047c590750c5e145c18f8d3f0b5e350a18dc02b079216b4062878d1a7e357c38c863909650b2e1f0809903a6) (ReplayFast.packedGroup 6 0x1aa2309c5ab199917ce7c280358bce00d465445e7806a023c1f3839d20c6194c62f8f8523ee01a405690a30e6638943928613009216ac5e8866f0bce4c0c2f94613873a3e1403491f7051a418c1f18a8712d6013c98191770c262b14341d3070b0119be54f88f918b5194e1f183e7073a11943298f85099a01a409186828ca70f8c01a839d0ca646a49a880691c722f62329c46507c600d41f3839d0cde194c0348ce10d0713bc11690a28ca7154c1f180cd21123e9400a92f90ca62292337c3e3011e0e7405680cd21123e9400a8fb48ca70c842c2464f89de01a2313c1451d8502f617d91ca806b023c1ce862700d202b401a80bd18ca193c2f68bde8c9f227c36286ad0e124df4310464d9c4a227c5ef464ba0c62a142f6c3e326a102f61ce8627011e02b42d5839d0c4e00d403483e7214617b439a874509de02f49738ee917a102f6047839d0c4e02b401a806907ce428c4ea85ed150a3bac5594035811e0e7431380ad051a00d405e8bdf0b56016466640bd806a023c1ce8627015a01a4632889f0d861c6c8f88c8a806b023c1ce8627015a01a41f390a30e6a275438d91f118b62a8c71c803517aa02f4844463d988e014458a4637954601445ea46358eb227b2316d3771f7d18ae0e58fb48c4f18ac31380cd07c618b4318cf6f17bd18b601692bb1f7d18ae9578627873a18841c48427019a418c1c483bf083e210a310d0631559184e8318ac08c1b1f047da460396ba31222fec255262638742cf45f3a05646342008cf88bdf01cc12486448bcf2f9444f8c6a8baf100c30140ad84ce02b403485ed0bcd02b613380ad0bae2c9c1338eeb0159179e13380ad169e175e03485d70bce17b61f385ec8bcf454c1f1804f2606380425480731a2e38240ac84f92619175e775915317c50d766579207156502b6056826707ce01a42eb85e706ba2efc59d85ed8686428a1aed01f06b9179e13385d700d20ea42f38ba1240e45bc53f45e784ce02b42eb91d906b9175e2eb8f9b1e6e418c1e145d78bce454c2eb45e780d2481c2f1d153195917565e2901f14f9169601689c4815b099c05685a48ba7014458b40ad851a174c8a980ad1cb23cdc05e83c2815b28ac05645d380d24b9c8a985cda40e2ac2056c0ad1cb1148e2919073113e2d92291cb390f9e2ca2133c1db04ce17345a98b490a46403a2e7c92507ad17360ed826700d22d1417c85c6828711bc0a145b388de0f5a2d2c0d916a9050e0a190ea850f2f2c80f8ba283b7099c14385d30b4a01a40ed85b300d241cc7cd8cd08b6741cc65541db83b62f8c106c28d00b1076e03485a50ba60a342d98f9b03b630b46e2908b0bc5076e14681db21160a341e88a8f006a0c5460d8ffd0419076e51481db185516ce64785cf09ea16cc2ea901f0b99175621a803d01ea46e4395872908ba106c291912c8b670f4460a45a580d217542d2804f260616ca2eac0690bce481c019828d0ba9179e1468c8f07a22f522f2c0cb1e81178e7878af88baf418c55845d587c2110c02c90630b024b5c54b45d387c212da2e7cc0f140a076a2e6ca8b12e6076a2d9c44319190f468ce81da850f099c14383d10b6617348318aa71f322ac22e6c0690b9e00ac2e645cf8b9e323a2d9c5b320c62bec7cc8b208b670f9c03485b3005603d485d911d02b2091c2e98f99251634822e9ccfd047600547fe45b3991e3e646b743d184ce0a1c2d9806907a21a7a2e8d063156516ce0348c910b4b16342e342c980660b22143c3e100d216cc80285a50ba214e47cc8287156114e629c8aa68ba30f840348065020213d407a900f0b0647e431f82a10ba200f42668f990a3a125c1e18e788ba30efc433887110d2142424a84cf10c20c6460d45a580d2481c2d284c50b8e145c7dd45b3991e16cc2e7cf99190916ce90385b28b8f00cc7f8912a8b7b100c17745b387c22f5498d8aa28b4b169427c84e318a24d6c58f45a580663f6c39a871b0b2515ae27c84e31b1d14d620084751c4a1c9443a8e2b2216142c12385330b4911561789168884b41dc7158157048e45a21d1c401096a0cfa16dc5f10be60e7a133c06904ce0b6c1d1805120c62cec027907323ae38e49c08bc50e6610945b343a38746407c028906316624a4c034907323ae38e49c08b9f0e662d7c212c15708ea3894715824708aa08ec00f93708747418c1f3842485b701a413382db0ad6099c16d8069074614d42cccf9b14e914d647c8f9b17050e8e13382db07ce01a41c491a1077e0e1c8b88a7085b701a429a83e700d20e8c2cc803d0a4613341cd857f0246106c16d4599954e23e464243a387c60f9c034838923420efc1c38aa31f660e8a1c3c7370d5a01240168f67070d0e8e8d080331fe1099e1339063169d0e1e39a87330e361c941c78f490745099e0348267171229ec0158f8703f62ef4354872523ca14cc1c38bc108023d448c68b36870f03643c68b3684cf01a414683e30b3216041338c8f14a62c540158f87240e38049838dbe84cf0f8c2c185810bc2145c14680591f36146c2cd8ed104ce35ac57a908b1b79099e1c380330b6627141338fda8b33332c03485bd0b322f7c2e38f9b15e9171e2e3802b1f3637042e6c59503f5171e7cd8d6a8b7b01a49038aac8b67481c54a459b880212e419f42678e6a1ccc38d918d071e10040198d8680b30f8c060805904cd)) (q (ReplayFast.packedGroup 6 0x1cd479d80912182225c61489711b2908065ec81db873a070e03480b7818e26849348253003609e405b80b306da277c0b88202823b00bc1ce81c300d2076c100902f0c26090c34f87350e663cec712809120ee048c0ab8c69023a0bc464f420183b60e740e1806902ea2f8c0288ab083b7070c1ce8069005e076c12182011f3640bc944869f0e6a1ccc79d8e25012238ac83b8123048e055c11d91f9003e33b47738c9c8403076c121828d0aea3e6c10045758386076c1218f9b0ae9173e2e7900e8aef4c741cb4201852a08022bac20101b247e46cc4201a3f2306a0edc1c3073a184c03441c383b6070c12191f9193d070e01783e701263abc35a8f3b1c4a1c940e19221221638ac83b8201068213cc2d892bd0ec1070e01783e71d5e076c1ce91bf0385129e62a85ad18a5070e268828d09b613cc2538051018e25e458d8b23080605ec763851523d6070a253d07518a9076e7cd857503b615dc12191f907be4a2464e9005096e328c2d68d9883b700bc1f381db0486176c067823525ee1acc13b8ca3048e434c88841db87ce024c75786b50f1a38943928e2b20ee23bc12384a703b649b42798dcf01aa37220edc3e71d5e024c35a8e2520ee1c9447784a70f1a076c57d45dba3f22b9a2bbc04f005e02241bf80930d6e3f8c35a878d042e08547128725050a38ac83b910b0682036c2f88f428aeb3e6c146868f052a031c02883e7073a181402483bf0d66133c351840b108e1ccc39b87250d5a3d8c76c8533042615d42bb85db04f91a8e35192171b911ace1bc86390a023f2485885710d311a9665886a38b5a13846e34605851a0a54063805115f625d41df85ad15fa0de421186390a02181441d8149109a0a84573831310711a3e7cd868f151e46fc90b82431856268c60d468f805e0f9c97b8c1b04863abc29c84f3185602c4618468d80624a82337d0e51779194e8728bc08c97439459b4631806a2c9a314cd8b1f9a3592310c44318a1184e01785f387ce405a2f6c6290d25179e80f8aa28bcb00d45a945cd806a2d522a4c3e7220a2a5229cc3e70a9112ae21884aa867300d45a841db81aa2bda0a3c035168902fe09b82448157091c18d8e2a812f29ac01ac035012e00ec05f4097806a0f84047839d067217940ed82670b9a14e404b809d018216ac54d40978a72173404b839d011e0ce40ed8267028e01a401a83e70b56275434d91b3018202ac9528cd28a73173404b839d011e0ce40ed8267006a0f842f285ab156616ac01684911921025e19c803507c2025c060809c812f173401a809706720e740ed808f04ce051c29c869a8b9b00d48be81468a7311bc1f085390b9a1b1483b81570236004c04f45cd8e1245dc657453987c20d7698e809e867300d40a0814683b73d3c01a40bf9ffa051a04bc147251600d601a8097017e0e742e6833900d239641f181db01822f7a0edc04f26061a3c3094097a0c6076c05f808f07ce0e7404b8069015a13bc20585e70e663894392853913aa0f8c32592b322ee2abc254835c8a7314e42f68bd88a730f9c277840b0e661c9471292b322ee0d743518caa812f02fc0668097027217ca19cc1392045076e1ee80bf0bce228478540cb8196395a05fc0bf0c4218c205fc62107ce0e740ed80bf0b9a0ce403490a30e6a1cdc38d86ad23e240a429c45cd811e0e7419c80ac817f076c3108147011e0f9c1ce80bf00d202b48518bd500a2173455141db8c42194c337906307ce0e740a381db00d2428c39b86ad205200f484480c1150919be01e862117aa030484440bf817e2f52329c147011e0e740ed80ac8c43051c047839d067201a4056866f0ca60f8c35286210d191a96047839d067202b433780690ca60f8c027814709524c0c66446a387c612a2329c5ab0ca6418c1ae465387ce428c39a871b009e16ac98181470ca623e48f883e30952418c57b4653809e4c0c0a383e30ca5188666680c50c411a3e2548cc88d1b013c98185ab1b0e12a46c4466f811e0e7419c80ad00d2013c0a393030b5619bc47c85d1073a01a404780ad0cde23e41ee906309522aba337c5ab07ba194e64884a9191917364ea8c84867340240a341db807a04e476141478cde0ce40a385ab18d5051e0ed839d028e01a4329866f006a0f8422185cd0b02145c63385a518bd076e1ce81470ca619bc04781db0d1a316c0628c6a8d1b051c1ce808f03b6154c34680348ca70a3433780351e8e194c8318a8700b203645624653873a00d43378f4700d20f84027868f1cae032c32993030b562b042218ac48d1f1a3c72080348d1f00d43378f47073a023c0ed85530d1a16ac562468d9e6a47e410585fc8cdf0ce433780350d1a47dc34790750b5e2f9a347c39d0b9a418c1f0889f0d8a1ab42d79005156a40a4649468d867219bc14680350d1a1a3c7b7869b8b562f92347d06307c20164221858117b22a145f085170b491a3619c90630cde00d444f86c50d5a1c248bb910b0a661a34657937d15651a368fc85fc8d1714644e245cda3d2032c7cc8f5486730ce43378193073a023c133934f00690ce601a866f073a064c047826707c2395c06583390b9a32b2344c02d092119be1ce814700d1194e8a98ac2828f00d40a3803507c23b0c00a864da3f23ed201ac03510fe179c6328035007e023c1ce85f3015a01a401a85e7155a322c81491f70c9a) (q (ReplayFast.packedGroup 6 0x1c940488e2b20ee057488588ef068206540cb85f10a6e10cc12680f90de20864300870101a6075a2dec39d0aca01a401783e70be6090c27a840b0e6a3cec04881250b5616f42e980511565174e0a18bf88acb154c2d585af0aca4a240ed82430ba6271c4d18e0e8ba70f6c80245658b5e16ac01785d3048616f42b2814904f5174e1ce85390b8e01440638b25163a3adc7638e9d0a29171e83a8c568b7b2bbc0288c228acb186402885578b562c922a8c5ab001d0e86017800f0aa60e742d785510aae47c428c87230e3a1afc39b939901260ce41d085490b8e01a22a4c0e90a910e8638c931926ee46341d08e048a930e7407280cf0a91155e2ab8af51b860144614928900e636f22abc02f073a155c03485f30673090c19c4557a3f2325412193991e761cd40ed88e10aae2bf457b86392695155e0288bd88aa316bc2d583e70aa247c4391871d0d7e1cdc9cc840b09a233342a9844b1062271a2a8cdcf1b822bec0288c2f251202c46e343bb8e6e23821d0cc9d0796462a1cbc5010edd0e1e06780e4870b0954989859b262d0cee14380b718910ce683a91f919450bae6cc8dcf231647e48768dc123ce33f2143ce0b07b6076c8c582431b45099e1468553073a25dc12a81db07b608ec2c185810486082c9838aeb0b3e4b34141425b8ba63122100c3db04aa02dc2c0823b2626160c4b393070416188c54b859f267e0d3c141894883c3462c64e41db809e00bc1f380930d6a078471281c70aad039612a8f35262609e4105836506f2392c2cf84010c3e196a055d1ef17e5016e7309268801f076c01a8339015601941ce800f04ce064c1f3802b077608041c4805b04b6039419d83bf26ee10041c39147231a3f6c354845722450396007839d04ce02ac01583bb0402016c072825b806a0f9c12d864b21ca0e8212dc38900ca00d41f3839d077e0e5c1c3838480b70e2403283e7073a016c2ca9123077e0e1c7ed878d0e32473202dc2870b120e240158065051a00d41f3839d077e192c1c380c702f61bb4201805b1d6e3f6c12d84d109920b8470983730aa20bac865428787be0a1c1ef8469006a16b41cb85bd167d0e5e27e83890c720de428a86990bba3b1c5934385a2220e5c59f4383818e42d2100c3bb01560e7400782670326159410083851f3600d41f38989130e2e745d1838300e6102c2768ba4870b00d47cd844317450cee01a83e7132626541c28bc081cb13f4234803507ce03945ab91110e6621d42008b5481cb00d41f380e516a908062b283bb001e08047cd803507ce0cec5ce4201806a11a47cd828b0401166623484031ff515961dd839d001e099c01a925f164d0f56712872507aa41da1ddc00f006a2d4490b80aa87430a344c78fd717810e5e1468bcf13363f5a055c03501560ce60078b448157003c2f280ab073a003c1338339006a0e741f38033072e0eec53483a121ca29ea1d0c0350742110c54043bb92ca0e2414680c71fae05ec376840300b63adc1df825b05c2384c872855106e60bac53d84fd21950e5e01a8a7d016e4a24534433980660e740078267006a0f9c19c90e5072e0eec0678235006a0f9c7e78247216238ac224d2fd17850eee19c83a1088617321d0c3df050d0e5e02880330c960e5c2218b3c872f0144019864b08d20a2c2d68b3e86730144318928906710b2612a8fce850f3ecc16440ab801e00d4055805114ea3e6c53f40ab8156076e01a800f16a502ae00780350b32003c1ce826703b6033c80f803516622e740558fce83b70e740078267006a076c80f846908860a2c14382018b5a2e920edc0cf051a00d41ce81db077600e41ec85d5010e0e5c21a91eb1089076e4c58fcf0b9e0954203400f801e0804903800f03b6028a100c201191e003c0518691051a0e741d0806901b238b4571829515bd0e861008c8f001e1a444b980a300620a341f38fd715c6439456f82cb0b5a18e45724201801e00c41f3820100920b048e183a11fb611442248f4a8403003c01883e721ca028c0508691051a0e742b2806901b244ac954873504863cec87091350401159600780b70145080654f86a304022c5c8f7929684030a542258aee823b30540288ae081ab304c0288ade801f003c6478f9b190a003e017811d040232b400780d504861594817868f1b42345c1ed91ef1c0e462c510456587ce427c0c9828d073a294c62392830232381a06ac11d040232b4309800f805e0e7403480d5048615940079289193e334497690711e0e31a2007c04f01120f9c1bf8da125120f6c700918b1e0e382468b91110e6a1ccc79d8e25012238ac83b8109048e003a2b2c0d504860e74034802f0c7a1b2c35986d50aca1b5c370907106da3c1c9318bf68dc300bc85946d7a4be30822b2cc4d0aca327236aca9924be2c6a365c63d0d66472c39a8f3b20e2485c351c6a315d91ace0288be28c7b311c6d08565818e43ea06ac02f0c7a15940498f3b0a72488470080d51c0d18f62b291bf0c791a8e54c8971153d1816103857e84033e6c08e8201195200bc302868fa59e4302302c11d040232a4027802f01120dfc94491d70e6a1ccc79d8e250e4a41c4715907711de091c1a08437086605b436b80d3001f003c0e3823a84033e6c10045db87b61602112c403044a08cc1a64575a33a3f5a100c11d005e00d41f38201032613d42f9840b0486) (ReplayFast.packedGroup 6 0x1422039c0ad001e00d41ef807307521602039c0d5009e02b423e8073006a16bc83a930302f507d62218b5081ab00d406a800e83b716bc5e140ad873a01cc0c980ad006a16ac0a38b5483af132c0fc414796ba003a039c00f16ba01ca06aceeb164d034e26a9246812f16ac2f24073873a01a401a8073012e2cf40698bc1001e26bc06a40d3873a01a404b8073006a2cf40698ba3028e3754540414781aa476400740d5809e00d44cb828d001e0f9c1ce8bcb01aa0f7c0a38ba301ba2a044ea9217005a16bc7ed8bc721062f3c268846920ee4b1c7e4851502ae12d4263851f0511051e0fa8f5481ab00d45e58997051a0f9c5e080d51746037454089d522090376007839d006e033c11489ed01ba458a06ac00f073a3cdc1e1800f200208a48f14097801e0354292900f01aa025c0a380ed801e08ac3ba8fa90a4a0f9c7358f25048e0c9c0768e2b0ae61b1429987091ec5051e06a8073012e034c01a8b31255e2cda04bc00f23b2025a06ac073073a01a4007803501aa051c0328f550b562cec5d08595005a470c8918ecd11d6115c8494147851a003c01a839d0b560ea453f8991006e033c11481f50c6903561ce8069001e00d41f3814701aa0f0c2d58f37177e47145d04147801e00d41ce8037019e08a443e8147077a230c42483a8828f003c297916e81ab00d42d58a7e80e7003c1ce806904d201ca069d02b001d01ce01a81d716a5003e00780d3028d003e10081db001e01cc81486a91c4a0354715824707ce1c947b18533051a034c2a98035073a08642d0840102da2ef210cc00f00e603140698035245200d4007807320521aac38d80ef018a034c5d183db040240145e04201801e01cc8de902883b7003c03990290d5203541f386ad0e6e0f5420540d580e6003c1f390290d521c9487384311ec614cc356873701a600d406a91b9220a16bc7a88b39166e0c4459f417b9792110c5e140d5801e01cc81486ab0e3603bc1f386a90e4a1ab439b80c501a600d459e8ba3237244145e38599178101ce069800f0aa600d41f3839d00e611f4273840b0e66389438281db00a205ec06a90771c5646340ab824707a610041c380690402148a0bdc00f00e60f9c273840b0e661c94069803502f60352100c23b08aa007c92940d581aa076e069809680e7034c01a807314f6154454081db088629f20edd28900e60e7400785530786034c01a8a7b07be25941468a6903b613ec221846d08d629f421f84db086a24ec245820114ea419c1ca4201888a47c20edc073001e034c01a85ab150101ce06a81db01a6003c01a8551178216bc5e1807325122ef20edc28d001e154c1ce816d01a6003c0ebc0350b562d520bdd17716a905d62799182823b271459c40df9502014459e40d581a600d40288b2681a7003c06a80d300520f9c1a940d381be0354007828d073a154c06983e7242e04740ba840100e64634399911102da362a0bac16d1b0d047606a92170239037e00780d50b56034c1ce80df20ba01a4648921703ae05ea06fc0d5001e426c1468123073a16ac06980df02ea01a40ed84011dbe131460941db873a035400780d321360a342d5812301be05d4034921702f703a460a40df873a362460b8a1502ea485c0348d8d09fa031c0bd840307063e341b2837305c1035610080df03b614ec06a420183b6034c9448c8c83b7034c31b41d79dbe2f5206ac0d5001e0a340698553073a047412a816d0476361c105923a82db0f7c12a85810476160c83a85e1041607441c2411d81a6003c2d58d891b1a11a414585b481ab4a2406980d501a6075c08e8551088605b20ebc0d3001e0f9c47084350b561ccc392839f0a6605b47a89075032b16bc60c416d95c6014460b410987b612a207cc5ab1b11037e0078d9101a7003c1f380d320521ab439b9105001e034c10d83e720521aa43928f630ab614dc2f886ad0e6e102c87385af00920224017837f050a3894358909b2022090c0ba9217086e114406f88e91c560d0470c86f10dea1bbc36686d90e2205b4151810903ae0b5a06fc0d3001e0f9c808804920521aa42d782430e4a3d8c2998fdd01be3d4419c8c2907b603e206fc39d0b56404402490290b5e05d403492170d563cec84d812304863f74175833b04f6171c2cc8e0e81a70f9c007802f01a6427c06f839d07ce003c01780d3213e01a423e828d0aa64394273840b0e6a3cec0489071032a2f6434d8387040106560918051018e0f0c54f88470e7e05c42818f8d06f242c487e81bc81bf16ac8eb92890e6a1ccc79d8e250e4a41c47159077221623bc06f83410a6e0576126866302d9034e007802f006a0e741d080d302ba065413381db04864a2410c80690d3e1cd43998f3b1c4a46340488e2b0802091c33b9159193908662a9839d070d06560ae828d005e154c1f3839d032a090c10c806909ea102c39a8f3b01220494055805112ee0462055c0ab183d08660748387152906560178553073a17cc04980691e761cd42a4415d82ba16ac2d7828682bb16ac12d40f99896462c60f40d38742003c017839d01a6057407c80690be616bc19c415da3f24a240ed8243262a327207cc0d323f200bc2a9839d01f2090c0748387151903e629c85af20ea18840288edf163d034e1f3802f01120dfc1ce856500d216f402785ab139640bc2f9869f0e6a1ccc39d8f3b1c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c6088131005e090c04a86b90d5a0e1480f81fb15250e161ef846f09f6003c18ec55307a9081e225800f1ce23e6c027844b087e0f7c23782ef07ca12dc0078c99040e090c6bf8d691a4e00c432c4207887e003c64c828d08661af435a870d1c4a38ac123846f07be0e74807828b084a160c290851b05da188c1c2831d040e412a225c28d073a05b421f8445851a0e74237813d203205bc1ef8255201e08ec8b585830a42146c0e782f5070a17e410382c306e609d221fc39d0751021e7118086875309542fe93131c3a4a1444883a91f7510de8908095005e35a221ac02f191110ce8908095115a4a7401785e687ab2cd40518c26879b4c4c1c2825507533cb41038274874304bc5b0439f880a09943a085a123be0a0c302439584923a3c2c0438787be0a842f5863f093d0e0e0b18e8486ff04ac63143539c4a3fba1a1c04f001e48ac69c90331b690cee3828306867304ec87543119d1e41f2183c40502ae02bc9b684ae8007003c0018cbe857b00bc8174205a0e2430462c4067a7320af2031c3c3272d000e1028067001e018c8158003060e330c6448aab18c6086c917430780060814031902b001e330c6448aab1fb2090c15ed1ef1931000e1ce838700ce018c15e800f18ee000c63142bd840a019c031902b07b6013c1f9800f095232244608c77198200bc32c4063801e330c1028067001e0af40318f851699018e81583db001e32242c0800f18ee003c1ce83db014226fc5a68307007a1004031430795563304015934285b7013c0079033113e3432165c04f001e38948c6903308022ed2102c0670142003c165820505af028c6db420585ae0b2c033839d0782003c653804f001e2aac16d8559024604b463182050d521c6476c81e50426145c0f9804d11b10b5e1658067073a0e1c00782d7194d0b868f78cf485af003c46090e110e60f3435a42cb851a019c00782bd1986003c16b82cb05c22e6c175c3e32042033409c860c85c3003c16d800f23522d32165c00f169a0f8c2c085830a2e17842f782cb194d0b5e04b82d7028b051481042d7801e0b5c653800f05b732243448aaa85af003c5a683e30ace160465385170a5a147c19f82cb99822aac37c8c76857b003c8318b4c80cf019c146800f073a02245ee42a9a3de2fc2033c067001e2f7465380e91182406a151c23b0b02071c83042859876309c9048c0283af39dc77c41c5864206f2031d30700c60bba0dec48908f616ec29841a189120bba0a3c4b102c10466295889b085103b634286ea807f00e4297803f03963c9417a81d681bb3a7c5da4073a0d243aa033c06700e5030e83482ee814f0fbc15e4067812e0e740334097801e2d32044cf5101d217e408c4073801e2f72033c3e309f61014132828d270e4674795845922b2006c10585bb0b6e11ec66f84bf0b4d00d654f812d1195003e007902b012e00d4033807300520124044800f03a60f9c1bf86b50d723cec39282850d5a0b6c7b18ed90aba029a033c0c3006a037403980970052003c1f3839d1e5e048c033840b034201a413d814716ba03b46e685ad1b95051e06e800f0b5616bc260406780e600a40248089001e074c1f3837f0e661cdc7128725050a1ab4715907705b63b6403381fd01b60d0487982d1055216ac379403580e6025c01490b3012e01cc797814707ce0a8c20584d101860f7c09180dd012e01cc007803507ce0e7436881bd08de1aa424e87250c72439c2188b5d038a01a45ec8ec70d490a8e39b86ad037b025c02480730052019c0788ed90426048c06e80c3001e00d41ce86d1054601a45ec88ab02e2031c009801f037a0dcc80342a381ba01cc0e2c1311929051e8fc80c281bb025c03980dd0e36079428b900f018503761f386ab0e4e1cd41839122812f0a8c03981470142030c06e82cb07be18e405185ab156601cc05080a3006203742c0862d0a2e16bc04b8b1e828f030c039800f028e3d4c0514147828e037400785ab1ea62a6a0a3c073059618fc31c862f051a0f7c06e800f0b0226a428f9395153a16bc54c40c385ae071417080c3028e37042d580ed1b7d030e050807307ce028c0618dd71f121aa42aa87e2818701cc061856308fd0b5e175807305c20b5c95780ac85d70b8416b92af06210b8617580dd05c22a9a102c725221614cc712907702ae38ac123918d0b3e0f4c7dd89df0bee185c0f7811a838b08140e28bd8840b01cc00782e1038a028c2d58602838b3d4c00741c1838207141028278862301cc7498fad001d0bae06e8aac85c31a3403942d7a5ea01ca151c0dd154d099e1148266850f3d6c8b14267819e49820f8c5ab1959037600780dd0a5e45bc00740dd801e03748ec80730b561a4465640dd851a003c815826701ba051c657800f135e08a401b8073073a112c165863f04d201a406789ed003607c473f916284d304c4650426781ba051c039839d043201a465780cf001e08a403986910b5e478c858924a843304cc66640dd801e0144039814701ba26bc10c85e9195d08660398c2f18a60b2c2d7863918ad037600791d9028e01cc00782190bd237041a180dc84330144039800f073a30bc6248e2d0d2216bc0348c5706f2458a06eca33073a03748d88068840304cc0988da2815b04dc64a4097a6320792039c0ad001e26bc04b807283f316ac1d4916e80e701cc2e640d58cc2) (ReplayFast.packedGroup 6 0x5ce071807507da475c39a87330e761d1438286e302322e445cf813502c60a8c7d840e387da01d486c805f01c60b6c0b983f31a52354c0198fa70e3a16bc39b8d5708160dbc31d865109a21a5220ad2a70ae21a4a0b9c3f31a52354c699817316ed0fce998923716d90b6e071828d00ea017c16d82c91a4a34ec20a83f285b701d407183ed051a017c16d8d3b13e60daa16dc05f00ea0a3416d89e106d6349216dc3f3005e109416d8d30884b0a341ccc3fd00720edc9c8839887e70a345b8898306d70f6c9838eba81c7017c03a90d906d6038c6948d5322ce35421ddc71d0775038e1b580e300be10945b68d2b00620fcc8e54425a6620dae14680e30592017c692836b1a750b26164807486d7017c03a80e306d6105601791d707e71cd479d91ef04090b261fe805707b646d475d83b70a3a3bb49c882c886d70a3402b8b7113060f6c8da8ebb076e147477682c98ace0a22071c05f051a01d41fe82c913c234a45b68d2b1a46135409b80e31a4a0d2690990e081c7118c1ed91b501c6106c62c936109050b2602f807521b20d2401993311aa60b24699434980be01d41a481191a750d2602f807506920464698434980be01d41f681191a7a13545b88325805e0bce1218eae82330ff41ed91b502323aea164cb771f4e3a649cc420fa4063e9a071c3db01863aea03ac0750691020e9c7919080eb000c5ed805f00d2020c1f1828d00ea407c001907d0a2e148428d83a301c6359c6bb81ffa65a2712071c0690006329465b80331389020e03a901f0aa6000c0418b330d223092041c00300be01d40418b85203e359c2a986908107407c164828d04aa4c4c11a8099047609d400d8015039e0d1404191f924ee0bcc192836b24b615fc66d89df05863a3c725839d087615a407184c68107095403480030106496c27a820e81074c4c11a825504ea0d1411d801500360f7c802900f03fe44c42cf85690105083e1078155112a090c64b42c9800601a410582c905f22ea21a7c4f909c6379a164cb9900663fc434f420ba6622e6203cc4f5266501d612a93130476005410581d11c96167c20089df1f760d3c37f863301da1a1c7f682c904ea01d403c8e79235e113a1f7c51712f50f966ed81091b510e6e5d685af17610e1627a86e88547415426c42079be237f477b8df682e7146412186a080bf0e6c02f40e58486081a02fc0e5070a0a341fe894f019e095498992851c960e7411d8277054638742a38173003e3374711805e879f0f3c80643d5848e45621e7c2431e790f362d78dc2874b47b45df439f971242bc596439da6261bfc9424385819e0e121cdc0cf06da0b221c2c3790593095413c40e5819e039406782c886e3105452c4349800632ca1a1c49b23ad0c760018b4a861f00bc16dc24326b10b2e1f483ed18690a8e12e836504f10a8639a874501a5081e09b80dc83cb10043dd82ee82db08c40fb900b0735037628c87c2814f18ec1b8409794d2028c547409588f24b02024c3e3009204e404e404987c61832001cb5d051a0e74024816d0005012602483e30b0616042f0828d0a36166c7cd9063001e0e741df809523f245340a28505084e37ec20c8932812b01241f185830b021784146851b0b363e6c831800f012e037404b804907c6160c2c085e1051a146c2cd80950a0a003c64c9063073a3e6c1df82a1084e040424088f312662444436830f1242466422d8936812f01241ce902102720ea204ac04907c6160c2c085e1051a146c1ce907522fa0f32024cb5d0092025a027c0671ad2349c8818d7c809302548f7809523f2000c2a98f9b051a003c151804f07aa097c2028f5100a202642d1854103ca47e402780031f36003c02480a701bb34e46b48af3211636d2027c0030aa63e6c146800f01420fcc02780dd070a00bc10286b51c4a1c9483b8e2b040e055c12384011dea496c2d08533074a10c426383cf08e20e52151c09523f2000c2a98f9b051a003c2ba831d070a0a8c051804f005e33d40cf90711b6a400c35a41e58caa0894850834c814f191c0078031040a1ad435c87050d5a1c740538dd70426079413a851706920b06141857e814f26c455e8acf014e2c2a15ec40504be168c4d0839f24ee1bfa024c00f1b6635f458482c10091081e83b8383001e0b6c6a540dd801e35246be82bd1a150256007843f012a000c1038b871f36003c001828d01ba0d0c59a40dd801e000c5d98b9b01ba2dd4019841f0596446206ec00f173600cc1468575166a107c1c687190e4a400c06e4207812a000c7cd8095001e081c0018553087e0a341ea834386860f2e0c190968687095411d80992626006c0e7874119be1bfc6778233255901260078def161230ec1f780491eee3d42103c09500063e6c04a800f193210fc1038f570142000c2a98385048606b41a185350d690e160518d688687013c00784370d6a38941a18d49206637ba103c0031f3602840018553001e32641c2820720061ad421a8090840f02840018553001e32641038385826e0a8e0518db2840f013c00782071afe35a474d8d7c840f4c4c17b8003001e326412181ad0d6a081c1e5918c840f09542c085830546148410992e50c890256146839d02da003c1ef843f08de13ec04a8b35009e12dc5da844524662dd20fdc4e51fd10256146839d02da112c1ef843f08de13ec0078c99040e)) (q (ReplayFast.packedGroup 6 0x2bfc6198da907b60754142cf9b1bb90756021821b1fc616bc1218de12316366a069c3e9000600bc26a80d303aa3abc105c24323de364a0eac4d507d200bc75782431f3647bc6ce40d38006034c6128af1008601e2069c55323961cd43a283c307b6160c31180d3083615da0b6cb33175229dc0b6820a82d7059c26a90a882d30df40158043011613548e590a90e6a1cdc0b4816b0e361ab48a3838f1f8e107410b821503aa1a720b6cb33175205b402183ed0aa6390c03c86a907362eac7128f8f1e0505b67cd8bac80f30acc7214075a6ba02d2025c0510095019e5db85ff1775012e025844300ea012c02fc3fd20ea0e72025d06300f20b34025807521b2019c02f8d7d176637c4685851913b1017e0338079059a012c03a90d900be05b46478bb71a1e222c0198393218105b60338079059a012c0b6803102660a241428ce6851304cc8ee428588ca42120b6c06700f20b340258b8716c200cc78e406780f2012c03a90d902da35f45d98df123e21c8c35f806682db01e4166804b00ea43640b692db176d05b603c82cd009605b414482850ece2e1a144c4750096048c09a90eb19310a1603c851910e6012c5a6416d80f20b34025816d170e4c846bf416d80f20e24025805f0a3205b41428b3482db01e4166804b02da04cc09a8bb51932058c144871923e10a261fb8e2507aa02a20b6c0790a3221cc03c8033059a012c8378bb480f3418c0258079194e01d402b816d0b160b220b6c07507b646d402b83b71dda0ff49c88ebb00be05440b68e65051a124a0b6c04b193201d41fe83b72722015c77683db1d7614748da80391f2e4ba40b68271051a160c180861b051101e6025807507fa329c02b83db0b1601e47fd42cd8096017c63b40e581ca3262025d06300950a8e36e86db0da60476712910e81574dbc88b40799d760edc9c89068809701d402f804b00f202ac08e91f921b211cc15183fd059a2fdc89a8f3b0e6a46cc2628c4c859b0b345f483f317d50b36092887320ea14640ca42a380622ff46048c591f4e1c8c35f82e323f22ffa08ec0ab00f201d402590d907fa017c2628b2d16761464019811d165502ae03a83fd0096131402591f9015601e402f8bd3059a303c6158c1b005e0fa427182f2815701e4025807506e22cc203cc04b08860a8c03c8075009611cc055869123f20fb4223834702b2049476990750ad623aa1a3c3ed19c633ac09881631da646ca055c2a300f201d4025847321b2017c62c8359191e35648fc8c591a6a0d1c0554359a3f2111c6958d23025644ec87042a38096110c03a804b21b2017c1518359178a47e42398b67068e1cc4982435980be01d486c804b08e601e415191f906b22e2c5ad8b812366049c17d4359806614644e285af20ea2f22151c58716f501e6025844300ea012c1518079059a11cc1b591f906b10dae1f68d6d19ca058c8d981251da50d6623992cf005e4e6450f8090859b01d41b8804a8547012c2218075009601e41518473059a0dc45af812717210b36239837116be2e7c5c881590e621b6c0fd8119a0ea2e9203cc04b00ea0ff4262807500be436463e805f00f231ba055d13b05c501e603c8075009611cc02f8c59015604ac8fc8c70815700bc04886b50e6216bc83a8d5a80f301d4025805f06e22dc2025c07521b2012c03c8119059a26f46098c470a3221cc098812501550b360258b26823301d403c804b21b2017c5fe8b2b180a30240198fa709ce107c39193570d7e31648f7811882e72ff46028c09180e00cc1074119a28606b45ff4079809601d403c8119084a30a208cc07900960a3403a90d902320e64616411980f2012c1468119059216bc1664119823205cc099807500f2012c1468399181e306c01781ad0d76427c7228755059b4804618417380ea01e4025828d12fe0dac598411980ea01e4025828d00be267c1b58c0080f3012c02f8079166230046078c29185600bc071c3e9213d01e608c8074809701d486c80e300f2012c0b982cd06b21a441c2869f0e6a3cec8709135024633a487684a8859b13bc4d59331168905ce03c80e300ea43640b982db0d2201d486c80e300f205cc16d8a6511d61cd479d871b21c247c4947404b80f2038c1f6807521b2012c1668359073e323c6d0824325510e7e1cf895e86b32e241c28bbe859b436427789ab059a4cc464742cda3621ccc71287350e361d148f891ed083e2e040008135223e13c41238f03171d012e03c80e300ea43642c4817305b604442198c8f1c02368452882432732058c271901302621aec77881fb034606942d88359059a012c3b14433873e1cd48d98c9d1b0e0fce098842c873f3cec38d90e123e204c46b242db97122efc5de80330d1505ce03c80e309de26ac9988b8b02c60e7a03cc0e3051a017c03c82c905b62e746b5802f0d3e1cd479d817301210b6e0718079051a0b2416d83ed1de6427a16dc07905470a341648b4882e747bc44b407981c60fb403a8173054610946ca8b9d1ad6090c03c42a380ea05cc071828d21b20e6415182db07da0fca16dc3ed05b6427c123802f1e0616bc6b843f3927a323a16dc3ed23ae427c399800126710a8e03a828d02e60e645a4417382e6038c1f6807514ca0a8c08c8d95064a35aa151c119173905ce03a82a301c60fb40b98133023235b48eb81631da50a8e07183ed127a) (ReplayFast.packedGroup 6 0x2416782430b06160431180c31c7e2fd45fd80a717d50b3e7d986e48567154c61583c5063a16bc61841db97a605ee10d802f22f643020b9c15d0436154c04c816d005e03bc28c8fdd0e4221cc00486e7024604cc09b81e30b5e0a440b98bd71c3e18ec5f3417382e64804606415d811248940ae809902da02240bd84d507d2128401783fd11c23abc39a87330e6e090c79d8e250d5a41c40ed903f1f8e091c109827504ab0de41ce41db984247bc5fb417b82ba02640b68089005e0ff414680a3129e038c6048d3f00860f6c0cf81e118b10576273808902da02640bd9225032616245f180db805e0fb4021912f11d61cd439987371e7638943569071014a38d47e380db068208540ae417b811205b402580d1244a09541fe804b0b42151c13f416d81120b3c04c802f0112012c0b6817b00ba0ff412f81851db6168c7538b1b15aa12fc27790c102663fec35d8f3b05662be20bdc16d0112026402e81851db605ec27784ed1ab2274c6af417b87fa097c2d18ea702ae017476d8185005e05ec4e984bf03063fec44582050d763cec7788e450e6a102c1e3845f03aa34fc7188dcc83ab0fbc439417b805e356486081330d763bc478a416d81320224025816d050201741fe825f1db6168c753815706aa075456984ef02f5075602e825f1d4e0ff42d18edb005e274c25f81831ff6081435c871d23e216bc57e417b805e0a3456990c102661ad435c86bb1c421c747788fa7034a2bdc1ed8ffb02c211848c5845f193a188c181857d1ee2030c560416d89ce05b2046c12d08ca02320b6c0990112086c01783fd04be168c753835502da0f6c7fd8461097e3ccc8c58c9d026e090c22f8fe30c460024830857c82db0ff412f85a31d4e0d547a8854700ba3b2c76d821b0aa60a3402583c524b644cc46b84c31c9e0b6413882e90d3223d431d824319390266044804b013229ec0bd8b3707da010c0ea8bbd02da2efc76e8247223e3894883416d83aa2ef402183ed0056263c1fe828d0436390c47486ab0d52059c38d8e2516c603bc71a85af173a091c5e18ffb07b6030c836847908ee05b20eac04307da0ff40ea8bbf1dba14fc123859d223e194422441d580860fb472186a91c4a38d41238f0303b505ee04c808903aa02642a9817b0112128402e83fd051a097c76d8ea70b462ddc1aa82db173a0f6c166c28902c105ee04c808902f607560c28bbe82f702645de89d30b5e05ea04cc2cd08c613541f481d50112026402e83fd23961ccc3828b530a7e0b8c2ce42cd8096022404c81d507fa097c0c285a31d4e2f1425f84c31ff64d52132c26505990b8e25583b2859b435c1838ea683ab0264044804b059a086c015805d07fa097c76d81d51d4e168c1718553078a44cc21884c316f2491439e8b9e85c70d540ab83db1ff612fc7998b79248a462c64e81350d5d0b3e23184d507d2017412f8ecb1d4e0c1c3a9873911c10b360258a6a8133022404c82cd05c60c04167831f244a2cea18fc02b23d90b3e0158491059e2ce218ec65109fe0de443c88d68603026404482cd05c600ac44742e396620fb402182e3173e0c045d08edd048e3daa180c0431c8616bc3548ba51c4a4cdc78142e380860fb403c8ba11dba091c18f8e34859b02641668088859f16bc9008b3e859b0b343978b52859b2c9c164c21b00560fb48dd8fc6857b0f6c1fe828d0513462c069c3db129e4a1498985810186387204cc0890096034c53e8a6905121cbc53f92010131034e0258a6901a60a269988a7481a7012c0698a6881570fb471287050155034e02580890e5e29fc26a828d11d61ccc04c83db07fa253c8c58a7301a629b40f0c0c30b0105b631985cb0a8a1682069c12f0e6102662d78a8281130c7404c800301a6012c57f8a3b080a0a3412f8f510b4602240b68ddb13a619546f085af1bba1504112834d21420f2c1d4416d805e0a3425083e902da3b8c75886b909c61c740348fa70aea37720b6c243057a366a044cda9050a0a342a9808881330c74069802f051a000c14481e1013205b42ba932b00d105b612f8de302da3b7c276932900d10ace4398e450e6a0fba04cc40504be168c04c8f51051a000c15985750a8201a427790c102661aec72282c91b56274c32a8db1044a0d348508d930796189471f8cf285933fec458846126910ace1468003011236b2144c02f07d2427c074806883c33d442a982ce83ab118c26a83e904be01e402091cb1d96385419d873282db378c7818dea81a7012c001816d01a62bfc61981d51bba3e6c0518da883ab45040ea83db1b51034e025800302da0784051804b000605b40f080d3051200bc1598c25186e2fbc458812d08ca188c99e42b385924bb48f3428995e23e6c58141e181a60784017828900062f6c10d860f0b5e04b468492011a050a260018abb06862a420f0c00303c2000c1448003005e0acc8e587351e7641c4164ccf31f363412159c02f23961cd439b8f3b0d5a41c454f8bef0417086c7e340d381a60acc001820b0006028c28c8873026616bc03482c9228230d43a68c3885932c043a68b068567000c0f0c1e104172bfc6a78c3283c300bc10780a281a7034c00183e5005e07841598c25041628f2159c3db09523e6c6f141e183c20f6c6128af10416010c7e941e189522c0461a821b0c1e16bc09b81e11bcd034e00180d30513))) (q (q (ReplayFast.packedGroup 6 0x3bc40558c3f1c8a0f6c1fe86b702ba343c09690cd090d05761ed80ef929e0a340f040ab87b6017412f8edb01b63a9c6a68df702ae04cc78b404f814e017c5a6804f0096017c555404f80be013c055914101de30ec39186bf1e6a071c843824321c60aa464c40ab80be028c027c0330712017476d80ab0a3203bc39188730d7e013c1028d49024a342a055c05d1db637c496d8d4c80bf000c02f80ab190d0226016908280bf0224146804b0006017c0558a7702ba0a54001804b23f22ba49cc8f3b0e6a05b20cac163026207ea0b6ca9107da154c0518af1116218e48888b0680bf017c001816d1695017e0ca80890942017a0cac16d03ea02220b6c089051a000c055815d052a05b42a980a300560fa48fc84db1d5e090c0c2cf9b1b250576055815c82e7190c4d3416d815602240018443196d057611e8088820b00ac61a820b1bc502ae04480a78886017a04ccfdf1fc5025e615872f189902260258089154602246458089168a02240018c87012e0ff40148089051a012c04c80a70942472c39a87330e6e3cec71286ad1e5e479c09b80ab207e3f1c123821304ee168c13a80d106f20db41a88ffb1ac502ae4a78c0f03b62fa2053c089012e0264014804b014e323c0559201032a475c39a87330e6e3cec71286ad1e5e40fc7e38137048e084c13b827501a20db479e40ab8112025c04c80a7191e35b415e85af1b1d029e76e872f048e303c18d903e81330ff412f8ea70b46055c323809909aa118c0b6409980ba3b6c04c90c318dd02660c28c8f04be3a9c0ab805d1db61aec77885af0132274c06d83db1ae1026669584ef02663c5204bc0290112025c4478098812f022401480a723da025c9008194814f025c02e89d304be3b6c7538183040a077c35d8f3b1c8a1cd42d78d2f09de075204cc029013247b460a40998052017476d932b1a55025e0558c8e8113012c0448099012e029c0ae8b13020a2bd41ed83fd02e6090c0848aea82e72c4c1ed83e9005e0ff414681bf1d5d04160828553005e0ff428c8fa70e461c7435f87370b5e2c640b98a95236623ac439939915a213440918aeb06da18ec72592591c3e1a642a382df046d05ce02e8edb138a2b420aec15d0209036e1fe80da82bb48042d78b18820b2c543978af50157061405140a7813200bc04483fd014e12841f480ab0aa6086c08280a11f8e183c47486a90d5a048c0ab8e250e6e40fc475824709a216842a3804b04fe034412a8172820b026405380ab020a0fa42508097005e02241fe815d18520f6c26d8eaf0486160c60f92cd05064a120aec4a107fa017412f8edb1d4e168c0ab864702ba3fec2308ed102db0fa48f9840a82bb0fa401792571a763abc003824319ee47bc6ca4105877603ba055c0a70132025c04480ab09b605b2055c0a7012e02240ae810500ba0fa41fe80ab030a3b6c7fd8d5308c2138c8d98e9504c905760538099012e02241f484a1005e0ff4051805d04be061476d8ea70b46354c1aa84e3138a3ac428b82430afe0a0c6d040a78132025c017808907fa012c05383ed008605742a9821b2282390c30788e91fc616bc35486ad0246055c1218e250e6e40fc475824709a206642d0854703c63c0c6ab8ca306da05ca0f1cdbd1c0a32740b0c3db23150576050815d02c20ff40b681e30e5e14fc2ce86511d91078e27992011c1105b61f6802f11d63abc399873724e2090c71286ad207e3f1c12382131dba09d46a9836d1b41058605080a282bb380439780a31b79029e04c80970112012c0534105988e1cbc61440a7814e04140ae81e302c213cc0b641e3988a017476d8ed082bb041410d815d02c248042d78c4a82c30ff412f89d31d4e168c25f8ffb079905761fe8c451b7a017412f8edb07b63a9c2d18d5102ae0d540b0918b14c21aba082c21b005e03bc28c8fdd0e42423c439800900821b9c12181e3052216bc09183fd02ba04140b6d2011895041612f8edb13a63a9c6ab8183020905766228c9d1c0a4a14131836f05060cda053c3fd014e02ac1ed872f188e380406dc25f09f63a9c25f85a2815730a40c28dbe814f0ff41c480a304be061475385a31c02130c9aa4097812e029c04c802f01120ff402580db02ba083c23184d507da253c017828d23963abc39a873304863cec05590710122055c0918a9f02da076e1ed81e082db43a4573415d82da0574273802f11d61cd479d9071153e12a41ed8aa682bb05b41fe828d15ee0f6c0ae81bf8512286a0aec3ed005e23ac757873504863cec0ae9071158105b628c8873253e04dc0968a9f0b5e0574550874d156905768f78c9c81b7029c0b6804b1509025e053816d013202241fe804b012e036c051922509aa12841f6802f15f20f6c757824315da04268c5839c81b7012c044816d014e025c04c84e7005e47b401788eb0e6a3cec838922516362be40848ac2812f2a643978096814f057404c816d005e02241fe828d129e029c03c820f2396010c39a8f3b20e22f641ed82d8814f057410d8553013205b4017808907fa012c2c480a707da183c4748fc7218a16bc091813702ae1aa406d8e2509a240fc12385a10a8e09fc0688a1102e706fc87e8274814f057404c816d011205cc27381db07fa253c10d802f051a012c15983db014e41c416cc58101862f42053c3db129e086c14686b90d761ab47228e430b5e) (ReplayFast.packedGroup 6 0xb5c5db40ab914e046a053c12f16d5025e9218b568097012c472830d121a0c1448d405980b221cc658405f80de017c0c4406f8ebe2f3202fd24300b32f245d28bc3051e2a0a027c92d26761f5433a892e80970d5c48488e480072d74001400992ba1292001c0030012013c65940098012012c146805e809700241f18f5907fa012c02c853f0b3a38bc037914d0b02045491e81470a4205b42388f910852446c437406f8012016414680aa80b3012c0278aab009e3224004828d00b2013c037809702d6030c653802b0922330a037c009051a0f8c1fe8583097216047ac80a700de034c0de406f80120a34053804f00b20f8c2c085830bc20ff44a78f59114e41a42a285a10186010c123806f07ee38d436286ad0086390c66140c3809e2f72037c02b187a36d42488df6809f012c03780031552013c00480c300de000c14683d108863d1c8be806920ea0d3c0848bdb070642a2061c06f047a013a037c009051a013c02fc3e31eb20ff42218583129e41d479c854525a5013e001804f190e030c027800900be0f8c7ac8461051a05142c18097030a188c0088ec3024601bc64540c3841a002202fc003009e321c004805f051a029a02fc04b00be013c551405f80120a3402f80ab81b602aa02fc05f001213341fe85db07c60a347c2894f0186053a02fc009009e0f8c7ac8461051a016402f85810b06048c28b81c50c4604e40378d6b1b0e1694694406f98de01bc5ea404f8096000c0b38aa90056059c004828d009e04140b683e308020bbc23084a90096000c0a280590b02160c0b481af00d219042cd83c1096212fc28885a1196a13bc42388d104da09bc49f8923032e05720c2c3e308020bbc2c186410b361514993845282cf0a34082816b0012059c0b6c3e308020bbc238894f072905ae004816987c610042c0894f0925059e00483e3020a10041778249009e0a3402585830c820cfc2a2859d09760f141d5415d98fa13bc3a48c2d215a33ea082c04b000604140ae8aa8820b000c0ae8cb502ba00240278003020a3e6c0b3410582ba0024027800302d200f43138069099a048c14683e300b2160c31182cb21461cd439b87450d5a0a6c082416982ba0024027800302cf0a341f1814500b216040348517196e16946128163214905760048097009d04561fe853f25a5025e1fe914d0739013e02780970096000c554409780120a3404b80a787c610041778249129e029a077c2a12395025e001804f012e0b2c015800907c6160428b80ef1bb630cc08a8ddd1f3636a42d2838f00d2033495d41158056086c474830b02ce01a48048d0081df013c07783a8821330d48558d0281df00241f185830c46000c027809701de0424804806882130b2c09a84ef196e44e48e340ef9b36307464e8a19142e010c03c8d9d030a03b60b5816881570f8c7ac83fd0a7e02ac2ce801b1c3a08fa06dc3e31eb211dc23c83fd129e0c42053c1e5014d02ae1fe853f0b3a0ecc30e9366814f16047408cda812f4e1c004409387c6030c83e404f8012012c027828d00be048c1fe894f07c63d6466d84b90b02178432281e500b2024c04b80a715ee2a3c57a80bd1571029e14683fd01a5025e23d84130a2e0ff42308389006606f476e853f048e0ecc020838f0e32389488f82931529024e1f18cdb0b021784146811480c313bc8fd404f8012017c091804e80bf0f8c1ae404f80560a3400483fd129e0f8c7ac8cdb097216042f0864503ca188c02c8461009e017c23d8413081e025c76e872f0a7e0184123825d0b3a0ecc2b780ed0082024c15a911c8127024c614409780120f8c7ac828d07fa253c66d84b90b02178432281e500b2188c027805f01a60712049c4e7090a1d1c72286ad0e72390c8e5809680bf253c14680c308ee229c74785110b42091c02f83ed008638d436186c50e8a1ab47218dc5053636fa02fcc2918564de414d404f851a0ff44a783e31eb2336c25c85810bc219140f28389009e48940de404f87c6160414683fd129e3d6466d85e105fe229a004c00900be3222004c05f000632cc91280a7009e017c0048b9b07fa253c04983db051a1a0a049c04f00be00245cd804b14f22edc5da8093166a0fdc10d802b01de3b5c5b0409387b60ff4146805d04be02aa004c3fd009e017c025800915e6024c1ed828d02b9024e06d8a9307b600bc1fe894f051a024c08486831615042635a8b0901de4bec55e40ef87b60ff407740db87b60a341fe805d04be036c055ce150b460d54166400980be013c055821b005e0ff44a7828d0012090c64c816d021206641ed86828333309c6d991ef245e33d2084c19907b604220cccc271b6636d4021819f05c105b61fe8f5104be03a42a385451d4e168c0ab816d01b606641ed808d1b6505b61aa804b050615fc2c191a70b6e196c8f79277031a0ac411b4009809e017c055816d005e024c0df83db005e024c35c86ad0436390c00482ce837f1ae4356821b005e3f1c613416d80be06fc1fe825f0b463a9c1aa815700ba3b6c10d808d02da36cc1ed80da837f0ff412f85a31d4e0d540ab805d1db606640b6c21b005e024c35c86bb0d5a3bc472180090dca145c0b6419984be3a9c06d818307b633d20b6c2c119323d5c2ed89ef1a7102ae14683fd1b6e0f6c055815d8486160464c851d0a56462c1d1839c815737c401780930d76)) (q (ReplayFast.packedGroup 6 0xc02c85ad1b8d0166001915f00b247e4330828d0026138402f85ad005e0bcc6cc40778b5e028a02fc5ad1add0166330828d0026017c0428059170e2ecc5da8b9b006601dc97b8c990c4a063a03bc059010a000c5dc85a9176d0166042805f0cc20a3400980771b6a37bc6bf805925ee32646fd8625026e107c4a94059810a1984146801300ee35fc6f78db51bee01640724077810a1984146801300ee02fc02c8c99268e19842d4807c81b718940f140bf80ee0214330828d0026000c6f98d8301a6016464c4077810a198414680131b6635a402c807719310216330828d0026000c04285ad17462e3459e933117810216330828d0026000c02c80850b5a371c7019237189d02162d68085017e368c6c48243243d02fe018888e810b37046b78d9900ef4e6472380be80b3017c146866125ee016202fc08506fa01dc02f8003268e29e45d98b3517722ed4231804301b6486c5d940db87f2389475091ce812f238c3ab90fe812b02548754085994e01de02f85530cc20a34009800300ee02142d689cb012d034e1218ef6810b16b4042409781462cf45408995178203b45e3408581462e3203bc0030b5a32ba02fc28d0cc2016400980030096326403e805f00ed01f60848c8f04862eda02fc5a9161e31043448d828097000c02540598006017c744836d00b2017c320860880bf017c037c3db0b05017e009800306da15fc19086571ca2013a009d1a900be26bc02f822b0026149c7d48f250c360c9c322405f80fa403c009807d014e025c32183df0006054c735824f04a243443158085027a05bc037837300be0b0a037c13d21a205bc128851722c601bc069821301b6087a069c3c50375029e297900e812f004c03e864300063a240e58e6b201e054c042809706e609ac80340979cd6000c8b1811504da0f140dd804b0185021673981d680fb40ac0098003010a01f4792861b1cf63a040f9916f0426025c0538bbb1886183c58840a7814e01ba03ec08500260db48b181cb1e4a39ac7d6807d24aa0ca406981f304da335c0c281e481a73eb40d740a78b563362042c00300263a247928e6b0c3602141b6826b1cf63a040f940859e4a186c73580851cf6191474085d903e609b408a40859cd6072c92a807d022a09b477c815303e501f60e592550c8239cc0cb81531df101de6db85a91b71016628191da809716bc2d68bcb0146372a009c77503c2004c0258e59036a408a025c00300264834025813b0afe14bc296916d0bbe01642bf852f0a2e01dc651807d1bb237f46218bbb1b7637d4018813725d6024203ec00f1bc22ec46d8819f1bcd01de281816a80b309c406783c111b60162009c1db009604ec2bf852f03a6000c8b183c1002609f413c81f7209e01da009c57f0a5e458c1e08013000645b402c832d11b501660e3800f0185004e2bf852d0a5e145c66d80031cee39d430582ad03aa19740099163078201640a781b703624dcc042404b83b6039c02b804b0c22277c09c80cf0a0608a42bf852d0a3e00dc001920d0276066403e801f03d206cc8d5810301560d1406980a681cf04ec02589df01ce04e4008801b0af626ea06dc9a5146a3e244be40d381b6034c2d7810481cf15fc28f89df0096000c0ae836501cd05762bf851f0a5e277c001804b06e60d9481a83c5075e437c13b826f1cd5012e001804b0bea17dc027805f949e298c2d58a6680b3025c02c404b8afe14b428f89df0276000c02f81e71d5207dc0738189009e3f0402588bd0a0605720c4cca300960d2c11d405f800615fc28f827521be413c8b1852d0a5e145c09d8609009e328c0c4805f198d06260918058827747e40f6857f000645b4828852d0a5e145c1b6916307824b3432e81df1d5207ac0278337027606220efc65d06da077c02788db00dd077e1b691632192197430582df03be0cdc17881b70312053e0a7894283db15fc29789df03da4e4409c8057078907b62bf852d0a3e14bc4ef800306da458c966865d01ce09d430483c521be013c46d8cd681cf079c1138e17043e07b4073904682d705ac42c866b10ad082e140904c806b023c01a420987be193208fc553023d06ee2a981ba8403080452a41bf9ca206fa0a7c679029d051e33d814680933e94024420787f60ada0fac4e710d5079641385611049078e09b845e810b22bc33988b6810300dc04080851e8907861ef858280ef213441c884f10761854334807683bf0a5c19941db87c6160a0eac5df1cea09f20e3cbad014636b20cfc0312409066607e8037200d00260048199033e48fc6a541c587064bcc601410381f6040c8b28e22837f39dc21781f2837b00b40188a6a835f145c0c4419f89ca135c6a4419989f227ec2708d50832f39dc75481f2831301640c2c88918d905b641e867310b105ae33e867110b900260048cc680b3016466340138026420208ac1150cfe19cc42e41699e46326204bc0971945059e018845e82bb05744aa867f1251057633d86790cea249a0a7c6810ce224c20a3c6650cf224aa06dc8bb0cce19b446340a79946029c06d41398bf627c2095c5ed1f961a4a08dc11b0b86247208dc11b06260c2448c411b920e0c0c4854115907e19ac4204109976e081c6db410598ba2314678812d1b41034e0698c9881b7207c1048820814f036c0538bc281b704dc0958d1a81a7499c1d08bb28187) (ReplayFast.packedGroup 6 0x3c5c240bf801e321a05cc3ed166502d60078cba807f003c5d74039937200fc643402587b600e480f83b7236a3aec29580250851029e0098d70813b0fb493940978a0220c2042c02d206d020e2fc83b080ef0a0451240739512056c543400180023f42037c41f1f563a7a02fc00f1731013e0078ca48097003c65a402580ae104420687d9004900861dc8e288013001c7cd80070cc2000c0108e890096418c7c2803d1d8647dc0918009092e123c353913d0a26101c1d3919310ed002600880070cc2002402f8649010a21942d48c991a9a2c3405c8c3e80970084008804b00be192426e80030cc23a2400385a9176e190c64c80a7191e090c47e404b809616a40258649000619840108e890c46001c146801107b637c45db8a4708c6135c42c804f1a9a031c0678c3f161a025c0148d0f08be036c2c0812300e63262027c4630266117c017902b191d012e008805e804301bc003401d9cd6323a008c007000616bc2d68f9b19a9001e0038003017e3302003c01d07be02d427280070096198400191f919320d6c0108cc50c9201dc06c80c126a2422404e80110282013c659407787be000c9a98c9900ee11bc0a08eff1d8a0e1c733938f232222cc4788319121d01de64c80031e3e07140c580df01a5008600e804b000e02d4061808301aa11bc0018cc500ee4114010407787be1984001935301b219248fc8c9906b61394088813101ca01dc073818101da23c444c81b9092a044c4738901061223b2076c46f1932090c1eb8f5307fe35ca073c0e7119901de9a98077125622fc46981130356247c182891681cb32641ef866101b219241ad84e502ca057c28480e481cf32641218f5324fe35ca072c15700064d4c02880a1125603fc440885904e209bc46f89031d4e07f41688a37049503568fc80031932331406c864906b60f7c272866101aa000c9a9892b226e234c0ad927f19fd020e0018007016a0074061804b198a16a406a808281bf0f7c9a98885092a160a069c1c50316021490688ce8107000c8fc8c99198a19241ad83df09ca19849a9892b0146020c59a4085838a062c469401d810a02d4003801d19320d6c02586610a0e139400180d307c64d4c06f8df30c9224ac7b78c3b0107058c04188d281bf198400183e326a60df464c835b09ca118c09a82450e86037c32483f5100624ac381858f120609bc42c40df826a418c0018b0f01723dbc62040d3810a02d4003801d19320d6c02580d3176604c406f80511612438435d8ef11df5037e5d981311876438473e819481a7037c1fa864909ca000c2318135048a1d0c3a587050d7e12bc0ab816301ca034c93f802081a7014409a82450e961afc06990c31ea62b72072c13521c22cd206fc4e5000637cc5dc8463026a18940b34085816a001c00e8c991b6604d4042906315e602e47b78c268173058c8e486c703f502166d98135173609143a586bf0dc606b40ca8d691ea6309a00ec04b0cc202d42728007000602e41f1935300be19241fa801d01824544091813f010a32fc9bf8c630e9e05e200ec6490cc2141c272801d1296071200ec01d11a502e6061804b0cc2141c05a84e5000e000c06f805f0b5203940738bb3259a25c44d0865d16c204a405c40e789ca198400180e7259a25c44d0865d1a16049405c40e789ca19840018133259a268432e80b9817222fa072c0a31699037e27286490cca37cc5dc846300621dca061c007194d02e61918329028e256205ac04b000e31da03bd35311f9016632b861d05dd013e02883ff21ae1df403a8257226e0ac40758e1104fa44cc2b68236800f01dc003804b000616b465785ad07be1384330800318fe016405c80c126a6052c844809d0022050406184950afe277c05a913704fa39d402740c381824224008866126a619840b5816d05ca464482c837a817302841ef800301be3ecc2d24059800616b463f80590b5a2f9483185ad09c2058c8548ab280ef012c3308507000e000c03b80c30b5a1d4405080e501723dbc06f40b989c20fa43a886610816169439a85170e8a039c1f180c11f764d4c0b580b924ea05b2073cbc1054a2e5a072c05115660fa42708661005a169428b857f1d12194c0609151065e05b2061c0770b5a3dbc5d140778b5a32bc2d684e10cc201dc2d684e101862acc8318bc1265e2cf2061c3e908161ccc71291c917c901de4e583e916fa35544fe8c0b07c6418c2318a0701da102c6968735082e408a003c0770186012c00385ad0b5e0a3400180e70062040c1f484e10006042409880e48213003c5118d9f019a3692081d2d7110d039e14689ff00d23574066c3ff0b9d001e2d680770186012c0018d4100a2003c57d8daf000e0ffc2d98cfc80ef01dc06640e3832a04c498040cd8b5a16bc061804b000635046178dcb23f236640ca81310dba3cec0d689af1add030e2d6804b0186000c06683e909c2000c071820101cb3ab487040e38142000c63f80e304b6001c4b88d1881c700c407140cd87d235046e08051218a2bea061c04b0b5e000c0518d41185e37046e5800f02c604cc6d78f9315f608d43478001004e40ec078936a817f16b466940859362119c685407d818e28344a2404b816e012c024c0cd0091012e0258b4d0096016600185ad16a9012e02c93470096017c2d480c280bf000c6624059994e012e02585530146)))) (q (q (q (ReplayFast.packedGroup 6 0x74146809923f203e2041c5fb010503e61ed8f9b022a042404e811b0816051c93880f9147e004c6aa411ba31637ea07cc1090086045439b81470d5a28fc09d8e431c0d026607c80990235051e39b86ad0e663894014903f1f8e091c1098275032209da04ccf9b013a026209fc4a70b5616bc62b409980520f642c0902b0b06145c31786390cae039c728813b04863abc04c84d104360b9c26d8e0c827716fc647411b9f360f648028010822f0de428086950d323f048c7811a802300442d59228802300445e6410d90a64e62084cc490b56311a07cc3db013a16048158f9b0a2e0454014810d01f23b8c75786b50d7237ec71286ad021240fc7e38247042609d41bc8ed08213304c623821b013103e608a824301f2042208acbc10b562efa089cfc122b618ec19a411189b63b3a086cda30b563682084cc8f04862efa081c135025e3162076c17100f1002e712800a808b003c5824041801e2aa200ec045003a0102057c47d2529010603680031565002e0b18041001501ce1c1807280eb0bc419c9383047e0f4c25e801b209101b62d58f9b156100163478005013501062c79116803b0114020801d1ede0114020801d00da03dc146806d003a01d41ff828101e501d6036801d1ec201d40808f6108fa0f6c7cd89710d9e05340578ea704de03b2075c0eb259a063203ac06d003a3d8423e85051da20ffc02e85890efa040440c83db1f36040c0758074820711f47b08ed10a0a0ffc02e877d02fe435c12b91010b123e6c081913307660d7c86f8fcd0b724b44304894710a1040e23e8ed10a0a162422085c50b92197c86f88590b22215207fc5ad0b562f3207bc3ff01ee49fa057c3ff00ba16247688505104602bc44e80eb031a0ae41aa88bf0b2e03fc45c40eb857e03ac1d980ff8342152a07bc9a11f2a3fea079d15d1ff503b623e8ed10a0a220c0cd82d281d32684052c1171ff50076036801d014a0ed406fc5ab17c50296146806d003a0ed40528f85099a048c01e83dd08fa40ac169918b1efe142c07483fb0a1e11c421486a720f2037c85240a5876a3e1401e83dd013e048c81580a523a60b4c074d157207a00ac64640a5817e0294072c02b259102fe01e8f7f07ba0fec7fd84b508e20a7400d81d10272172a052c47d1da2010c1f5840b225e1ccc71280a5070603d42d58d588167074411d401d803a3e6c965401d81660fac7cd801d01da2f5a00ec3eb017e039409b8f2f0d6a389475e85ab048e0072072c3eb23ae1ccc7128ebd048e39ac64140bf8b56039464f40b381663e6c07440b39f3602fc05980d11f3600a42d685ab23ae1cdc8ab86ad1f8e357c10992a6817f16242d580be81673e6c05980e98b5a16ac0b08bcc81670fac2c485ab016602fe0b084a6816700a41b691d70e661cdc71286ad257102b696e80be80db003c7cd92c2808301140368003008202ac8fb8b54815731fc8618f3b0e6a258c882408d8dba1b7c36986ad241e0432020c0e9008212b203cc25324d2006c059404180823d8406381a707e101060558f61001e031c6bc821b00f2341c8f3808d0d72055c35680411c8642dc6f24079801e031c0b8804124ba3792020c079008245ca055c00f1f363d846f4406d808a01b4056800313962d5402183ed051a03cc7e1852f23ae1cd439987371e76389435691e71e5e029476c812302ae084c84c90f91f7217ac0e689d1015631aa079c0f305923242079c04307da139c8eb913f0e661cdc07980f71c4a1ab475e80a51db20d0407f8a1321e503fe10a824d0de2273c36640e78022328a036cf8500da000c63f406d815a010c01e91b10e661cdc39d8e250d5a1b8c88f82471d86048c07a81a900da0d5c95a40ad80062f92022caa7008a012402281111ede31cc056802b22ae2f62056c5ab0bc63212005c463001502560848d40808b01145a4405b80b647f2022c0ad012a011456d8ae7026e06b479d873501ce475c54740e7805e000c57d83eb001e039c5784045812a02b402283eb022a03fc081830f005234c48ab8c1a820700a460791571a4903fe1f580ff061e16b460d80291422044c08140ff981e03fc6b14115808a02540568115016e0fac18783eb218a34c208ac3eb01da358a022c095015a011408a8003185e3664072d2ed2731011604a80ad022a039409d90c31e761cd40018d99027e44145168a3121861aec7228ef10d721ab409984ef00521d5407a8f1b1e4e06a40d182170b620cf40228760827f05ec09dc0031a810396007819301c904560018d6e812b025455340e79ec2427c5654095851a039c08883eb218a00a40f8811513d23c0439a8f3b1e5e0254102411580520db45ec8f0102271ccc39b8e250d5a4adc81f409582460252088c003195d039e08883eb218a003c78087351e76479c4b880e68223003c08890c302661ad471080031b5e25c493f89a119fa055c83f4111801e039600180e48213455c6174103a3ae306a07fc13725da3cba076c13701fd03966d78f611a8102b65a480ed01ca2a9c1f580ad01ff4bfc79740ed96922a9c7a980e503e208ac5ec80ed23ce3eb462f40ed8d6a389481f85ad048e49dc65840e799e63d8462c40e596ba32ba00bc1cb1e4a00dc17b801703de08841bb40df82ae132206dc00f175102761f4809c81ab3acc7d340d38a2e0dda061c87b1fea10bc72890408183) (ReplayFast.packedGroup 6 0x2a52056ca9f015a03dc53d8a69017a29f207bd0e1089a1ad458b8a9b25f62c72079c44d156503ae0078a77089a2c12045ca810062022a056c8cb025a04bc539408b83ea2c5a044c13703e9016e0448f6f0112016c00e802d07120a3400184cf015a003c045870720ea0d3c205873501d6001c07240eb801e0e240038bb081cb3cec38d90e1071e04c428b8887194502b60e1808b811601de001807681170ffc14085ce8113016c00e8089011602b40728be10b4a145c7e48389000e2f9a072cf4717a502b6045808900b60074016828d22ae3d1c0018389135a31fc16985cf000e4b1c640408b80b6022c007896917b5022e00e805b01123d1c93780ac8113016c00e828d0112022c051800301ca034407580f3089a302c8d987351e76438491181310c86308a079c0030b56313a075c003005a010c95d838f0a2e3f240759303141103ae00185ab0b5e383a072c0030146154c04b813f0146000c34480970b56004c64840df80062ce40038b3f01d618e40a4877509b6045c597408b8112016c00e8389000e41d45ab408980b6007404580a3000639542a98089027d02b64b480688113028c0218089207e091c34485531caa000c735813a8117022c049c00316a9022e02d84690116003c14585ad1761022e4b4805b80b63dbc001808b003a02b40498be4815b00746ea808a81330fec05f408b8132016c00e808b188a0124602858d0b49022e00e80990086016c02480df015a010c1f1808b005a0df42c08517071e449c38c871d1c4a1cdc786911f0816163c0ce87030946354206fcd552606380a04cc01d00b60124056828d0132042400780df01ca377a06fc02d028e0f8c1fd80df204616ac5298f2526460ca42c140df801e037c6ee86891ae9037e02183e301be34a4647808920ca474c67440df8d12332a04cc04922a602b40168099180a13d4916840a817f0f8c25a907d058e143a04cc0ad013200b408d8043011600b41be83fb20fa145c1c787191c4a447c2c7870308c2143a04cc0991aa902b61f683eb1891016e001805a8157223c5bc4095825e0a4a02dc095003a0e2414680ad01be02ac05f805b00d2193c09990c3218a21cc35d83c70a2e39148d28484817f024c055800f005a02fc7b08de91bca083c7a98d78817f452c65d40ab817e02dc05540bf801e02841c483eb218a02dc03489eb01e6001c05f825304c2082c119827506ea320205fc3eb218a01a4016820518b23cec096873510e6472c28b8d5b24fe26847e680be81bf02dc06f8d5501ee381c07c85191ea6362207cc21910e503de7a980f7148a043207bc00f01ee377a06fc00f196a037c1f580b701f23d4c086c389000e00b47688eb108161cd439b8f3b0e361ab4870838f0a2e043409892d90c5104366948d5704863f3469940f9801e03de51d80f384a649fc4d082610306061c829822521422d64101829881cb16ac6ee40ad812a0074056809316a9037e1c4805a817f080c2bf40ad978202b45bb83eb005a44a439a871b248102b60078f611751025600e8095015a02fc6ea8be4817f028c62480430d1202240798d88815b025400e802d269a194a04ac01d089a00745a7809387d64712027c3fb012602fa00ec04f003a2a9a03bcf61019a25a407b406d81b22aa2027c003003a01b4559403b87d22c7200ec00300ee3dbc03b801d0076013c025800f17b6397c034803d062a0f7404a81411dfe02b204ac00f18c2325c09383ed001e318427a80de807701dc00e80950075037e07a809f82b240e4832403b99522f647a38c73013e00ec7fe83ed0d3e1ccc9a08c5e813f3d1c63991570056321204ac28d012a027c7cc80df17c9027e04f902b1f320fb401e8ec32516048c07a80e501f240f485d815912d2347a072d28b01ea00f418a80e507da42ec2d580bf1a39027e01e83dd013e3e6401e8ee5028240ac4b48c6f07da00ac63e8c7b04360e0c474409597be333404a83b5021a40ac0a6410d821a03d497085ab1c0104361f680f5021a42ec43281590b56345a0a6c02b191504361fd80bf08ea143a07cc02b1921026662492dd1b1102567c28c7880ef000c00e828d0132025403b805b009d03de1ff805d24fe49a44b892cd1cc23de40c640cd87fe49fc4d08f9507ad029e1e280a680ef013c654800f00ee0332074c1130d29039e2d58ba0814f251482b913305620abc7fc4095813200745a480a7012a039c5ec802922ae0b1404ac0290129039e5ec80e7169200a48ab91f91a75039e0748c2907be16b407340e99692010c1f5802901ee03a485e8d3081d3010c1f580290b5a03e485e8d4301d2349207cc3df04863afc8028d4281ef42f469d40f39ee640fa053c28d003a026465480a71691039e8028c30814f0f7c07380f3000e401405340e781e6001c83a80e681e7003c4b48ca481cf47e407340eb8a02108c1bc869681cf039c0868dc881d318e43ba40998132003c7cd8cbb001e4b0a04cc09901d20a3414083ff07ae05cc07b40e981e60f6c1ff805d24fe3d8407b8f9b01d203aa079c3ff00ba49fc9348f9b1ff639847d04099803a026407980f9001e11a40a68f9b051637a42d78dec829b11a47cd828b001e052e2d585ad1bd503e600780f91bbd03ce00e809912d20fec146814b14ae03ca0a5cf9b0b56332a0a3d1571aa9046e8ab806881f3003c2d582848133)) (q (ReplayFast.packedGroup 6 0x94412783b9010d022e00090630006026405480ad171a2f04019841f071a1c7c722841f000600048318997019e0a340588bcf0b5e2f2c97b8fcf141a2e5c128824f01160cac1618b69024611d40b740b18002033c1468176815b16ac2d6800120c6033c05680af846a42c45ab40ad8002418c067828d132205dc5e640a7819e2e3c0538c8e815300740009063019e000c5d185ab0b5a2e845d280a7846a42c2044c057011102661ef8001003a418c06b90050b02160c104863f03a214c404a80990b5a266a04ec3df0002418c14685cf200a266a04cc00120c6000c4cb809587be0074000823525ee033c14680d71f9e3ed45068251049e0054918408b88ca0252044c3fb075e283c1d640838a86093c108403986da08d4067803880fb00746394073883e1172030c00f00c245c45c2407184520db4927836300e101861f380b880b7015c02d405f803a32ba02dc0411ec9012e0e491951d724592022c01d00bd0106114803722de3ae477c403986c64934043401d8006007401c80b4803b003c000801d00720f6480f9005029500e61468001003a0f6401ac3b700ae46d40418421229e18bc2c1401d8002014400e804b006a007401c800f0002407c2d58c36807300e4020801d23ae003c39a8f3b000240040228c972732321a020c00f00020f6c80f801d008101167c28b4a807300740348001001e011401c83eb1279011600e800f0002418c5a54041a316052a01dc2dd246100d605a801d804a000200dce61203a3ef2005c4e709ea2dda000c01d001e000402d8aa88003000c000805b1565000600091f90015000602d80010036002c01a84f507d600ec20587350e36010401382ab155a2a7c5018a848083164c00d403b9ede006a01ac05b1541006e000800b00b6007400d803514d6190c01d800324461cd48d98b1d07d616b42058833163d00ee3218ad307d2488c884403580360004005805b003a141401a8a7b083e29f40018a810b5a03bc8db8a830c46048c1b780e8806b00c4001803500822c5c2d6803a808300c484f813307d6022a01dcb1316323db44e2403595a2474456b401b92d2007402d800100362ab40578a6a803706f40fa8aac8003016c0008040801b044c31d84151f99000600581450016016c00e8001000645240068643072e268c084809d006a1cd438d81bd096500368a4800d015a29ea006d14900620a9c5424001851a007402d800b001a000c00d81490c86268c13d809d153e042401a87350e661c6c9118e25096629a40008a7c806b16ac2058b1d09c22c9200dc389018e452c8ba807d014d00360018f6100b603cc00e400b80b6010400e805b00160034237838912d20a2c0038ab4801b016c01a800d001e00ec00d8aa880772a9454f8f6f1542049c542869f05f62aba00dc00b001a0fec234850e801b000c007800b006a016c00e801b008a01a455d8a770b5a003458380b11601006e00e805b006a002c00d896900c200ec5644061813a062c068806114da29bc53e8a69024e119c0ad84e300e60a8c416882b034a125418b882e80c3027452690e10d6a1aec7128ef100c202645608a870706138c0444099a1c21ad422680f680c32a2462c873115a5006e001801d00b600d4005801b001e03340228069157629dc0068b0080772adc5398aef001a327200dc4cf0017016c556800300b600d4030801b15423dbc1f1800f0016474c554400b8ba203b45428aaf00161cca00dc06100b60074146801b000629ec58b844d162e16b458c85ab162a003c57f897724fe094c0c0817f04c2277200dc061006a016c00e801b00762b24539929f1519022605481a5048e0d5c13c403b807604d43b38a6a807729bc01880888037000c04c800f003629cc5778ae9252e0fac05d401b84a649a400d85d7017a0fac01d40bd813204d400780bb0ece29da05dc0991ebe13bc20587351e761c6c87080f8813329bc5648069026e49fc0c1810280c3016c01a801d013203ac7b780bb07c601845688abf162602f4982406180060184524822d01d903ae05d815101d601ce068818b103601cc5698ac102b22a5a075c0bb0006268417680ea820729bc1a48ad281d703ac39a80ed15a246cc58940ed80c2472c90a840a81d73cec36990e114da29f40878a6e817702ec5758ad1024e2afa05dc10305aa2b2204cc0bb00b60074146800f07c60e242c0862b0b063ed428b85e10c4600540e88ec30a62048c075897701322bfa075c4e7081102ee01a805b003a2d6400180bb153e03ac53d8a691c7229ba075c44d162e2a6c94f8ad68177100c12989a124d2006c05d8203053229aa01ac0351e8e007402d803501da03ac00c846f027a406408480030b5e155a084c38901460422076c0351e8e016c552801d00b600d407580ed07be04348028a82821b0e2400340ed81da04341ef92c5204a1612086c0b70146000c216844d15c5035e79f80d709fa04f41ef824108560962075c0351e8e03aa076d09514d503ae00e805b006a25a4267800301d502b653481bd23d900d6175801d00b6045c08680ed006a000c05b80ac806b00d453d8a7314da49745348465025e0bf201ac003006a1d9c58b925d0899045e00e805b018e043600180f28213001c54140f9883e43941c580270066145c0908a7081e706f40798a7b269a439207bca9b0e622c7205ecb130e62) (ReplayFast.packedGroup 6 0x44002800120c625fc04a8b2a802300040288011000600145f240118002418c002801d0b5640b2006c05b0779002e00e8bd9000b000400291d9003e002c001800d00464a7c666800d00461a7c39a801f0016000c79d922321c2190c134400d8022008c006801f0062002c1f6800321ca3332006c00b000631fc002801f01420a3404b800d0025004600e80030016007c007800507da36bc6f480310022020a011c00b0043000c02f401f8002418c049800b800200148ec801f0172007c00585ab003a28ac0078dad000a0fb414680011e4a39ac128877705da091c00b810b19f5007e000906303f20012008c01d077a0f7c00082291cd645bc802824f1ca2047a005c0110172002a008c01d18e6002c1f6801123aa007400080cf000a08a485885ad1961004600080cf000a08a485880a1051a004c00080cf000a08a485891d9147e00040678005045242c48ec80a10132003600080cf00ae0fec7b2813901f60032005c00b0002001401b83ed003a08a48318011019e2dc4882841f0e6a1c6c069838a8023001472c800123b2022c72c800123b208a485880fe80170004831800b019e2d0a005c00b0002007c002906323b206fc5a7801116fe2dec0ba89690a1100460008057000a3d9400880fb07f604e4006400b8002418c00580cf20ea2dda00fc0050002418c114800f014200740348ba9019e42c44d781bf1762071c1de8f9c8023001472c8001001600840018010801b00047b28229006e0a3407e89a3200e012c00f8e2306ca05f413981d91ddd002e000800504524a9c1e440058016003401181330ece003400283ed0006007449e8d6e8047002c00683ed003a008c022803f000e13d4018840b0e6a488c31c80e4808b002c0118031000a003405080031b121a7c06a80a2807f002c002800f0142000c0518e550b5e25a46f64023800a000c00e8dc107be008c00380aa8047000c002801d001e25a46d7400b8002418c0028003001600740038bcf17462e3401991ed20ea2f02005c01d0002418c002800317462e34019803f23da25a45e040058b56028400580a3001601bc002800d005e00743478ca8800b008c005806f001a00746b580051ad9008e00585ab0142028c00e85ad196200342d5806f001601140308001010e015c1fd81390045021e017800d001e0fb400e909f1b51018601783ed003a427c6df4045803a16b42d5800f191e359c6b88a050045002e037800120c616b42d5800d03260fb4050800b008a0df403080870a0a0224019866f074a143411a83b903fe235c28b81dd1f9a15e48c78912811301bc0068b8901362e2a043c0010142418c037804500c2015c2d685ab07f604e45a28033074a008c28640458002418c006819300de002c00e85ad173a2e9405780450772021c2828b9f0fde026a043c001003a418c4c5802280df01bc2d580a10146003427a806f07be16b41f6801d200a47e46b88325194501be043800120c601bc2d6800d20ea2f2417c81fe810f000483185ad010d01be03780b912d211a42d6800f003a0a2c6d8406f8002418c03785ad001a0fb427a8087006625a40078bb10816393428a4087803a0462037c5ad0b5600046479063051a00044c280c100de2e3a041c00f000643946ef407da3a63192011c001046a015c04180870045018603080da80df0ee4044400d814201bc03e934700fa01bc050800d012200bc001809d1aba16bc28c8fa71ac221cc39181230d7e4e6469b863b06de47e47f982051aa9027603e80a1089a01ba011c001046a0ee402b828d07f612341d7843d087214f472d82c30c0e15e4011812a8123000c00e8d25089a34b2041c1cf0105021e1b3825104e901f603e800d80de0284006855301460074037800d000632bc00e8001019e003c14685ad012236c451a80871f9d02460008235019e42c2006c3ed014e0034048809d0062000406783ed01420a3400180a323e216bc28c871d10e61cdc091840b09a202c48f68e0a81630de485886970381027605c800c812300c40018c8f0b5643946c4400d813a00bc053801d0002033c1f68003016a372c5198dc10b5e475c2738dcf0e6a3abc1bc8f3b048602440588d990246003205ac01d03e1029e05380b50062000405080a3012e08741e740b98142113205ac003012e04ea053c3df003a000c0538dcb0b5e02ae8028dce814f0f7c00e85ab0b5a40146e6409d800600749648d6e8133007400080cf001e023c1de9181089a212c0e385ff1b6101be0009063013201bc5b6801d16e200cc0038b7f20ea00745b880ab16ed0266000806f00d2026402b83ed051a0fec09c80bf00d20fec000805707720ebc2a1853d091a10e421e8139051a000c00e8b6d16e22df401985ad16fe27e41c0409980de0004831808b80061532037c08b0002418c06780a1051a000c04c81110152004408a8379216209e4118822304a202bc04e85ab171a2f1c4cb803308c63374711841f00de0a4c1b48baf0246188c7c089df0afe0d8400d8e10813b02a400e8001000e418c04e80a6815f000c00e80e7174502a6000801d20c6001c06780ae813b000400e90630222033c1468003002204545d08bc513220de48588463083e00cc13c829306d20944091862319ba003466d816f0209026600e80070002418c067828d00060f7c8028011133602747e78407010f))) (q (q (ReplayFast.packedGroup 6 0x4ac407b8143011500ae016802b000204140208022805b00941ef85530b12008c807916d2312154c1de8001001a03dc07f8243085a23dc060402b8002004c1fc802b005e00b4039805b02520564232907100621ad2016c001002601ac8bb802d010d009601c8035004a007201ac01d07b60a3401a4039800204140118039008301a4000800d22ee1c9c3968f3b0d9200ec1ea8e2a807703dc07f8892807301a4009806b012500b694090c08057004c030806b011500867f291768003001400080390042004c01d802d001d000600280390042004c01d83e301ea0194006804f004e02fc01580851cd2036c0ac808723a604042138001077e21b201cd02b007100f6062807280730fe4010801307b600142668123207a3e6c01e804101ea13ac01c8023012603b405791d3018a01a2020c0f5004e036c072802b018a39a402d815900f900ee8ff80b4807304a404f40319c420472010c01d20c60012009c00b001b064c0508021011e01d406e801300720fe42c48e6b048e003475e86c30e363dd405a400d9cd609441278f2508fa109c0508041001a0bc4018841f003a033c8ec828d006e08a402982dd00ae1ddc9188f6501c21702018c28d019a02c401b80cf045200ea006c4d308c6023c23e8109001a00c487b400d9cd6094414680cd0162033c11491d9001a0202020ce6b04a2093c14680d301ce033c11491d90102388c7b483bc80430104021801303260fe40508049235203740108f7506a61c62024c1930142012403a4041802611f401c8193014201041c4841f009201d406b80f109a6033c11491d92162019c02a8503084e2532020c1930142010406e80208083418c0204013801e064c050810f011e01d401c828d20ea004a01cc039028a0bac01c40419f0a033201cc1930142037401c807b000a01d4020841f1e221c6471283f91cd6091c75e801c80f7064c05080dd016900e60508193019200e2038c28d0b9d015601b80c2801312840044041816a0fe47358247003a3af400789cd0d8500e600280dd00ea0a3402093470162033c117803703960a1c16e8039047201c47c14041851a01d400280dd015202d420f804080a708a40678037021a0ef44f688d500aa42c42a780c3126a157c49b4041819e00c48b7851707221c643928041039608a40678037021a0ef44f691771e0a014c02c807a81530a3406e8075019e02a4020c3fb00ae04e402040a9839608a40678037077a27b4782805300f6401c4d180f880833d9401b80a90081037681580748153099c11480cf049e0944918837322c500462ff8649002101d6005800500ea154c0518f9b016901ee11d901d1ef501d606e828d000a008c076800f0b1201ec10d80c50c1e01a4084812d00ea024a03dc00f0b1201ec054801d016a107c78887190e461c9435f9177022a01a403a80fb012602ac274935681f74b34067836d21623f3431d82310446006c14f85710d260ccc0888fc080f70f6c054801d00f601a48bb87271e7604548c580fa822b04240d680f6822700a485d410d814602e206ec0dd0aa604340838f9b01b9041e05180b481bb037400580ed027a11bc80c80fa81bb47e4011810d022603b407b8243020e037405a411381da0f6480280fb8b5202aa027c10f009e0012065c0f5003900b6065934f07c23bfc0a083f9016a007404980f5005a044a065c3e1019501ae3e29176809f0fe48318023003a00ac08a81411d8a4a34733403da0c600f4146928b062a008c2668123003a40f4076802b01ea0fe403590bb02b203ec039804f0111045604980f50056044e0ac90ba8223081c161404d809a15c477c40178eee3c9417a8016821f003c086c00b1e8e0012000c001083104260008168820f00041bf4105800210d2033c00100cd040e00088c081ff000473840fd80023d5a07dc00113ad03e60008a4081ef000464c40f380022ee2078c00114f103be0008bba81db000466140eb8002293a074c0011495039e0008a4281cb00046f840df800237d206dc0011bdd035e0008bb481ab00046a540d380022c2a066c00115e503060008da6817f00046d940bd800236d205dc0011b7502e60008db6816b000465340b18002289a057c001198102b60008cc48157000466340a9800226fa053c0011bf102760008b0e813700046f94099800237fa04bc0011a1d02560008cf481270004631409180023442045c00119cd02260008d0c810f000468540838002344a039c00119fd01be0008dd280d300046594061800235ca02fc001174d016e0008dd080b3000451c404b80023762022c0011ad100fe0008d7e806700046c24027800235f2011c001191100860008b9a803f00045ee401d80022aaa008c05912ad003e0008cbe8017000463b4005969a000600780050022154c3488000800b0004028800b000a000c00090631679003e010800b80020144007800b268e0042007c00100a2002c00f8033001e064c28284f50022000401183b9000a007408384271265003e002801f006613d400583eb002200048318235166e003c851864b16661cdc01383fb26d61c2c24680f1086201ca019c03300220014000906301522caa019c0050002418c0568b2a803f002c00f803f002200140009063135e2ce4596803305f2271201fc9690047003c0028bda803f0044002828d003a00048318b2b01be) (ReplayFast.packedGroup 5 0x1e2004c01b002e006c004846f07b213ec011825300020a3402892691342005417b8f7f001e108403140098036000c00b802c8003006c14680010aea004400d80190003006c00180010042009c015850900120032010c01b004e00bc04c4001803601741ff8001004244cc1d98569201d008600d8253003600ac1ff800300460a3401084411f6e006c1ff800108de00c42898027005614241ef8498806300040018023051a17247ea40238046006a017c0d90095009e0138000800b0094002402788de0a2a010c01b05620aec0bf87b68027008400d80e5004e004c8ee402d8042006c04d80d900b5008e01180d901d100ae00d80030806131400840259ede006a011c28100b1008623e8000803f024406c8072801701a400180d90159000600080030015006e000801e80230004005400f8166172a005c01f001e3dbc05b8011000a014400e80510016032c4e1400b816e002a00bc3ff1342029493f401381fa25c407b40118662004400980f301b2017a008c0510021004e01490c30d7242fc034401180da0272006c0d5014e4a0c0374001800602b400d801301ea000400683f91ee61b02006c013002203d4000802907f20284012800d002e028c34490bb02b2022a00bc01300020fe407a809502b2044a006c02b0026004407a800107f2005c006802100fd005e00880010142028c3448022801b0094009801101ea000400b800d0142023c068804501ee090c0808814805700940098011000202840158553020d00ae0219043004e02fc7ee80e4804b004c00880f5000200a400b808f001a0fe405080d11f360094080802b005a4b8485d881702b20f0c4b48088805b4a34023402b8202028404780d101ea00a407f903d204e205c35583c31e7600ec4b4803e804b00340508001011e005c0688013002203d40808103102605541ed918b0a16206427b84eb01bd008612386c0802f019400b80108037004400e8017a3b20004009801b026645bc28b902b002e02e420f8fae802f000400d828d00260fe496d80b11ee63c9401082ed0182042c00b80948037006c2a980010142028c29480b4803745bc28b8001001a006c81580bf020621ca00dc0ed22de00dc026822903960a34000801307f2162481590750476006c1238021004a236c00389690779009679282ed009603ac00b810b0105004600880010142028c05a80111f3603b2008c0110002004c01292db001d009601280b4802300ac012896920ea0004009800d0a1200b4017851910e60f7c2a985890246049409880f70c86050c443849d0112020c72883d309be0042017c00d0a1202f400480ba805b0114019803f01c6)) (q (ReplayFast.packedGroup 2 0xc0008051003a024404b808b007a006c00180770021001e7a9801a800b001c00d80030662006c002812500a2007401484671e32056c04640078036007c000c027004a0024000800701dd000600d80b70036002c00d800d001202d40008f530025001e0158006801b006c00080768013006c0048171018e) (q (ReplayFast.packedGroup 1 0x1c2002c01b015e000c00883df05de0ffc00240018036000c0088077000602b400d80af0002119c001801100a20074034881d20ea02aa000c01b000e) (ReplayFast.packedGroup 0 0x6c0018011099e006c05b800100060044011800507a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29658 : (runProg 6 (evenMask 217) (s29658,get4 s29658 0) p29658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h56 h74 h85 h88 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u86 := (R u118 (R u88 (R u85 Z1125 85) 88) 118)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4624,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z6348,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1998 101),Z7072,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u44 Z3072 44),Z7833,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z190,Z5041,Z190,Z190⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6729,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),(R (R Z7201 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u56 Z3284 56)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5508 u86 86),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1503,Z6851,Z1503,Z1503⟩,⟨Z2477,Z7364,Z2477,Z2477⟩,Z3574⟩,⟨⟨Z764,(R (R Z6036 u10 10) u74 74),Z764,Z764⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6948,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R Z7542 u104 104),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120)⟩,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4756 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z6525,Z1018,Z1018⟩,⟨Z2148,Z7124,Z2148,Z2148⟩,(R u121 Z3150 121)⟩,⟨⟨Z300,Z5116,Z300,Z300⟩,⟨(R Z1358 u74 74),(R (R Z6749 u10 10) u74 74),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2382,(R (R Z7246 u10 10) u74 74),Z2382,Z2382⟩,Z3322⟩,⟨⟨(R Z670 u69 69),(R Z5708 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1527,Z6879,Z1527,Z1527⟩,⟨(R u118 Z2578 118),Z7393,(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3639⟩,⟨⟨Z790,Z6113,Z790,Z790⟩,⟨(R Z1787 u36 36),Z6997,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7719,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z4858 u8 8),Z88,Z88⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z6608 u104 104),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R Z2219 u108 108),(R Z7150 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u118 Z3202 118)⟩,⟨⟨(R u88 Z382 88),Z5178,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u91 Z1392 91),Z6774,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2425,(R (R (R Z7267 u10 10) u74 74) u104 104),Z2425,Z2425⟩,Z3382⟩,⟨⟨Z706,(R Z5771 u36 36),Z706,Z706⟩,⟨(R u27 Z1570 27),(R (R Z6901 u10 10) u74 74),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,Z7451,Z2627,Z2627⟩,Z3729⟩,⟨⟨Z827,(R (R Z6209 u10 10) u74 74),Z827,Z827⟩,⟨(R Z1867 u104 104),Z7025,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2937 121),Z7757,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4911 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1186 85),Z6697,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2276,(R (R Z7179 u10 10) u74 74),Z2276,Z2276⟩,Z3264⟩,⟨⟨(R u91 Z541 91),(R Z5431 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),Z6801,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z7303,Z2443,Z2443⟩,Z3472⟩,⟨⟨Z732,Z5894,Z732,Z732⟩,⟨(R Z1632 u24 24),(R Z6924 u104 104),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u56 Z2658 56),Z7488,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3826⟩,⟨⟨Z906,Z6296,Z906,Z906⟩,⟨(R u101 Z1940 101),(R (R Z7048 u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2977 121),Z7786,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4684,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R Z6372 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u56 Z2019 56),Z7078,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R Z3099 u108 108),Z7839,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z5082,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6733,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),(R (R (R Z7207 u10 10) u74 74) u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩,⟨⟨Z619,Z5596,Z619,Z619⟩,⟨Z1507,(R Z6857 u104 104),Z1507,Z1507⟩,⟨(R (R Z2486 u104 104) u108 108),Z7369,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3586⟩,⟨⟨Z771,Z6063,Z771,Z771⟩,⟨Z1712,Z6953,Z1712,Z1712⟩,⟨Z2806,Z7555,Z2806,Z2806⟩,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4766 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1027 88),Z6552,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7131,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u118 Z3186 118)⟩,⟨⟨(R Z324 u8 8),Z5125,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z6755 u10 10) u74 74),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,(R (R Z7251 u10 10) u74 74),Z2392,Z2392⟩,Z3351⟩,⟨⟨Z675,Z5736,Z675,Z675⟩,⟨Z1536,Z6885,Z1536,Z1536⟩,⟨Z2583,Z7405,Z2583,Z2583⟩,Z3645⟩,⟨⟨(R Z803 u8 8),(R (R Z6173 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1808,Z7003,Z1808,Z1808⟩,⟨(R u56 Z2864 56),Z7735,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z4124⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4863 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z6621 u104 104),Z1167,Z1167⟩,⟨(R u44 Z2224 44),Z7161,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3219⟩,⟨⟨Z390,Z5191,Z390,Z390⟩,⟨(R u27 Z1398 27),Z6782,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,(R (R Z7278 u10 10) u74 74),Z2431,Z2431⟩,Z3390⟩,⟨⟨Z713,Z5789,Z713,Z713⟩,⟨(R u91 Z1586 91),(R (R Z6907 u10 10) u74 74),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,(R Z7462 u104 104),Z2641,Z2641⟩,Z3746⟩,⟨⟨(R u65 Z859 65),(R (R Z6220 u10 10) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7030,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2942 121),Z7762,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4324 u86 86)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4981 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1194,Z6713,Z1194,Z1194⟩,⟨(R u101 Z2304 101),(R (R Z7184 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨(R u91 Z555 91),(R Z5443 u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z6830,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2447 44),Z7314,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3508⟩,⟨⟨Z742,(R (R Z5961 u10 10) u74 74),Z742,Z742⟩,⟨Z1642,Z6930,Z1642,Z1642⟩,⟨Z2676,(R Z7523 u104 104),Z2676,Z2676⟩,Z3858⟩,⟨⟨Z918,Z6312,Z918,Z918⟩,⟨(R u37 Z1960 37),Z7054,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2981 121),Z7792,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4728,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,Z6393,Z985,Z985⟩,⟨(R u121 Z2100 121),(R Z7087 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z5090 u86 86),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1307,Z6739,Z1307,Z1307⟩,⟨Z2367,(R (R Z7213 u10 10) u74 74),Z2367,Z2367⟩,Z3309⟩,⟨⟨Z643,(R Z5608 u36 36),Z643,Z643⟩,⟨Z1512,(R Z6862 u104 104),Z1512,Z1512⟩,⟨(R u121 Z2516 121),(R Z7375 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3614⟩,⟨⟨Z775,Z6088,Z775,Z775⟩,⟨(R Z1737 u38 38),Z6982,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 Z2811 56),Z7566,(R u56 Z2811 56),(R u56 Z2811 56)⟩,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4784 u8 8) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1032 88),Z6563,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2170,Z7136,Z2170,Z2170⟩,(R u118 Z3193 118)⟩,⟨⟨Z336,Z5141,Z336,Z336⟩,⟨(R u91 Z1381 91),(R (R Z6760 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2411,(R (R Z7256 u10 10) u74 74),Z2411,Z2411⟩,Z3357⟩,⟨⟨Z685,Z5752,Z685,Z685⟩,⟨Z1545,Z6891,Z1545,Z1545⟩,⟨Z2591,Z7434,Z2591,Z2591⟩,Z3663⟩,⟨⟨Z812,(R (R Z6189 u10 10) u74 74),Z812,Z812⟩,⟨Z1815,Z7008,Z1815,Z1815⟩,⟨(R u56 (R (R Z2881 u24 24) u54 54) 56),Z7740,(R u56 (R (R Z2881 u24 24) u54 54) 56),(R u56 (R (R Z2881 u24 24) u54 54) 56)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4869 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z6659,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨(R u44 Z2230 44),Z7166,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3245⟩,⟨⟨(R Z401 u104 104),(R Z5270 u36 36),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u27 Z1402 27),Z6787,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R (R Z7283 u10 10) u74 74),Z2435,Z2435⟩,Z3441⟩,⟨⟨Z721,Z5822,Z721,Z721⟩,⟨(R u91 Z1596 91),(R (R Z6912 u10 10) u74 74),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7474,Z2646,Z2646⟩,Z3753⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6228 u10 10) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1894 101),(R (R Z7037 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2949 57),(R Z7770 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4384 u36 36)⟩⟩,⟨⟨⟨Z176,(R Z5014 u36 36),Z176,Z176⟩,⟨(R u88 Z1244 88),Z6717,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u101 Z2313 101),(R (R Z7191 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3272 56)⟩,⟨⟨Z565,(R Z5463 u86 86),Z565,Z565⟩,⟨(R u85 Z1481 85),Z6839,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2451,Z7349,Z2451,Z2451⟩,Z3539⟩,⟨⟨Z752,Z5973,Z752,Z752⟩,⟨Z1648,Z6936,Z1648,Z1648⟩,⟨Z2688,Z7530,Z2688,Z2688⟩,Z3864⟩,⟨⟨(R Z930 u86 86),Z6325,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1970 37),(R Z7060 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7804 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4744 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z6499,Z1004,Z1004⟩,⟨Z2112,Z7094,Z2112,Z2112⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z295 u69 69),(R Z5101 u86 86),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1354 u74 74),Z6744,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2376,(R (R (R Z7240 u10 10) u74 74) u104 104),Z2376,Z2376⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z665 u69 69),Z5656,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1517,Z6873,Z1517,Z1517⟩,⟨Z2557,Z7386,Z2557,Z2557⟩,Z3632⟩,⟨⟨Z781,Z6098,Z781,Z781⟩,⟨Z1761,Z6992,Z1761,Z1761⟩,⟨Z2850,Z7695,Z2850,Z2850⟩,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4828 u8 8) u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z6572 u104 104),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨Z2207,Z7144,Z2207,Z2207⟩,(R u118 Z3198 118)⟩,⟨⟨(R Z350 u69 69),Z5173,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1387 91),Z6769,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2417,(R (R Z7261 u10 10) u74 74),Z2417,Z2417⟩,Z3375⟩,⟨⟨Z699,(R Z5760 u36 36),Z699,Z699⟩,⟨(R u27 Z1554 27),Z6896,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,(R Z7445 u104 104),Z2616,Z2616⟩,Z3692⟩,⟨⟨Z819,(R (R Z6200 u10 10) u74 74),Z819,Z819⟩,⟨Z1854,(R Z7014 u104 104),Z1854,Z1854⟩,⟨(R u121 Z2932 121),(R Z7746 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4888 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),Z6676,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2239 44),(R (R Z7173 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3259⟩,⟨⟨(R Z455 u74 74),(R Z5376 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1421 91),Z6792,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R (R Z7292 u10 10) u74 74),Z2439,Z2439⟩,Z3465⟩,⟨⟨Z726,Z5852,Z726,Z726⟩,⟨Z1609,Z6917,Z1609,Z1609⟩,⟨Z2651,Z7479,Z2651,Z2651⟩,Z3763⟩,⟨⟨Z894,Z6269,Z894,Z894⟩,⟨(R u101 Z1936 101),(R (R Z7043 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2973 121),(R Z7775 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4448⟩⟩,⟨⟨⟨Z186,Z5026,Z186,Z186⟩,⟨(R (R u88 (R Z1251 u86 86) 88) u120 120),(R Z6723 u104 104),(R (R u88 (R Z1251 u86 86) 88) u120 120),(R (R u88 (R Z1251 u86 86) 88) u120 120)⟩,⟨(R u101 Z2322 101),(R (R Z7196 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z586 u10 10),(R Z5483 u86 86),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1496,Z6844,Z1496,Z1496⟩,⟨Z2455,Z7357,Z2455,Z2455⟩,Z3566⟩,⟨⟨Z758,Z6016,Z758,Z758⟩,⟨(R u88 Z1652 88),Z6941,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2699 u120 120),Z7537,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3879⟩,⟨⟨(R Z934 u86 86),Z6336,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1974 37),Z7066,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7810 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4584 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4669,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z964 91),Z6357,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1999 101),(R Z7074 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z3074,Z7835,Z3074,Z3074⟩⟩,⟨⟨Z191,Z5066,Z191,Z191⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6730,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),(R (R Z7204 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3291⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5571,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1504,Z6852,Z1504,Z1504⟩,⟨(R (R Z2482 u104 104) u108 108),Z7365,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3575⟩,⟨⟨Z765,Z6044,Z765,Z765⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6949,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R Z7544 u104 104),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120)⟩,(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4761 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1021 88),Z6528,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2160,Z7126,Z2160,Z2160⟩,Z3158⟩,⟨⟨(R Z321 u8 8),(R Z5117 u36 36),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u27 Z1363 27),(R (R Z6750 u10 10) u74 74),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2386,(R (R Z7247 u10 10) u74 74),Z2386,Z2386⟩,Z3337⟩,⟨⟨Z671,(R Z5710 u36 36),Z671,Z671⟩,⟨Z1529,Z6880,Z1529,Z1529⟩,⟨(R u118 Z2579 118),Z7400,(R u118 Z2579 118),(R u118 Z2579 118)⟩,Z3641⟩,⟨⟨(R Z799 u8 8),Z6125,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1788 u36 36),Z6999,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7721,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4859 u8 8) u36 36),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z6612 u104 104),Z1112,Z1112⟩,⟨(R Z2220 u108 108),(R Z7151 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u118 Z3204 118)⟩,⟨⟨Z384,Z5180,Z384,Z384⟩,⟨(R u91 Z1393 91),Z6775,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,(R (R (R Z7268 u10 10) u74 74) u104 104),Z2427,Z2427⟩,Z3384⟩,⟨⟨Z707,(R Z5772 u36 36),Z707,Z707⟩,⟨(R u27 Z1571 27),(R (R Z6902 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z7452,Z2630,Z2630⟩,Z3742⟩,⟨⟨Z828,(R (R Z6211 u10 10) u74 74),Z828,Z828⟩,⟨(R (R Z1869 u104 104) u108 108),Z7026,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2939 121),Z7758,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4296⟩⟩,⟨⟨⟨Z139,Z4914,Z139,Z139⟩,⟨(R u85 Z1188 85),Z6700,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3265⟩,⟨⟨(R u91 Z544 91),(R Z5432 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),Z6804,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,Z7309,Z2444,Z2444⟩,Z3475⟩,⟨⟨Z733,Z5930,Z733,Z733⟩,⟨(R u88 Z1634 88),Z6926,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u56 Z2660 56),Z7512,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3828⟩,⟨⟨Z907,Z6305,Z907,Z907⟩,⟨(R u118 (R u101 Z1941 101) 118),(R (R Z7049 u10 10) u74 74),(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 Z2978 121),Z7787,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4700,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z977 91),Z6377,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7080,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z3100,Z7842,Z3100,Z3100⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5083,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6734,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2356,(R (R Z7209 u10 10) u74 74),Z2356,Z2356⟩,Z3302⟩,⟨⟨Z639,Z5601,Z639,Z639⟩,⟨Z1508,(R Z6858 u104 104),Z1508,Z1508⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7371 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3587⟩,⟨⟨Z772,Z6064,Z772,Z772⟩,⟨(R (R Z1733 u36 36) u38 38),Z6954,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2807 56),Z7556,(R u56 Z2807 56),(R u56 Z2807 56)⟩,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4769 u8 8) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),Z6556,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2167 u74 74) u108 108),Z7132,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,Z3187⟩,⟨⟨Z331,Z5126,Z331,Z331⟩,⟨(R u91 Z1378 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R (R Z7252 u10 10) u74 74),Z2403,Z2403⟩,Z3352⟩,⟨⟨Z679,Z5737,Z679,Z679⟩,⟨Z1538,Z6886,Z1538,Z1538⟩,⟨(R u118 Z2584 118),Z7406,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3647⟩,⟨⟨Z806,(R (R Z6175 u10 10) u74 74),Z806,Z806⟩,⟨Z1812,Z7004,Z1812,Z1812⟩,⟨(R u56 Z2865 56),Z7736,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4865 u8 8) u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z6624 u104 104),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨(R u44 Z2226 44),Z7162,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3233⟩,⟨⟨(R u88 Z391 88),Z5192,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1399 27),Z6783,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,(R (R Z7279 u10 10) u74 74),Z2432,Z2432⟩,Z3403⟩,⟨⟨Z717,Z5793,Z717,Z717⟩,⟨(R u91 Z1590 91),(R (R Z6908 u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,(R Z7463 u104 104),Z2642,Z2642⟩,Z3749⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z6225 u10 10) u74 74),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1889 101),Z7032,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2945 121),Z7764,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5005,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1232 88),(R (R Z6714 u10 10) u74 74),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2307 101),(R (R Z7186 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u91 Z557 91),(R Z5452 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z6833,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2448 44),Z7315,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3509⟩,⟨⟨Z744,Z5968,Z744,Z744⟩,⟨(R u88 Z1643 88),Z6931,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2677,Z7525,Z2677,Z2677⟩,Z3859⟩,⟨⟨Z924,Z6316,Z924,Z924⟩,⟨(R u37 Z1961 37),Z7057,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2982 121),Z7793,(R u121 Z2982 121),(R u121 Z2982 121)⟩,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4733 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,Z6395,Z989,Z989⟩,⟨(R u121 Z2102 121),Z7089,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3105⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5091 u86 86),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1329,(R Z6740 u104 104),Z1329,Z1329⟩,⟨Z2369,(R (R Z7214 u10 10) u74 74),Z2369,Z2369⟩,(R Z3312 u120 120)⟩,⟨⟨Z647,(R Z5610 u36 36),Z647,Z647⟩,⟨Z1513,Z6869,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R Z7376 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3616⟩,⟨⟨Z777,Z6093,Z777,Z777⟩,⟨Z1750,Z6986,Z1750,Z1750⟩,⟨(R u56 Z2813 56),Z7688,(R u56 Z2813 56),(R u56 Z2813 56)⟩,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4789 u8 8) u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1033 88),Z6564,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u44 Z2172 44),Z7139,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u118 Z3195 118)⟩,⟨⟨(R Z347 u69 69),Z5147,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1382 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2414,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2414,Z2414⟩,Z3359⟩,⟨⟨Z686,(R Z5754 u36 36),Z686,Z686⟩,⟨(R Z1548 u86 86),Z6892,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2594,Z7438,Z2594,Z2594⟩,Z3689⟩,⟨⟨Z815,(R (R Z6194 u10 10) u74 74),Z815,Z815⟩,⟨Z1817,(R Z7010 u104 104),Z1817,Z1817⟩,⟨(R u57 Z2915 57),(R Z7742 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4878 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u85 Z1177 85) 88),Z6660,(R u88 (R u85 Z1177 85) 88),(R u88 (R u85 Z1177 85) 88)⟩,⟨(R u44 Z2233 44),Z7168,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3246⟩,⟨⟨(R Z429 u10 10),Z5297,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1403 27),Z6788,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2436 44),(R (R Z7285 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3443⟩,⟨⟨(R Z722 u74 74),Z5829,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1597 91),(R (R Z6913 u10 10) u74 74),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7475,Z2647,Z2647⟩,Z3754⟩,⟨⟨Z883,Z6233,Z883,Z883⟩,⟨(R u101 Z1895 101),(R (R Z7038 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2950 57),(R Z7771 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4424⟩⟩,⟨⟨⟨Z182,(R Z5018 u36 36),Z182,Z182⟩,⟨(R u88 (R Z1248 u86 86) 88),Z6720,(R u88 (R Z1248 u86 86) 88),(R u88 (R Z1248 u86 86) 88)⟩,⟨(R u101 Z2316 101),(R (R Z7192 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u44 Z574 44),(R (R Z5464 u36 36) u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u85 Z1482 85),(R Z6840 u104 104),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u44 Z2452 44),Z7353,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3540⟩,⟨⟨Z754,Z5976,Z754,Z754⟩,⟨(R u88 Z1649 88),Z6937,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2695 u120 120),(R Z7531 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3866⟩,⟨⟨(R Z931 u86 86),Z6328,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1971 37),Z7062,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7806 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4751 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z6509,Z1005,Z1005⟩,⟨Z2117,Z7118,Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z5102,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1355,Z6746,Z1355,Z1355⟩,⟨Z2377,(R (R Z7242 u10 10) u74 74),Z2377,Z2377⟩,Z3317⟩,⟨⟨(R Z666 u69 69),Z5661,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1518,Z6874,Z1518,Z1518⟩,⟨(R u118 Z2568 118),Z7387,(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3633⟩,⟨⟨Z783,Z6100,Z783,Z783⟩,⟨Z1763,(R Z6993 u104 104),Z1763,Z1763⟩,⟨Z2852,Z7699,Z2852,Z2852⟩,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4849 u8 8) u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),Z6580,(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨Z2209,(R Z7146 u104 104),Z2209,Z2209⟩,(R u118 Z3199 118)⟩,⟨⟨(R Z352 u69 69),Z5175,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1388 91),Z6770,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,(R (R Z7263 u10 10) u74 74),Z2420,Z2420⟩,Z3376⟩,⟨⟨Z700,(R Z5761 u36 36),Z700,Z700⟩,⟨(R u27 Z1558 27),Z6897,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2621,Z7447,Z2621,Z2621⟩,Z3696⟩,⟨⟨Z823,(R (R (R Z6201 u10 10) u74 74) u104 104),Z823,Z823⟩,⟨Z1860,(R Z7015 u104 104),Z1860,Z1860⟩,⟨(R u121 Z2933 121),(R Z7747 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4893 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1182 88),Z6684,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2242 44),(R (R Z7174 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3260⟩,⟨⟨(R u27 Z518 27),(R Z5377 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z6796,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2440 44),Z7293,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3469⟩,⟨⟨Z728,Z5872,Z728,Z728⟩,⟨Z1622,Z6918,Z1622,Z1622⟩,⟨(R u56 Z2652 56),Z7482,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3784⟩,⟨⟨Z896,Z6280,Z896,Z896⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z7044 u10 10) u74 74),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2974 121),Z7782,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4472⟩⟩,⟨⟨⟨Z187,Z5029,Z187,Z187⟩,⟨(R (R u88 Z1252 88) u120 120),Z6725,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2325,(R (R Z7197 u10 10) u74 74),Z2325,Z2325⟩,(R u56 Z3279 56)⟩,⟨⟨Z596,(R Z5491 u86 86),Z596,Z596⟩,⟨Z1500,Z6846,Z1500,Z1500⟩,⟨Z2464,Z7358,Z2464,Z2464⟩,Z3569⟩,⟨⟨Z759,Z6021,Z759,Z759⟩,⟨Z1655,Z6942,Z1655,Z1655⟩,⟨(R u118 Z2796 118),Z7538,(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3880⟩,⟨⟨(R Z935 u86 86),Z6341,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1995 101),Z7067,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7811 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4588 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z967 91),Z6364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z2000 101),Z7076,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3089,Z7836,Z3089,Z3089⟩⟩,⟨⟨Z192,Z5072,Z192,Z192⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6731 u10 10) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R (R Z7205 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3293⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5587,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1505,Z6854,Z1505,Z1505⟩,⟨(R (R Z2483 u104 104) u108 108),Z7366,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3577⟩,⟨⟨Z768,Z6048,Z768,Z768⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6950,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 (R (R Z2804 u86 86) u117 117) 118),(R Z7545 u104 104),(R u118 (R (R Z2804 u86 86) u117 117) 118),(R u118 (R (R Z2804 u86 86) u117 117) 118)⟩,(R (R Z3992 u8 8) u86 86)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4762 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 Z1022 88),Z6536,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2164 u108 108),Z7128,(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3174⟩,⟨⟨(R Z322 u8 8),Z5121,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1366 27),(R (R Z6753 u10 10) u74 74),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2388,(R (R Z7248 u10 10) u74 74),Z2388,Z2388⟩,Z3339⟩,⟨⟨Z673,Z5718,Z673,Z673⟩,⟨Z1530,Z6883,Z1530,Z1530⟩,⟨(R u118 Z2580 118),Z7401,(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3642⟩,⟨⟨(R Z801 u8 8),Z6168,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1791,Z7000,Z1791,Z1791⟩,⟨(R Z2857 u120 120),Z7728,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4860 u8 8) u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1117 u21 21) u24 24) u54 54),(R Z6613 u104 104),(R (R (R Z1117 u21 21) u24 24) u54 54),(R (R (R Z1117 u21 21) u24 24) u54 54)⟩,⟨(R Z2221 u108 108),Z7158,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3207⟩,⟨⟨(R u88 Z385 88),Z5184,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u27 Z1395 27),Z6777,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2429,Z2429⟩,Z3385⟩,⟨⟨Z711,(R Z5776 u36 36),Z711,Z711⟩,⟨(R u91 Z1580 91),(R (R Z6903 u10 10) u74 74),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,Z7457,Z2632,Z2632⟩,Z3743⟩,⟨⟨Z829,(R (R Z6217 u10 10) u74 74),Z829,Z829⟩,⟨(R (R Z1870 u104 104) u108 108),Z7027,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2940 121),Z7759,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4304⟩⟩,⟨⟨⟨Z141,Z4915,Z141,Z141⟩,⟨(R u85 Z1190 85),Z6709,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2285 37),(R (R Z7182 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u91 Z548 91),(R Z5441 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),Z6805,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,Z7310,Z2445,Z2445⟩,Z3491⟩,⟨⟨Z734,Z5956,Z734,Z734⟩,⟨(R u88 Z1640 88),Z6927,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2662,Z7516,Z2662,Z2662⟩,Z3830⟩,⟨⟨Z908,Z6309,Z908,Z908⟩,⟨Z1958,(R (R Z7051 u10 10) u74 74),Z1958,Z1958⟩,⟨(R u121 Z2979 121),Z7789,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4704,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z979 91),Z6385,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2093 121),Z7081,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z3101 u108 108),Z7845,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5085,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6737,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2358,(R (R Z7210 u10 10) u74 74),Z2358,Z2358⟩,Z3303⟩,⟨⟨Z640,Z5606,Z640,Z640⟩,⟨Z1509,(R Z6859 u104 104),Z1509,Z1509⟩,⟨(R u57 Z2490 57),(R Z7372 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3603⟩,⟨⟨Z773,(R Z6072 u104 104),Z773,Z773⟩,⟨(R (R Z1734 u36 36) u38 38),Z6957,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2808 56),Z7559,(R u56 Z2808 56),(R u56 Z2808 56)⟩,(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4777 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z6561,Z1029,Z1029⟩,⟨(R Z2168 u74 74),Z7133,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3188⟩,⟨⟨Z332,Z5127,Z332,Z332⟩,⟨(R u91 Z1379 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R (R Z7253 u10 10) u74 74),Z2404,Z2404⟩,Z3353⟩,⟨⟨Z680,Z5750,Z680,Z680⟩,⟨Z1539,Z6887,Z1539,Z1539⟩,⟨(R u118 Z2585 118),Z7409,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3651⟩,⟨⟨Z809,(R (R Z6176 u10 10) u74 74),Z809,Z809⟩,⟨Z1813,Z7005,Z1813,Z1813⟩,⟨(R u56 Z2867 56),Z7737,(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4866 u8 8) u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1170 u21 21) u24 24),(R Z6625 u104 104),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u44 Z2227 44),Z7163,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3234⟩,⟨⟨(R u88 Z393 88),(R Z5221 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u27 Z1400 27),Z6784,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,(R (R Z7281 u10 10) u74 74),Z2433,Z2433⟩,Z3405⟩,⟨⟨(R Z719 u74 74),Z5799,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1591 91),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R Z7464 u104 104),Z2644,Z2644⟩,Z3750⟩,⟨⟨(R u65 Z866 65),(R (R Z6226 u10 10) u74 74),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1890 101),Z7033,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2947 57),Z7765,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4332 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5012 u36 36),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u88 Z1233 88),Z6715,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u101 Z2310 101),(R (R Z7187 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨(R u91 Z558 91),(R Z5453 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z6835,Z1447,Z1447⟩,⟨Z2449,Z7343,Z2449,Z2449⟩,Z3528⟩,⟨⟨Z747,Z5969,Z747,Z747⟩,⟨(R u88 Z1646 88),Z6932,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2683,Z7526,Z2683,Z2683⟩,Z3860⟩,⟨⟨Z925,(R Z6317 u104 104),Z925,Z925⟩,⟨(R u37 Z1962 37),Z7058,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7796,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4736 u8 8) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z6396,Z992,Z992⟩,⟨(R u121 Z2106 121),Z7090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z272 u38 38),(R Z5095 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1330 u10 10),Z6742,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2371,(R (R Z7238 u10 10) u74 74),Z2371,Z2371⟩,(R Z3314 u120 120)⟩,⟨⟨Z654,Z5636,Z654,Z654⟩,⟨Z1514,Z6870,Z1514,Z1514⟩,⟨(R u121 Z2529 121),Z7383,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3619⟩,⟨⟨Z778,Z6095,Z778,Z778⟩,⟨Z1759,Z6988,Z1759,Z1759⟩,⟨(R u56 Z2815 56),Z7691,(R u56 Z2815 56),(R u56 Z2815 56)⟩,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4800 u8 8) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1034 88),Z6568,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u44 Z2175 44),Z7140,(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3196⟩,⟨⟨(R Z348 u69 69),(R Z5154 u36 36),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z6763 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R (R Z7259 u10 10) u74 74),Z2415,Z2415⟩,Z3372⟩,⟨⟨Z687,(R Z5756 u36 36),Z687,Z687⟩,⟨(R Z1550 u86 86),(R Z6893 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2600,Z7440,Z2600,Z2600⟩,Z3690⟩,⟨⟨Z817,(R (R Z6196 u10 10) u74 74),Z817,Z817⟩,⟨Z1847,(R Z7011 u104 104),Z1847,Z1847⟩,⟨(R u121 Z2930 121),(R Z7743 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4884 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u85 Z1178 85) 88),Z6665,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨(R u44 Z2235 44),Z7169,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3257⟩,⟨⟨(R u65 Z443 65),(R Z5373 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1404 27),Z6789,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,(R (R Z7288 u10 10) u74 74),Z2437,Z2437⟩,Z3446⟩,⟨⟨(R Z723 u74 74),Z5850,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1598 91),(R (R Z6915 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2648 56),Z7477,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3756⟩,⟨⟨Z887,Z6237,Z887,Z887⟩,⟨(R u101 Z1898 101),(R (R Z7039 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2953 57),(R Z7772 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4428⟩⟩,⟨⟨⟨Z184,Z5021,Z184,Z184⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z6721,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R u101 Z2317 101),(R (R Z7193 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u44 Z583 44),(R (R Z5466 u36 36) u86 86),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u85 Z1487 85),Z6842,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u44 Z2453 44),(R Z7354 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3542⟩,⟨⟨Z755,Z5992,Z755,Z755⟩,⟨(R u88 Z1650 88),(R Z6938 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u120 120),Z7533,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3868⟩,⟨⟨(R Z932 u86 86),Z6333,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1972 37),Z7063,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7807 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4753 u8 8) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u24 24),Z6512,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2122,Z7119,Z2122,Z2122⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R Z297 u69 69) u86 86),Z5108,(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1356 u74 74),Z6747,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2379,(R (R Z7243 u10 10) u74 74),Z2379,Z2379⟩,Z3319⟩,⟨⟨(R Z668 u69 69),Z5691,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1524,Z6876,Z1524,Z1524⟩,⟨(R u118 Z2573 118),Z7388,(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3635⟩,⟨⟨Z784,(R (R Z6101 u10 10) u74 74),Z784,Z784⟩,⟨Z1765,Z6995,Z1765,Z1765⟩,⟨(R (R Z2853 u117 117) u120 120),Z7701,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4852 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),Z6588,(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨Z2214,(R Z7147 u104 104),Z2214,Z2214⟩,Z3200⟩,⟨⟨Z380,Z5176,Z380,Z380⟩,⟨(R u91 Z1389 91),(R Z6771 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2421,(R (R Z7264 u10 10) u74 74),Z2421,Z2421⟩,Z3378⟩,⟨⟨Z701,(R Z5765 u36 36),Z701,Z701⟩,⟨(R u27 Z1559 27),Z6899,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2623,Z7448,Z2623,Z2623⟩,Z3726⟩,⟨⟨Z824,(R (R (R Z6203 u10 10) u74 74) u104 104),Z824,Z824⟩,⟨(R (R Z1865 u104 104) u108 108),Z7022,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u121 Z2935 121),Z7754,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4902 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1183 88),Z6693,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7177 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3262⟩,⟨⟨(R u27 Z522 27),(R Z5379 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1423 91),(R Z6798 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),Z7296,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3470⟩,⟨⟨Z729,Z5874,Z729,Z729⟩,⟨(R Z1628 u24 24),Z6921,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u56 Z2654 56),Z7484,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3792⟩,⟨⟨Z898,Z6285,Z898,Z898⟩,⟨(R u101 Z1938 101),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2975 121),Z7783,(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4476 u36 36)⟩⟩,⟨⟨⟨Z188,Z5033,Z188,Z188⟩,⟨(R (R u88 (R Z1253 u86 86) 88) u120 120),Z6726,(R (R u88 (R Z1253 u86 86) 88) u120 120),(R (R u88 (R Z1253 u86 86) 88) u120 120)⟩,⟨Z2329,(R (R Z7198 u10 10) u74 74),Z2329,Z2329⟩,(R u56 Z3281 56)⟩,⟨⟨Z608,(R Z5493 u86 86),Z608,Z608⟩,⟨Z1501,Z6847,Z1501,Z1501⟩,⟨Z2465,Z7360,Z2465,Z2465⟩,Z3570⟩,⟨⟨Z760,Z6028,Z760,Z760⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6944,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R Z7540 u104 104),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,Z3881⟩,⟨⟨(R u27 Z941 27),Z6343,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z7068,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3052,(R Z7814 u104 104),Z3052,Z3052⟩,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4676,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R Z6369 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2009 u104 104),Z7077,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z3096,Z7838,Z3096,Z3096⟩⟩,⟨⟨Z193,Z5075,Z193,Z193⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6732,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z7206 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3294⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5591,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1506,Z6855,Z1506,Z1506⟩,⟨(R Z2485 u104 104),Z7368,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3579⟩,⟨⟨Z770,Z6061,Z770,Z770⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6951 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),Z7552,(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩,(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z35,(R Z4765 u8 8),Z35,Z35⟩,⟨(R u88 Z1026 88),(R Z6540 u104 104),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z2165 u74 74) u108 108),(R Z7129 u104 104),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z323 u8 8),Z5124,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1375 27),(R (R Z6754 u10 10) u74 74),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2389,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2389,Z2389⟩,Z3341⟩,⟨⟨Z674,Z5735,Z674,Z674⟩,⟨Z1533,(R (R Z6884 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2582,(R Z7403 u104 104),Z2582,Z2582⟩,Z3644⟩,⟨⟨(R Z802 u8 8),(R (R Z6169 u10 10) u74 74),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1796,(R Z7001 u104 104),Z1796,Z1796⟩,⟨(R Z2858 u117 117),(R Z7733 u104 104),(R Z2858 u117 117),(R Z2858 u117 117)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4861 u8 8) u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R Z6616 u104 104),Z1148,Z1148⟩,⟨Z2222,Z7159,Z2222,Z2222⟩,Z3211⟩,⟨⟨(R u88 Z387 88),Z5190,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u27 Z1397 27),Z6779,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2430,Z2430⟩,Z3386⟩,⟨⟨Z712,(R Z5780 u36 36),Z712,Z712⟩,⟨(R u91 Z1585 91),(R (R Z6906 u10 10) u74 74),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7460,Z2639,Z2639⟩,Z3745⟩,⟨⟨Z830,(R (R Z6219 u10 10) u74 74),Z830,Z830⟩,⟨(R u37 Z1879 37),Z7029,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2941 121),Z7761,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4320 u86 86)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4956 u36 36) u86 86),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1193,Z6712,Z1193,Z1193⟩,⟨(R u37 Z2291 37),(R (R Z7183 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨(R u91 Z554 91),(R Z5442 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z6829,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2446 44),(R Z7312 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3495⟩,⟨⟨Z739,Z5960,Z739,Z739⟩,⟨(R u88 Z1641 88),Z6928,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u56 Z2665 56),Z7522,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3854⟩,⟨⟨Z913,Z6311,Z913,Z913⟩,⟨(R u37 Z1959 37),(R (R Z7052 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2980 121),Z7790,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z980 91),Z6388,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2096 121),Z7085,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z3102 u108 108),Z7848,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z247,(R Z5089 u86 86),Z247,Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6738,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,(R (R Z7211 u10 10) u74 74),Z2365,Z2365⟩,Z3306⟩,⟨⟨Z642,Z5607,Z642,Z642⟩,⟨Z1511,(R Z6861 u104 104),Z1511,Z1511⟩,⟨(R u57 Z2499 57),(R Z7373 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3613⟩,⟨⟨Z774,Z6080,Z774,Z774⟩,⟨(R (R Z1735 u36 36) u38 38),Z6958,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2810 56),Z7560,(R u56 Z2810 56),(R u56 Z2810 56)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4782 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z6562,Z1031,Z1031⟩,⟨(R (R Z2169 u74 74) u108 108),Z7135,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z334,(R Z5138 u36 36),Z334,Z334⟩,⟨(R u91 Z1380 91),(R (R Z6759 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,(R (R Z7255 u10 10) u74 74),Z2406,Z2406⟩,Z3355⟩,⟨⟨Z681,Z5751,Z681,Z681⟩,⟨Z1542,Z6890,Z1542,Z1542⟩,⟨(R u118 Z2586 118),Z7410,(R u118 Z2586 118),(R u118 Z2586 118)⟩,Z3661⟩,⟨⟨Z810,(R (R Z6177 u10 10) u74 74),Z810,Z810⟩,⟨Z1814,Z7007,Z1814,Z1814⟩,⟨(R u56 Z2876 56),Z7739,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4867 u8 8) u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u85 Z1175 85) 88),(R Z6628 u104 104),(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨(R u44 Z2229 44),Z7165,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3240⟩,⟨⟨(R u88 Z396 88),Z5261,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u27 Z1401 27),(R Z6785 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,(R (R Z7282 u10 10) u74 74),Z2434,Z2434⟩,Z3437⟩,⟨⟨(R Z720 u74 74),Z5820,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z6911 u10 10) u74 74),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,(R Z7467 u104 104),Z2645,Z2645⟩,Z3752⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6227 u10 10) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1891 101),Z7036,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2948 57),Z7768,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4348 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5013 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u88 Z1235 88),Z6716,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u101 Z2311 101),(R (R Z7188 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨Z560,(R Z5462 u86 86),Z560,Z560⟩,⟨(R u85 Z1475 85),Z6837,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2450,Z7347,Z2450,Z2450⟩,Z3536⟩,⟨⟨Z751,Z5972,Z751,Z751⟩,⟨(R u88 Z1647 88),Z6935,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2687,Z7529,Z2687,Z2687⟩,Z3861⟩,⟨⟨Z929,(R Z6320 u104 104),Z929,Z929⟩,⟨(R u37 Z1969 37),Z7059,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7803 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R Z4563 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4741 u8 8) u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z6497,Z1003,Z1003⟩,⟨(R u121 Z2109 121),Z7093,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z5097 u86 86),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨Z1344,Z6743,Z1344,Z1344⟩,⟨Z2374,(R (R Z7239 u10 10) u74 74),Z2374,Z2374⟩,(R Z3315 u120 120)⟩,⟨⟨Z660,Z5637,Z660,Z660⟩,⟨Z1515,Z6872,Z1515,Z1515⟩,⟨Z2541,Z7384,Z2541,Z2541⟩,Z3620⟩,⟨⟨Z780,Z6096,Z780,Z780⟩,⟨Z1760,Z6990,Z1760,Z1760⟩,⟨Z2824,Z7693,Z2824,Z2824⟩,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4812 u8 8) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,(R Z6571 u104 104),Z1039,Z1039⟩,⟨(R u44 Z2179 44),Z7141,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3197⟩,⟨⟨(R Z349 u69 69),(R Z5156 u36 36),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1385 91),Z6768,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2416,(R (R Z7260 u10 10) u74 74),Z2416,Z2416⟩,Z3373⟩,⟨⟨Z691,(R Z5758 u36 36),Z691,Z691⟩,⟨(R Z1552 u86 86),Z6895,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2604,Z7442,Z2604,Z2604⟩,Z3691⟩,⟨⟨Z818,(R (R Z6197 u10 10) u74 74),Z818,Z818⟩,⟨Z1848,(R Z7012 u104 104),Z1848,Z1848⟩,⟨(R u121 Z2931 121),(R Z7744 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4886 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1180 88),Z6668,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2236 44),Z7172,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3258⟩,⟨⟨(R u65 Z450 65),(R Z5375 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1420,Z6791,Z1420,Z1420⟩,⟨Z2438,(R (R Z7289 u10 10) u74 74),Z2438,Z2438⟩,Z3463⟩,⟨⟨Z724,Z5851,Z724,Z724⟩,⟨Z1606,(R (R Z6916 u10 10) u74 74),Z1606,Z1606⟩,⟨Z2649,Z7478,Z2649,Z2649⟩,Z3757⟩,⟨⟨Z888,(R Z6264 u104 104),Z888,Z888⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z7042 u10 10) u74 74),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u57 Z2956 57),(R Z7774 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨Z185,Z5022,Z185,Z185⟩,⟨(R (R u88 (R Z1250 u86 86) 88) u120 120),Z6722,(R (R u88 (R Z1250 u86 86) 88) u120 120),(R (R u88 (R Z1250 u86 86) 88) u120 120)⟩,⟨(R u101 Z2320 101),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276⟩,⟨⟨(R u44 Z585 44),(R (R Z5468 u36 36) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u85 Z1493 85),Z6843,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2454 44),Z7356,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3564⟩,⟨⟨Z757,Z6008,Z757,Z757⟩,⟨Z1651,Z6940,Z1651,Z1651⟩,⟨(R Z2698 u120 120),Z7534,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3875⟩,⟨⟨Z933,Z6335,Z933,Z933⟩,⟨(R u37 Z1973 37),Z7064,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7808 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4755 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1016 88),Z6520,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 Z2128 44),Z7122,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z5115,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R Z1357 u74 74),(R (R Z6748 u10 10) u74 74),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2380,(R (R Z7244 u10 10) u74 74),Z2380,Z2380⟩,Z3321⟩,⟨⟨(R Z669 u69 69),Z5692,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1525,Z6877,Z1525,Z1525⟩,⟨(R u118 Z2574 118),Z7390,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3637⟩,⟨⟨Z787,Z6112,Z787,Z787⟩,⟨(R Z1786 u36 36),Z6996,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7703,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4856 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z6593,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R Z2217 u108 108),(R Z7148 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u118 Z3201 118)⟩,⟨⟨Z381,Z5177,Z381,Z381⟩,⟨(R u91 Z1390 91),Z6773,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R (R (R Z7266 u10 10) u74 74) u104 104),Z2424,Z2424⟩,Z3380⟩,⟨⟨Z705,(R Z5769 u36 36),Z705,Z705⟩,⟨(R u27 Z1560 27),Z6900,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2626,Z7449,Z2626,Z2626⟩,Z3727⟩,⟨⟨Z826,(R (R (R Z6204 u10 10) u74 74) u104 104),Z826,Z826⟩,⟨(R (R Z1866 u104 104) u108 108),Z7023,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2936 121),Z7755,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4910,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),Z6696,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7178 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3263⟩,⟨⟨(R u27 Z531 27),Z5402,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z6800,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),Z7301,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3471⟩,⟨⟨Z731,(R (R Z5886 u10 10) u74 74),Z731,Z731⟩,⟨(R Z1630 u24 24),Z6922,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2656,Z7485,Z2656,Z2656⟩,Z3823⟩,⟨⟨Z901,Z6293,Z901,Z901⟩,⟨(R u118 (R u101 Z1939 101) 118),(R (R Z7047 u10 10) u74 74),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u121 Z2976 121),Z7785,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4512⟩⟩,⟨⟨⟨Z189,Z5039,Z189,Z189⟩,⟨Z1254,Z6727,Z1254,Z1254⟩,⟨Z2342,(R (R Z7200 u10 10) u74 74),Z2342,Z2342⟩,(R u56 Z3282 56)⟩,⟨⟨(R Z612 u74 74),(R Z5507 u86 86),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1502,Z6850,Z1502,Z1502⟩,⟨Z2471,(R Z7362 u104 104),Z2471,Z2471⟩,Z3572⟩,⟨⟨Z761,Z6032,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6945,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R Z7541 u104 104),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120)⟩,(R Z3980 u8 8)⟩,⟨⟨(R u27 Z945 27),Z6344,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1997 101),Z7071,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u44 Z3069 44),(R Z7817 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩,Z4596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29658 ok29658)
