import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686273) (lf 114360215797796) (lf 57349)) (node (lf 106113677893785) (lf 6862891440528599253016) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064438813) (lf 8264979113515059462196) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025212113) (lf 7674638242969750470664) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 900812293645844612) (lf 3375413) (lf 120959567364166) (lf 900812293645844612)) (node (lf 3825541129) (lf 9150485864056349065240) (lf 3825541129) (lf 3825541129)) (node (lf 141300197744817) (lf 9150666042126304673878) (lf 141300197744817) (lf 141300197744817)) (node (lf 13282196226605524254760) (lf 7674584201973245181964) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 61026184060971) (lf 9371909845535072895004) (lf 61026184060971) (lf 61026184060971)) (node (lf 16107962577) (lf 98416223518740) (lf 16107962577) (lf 16107962577)) (node (lf 1859795) (lf 8191075026037589147668) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 9002857885867424759972) (lf 8265096200508301541416) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846119067) (lf 1466456) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 130852219371546) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 103365502009386) (lf 1409359877)) (node (lf 11476983971) (lf 7379454317788934766616) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 8855473085556978401338) (lf 106115557187757) (lf 106115557187757)) (node (lf 15504023779) (lf 114358336749576) (lf 15504023779) (lf 15504023779))) (node (node (lf 1425542) (lf 3408193) (lf 130855843250256) (lf 1425542)) (node (lf 32438747488291) (lf 8855446045267516456984) (lf 32438747488291) (lf 32438747488291)) (node (lf 9445602264933327044768) (lf 9372026979807314968678) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192090855) (lf 7305757406889440149516) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715631349909) (lf 95667712540696) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416622125) (lf 7379454321087469649950) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 98417028825120) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 108861583835156) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 138550948364346) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564823) (lf 8855464068462118993960) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 17180917879) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 69826438225983) (lf 8191147090228696973344) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1543577607) (lf 3227925) (lf 103365904662576) (lf 1543577607)) (node (lf 125906229436579) (lf 8412490000317058220056) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 8265105225299742343240) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 83417800140907063963435012) (lf 3490133) (lf 9445804943405474496604) (lf 83417800140907063963435012)) (node (lf 1053937981860438178) (lf 6641584557038233780252) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 127008023044231) (lf 936847137911209992) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211025) (lf 8781587004781436207116) (lf 7584211025) (lf 7584211025))) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (node (lf 132503030849705) (lf 8264925063722461151272) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553853078) (lf 1071955129014272042) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 140747421515796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606352326811) (lf 123159530176596) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526441) (lf 7084387488397454164012) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 5682263782215928414216) (lf 123710025162911) (lf 123710025162911)) (node (lf 2105473) (lf 9445669802431304302624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 108864268189756) (lf 40134926082057)) (node (lf 6912598055) (lf 7896044216647034552344) (lf 6912598055) (lf 6912598055)) (node (lf 12819325087) (lf 9372062992111659581512) (lf 12819325087) (lf 12819325087)) (node (lf 8121016361) (lf 84671790792716) (lf 8121016361) (lf 8121016361))) (node (node (lf 117110136316053) (lf 3375457) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915728511147) (lf 9150359765465805717532) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 936847138179645452) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011731607728) (lf 9445804899425009385484) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 15944730714125) (lf 109962437656616) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532083) (lf 7822284270745919422504) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 108863664357446) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114816699) (lf 846761398247063578) (lf 17114816699) (lf 17114816699))) (node (node (lf 53328528793625) (lf 139653278580836) (lf 53328528793625) (lf 53328528793625)) (node (lf 138001394393243) (lf 8486466138791496826924) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690018337) (lf 6936696422425988169736) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889394241) (lf 93469494558756) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 286727) (lf 141303956119745) (lf 1071946878650351652) (lf 286727)) (node (lf 864779649745649816) (lf 8264843990133075312664) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 35738221977629) (lf 8265006135112823734324) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025113761) (lf 96766150443016) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1155085) (lf 3522869) (lf 140750776959046) (lf 1155085)) (node (lf 101716705222821) (lf 8486457120597125791768) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 9150621011627589025888) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772442795) (lf 8781388846397831544844) (lf 15772442795) (lf 15772442795))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 9298167905236374257692) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 16577101844) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 7305649324896429572116) (lf 8389599349) (lf 8389599349))) (node (node (lf 86322065875085) (lf 138550008840236) (lf 86322065875085) (lf 86322065875085)) (node (lf 516153) (lf 8486466136592473571368) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 14764703795) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 9445471644047699640352) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 8191291210914331230250) (lf 2483200005)) (node (lf 55528894308389) (lf 8412471985918548705304) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 8855446067257749012544) (lf 139100906021045) (lf 139100906021045)) (node (lf 15504007331) (lf 8191345235418162102280) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 3211591) (lf 14764703832) (lf 1812111379)) (node (lf 1342104577746755618) (lf 8486529178191163850776) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 15369576581) (lf 9372081032898448162936) (lf 15369576581) (lf 15369576581)) (node (lf 132507192058031) (lf 103363488743436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 720660063086346376) (lf 109961363914776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 62125695672361) (lf 6641602578033813061672) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 12013797408) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 8191291198819703324692) (lf 16443416757) (lf 16443416757))) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2023575) (lf 9150620980841263448104) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 8117414157129253093408) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 936845485422542896) (lf 4765048839)) (node (lf 125906229469349) (lf 6862972505321892069400) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 9371909869724328706120) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1108016365720846502) (lf 81373255860236) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 83418980840616371656237060) (lf 3211609) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1417261) (lf 8412471988117571960860) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 1112511162878771208) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856716849) (lf 9395961868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120407194820755) (lf 126454307012636) (lf 120407194820755) (lf 120407194820755)) (node (lf 132504104607917) (lf 7896017203845363302440) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 1112511165563125808) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284664) (lf 8117288053041151606810) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365609119) (lf 126458199326806) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622825) (lf 9298023798844391161900) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 7305577260705321746440) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023841345) (lf 1071944679627096096) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 79791760605869319544422404) (lf 3309861) (lf 122058407919676) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 7822284261949826400280) (lf 15503532199) (lf 15503532199)) (node (lf 17114325151) (lf 9150548947436481200212) (lf 17114325151) (lf 17114325151)) (node (lf 7584129065) (lf 6493974566855176880140) (lf 7584129065) (lf 7584129065))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915460059277) (lf 9297969746852769595420) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362699792520) (lf 999897532962947084) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023669) (lf 7674539170375017906196) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 125355600674856) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339638464533) (lf 9150449844055423057960) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297584173128) (lf 1071965574978715718) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926889607229) (lf 108861986488346) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 10625612834976808796184) (lf 139653412798566) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9224227824150620029098) (lf 9150593961442522431532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 6936714436824497684488) (lf 53332555800657) (lf 53332555800657)) (node (lf 70926084087873) (lf 8117360116132747804708) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204357) (lf 9482770506747171569856) (lf 9445732855025110859812) (lf 1204357)) (node (lf 1008911880453079192) (lf 9150287705672744402968) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 68723839311901) (lf 8855473082258443518004) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474209) (lf 103363220307976) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 94568470126724) (lf 3359035) (lf 13959364688) (lf 94568470126724)) (node (lf 6789194545579406164104) (lf 8265105198911463276568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115288670369) (lf 9372026976508780085344) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856897071) (lf 765688908372852748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 981902380739747986) (lf 12013748250) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389566517) (lf 93468420816916) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572230797) (lf 105565196386356) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564857) (lf 9371909852132142661672) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 1071977669606621276) (lf 139103053766869) (lf 139103053766869)) (node (lf 1153060609606779068) (lf 8117333092335960277024) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1122437) (lf 3326217) (lf 11409227818) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 9297915701458217795608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 8855473088855513284672) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789605) (lf 9445732839631948070920) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161191059) (lf 3342663) (lf 1071978764487606360) (lf 14161191059)) (node (lf 129204361732267) (lf 9150620972045170425880) (lf 129204361732267) (lf 129204361732267)) (node (lf 15302459524) (lf 806229004821676040) (lf 15302459524) (lf 15302459524)) (node (lf 140203773452463) (lf 8117459182130410602508) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 828750302635262088) (lf 125354526933016) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11216124826914795126824) (lf 8264916056523206393896) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106488855) (lf 806237802793877540) (lf 48934106488855) (lf 48934106488855)) (node (lf 974935) (lf 9932832788) (lf 974935) (lf 974935))) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 7305541231908302716936) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358756543) (lf 8117459193125526880288) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355786375) (lf 3277083) (lf 990888681219489840) (lf 13355786375)) (node (lf 125906229436549) (lf 7379508360984463310872) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523358271) (lf 8855464086054305038408) (lf 8523358271) (lf 8523358271)) (node (lf 7584145509) (lf 6051225687487578062860) (lf 7584145509) (lf 7584145509))) (node (node (lf 99516339626131) (lf 3195229) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538124898341) (lf 6641602571436743295004) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120453641) (lf 1153019920025387016) (lf 44535120453641) (lf 44535120453641)) (node (lf 70926083956785) (lf 120955675049996) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 981886983952629915) (lf 117658348077086) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1080961229026328744) (lf 7084387486198430908456) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882121) (lf 891816092325429308) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 7674611231267590848538) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (node (lf 33539064422427) (lf 8855337969871575646252) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144036915530088606) (lf 8191020976244990836744) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023743073) (lf 8781641058972081029152) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 110511187370119) (lf 3260715) (lf 8117504250012521594950) (lf 110511187370119)) (node (lf 15503581351) (lf 8855301930079440338968) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 9372026969911710318676) (lf 70922862567457) (lf 70922862567457)) (node (lf 8121098313) (lf 720652912099065868) (lf 8121098313) (lf 8121098313))) (node (node (lf 2080579607) (lf 3260783) (lf 2080579607) (lf 2080579607)) (node (lf 103915460010125) (lf 8265006121918684200988) (lf 103915460010125) (lf 103915460010125)) (node (lf 663565) (lf 9396215820) (lf 663565) (lf 663565)) (node (lf 2007219) (lf 8781343814799604269076) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521685) (lf 138549740404776) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568007182266614972436) (lf 8265042157312772997160) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967087323) (lf 990906279244038224) (lf 14967087323) (lf 14967087323)) (node (lf 68727329235005) (lf 114359544709146) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10625756967207516225560) (lf 138555109113976) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1548349) (lf 9150620983040286703660) (lf 1548349) (lf 1548349)) (node (lf 53332555735073) (lf 8117306057544056471560) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358969585) (lf 8117414159328276348964) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 792726998811541546) (lf 1335443)) (node (lf 6644129827) (lf 6346436649659320827928) (lf 6644129827) (lf 6644129827)) (node (lf 68723570745373) (lf 9298023806540972556346) (lf 68723570745373) (lf 68723570745373)) (node (lf 9445746397716005126304) (lf 108860778528776) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 94568470126724) (lf 3178813) (lf 9445723872015111913552) (lf 94568470126724)) (node (lf 828759099802173576) (lf 9298122867041077215256) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7121298999747529801888) (lf 8855473108646722584676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1648379043718676526) (lf 792710506137124876) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 88520954929301) (lf 85772107743256) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 9150666010240467468316) (lf 16040583343) (lf 16040583343)) (node (lf 64327672078421) (lf 1112485875721568288) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712114405) (lf 846758099712180244) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682645) (lf 138550545711156) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564851) (lf 9150593959243499175976) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 1153043562411065438) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023824991) (lf 7305703374689027883040) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 9445723851124390985770) (lf 11074183301)) (node (lf 99517145063587) (lf 7379472332187444281368) (lf 99517145063587) (lf 99517145063587)) (node (lf 103915996946589) (lf 9298276011418640646208) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913024071) (lf 5903624713299868942348) (lf 6913024071) (lf 6913024071))) (node (node (lf 7748434236364146507923) (lf 3260753) (lf 122060555403356) (lf 7748434236364146507923)) (node (lf 129204361715875) (lf 7895918118056491204636) (lf 129204361715875) (lf 129204361715875)) (node (lf 56630687899719) (lf 806237800914829320) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788341934) (lf 936825694213242892) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1270046982769180699) (lf 138548666662936) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 97318524526761) (lf 9150359772062875484200) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 11006828580) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 8781641052375011262484) (lf 2023639) (lf 2023639))) (node (node (lf 34636831121435) (lf 136352864600136) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526453) (lf 7084360466799689891884) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 8190984947447971807240) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445881521099734106302) (lf 8117504229121800667168) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355901063) (lf 3211553) (lf 120958090969136) (lf 13355901063)) (node (lf 8412526037914533249156) (lf 8855247886883911794712) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 9150666034429723279432) (lf 12953575599) (lf 12953575599)) (node (lf 8121098343) (lf 7674539165976971395084) (lf 8121098343) (lf 8121098343))) (node (node (lf 99516339658901) (lf 3244383) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973352521) (lf 1112477078286237708) (lf 5973352521) (lf 5973352521)) (node (lf 141303419117745) (lf 8781650055176219508748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143888236565) (lf 95668786282536) (lf 18143888236565) (lf 18143888236565)) (node (lf 434227) (lf 8412553059507934543912) (lf 434227) (lf 434227)) (node (lf 53332287332377) (lf 16577429564) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980599003) (lf 792718202718519322) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022470681) (lf 139653010145376) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559979) (lf 8265096202707324796972) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010329693) (lf 6936669400828223897608) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590881) (lf 130852622024736) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261111941) (lf 3178801) (lf 990900775847395398) (lf 110512261111941)) (node (lf 26940786647049) (lf 7896107267041817853976) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288176160) (lf 9371954913417183887446) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13282196226605658701896) (lf 8781370831999322030092) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 10268893319) (lf 3482023) (lf 10268893319) (lf 10268893319)) (node (lf 846773498580123788) (lf 8855337961075482624028) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 132506252353737) (lf 806232304161914900) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 7305631310497920057364) (lf 2023603) (lf 2023603))) (node (node (lf 33537050976269) (lf 105564659515436) (lf 33537050976269) (lf 33537050976269)) (node (lf 134702591025301) (lf 9150485872852442087464) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967070931) (lf 16577593424) (lf 14967070931) (lf 14967070931)) (node (lf 14020088513050675216444) (lf 10335485978) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 123705863954589) (lf 6198808653873847435288) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723839311931) (lf 9372062976718496792620) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010280481) (lf 7305676339897124077576) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224751857) (lf 108862657576996) (lf 141304224751857) (lf 141304224751857)))))) (node (node (node (node (node (lf 155653) (lf 141304224555201) (lf 9445669804630327558180) (lf 155653)) (node (lf 123705863938201) (lf 7084252369413516525592) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860077) (lf 8486340042399976734772) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490653) (lf 792708307113869320) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 9445723866517553774662) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 9298059816646293913624) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744801) (lf 9372026971011221946454) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 738667310608580620) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3449251) (lf 14429708439) (lf 14429708439)) (node (lf 11142328850567662002214) (lf 8412724189696705167388) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 990890334245060628) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 87970862596116) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (node (lf 9002857885867424759956) (lf 8855392010868080934952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 2023512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 140747824168986) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 8781496949281563050026) (lf 2483101701)) (node (lf 15235113123) (lf 7822176175558769311768) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187741) (lf 9150620990736868098106) (lf 106115557187741) (lf 106115557187741)) (node (lf 15772459235) (lf 8781587002582412951560) (lf 15772459235) (lf 15772459235))) (node (node (lf 1425566) (lf 3440961) (lf 140751448047696) (lf 1425566)) (node (lf 10994520702001000833058) (lf 9150593950447406153752) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 9445602263833815416992) (lf 9298276037806919712880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 140203907735787) (lf 846753701665669132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094446217) (lf 98966247473176) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695688749) (lf 8855247890182446678046) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916693) (lf 990890335050367008) (lf 14295916693) (lf 14295916693)) (node (lf 16980549813) (lf 9445624759837960749076) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 109964048269376) (lf 121506572181645) (lf 121506572181645)) (node (lf 2023615) (lf 9150611973642008690728) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 17181892736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634747966) (lf 96767761055776) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 7674737344151785357360) (lf 2617319431)) (node (lf 99517413531813) (lf 9150359763266782461976) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 8486466154184659615816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407143526599) (lf 7674512144379207122956) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 130856782774366) (lf 83418980732527781374738436)) (node (lf 1053944579064430763) (lf 7379454319987958022172) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 126458200129735) (lf 98415418212360) (lf 126458200129735) (lf 126458200129735)) (node (lf 7584210993) (lf 9445669791436188024844) (lf 7584210993) (lf 7584210993))) (node (node (lf 102814874558611) (lf 105563585773596) (lf 102814874558611) (lf 102814874558611)) (node (lf 132504104607919) (lf 9150368779262130241576) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798001593970114710) (lf 1112497971423395888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 9445804903823055896596) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (node (lf 12953526425) (lf 9297996777246626889772) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 6051198663690790535176) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841401) (lf 990879885126467616) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 114361826410556) (lf 9740061028098481635332)) (node (lf 11342766243) (lf 8264979098121896673304) (lf 11342766243) (lf 11342766243)) (node (lf 17114325179) (lf 9372081006510169096264) (lf 17114325179) (lf 17114325179)) (node (lf 6912811049) (lf 8781343810401557757964) (lf 6912811049) (lf 6912811049))) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318390292621) (lf 9297933718055750565916) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 98415686647820) (lf 13490512009) (lf 13490512009)) (node (lf 140753663295664) (lf 5903651739295679725588) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 33537051025429) (lf 116559507521576) (lf 33537051025429) (lf 33537051025429)) (node (lf 1466531) (lf 7896071247040891846696) (lf 1466531) (lf 1466531)) (node (lf 53332287234073) (lf 990900781685899334) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846250171) (lf 8117414153830718210074) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911211163) (lf 8855401020266358947884) (lf 105015911211163) (lf 105015911211163)) (node (lf 70925010329681) (lf 8117288043145546956808) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926621089889) (lf 8781415881189735350308) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 286739) (lf 141303419248833) (lf 8191345250811324891172) (lf 286739)) (node (lf 1008894837821505688) (lf 8412417942723020161048) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490593) (lf 7305757404690416893960) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3020136461) (lf 3359031) (lf 9445804931310846591046) (lf 3020136461)) (node (lf 97318121808009) (lf 8855392002071987912728) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 9371981940512506298464) (lf 106115557105825) (lf 106115557105825)) (node (lf 16846250155) (lf 9445471633052583362572) (lf 16846250155) (lf 16846250155))) (node (node (lf 48929945346057) (lf 3416479) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819243183) (lf 9371954881531346681884) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 1071955127537877012) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 8191093040436098662420) (lf 8121131093) (lf 8121131093))) (node (node (lf 103914386186389) (lf 139649520484396) (lf 103914386186389) (lf 103914386186389)) (node (lf 516119) (lf 8855401018067335692328) (lf 516119) (lf 516119)) (node (lf 123709890978005) (lf 14765416540) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153060609606975708) (lf 7305676353091263610912) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 114360618450986) (lf 9463472261)) (node (lf 55528894341157) (lf 8486258962213521129496) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399599773) (lf 9150593972437638709312) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 120955406614536) (lf 15772442787) (lf 15772442787))) (node (node (lf 5570256915) (lf 3227975) (lf 1071977664975962200) (lf 5570256915)) (node (lf 1342104577880973346) (lf 8855464059666025971736) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 15369674885) (lf 806221308240166920) (lf 15369674885) (lf 15369674885)) (node (lf 140203907735727) (lf 8781496932788888633356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 828750302635278484) (lf 116558433779736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 62126769446957) (lf 7084324435803647606824) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098999269653364884) (lf 16577200160) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991351) (lf 114359142055956) (lf 991351) (lf 991351))) (node (node (lf 8117288054694580748428) (lf 126456722931776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9076653869361316282518) (lf 9298194933431208296488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 6272523563778688778248) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 103364830920736) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1122439) (lf 3162395) (lf 8117504237917893689392) (lf 1122439)) (node (lf 125905424130181) (lf 7822203197156533583896) (lf 125905424130181) (lf 125905424130181)) (node (lf 9298023808193998979228) (lf 8855446071655795523656) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1108012517094375590) (lf 8781316788803793485836) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 86321931657363) (lf 3227993) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055131685) (lf 8486258964412544385052) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 12013600776) (lf 1646665) (lf 1646665)) (node (lf 8657969233) (lf 1071933684510818316) (lf 8657969233) (lf 8657969233))) (node (node (lf 120409073901723) (lf 131951865233436) (lf 120409073901723) (lf 120409073901723)) (node (lf 132504104607913) (lf 8264952085320225423400) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332287348809) (lf 11811577904) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708437688) (lf 87971265249306) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 9371810775139363586092) (lf 16711622809) (lf 16711622809)) (node (lf 1008928926708973726) (lf 7674512142180183867400) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023808625) (lf 1153009474127724576) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 9740205152083657170950) (lf 3162411) (lf 130854501072956) (lf 9740205152083657170950)) (node (lf 11745419427) (lf 7896071238244798824472) (lf 11745419427) (lf 11745419427)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 8121000009) (lf 6936696424625011425292) (lf 8121000009) (lf 8121000009))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915728511141) (lf 7084387479601361141788) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 1112511163147206668) (lf 1925339) (lf 1925339)) (node (lf 2056437) (lf 693635712381304852) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 126455112319016) (lf 51131384569883) (lf 51131384569883)) (node (lf 33538661720085) (lf 9371810772940340330536) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 1153030368271532102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727731888189) (lf 936833390794637338) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10625756950164884652056) (lf 136355548954736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9224227824150620029082) (lf 8486529189186280128556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313305) (lf 7305649318299359805448) (lf 70925010313305) (lf 70925010313305)) (node (lf 116061638510497148122693696) (lf 8191147092427720228900) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1335429) (lf 9482770506746634698944) (lf 130852890460196) (lf 1335429)) (node (lf 1008911880453062808) (lf 9297861658262689251352) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 33538661785629) (lf 9298276004821570879540) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345375905) (lf 7674737322161552801800) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10470137988) (lf 3391803) (lf 1071971067906162768) (lf 10470137988)) (node (lf 828759099802173604) (lf 8486466127796380549144) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 141300197695665) (lf 9298276029010826690656) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826572574767) (lf 8191120057635816423436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48930482233353) (lf 3473791) (lf 48930482233353) (lf 48930482233353)) (node (lf 131404458746027) (lf 8855473069064303984668) (lf 131404458746027) (lf 131404458746027)) (node (lf 1744981) (lf 16577151002) (lf 1744981) (lf 1744981)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730843) (lf 117659824472116) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515687) (lf 8412724196293774934056) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 1153057309057876060) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548161054572732) (lf 93469226123296) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 1071950177185234986) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 9371702677753190219800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138589) (lf 9150666030031676768320) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443547813) (lf 130851011411976) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403111059) (lf 3178833) (lf 15972810840) (lf 10403111059)) (node (lf 102815948431523) (lf 9150666008041444212760) (lf 102815948431523) (lf 102815948431523)) (node (lf 125358554284164) (lf 806232303356608520) (lf 125358554284164) (lf 125358554284164)) (node (lf 1144046262788374758) (lf 8191246158425383026700) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (node (lf 11216124835161333678124) (lf 8412490009113151242280) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 936847139790258212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040055) (lf 1071938082557329428) (lf 2040055) (lf 2040055))) (node (node (lf 8117414157133615890572) (lf 139650862661696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 1576329145255452758) (lf 7674476113383164837896) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 140204578824415) (lf 108862389141536) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1237127) (lf 3293467) (lf 11811881008) (lf 1237127)) (node (lf 6641602578041397330052) (lf 7896017195049270280216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341883) (lf 9150611991234194735176) (lf 8523341883) (lf 8523341883)) (node (lf 8121016421) (lf 6493947545257412608012) (lf 8121016421) (lf 8121016421))) (node (node (lf 117108525670547) (lf 3342685) (lf 117108525670547) (lf 117108525670547)) (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 1153057303420731400) (lf 5973286983) (lf 5973286983)) (node (lf 141303419363537) (lf 8781641047976964751372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 981886983818403986) (lf 123155906297886) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1080969475564880044) (lf 7822257249148155150376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106505241) (lf 103366106218556) (lf 48934106505241) (lf 48934106505241)) (node (lf 8523833403) (lf 93468823470106) (lf 8523833403) (lf 8523833403))) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (node (lf 67623924883483) (lf 9150485875051465343020) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 70927023743041) (lf 9445723845626832846880) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 110512261111943) (lf 3309867) (lf 8191291226307494019142) (lf 110512261111943)) (node (lf 15503515783) (lf 9150449835259330035736) (lf 15503515783) (lf 15503515783)) (node (lf 70922862469153) (lf 8486511197877514797142) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121098281) (lf 8117288045344570212364) (lf 8121098281) (lf 8121098281))) (node (node (lf 5838725143) (lf 3285391) (lf 5838725143) (lf 5838725143)) (node (lf 6936768500368374268044) (lf 8855301932278463594524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 761869) (lf 16577036300) (lf 761869) (lf 761869)) (node (lf 2056439) (lf 9445426601454356086804) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477261) (lf 139649252048936) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916265447589) (lf 8412616109902717845544) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 999913478498795600) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227619388) (lf 8781587012478017601562) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10625756967207516209176) (lf 139654620758136) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222026805) (lf 9371981911925203976236) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313249) (lf 8191093033839028895752) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358969569) (lf 103365099356196) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 89070240841860) (lf 3227907) (lf 96768432144426) (lf 89070240841860)) (node (lf 11208532131) (lf 6641584554839210524696) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 9298059835337991585850) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1153045214564843680) (lf 936823495189987336) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11745353863) (lf 3195197) (lf 122059750096976) (lf 11745353863)) (node (lf 828759099802157192) (lf 9371909843336049639448) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1648386740367253550) (lf 8117360102938608271372) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84122774184073) (lf 86871619387416) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 9298275991627431346204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51133264076821) (lf 1112492472791433248) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114389) (lf 8117414150532183326740) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638221) (lf 105565599039546) (lf 103914654638221) (lf 103914654638221)) (node (lf 1466535) (lf 9298167911833444024360) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 15973376110) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023726687) (lf 7674638256163890004000) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1220741) (lf 3293453) (lf 122057199960106) (lf 1220741)) (node (lf 125905424130211) (lf 7822194189957278826520) (lf 125905424130211) (lf 125905424130211)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449927751) (lf 6051198665889813790732) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3293521) (lf 9445732885811436437596) (lf 1220629)) (node (lf 129205167055019) (lf 8264852999531353325596) (lf 129205167055019) (lf 129205167055019)) (node (lf 1468229559387750471) (lf 1112485874110955528) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1144045712696983726) (lf 8117504218126684389388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270046982634954770) (lf 139648178307096) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106114751783085) (lf 9297933724652820332584) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951430) (lf 891811143919124522) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 9445723839029763080212) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165851) (lf 138551887888456) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 7822230229749414133804) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 76974940848136) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099733975230) (lf 8191291205416773091360) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13356032135) (lf 3244321) (lf 122057602613296) (lf 13356032135)) (node (lf 8412526040113556504708) (lf 9297969744653746339864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 9298239987019668127816) (lf 12953575583) (lf 12953575583)) (node (lf 7584145481) (lf 693631314334793740) (lf 7584145481) (lf 7584145481))) (node (node (lf 117108525703317) (lf 3277151) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538393350157) (lf 7895981168451274506268) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933703852041) (lf 1112492471449255948) (lf 48933703852041) (lf 48933703852041)) (node (lf 140753663541456) (lf 9445732841830971326476) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 18143888236557) (lf 98967321215016) (lf 18143888236557) (lf 18143888236557)) (node (lf 483379) (lf 9150422822457658785832) (lf 483379) (lf 483379)) (node (lf 66526426865737) (lf 1071960077420576828) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980598971) (lf 8117360110635189665818) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749213) (lf 131956697071716) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559963) (lf 9150539918246993887276) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 8117261021547782684680) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590849) (lf 140748226822176) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 999907975236354118) (lf 110512261243017)) (node (lf 3288670245) (lf 8265042148516679974936) (lf 3288670245) (lf 3288670245)) (node (lf 96718788228420168508112928) (lf 8855473100950141190230) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13282160192310947151912) (lf 9445453618654073847820) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 14429659287) (lf 3391859) (lf 14429659287) (lf 14429659287)) (node (lf 846771849111306380) (lf 9150485866255372320796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131956429430984) (lf 891811142442729492) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056419) (lf 7674566191972782178324) (lf 2056419) (lf 2056419))) (node (node (lf 51129237020685) (lf 109962706092076) (lf 51129237020685) (lf 51129237020685)) (node (lf 103915996881045) (lf 9298059825442386935848) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 1112519963803762768) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025498824769596) (lf 120956614574106) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 106113677910169) (lf 6346382606463792283672) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064504365) (lf 9372080991117006307372) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010214945) (lf 8191120055436793167880) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751841) (lf 936838888352776228) (lf 141304224751841) (lf 141304224751841)))))) (node (node (node (node (node (lf 286725) (lf 141303956250849) (lf 990882084149723172) (lf 286725)) (node (lf 123708011454621) (lf 7822122132363240767512) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 8855274923874838855732) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025212065) (lf 8117360100739585015816) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 900812294652502150) (lf 3424565) (lf 122059079008326) (lf 900812294652502150)) (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557171377) (lf 9372062999808240975958) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846282987) (lf 8191093036038052151308) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 11879702699) (lf 8486511165991677591580) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 1112510064172433428) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8781370836397368541204) (lf 1728691) (lf 1728691))) (node (node (lf 103914654638235) (lf 126455380754476) (lf 103914654638235) (lf 103914654638235)) (node (lf 9002839869819446395028) (lf 9150539916047970631720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 140749501890648) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 6493992592248802672672) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7674737340853250474026) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 7895963151853741735960) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472891) (lf 9298059838636526469184) (lf 139101174472891) (lf 139101174472891)) (node (lf 15369789603) (lf 999873890375893000) (lf 15369789603) (lf 15369789603))) (node (node (lf 11678236806) (lf 3547567) (lf 9445804936808404729936) (lf 11678236806)) (node (lf 1342097980676988962) (lf 9298167903037351002136) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 15369674953) (lf 9372063014101892137072) (lf 15369674953) (lf 15369674953)) (node (lf 132507192090799) (lf 8117414146134136815628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349897) (lf 102264782405656) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446959) (lf 8265006123018195828766) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 1112510064977739808) (lf 16443482325) (lf 16443482325)) (node (lf 16443547861) (lf 936830092259754004) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 116561118134336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1368215) (lf 9298185926231953539112) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 5460866824533992112136) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 8781442900588476366880) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 891809489148756016) (lf 4764803079)) (node (lf 95119098552453) (lf 9297933715856727310360) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697948) (lf 8855401035659521736776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407143297191) (lf 666609716570521612) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980840616371656237074) (lf 3539287) (lf 140752387571806) (lf 83418980840616371656237074)) (node (lf 1053944578930204834) (lf 7895963154052764991516) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 117661167575174) (lf 990890333439754248) (lf 117661167575174) (lf 117661167575174)) (node (lf 70926084202577) (lf 990868890010189836) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 120409073885339) (lf 117658213859356) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751766697) (lf 6862999535715749363752) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332287348821) (lf 1112503468981616688) (lf 53332287348821) (lf 53332287348821)) (node (lf 140754200477940) (lf 7674566195271317061658) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 6272559592575707807752) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841393) (lf 999887084515426336) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 12617187388) (lf 9740205143286557491204)) (node (lf 11745435815) (lf 8855274908481676066840) (lf 11745435815) (lf 11745435815)) (node (lf 12819226783) (lf 8265105231896812109908) (lf 12819226783) (lf 12819226783)) (node (lf 8121098341) (lf 9445426597056309575692) (lf 8121098341) (lf 8121098341))) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915460059301) (lf 6862999529118679597084) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614601) (lf 990890333708189708) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007733) (lf 6493947549655459119124) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069845) (lf 117659019165736) (lf 51129237069845) (lf 51129237069845)) (node (lf 1466515) (lf 8265006128515753967656) (lf 1466515) (lf 1466515)) (node (lf 66526963769369) (lf 13289021510) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846119099) (lf 103364428267546) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342732825) (lf 136354877866086) (lf 35736342732825) (lf 35736342732825)) (node (lf 138001260044443) (lf 9150548925446248644652) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332689952801) (lf 87970057289736) (lf 53332689952801) (lf 53332689952801)) (node (lf 70926621089857) (lf 7674638258362913259556) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1161947396767268868) (lf 9482770506747171700960) (lf 120957285662756) (lf 1161947396767268868)) (node (lf 8265006124671624773784) (lf 8486204919017992585240) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738221912093) (lf 8855401024664405458996) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474257) (lf 846751502642413576) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1206988891270258692) (lf 3408183) (lf 990906273405534288) (lf 1206988891270258692)) (node (lf 101716168319113) (lf 9150539907251877609496) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728433) (lf 9150666047623862812768) (lf 141300197728433) (lf 141300197728433)) (node (lf 1126030764498763946) (lf 7305676342096147333132) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 18143619751945) (lf 3539325) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 806234503587856410) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 90169885884436) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230805) (lf 131953073193006) (lf 121506572230805) (lf 121506572230805)) (node (lf 93696104730989123072213014) (lf 9150548923247225389096) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 14764925020) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975676) (lf 7674611234566125731872) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000343173) (lf 3260681) (lf 8781587021274110623786) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 8855193843688383250456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021037) (lf 9298167925027583557696) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 9445723832432693313544) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 10134659219) (lf 3260743) (lf 1153042459476590680) (lf 10134659219)) (node (lf 96218878664867) (lf 9150611964845915668504) (lf 96218878664867) (lf 96218878664867)) (node (lf 15302557896) (lf 1112466082901360648) (lf 15302557896) (lf 15302557896)) (node (lf 131407411994799) (lf 7674737324360576057356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 62126769446953) (lf 7822194198753371848744) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1153019921635999776) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 9445669795834234535956) (lf 1040503) (lf 1040503))) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 9371981909726180720680) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 6493884492663606050824) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 7674737335355692335136) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3195163) (lf 8191291214212866113584) (lf 10134560903)) (node (lf 99517413499013) (lf 6862999526919656341528) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592315) (lf 9150593976835685220424) (lf 4362592315) (lf 4362592315)) (node (lf 1108016365720617126) (lf 9445399575458545303564) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516071190675) (lf 3277145) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538393350187) (lf 8855193845887406506012) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933703852103) (lf 16577003528) (lf 48933703852103) (lf 48933703852103)) (node (lf 8657969201) (lf 1152998479011446796) (lf 8657969201) (lf 8657969201))) (node (node (lf 837756402579759250) (lf 136349911810076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864788446912544936) (lf 8486313014205142695976) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 66526963769431) (lf 12013928496) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200477880) (lf 9445453626350655242266) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405299277976) (lf 7896107278036934131756) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1144037465621479582) (lf 666607517547266056) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023808609) (lf 8191345248612301635616) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152083657170948) (lf 3195179) (lf 140750105870396) (lf 9740205152083657170948)) (node (lf 15503515811) (lf 8265006119719660945432) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 8855473099850629562452) (lf 35738221944865) (lf 35738221944865)) (node (lf 8120999977) (lf 7305631306099873546252) (lf 8120999977) (lf 8120999977))) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390243469) (lf 8264979100320919928860) (lf 97318390243469) (lf 97318390243469)) (node (lf 1917146) (lf 9395658764) (lf 1917146) (lf 1917146)) (node (lf 2007267) (lf 8117261028144852451348) (lf 2007267) (lf 2007267))) (node (node (lf 18143888187405) (lf 131952670539816) (lf 18143888187405) (lf 18143888187405)) (node (lf 93091568025198314593337380) (lf 7822320299542938452008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 114361222496336) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 70926889558077) (lf 8117504225823265783834) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 87046201075363972919820312) (lf 138554572243056) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9224218816401005428890) (lf 9150611975841031946284) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800609) (lf 7674584199774221926408) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002361) (lf 96768029491236) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 140748495257636) (lf 1204359)) (node (lf 1335331) (lf 6198817661073102192664) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 8265006138411358617658) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714698912) (lf 891787498916200456) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 11543879812) (lf 3440955) (lf 8191345275000580702288) (lf 11543879812)) (node (lf 792726454291169416) (lf 8855401009271242670104) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438291503) (lf 93467883945996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092846089) (lf 3539327) (lf 48932092846089) (lf 48932092846089)) (node (lf 16040452267) (lf 9150620974244193681436) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076883) (lf 1071955127940530202) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852433461) (lf 792714904183635988) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515671) (lf 8486511172588747358248) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 14899634270) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204125884) (lf 8781415878990712094752) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 8191345254109859774506) (lf 11074117765)) (node (lf 88255274414894044227608580) (lf 6641602569237720039448) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115557073053) (lf 9298239982621621616704) (lf 106115557073053) (lf 106115557073053)) (node (lf 134155788370084) (lf 140746616209416) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14161207443) (lf 3211601) (lf 17180917848) (lf 14161207443)) (node (lf 129205167038635) (lf 9372080980121890029592) (lf 129205167038635) (lf 129205167038635)) (node (lf 15302557828) (lf 806234502379896840) (lf 15302557828) (lf 15302557828)) (node (lf 1080995317913796782) (lf 108861046964236) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11216124835161333678120) (lf 8486276985408123666472) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 122609976631495) (lf 1112503468176310308) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 1153002877057957908) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (node (lf 4362543145) (lf 9372080988917983051816) (lf 4362543145) (lf 4362543145)) (node (lf 1576312652513853470) (lf 630578720528236552) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 140203773386943) (lf 9445624766435030515744) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1368199) (lf 3326235) (lf 1071953475720118320) (lf 1368199)) (node (lf 8412526040113757855906) (lf 8264952076524132401176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 8855473093253559795784) (lf 8523341871) (lf 8523341871)) (node (lf 6913040457) (lf 6936669403027247153164) (lf 6913040457) (lf 6913040457))) (node (node (lf 117110136283283) (lf 3162463) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538124898317) (lf 7084324429206577840156) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933166964745) (lf 806229005090111500) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363505) (lf 9445723834631716569100) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 981886983952621714) (lf 139648580960286) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1080969475564880040) (lf 7896044225443127574568) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 66526426882073) (lf 1112510066856788028) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114833147) (lf 8781415875692177211418) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 9298059827641410191404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690051161) (lf 8781316786604770230280) (lf 53332690051161) (lf 53332690051161)) (node (lf 70927023611969) (lf 122056528871456) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325701) (lf 3326251) (lf 114362497499206) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 9298023787849274884120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 8855446079352376918102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7583899689) (lf 8191075021639542636556) (lf 7583899689) (lf 7583899689))) (node (node (lf 10268893331) (lf 3309935) (lf 10268893331) (lf 10268893331)) (node (lf 846773498580123812) (lf 9298023790048298139676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 1112519959240359948) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 6493974571253223391252) (lf 2023651) (lf 2023651))) (node (node (lf 51129505521677) (lf 98967589650476) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916265447573) (lf 8486403086197690269736) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846135515) (lf 1112511167710609488) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 9445669799132769419290) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357631641) (lf 139654889193596) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222026797) (lf 9150666019036560490540) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010280529) (lf 90169080578056) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358904001) (lf 8781496945983028166692) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1089541) (lf 3260675) (lf 7305757423382114566186) (lf 1089541)) (node (lf 11476967587) (lf 6862945483724127797272) (lf 11476967587) (lf 11476967587)) (node (lf 95509714830349899919622172) (lf 8486466146488078221370) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1153045214430625952) (lf 8117504215927661133832) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 11678236806) (lf 3350935) (lf 8781650092559614853200) (lf 11678236806)) (node (lf 1400875) (lf 8412724187497681911832) (lf 1400875) (lf 1400875)) (node (lf 9445602264933595545760) (lf 9150666049822886068324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13503584177088541540398) (lf 96766418878476) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 88520954929289) (lf 92369177608216) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 9372062967922403770396) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623764) (lf 891811143248035872) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16712114357) (lf 103364025614356) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 126456320278586) (lf 121506840682637) (lf 121506840682637)) (node (lf 1466519) (lf 9371954888128416448552) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 16577839214) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023595583) (lf 792721501253402656) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1351813) (lf 3178773) (lf 130853293113386) (lf 1351813)) (node (lf 99517413499043) (lf 7895981166252251250712) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971869) (lf 9372081002112122585152) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 6493920523659648335884) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801155093) (lf 3342673) (lf 130856648556636) (lf 46732801155093)) (node (lf 129205167022243) (lf 9371657643955939688476) (lf 129205167022243) (lf 129205167022243)) (node (lf 1468220762355195910) (lf 846775145363636232) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769747) (lf 92369446043676) (lf 87421711769747) (lf 87421711769747)) (node (lf 132503030849709) (lf 9371720700947792756776) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 98417699913770) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131097) (lf 122055723565076) (lf 8121131097) (lf 8121131097))) (node (node (lf 88521357615255) (lf 139651399532616) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 7896017206044386557996) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195679) (lf 8781280757807751200776) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881518900173848766) (lf 114359947362336) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1122313) (lf 3277089) (lf 130853695766576) (lf 1122313)) (node (lf 8412526040113757855876) (lf 9371756720948718764056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 9372026963314640552008) (lf 17114341567) (lf 17114341567)) (node (lf 7584145449) (lf 8117261023746805940236) (lf 7584145449) (lf 7584145449))) (node (node (lf 99516071190661) (lf 3318163) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538124849165) (lf 8264916049926136627228) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416009) (lf 891811141905858572) (lf 5436416009) (lf 5436416009)) (node (lf 140753663541424) (lf 130851279847436) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 33537319477275) (lf 102265856147496) (lf 33537319477275) (lf 33537319477275)) (node (lf 417811) (lf 9297996775047603634216) (lf 417811) (lf 417811)) (node (lf 48933972287513) (lf 936857586157355078) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114816747) (lf 96767358402586) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793629) (lf 136354743648356) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399583387) (lf 9298113870836938735660) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690018385) (lf 84671522357256) (lf 53332690018385) (lf 53332690018385)) (node (lf 70926889525345) (lf 9445804910420125663264) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 756688309476966532) (lf 3244337) (lf 13288276038) (lf 756688309476966532)) (node (lf 2751766537) (lf 8486403077401597247512) (lf 2751766537) (lf 2751766537)) (node (lf 106115691421857) (lf 9150621006130030886998) (lf 106115691421857) (lf 106115691421857)) (node (lf 13282196221107966115880) (lf 6493992581253686394892) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 846773498580074636) (lf 8265105201110486532124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15034097864) (lf 936847138716516372) (lf 15034097864) (lf 15034097864)) (node (lf 2056403) (lf 720657310145576980) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569877) (lf 116559775957036) (lf 51131384569877) (lf 51131384569877)) (node (lf 134702859460773) (lf 9371846801737359360040) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 1153057308252569680) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768221) (lf 9445723842328297963546) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 123705863954585) (lf 6420169582758764707864) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 8265006131814288850990) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537232) (lf 93467615510536) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224751809) (lf 8117504231320823922724) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 155655) (lf 141303956250817) (lf 11006574628) (lf 155655)) (node (lf 123708011454617) (lf 7895909108658213191704) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 9297996781644673400884) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345490641) (lf 8191147077034557440008) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 900812294652502148) (lf 3506485) (lf 130855172161606) (lf 900812294652502148)) (node (lf 97318121824393) (lf 8265096191712208519192) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171361) (lf 9150612004428334268512) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943787) (lf 90169349013516) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403519221931) (lf 9150593952646429409308) (lf 131403519221931) (lf 131403519221931)) (node (lf 14698586323) (lf 12013699092) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 9445453623052120358932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 136350985551916) (lf 121506840682651) (lf 121506840682651)) (node (lf 9002857884217955877012) (lf 8265105207707556298792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057749) (lf 999920075568562268) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224522429) (lf 90170691190816) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 108863060230186) (lf 2483134469)) (node (lf 1351717) (lf 8264898033328603856920) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 8265105220901695832128) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 9127526408) (lf 15772475619) (lf 15772475619))) (node (node (lf 1204243) (lf 3162439) (lf 999920069864292440) (lf 1204243)) (node (lf 1342104577880981547) (lf 9371954879332323426328) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14295834757) (lf 9372081028500401651824) (lf 14295834757) (lf 14295834757)) (node (lf 140203907735783) (lf 8191201122429109239820) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737416605737) (lf 9150666011339979096094) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 999897534305124384) (lf 14832803989) (lf 14832803989)) (node (lf 16443547829) (lf 8117504222524730900500) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730829) (lf 117660629778496) (lf 121508719730829) (lf 121508719730829)) (node (lf 2023591) (lf 8855473075661373751336) (lf 2023591) (lf 2023591)) (node (lf 1135030266232471708) (lf 5682227753418909384712) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138711701987074490430) (lf 7305757417884556427296) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764917767) (lf 3326229) (lf 108863462883376) (lf 4764917767)) (node (lf 125905692598437) (lf 9371720692151699734552) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 9150548940839411433544) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1108016365720846534) (lf 8117234002149041668108) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 83418980840616371454885892) (lf 3178841) (lf 140753461313646) (lf 83418980840616371454885892)) (node (lf 1053944579064422562) (lf 8264898035527627112476) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 126457260597382) (lf 999897532694511624) (lf 126457260597382) (lf 126457260597382)) (node (lf 70926084202545) (lf 999876089399148556) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 102815008776339) (lf 125354795368476) (lf 102815008776339) (lf 102815008776339)) (node (lf 132503030833321) (lf 7084360464600666636328) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 135801497911344) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 720660608680460314) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (node (lf 12416524441) (lf 9150449846254446313516) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 6936642379230459625480) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841377) (lf 10738139168) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205152082650513412) (lf 3260709) (lf 120958896275516) (lf 9740205152082650513412)) (node (lf 11342766215) (lf 9371783742546483036184) (lf 11342766215) (lf 11342766215)) (node (lf 17114325167) (lf 8486466160781729382484) (lf 17114325167) (lf 17114325167)) (node (lf 7584129097) (lf 6051252709085342334988) (lf 7584129097) (lf 7584129097))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 95119232770189) (lf 7084360458003596869660) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 1112510063635562508) (lf 14027399305) (lf 14027399305)) (node (lf 111830139851395718072385586) (lf 6936669407425293664276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 123156577386536) (lf 33537051025421) (lf 33537051025421)) (node (lf 1482805) (lf 8412580081105698816040) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 16577511494) (lf 66526426767385) (lf 66526426767385)) (node (lf 2072701) (lf 7674737332057157451802) (lf 2072701) (lf 2072701))) (node (node (lf 53330676293657) (lf 138553901154406) (lf 53330676293657) (lf 53330676293657)) (node (lf 7010609527555859234970) (lf 8486511174787770613804) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010329633) (lf 9445453616455050592264) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926620958785) (lf 792723700276658212) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1106053) (lf 9482770506747171700928) (lf 122056797306916) (lf 1106053)) (node (lf 1008911880453079196) (lf 8855139800492854706200) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 68723839311917) (lf 9298167918430513791028) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890896033) (lf 8117414143935113560072) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95118293049477) (lf 3522871) (lf 999913472794493008) (lf 95118293049477)) (node (lf 101716705222793) (lf 9371900836136794882072) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728417) (lf 9298240000213807661152) (lf 141300197728417) (lf 141300197728417)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233365) (lf 3359103) (lf 48930482233365) (lf 48930482233365)) (node (lf 11745452199) (lf 8855464061865049227292) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 891811142845382682) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 765693306419363860) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914386186381) (lf 102266661453876) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515699) (lf 9298122875837170237480) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 16577691740) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345000124) (lf 765699903489130528) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 990885382684606506) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 9150341748868272947224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100906021021) (lf 9371954901322555981888) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 122054918258696) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3293511) (lf 14898937944) (lf 10403094675)) (node (lf 102816082665643) (lf 8855473066865280729112) (lf 102816082665643) (lf 102816082665643)) (node (lf 14228717700) (lf 806225706286743560) (lf 14228717700) (lf 14228717700)) (node (lf 140203773485231) (lf 891789697939456012) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 828750302635278472) (lf 123155503644696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11215908654132681343016) (lf 7895981175048344272936) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232775721031) (lf 1153057305031344160) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 990873288056700948) (lf 974951) (lf 974951))) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362543157) (lf 9150666016837537234984) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 6936606350433440595976) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 891800693055733792) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3244315) (lf 114361021104176) (lf 11208302727)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 8486529204579442917448) (lf 4362592303) (lf 4362592303)) (node (lf 9076870067985174806694) (lf 5903651734897633214476) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941055131661) (lf 9150341751067296202780) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416071) (lf 1071955126732570632) (lf 5436416071) (lf 5436416071)) (node (lf 7583965233) (lf 8191345237617185357836) (lf 7583965233) (lf 7583965233))) (node (node (lf 981871590655615122) (lf 138548935098396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8855301943827497320616) (lf 9297969753449839362088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332287348761) (lf 16577331248) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523849851) (lf 90170288537626) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (node (lf 1531963) (lf 8486403088396713525292) (lf 1531963) (lf 1531963)) (node (lf 1144037465621446814) (lf 8117233999950018412552) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023808577) (lf 120957017227296) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 92919001325703) (lf 3244331) (lf 936857580050448454) (lf 92919001325703)) (node (lf 11745419399) (lf 8486367048604578218008) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 9150666041026793046100) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778593321) (lf 7674566187574735667212) (lf 6778593321) (lf 6778593321))) (node (node (lf 7822230220957885309060) (lf 3244399) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915728511117) (lf 9297996768450533867548) (lf 103915728511117) (lf 103915728511117)) (node (lf 761937) (lf 12013633548) (lf 761937) (lf 761937)) (node (lf 2007251) (lf 84672327663636) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477269) (lf 136350717116456) (lf 33537319477269) (lf 33537319477269)) (node (lf 93091568025198314593337364) (lf 7896107275837910876200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297449857048) (lf 135803645395024) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 70926889361469) (lf 8191291202118238208026) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225564) (lf 139654083887216) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9224227823600260169882) (lf 8855473077860397006892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010313297) (lf 738665111585325064) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002353) (lf 7305757420083579682852) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 7674638261661448142890) (lf 1335431)) (node (lf 2885984291) (lf 8264852997332330070040) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810909) (lf 8855301948771138011194) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 8117459179931387346952) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 11544002701) (lf 3522875) (lf 120960238452816) (lf 11544002701)) (node (lf 828755251310133384) (lf 9150548914451132366872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 141300197630113) (lf 9372081019704308629600) (lf 141300197630113) (lf 141300197630113)) (node (lf 1648386740367253606) (lf 8781415867995595816972) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 84628054252200188107210772) (lf 3211649) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040452263) (lf 9371981903129110954012) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1112519960179884058) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980582645) (lf 96766955749396) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638229) (lf 136351522422836) (lf 103914654638229) (lf 103914654638229)) (node (lf 2023609) (lf 8855446054063609479208) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 16577708126) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 9445498665645463912480) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155205) (lf 3244301) (lf 120957688315946) (lf 1155205)) (node (lf 95119098552483) (lf 7084324427007554584600) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472877) (lf 9372026958916594040896) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3244369) (lf 1153052355081388120) (lf 14161240211)) (node (lf 102816082649251) (lf 7084261378811794538524) (lf 102816082649251) (lf 102816082649251)) (node (lf 1630279) (lf 1112479277041090568) (lf 1630279) (lf 1630279)) (node (lf 1144046262788374702) (lf 9445624755439914237964) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1270031589472165906) (lf 136349643374616) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11216124835161333661736) (lf 8855211866882985787432) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122609976631447) (lf 12013830180) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 120956211920916) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454295) (lf 126457259802696) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 1576329145255452702) (lf 8117197971152999383048) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445881521099734106334) (lf 936836689329520672) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3178785) (lf 8191345257408394657840) (lf 1630343)) (node (lf 8412490009117514285188) (lf 8486313005409049673752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 9150620998433449492552) (lf 12953575611) (lf 12953575611)) (node (lf 6913040425) (lf 7305604284502109274124) (lf 6913040425) (lf 6913040425))) (node (node (lf 86321931657349) (lf 3211615) (lf 86321931657349) (lf 86321931657349)) (node (lf 33538393350181) (lf 7379472334386467536924) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528713) (lf 1112473779751305228) (lf 4899528713) (lf 4899528713)) (node (lf 132507191877809) (lf 122055186694156) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 1080969475564863656) (lf 8264979106917989695528) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526963769429) (lf 12617932860) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599019) (lf 7674638252865355120666) (lf 16980599019) (lf 16980599019))) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665754) (lf 7896161321232462676012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690051153) (lf 9445399573259522048008) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590897) (lf 9445732852826087604256) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 110511187370117) (lf 3457327) (lf 9445669823322025230406) (lf 110511187370117)) (node (lf 1384489) (lf 9371810764144247308312) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 9150593984532266614870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8120770601) (lf 87970325725196) (lf 8120770601) (lf 8120770601))) (node (node (lf 10671562903) (lf 3342703) (lf 10671562903) (lf 10671562903)) (node (lf 792728653582860428) (lf 8412616103305648078876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513271053890756680) (lf 1153057303689166860) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2023635) (lf 6936696429023057936404) (lf 2023635) (lf 2023635))) (node (node (lf 51131384602653) (lf 102266124582956) (lf 51131384602653) (lf 51131384602653)) (node (lf 101716973625493) (lf 8855337967672552390696) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853147) (lf 13960110160) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227422780) (lf 990876586591584282) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 106113677910173) (lf 5829873772398985314328) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738222026781) (lf 9298276000423524368428) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332287299617) (lf 8781388844198808289288) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304358772929) (lf 7674737337554715590692) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 872488965) (lf 3293443) (lf 846770194340085802) (lf 872488965)) (node (lf 15235063971) (lf 7084306412609045069848) (lf 15235063971) (lf 15235063971)) (node (lf 95509714830349899516968988) (lf 9298167921729048674362) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1594330349893869602) (lf 8191291192222633558024) (lf 1594330349893869602) (lf 1594330349893869602))) (node (node (lf 1294470) (lf 3375425) (lf 9445732879214366670928) (lf 1294470)) (node (lf 32438613270563) (lf 8486511163792654336024) (lf 32438613270563) (lf 32438613270563)) (node (lf 9445602264933595480224) (lf 9150666050922397696102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1648386740300070958) (lf 8781442889593360089100) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 88520954912905) (lf 94568200896536) (lf 88520954912905) (lf 88520954912905)) (node (lf 26941189365801) (lf 9372080982320913285148) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 936847139521822752) (lf 14832804051) (lf 14832804051)) (node (lf 16980549861) (lf 891794095985967124) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719763613) (lf 131953878499386) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564839) (lf 8486529186987256873000) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 17181335680) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 69827243663455) (lf 8117360113933724549152) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1105927) (lf 3195157) (lf 140748897910826) (lf 1105927)) (node (lf 125905692565667) (lf 8264916047727113371672) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905906333) (lf 8855392028460266979400) (lf 139100905906333) (lf 139100905906333)) (node (lf 61029808365639) (lf 6936642381429482881036) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801187861) (lf 3391829) (lf 140752253354076) (lf 46732801187861)) (node (lf 837765199746654370) (lf 6346436651858344083484) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1468229558448218118) (lf 891811141637423112) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8657969263) (lf 114358605185036) (lf 8657969263) (lf 8657969263))) (node (node (lf 102815008792731) (lf 94568469331996) (lf 102815008792731) (lf 102815008792731)) (node (lf 106114751783081) (lf 7895990182247599030312) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108003719927611542) (lf 12013879338) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034777) (lf 130851816718356) (lf 8658034777) (lf 8658034777))) (node (node (lf 10805829787) (lf 117661971955796) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 9297969755648862617644) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862871) (lf 9445363544462503018504) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 8781587015776552484896) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666164743) (lf 3326241) (lf 140749300564016) (lf 22541666164743)) (node (lf 6912548903) (lf 7084387477402337886232) (lf 6912548903) (lf 6912548903)) (node (lf 12819325103) (lf 9298276015816687157320) (lf 12819325103) (lf 12819325103)) (node (lf 8121016393) (lf 8191048000041778364428) (lf 8121016393) (lf 8121016393))) (node (node (lf 117108257235077) (lf 3342687) (lf 117108257235077) (lf 117108257235077)) (node (lf 97318390292645) (lf 8855211860285916020764) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286921) (lf 1112497969007476748) (lf 5973286921) (lf 5973286921)) (node (lf 132507124760752) (lf 140746884644876) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 51129505521691) (lf 105564391079976) (lf 51129505521691) (lf 51129505521691)) (node (lf 1482931) (lf 9371783751342576058408) (lf 1482931) (lf 1482931)) (node (lf 66526426865689) (lf 1112503470458011718) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114816731) (lf 8781442897289941483546) (lf 17114816731) (lf 17114816731))) (node (node (lf 35736342749209) (lf 138553766936676) (lf 35736342749209) (lf 35736342749209)) (node (lf 138001394393259) (lf 8265105209906579554348) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010329689) (lf 6493974564656153624584) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889525313) (lf 7305676355290286866468) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 900803497552822404) (lf 3309873) (lf 1153030364848652358) (lf 900803497552822404)) (node (lf 3288670217) (lf 8855337958876459368472) (lf 3288670217) (lf 3288670217)) (node (lf 106115691323553) (lf 9371981935014948159574) (lf 106115691323553) (lf 106115691323553)) (node (lf 13282196226605658472488) (lf 7305649320498383061004) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 14429642899) (lf 3252619) (lf 14429642899) (lf 14429642899)) (node (lf 1433647) (lf 8486466129995403804700) (lf 1433647) (lf 1433647)) (node (lf 16107839688) (lf 1112503467102568468) (lf 16107839688) (lf 16107839688)) (node (lf 2056371) (lf 8117288049742616723476) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569869) (lf 117659287601196) (lf 51131384569869) (lf 51131384569869)) (node (lf 6936804533563976614036) (lf 7896161319033439420456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569883) (lf 120958292295768) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768189) (lf 122056126218266) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123708011454623) (lf 6641530511643681980440) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471083827036192) (lf 7305703361494888349704) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224686305) (lf 8191291207615796346916) (lf 141304224686305) (lf 141304224686305)))))))
set_option maxRecDepth 524288 in
private def p35871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeaa927c04b005a01f2926c7af06321ada1f5c36108c20faa925c45b09320e540ea524982260192923c607230d491637d86850c961aea921c9b313521f344d751738e7245ca8f3d1e7014549061b083eaa47f0f447c9453f8e7214fa425c84b0186241441e523d8d161c1a91dc5050e0d48e613f9100a46f0bf417c83150d0e46aa47dc8fb0dcd48d634386b6a46700cc0c480af01d948c600b8256a3ef0c5434391f6a45f028c916c6af09d948ae0ae816f1dd148a6479882ca32703dc8c9522784fe4896089806aa447178408981eaa44302a4034921f818620fe414806d920e20fa035c06d000201aa90ec3a1093120ae19b882b11fe21f290bd2170b3d486e292851f23f9486623483e6a42f149490ac51f23fd45d639c9174a427172439c81030a7d210647f8840a42346dc2e5809f0a0a014c29f520f843a0962906c68909d9482e34586890e0d124e507849315e548260f492079096241442b520580960282901c04b00560202900c8bd10bf227442f51ff89da47f634286830e0d47ee3b79080a3f311b40f751f7858e005c05251f584b247ce1bb83aaa3e302a406051ef8ae247248ad85cca3db183c27e51eb84460b1a8f4c6ed0df61e4a8f3c6a509d9479638b8792a3c700d41738098a3c31d6c1f451df843a094a44dc90711352d3e5ae83f3169d47761e18498a3b7048c1d551d98c26461a8ebc2e7222947563038500a3a723cc42e486b90d6241443c48d1920e23428e8c68709d9473e8dc800f013d47362b885cca39315c43d691c8a39715c48e4c6030b99471e18a868722794716390878ca38702bc3ca51c18096027a8dfc687058d46f605791bb8afa053a8dcc19d012546de39c87350ba146d639c87350b9146ce1cd87030c9146c600f806690a323cc42851af843a0bf28d6c6d50d6d46ae10e82c6a3531dfc3c28706a34f014427184c6a34b0b948d1c21d04ad4686175834c8907120c24a83aaa33f0d941b1801aa33b4644052519ba33617a42fb8fcca337429c2f88fc4a333205c355881090ff237443f5197838e172a8cac03b0a4e12ba8c9c08100fe0f1c0955191838607141d5518f806212c28c6c3c7025d462e27585ca8d471a8c276488b81fe14f23ddc73508c6222a1f3c7350f750e061b0842707060e041f38039047a4626057801aa3030d848c051878da614028c2c5230e0d460e73481691f3d460623083e6a2ff20dc033917d91fe20aa489c73312251d36399874ca2f7144c2cf5179878201f23a4c7330e91453e8a7836e9eb70f2c3a4491182ea3d6a1ebc35b07ad243e488890ea2ef0e84250487391ba21cc1535175820645ce282853e910b240c44251718e3212d28b7c0bd06dd22464888890a2db1cd4353829aa2d709a43255169a2ae0dba3a3c7330e8d459e1699000a2cb1b4436390a0a2c71c7c3c5516188ce1ad28afc71f0f1922260be8e5c9047208c444436f86b20dba3aac7350eaa1eda45fc90b117d454639b9150a2bb0d843b083ee870f0d7c1c3515b8eaa1e328acc35f07720e0a8abc8831201393e0b28e4ea2ab20d448388589dcf3b9c0b48f1aa2a71ccc38e83bf0e8d21264418848a2a31884325514f9142220e485888291171d843dd4825904a222c1c6514d84e21aa43264ee382ea3b8a8a5c6ff075545260b4815b1dfd451e1af8380870b0d7c1c25145a036450e1698e9ca2831d441eac35b07a9230e48888c2a27f1d543dc513d843a0b0289dc0f5025944e65218557147509d610d8274908723cc42147958aee053a1bfc35f06fd1e463ca86eb0f2144de39c80fb0a0a14f289ac7330e322a32899c71f0f2644c637d8634a25f0d841f3512b8e6644aa896c7210f25438e1c690e3113d4436399910c89471cdc13686290c9104c637586fd0a5504a609883950251127e2518391093d2da65b58b650f9a2da2895c3c90e361d2a894cc2f19221f9464a512787220e7c14b51259866328c3e48ca4a247066429385a0a243067488fc037012544761e38298a23704bc0969119832a23aa88bc0db11d700cc0494493878607ec0974481892612041d54821904223aa88ac0350129444e01981a30125244e1e2874c91f300dc25847a78e661e9a43bc03701291e9e1e4874c88ab0f041e3821086071cb422a87a70606244c47c8876a22303ec097429b84d2193214ac29507260a6a546c3c90e952a1e5438a8d152e1514551510f87961d32886c3cb0e952e168868b8d173215145c2510da21a2e1c2a38b80a21b15342ab8b7e950f442c5488547150d442e2a685571509442613886210c91441e38c8744a20b20d4483887aa207027c050808100fe040c23283c721ad440626b90eca1ff241443550fd8772127287dc2ed012943e638f8706a1ef13cc85650f5804609f403350f3904221ca434c8dd10d143c62bc870690db241c43650ef8afa13b2876c04500cd43ae18082a48e931c5c3a450e9810201fc873c3c70525439648588fa914f241445350e39222222a870c28b0101437e08681eaa1bb21ac4828832a1b704741d550d9904e2196482884a8a6723fc43240d78a0614ca065c0cb01ae006a86bc73704d20eaa86ac4630ec20faa125c23b0496006a869d0d3193e19a45d450d38ca2195c5d750d18ca2195462c50cf84d21922866c0fb0a79432e397873118f943261d783f308e9091611b82450035) (ReplayFast.packedGroup 6 0x4e3602884e311e7131447984c6a7170a5448e52fb8bc214bc42692faa327464c03f538989d212ba9c3c191223d4e16446884ea707214400653818e3218d29bfc4e323294dde025928911fa4dda9bec02d0a4e440c07380ed0e4e048c8a3537b8a5e2f7a9bcc3ab26ef048c9275375820615029b9c71f0c694dc60ad81bb0b6a235c46c884d111a04dc00384bca513027c94480a0a6df144438348d3877a0e0a423c84711a54db618b831907554dae0259142a4a30c3c92853698a9207aa9b3c1d103a60eaa944c46525114386017804b21c14d96286853ea6c7006c12080eca6c306340578152a55b4394022852f25594d7e0a9935d8ec60fa29adc5710b3d14de29b8510a6b302c429a8510a6af15c42765355896e13a29a9c24100354d461c881d4a69f06ec09b534d80a601541d5534b807a16042bf92a1096949ce0e69272a69302bc88593478b4a4d160a981cd11394d0e231876107d14d0690381eaa67f005c12c48c58f5a1872447c88f11894ce628d9338920b0634482533d8252246299dc0a901854ce608780c2a66f04a44945335844618b2999c27d22014cc6271803b0a4e039c07680f7077a04ba997c10d00c94cb6132831aa65700dc04c5329a1e6207a979c21725e54c9e2979318a64b18ec621532387820a4a990c1c723814c7e93c919123814c7631b867aa6370eec8a353198c7612ea949c73f25254c5e3938386a62b15dc276531390fe0cc2988c52f09794c3e3358acea61b0c54163530b8e0214f2984c58107ca054a983c0b10a214c1600c825681df14b425e40e981de004407453038afe1c1a953c1bf254d4c060b092bca5ff00f494352fda1e6211297dc8d70b694be618a80a0a54b06d495252c980624b2297bc04b03ea07140e192f591fa01f286ec027042e023486e90eaa5e743cc15252f187760e0a977c3bb0e520e0a976c4630ec21efa975c6210c914ba602b92e7860a0282972c29512ad4b8e93884eca5c3027c02983aaa5bf141429e52dd859221da86dc12521b54b6e40d884f02694b6610e82c4a5af117c92052d58b6a4b4e46d88aca5a3038c1c1478f8e421e3a967c8a7104d4b3601980eca597142405c52c989c6014403f52c78f5a1722962c0a902ca04da961c76507d54b061d592bf81fa040400d52bd815204da95dc21705494ae63af8706a56f1c9431a52b5805208d4063862f0a2612d2959c05100354ac6257807f226e1312957c0e70e4e093c1de9146a55b209c45384bca5574a1403e52a989d61aca953c1812215228623b889391262282952c2ff0149245610d801a912f225c48a52a3807612d2950c6310c661c1a94fc719253b188431a529b823a23f294cc03100a2138c0405255815204ea922c63b097d478625f91af8d32452647a88aea28700bc145807ca21702bc0a751038076149c25a50d1861a028208cc11902420eaa864c30d0145241e37189069217015c05249078e7e2fd2482c0af01cd240e2b985750c621c1a47fc687237e46bc16148fd850e0a3c1d548fb80ae027a479c04b22052396379924491c70b2c8a1474182c24522398c5652215035e39880d68e571cac3a047a58e5a1e923d1c72d0f45237632990d086db0d641b6437186b20dc246ac44d219122960c09254913b0d848f04897914a225a373c9030dcd21d644e887490ab227442a4847913a211a431c90710c5230647188c0919b242c47d48939216224a30fc8dd0c3d232e47988cc903723fc40d48ab91fe232a446c8ff115520664828818903b241446a46e791fa1b9a30fc8e50c3d0e36446838c801b2074006481f903e003240dc81b0019206640c800ca367060c0494f5b8e663d6a403c807122545ae39b916a91171434445513f8e6a44fa8a6c7372299443e399910ea20f1ccc8834a8d8e662a32884c73722110a6e39b829a8f6f1cd43db43ef86c20fba1f6c36107d91efe39a87be8f731cd43dc43e986c20fa23a5c7330e951d1639987448f7b1cd43de40b986ca02e21c1c35f0705192e39b864a8c9f1cdc32746478e6e191a867c737219d192639b86488c9b1cdc326422586c60892866c739219914ee39c853a8a871ce42a1453d8e7214f22a0c7390a811be637c91b2a1971cac86548f18d3616dc47888db91e6236a94bc03d0a4a4a5631984b4a5271e6c65252718aea49c2948c73f13d54a3e017928d843a006a23fc11f249e0a3c143919108fe0822945c30904e94a2618483aa91eb237447a528789d212c28cbc5710c0a465a23fd19108fe0cfc1d5805301394a16026804f075519e631d8678a50700840888064a5030674418c02b0125021e44e8830810b02140078086a4ff1a1c18382c0a4fb1834280527b808a46c2930c1130bda07ca872c04524c109761c686e721ca223212ac25d0026095293cc055062e028293bc71f0f2549d62838582a4e7072c1d552718ae61c1a91ad0f310a5223e1c688a5111d479640991e510292136483884ca4530c5491a485da4522172937c2e7238d49b6936816b02ee3d12936cfb902ba3db2935c3c1093147ae34491eaa4d3097490782f8a4b315f40e79258a4cf09fc0355265905220d64838834a4c7091c14a526182261354032525f807a12c292ec01f247143561b090d4a4b715c42d05259829e495e00a809ea4ab06fc8e152538ebe0f9a5d8cbb117361f345da52518622)) (q (ReplayFast.packedGroup 6 0xd7ca434bbba8c63a72387c70f17ba1c445dd470f8e2a1c3c5df480d901a2f245df83f3178520364068bc107fe2ee2406c3f908162eda353d0d50d6d07ee070946480e351c4a42940b09d607ec2c8852518ca12ac0388397078649c440b88110d4e4cd2038c1fb18ca12ac00794850b22149c292807128e2502c275812d074a0ea49389335101a4672632c1fb0a4e14942c88071290a502c6329199092a04b41d4947306253196a3881fb0a4a52142c885270ae2502c89b80710aea15dc275946718ca51cc938947f0626123c09691d9102e20441e386a7266a1294261947483f707ec2d3819d250907ee89081faa35b435435d431381f203d400d41fba8e21e0ca4585730aea15dc27581fb096a4a3c950831528cd07ee3c185750aee13ac009803d03f61cdc1898c65058243548d682fc86270c1c18982fd24820b12947c635044618840fdc1fb0d661ad486a948283f71b543f782fd0d760b14189924080e3502c2b985772502047c08e8031017207ec25a84af00e24a3c00d8223250a1e0c31a5285a9165214a0585750aee169ca3e947f0402466447f41fb8aee15cca05811f023a02e4018812528e252142c88525250a20440fd91c0a50b1cd43d79473250a006aa38c3610de20c54a38548d8d52131a966c35f06ca4b32a45c19f29131e1c2d35487833e123c3c38444a90b5214886940aa90b502c1e587830e361c642d3819f033206742ba857709d64a5c25684b5002601dc09683a1248246fca41c2c5060e0bf2a40c4f11d3922e642888b8a8ff4354a0e8810a8fb125c36a8816a8f709ec1b58234a89f5054a0e8210a81713ac2bb8575289e067c0cc819d281551e641a808ca8d70094a35547781fe006aa3acc69136e258433089b8a8e70d8c1119270a8e3519c632540b862a0284a05800f002e015c0258055058246fc86a92410d760e448a882fd0c960a64a37c2590dda0e0aa27d44f091e084aa36c643099151ae980816110a251a641c808ca8cf13ac39b87350d7551963948384a8c7518c82082dd1fd9518e16d82d91fe5313616b8e8694f326044bf854d130d158e07e801a8ac3119423091be8a97152c2b0856314f6153454045638aaa153c62645618a96310453c8565188d152e2a585631522158454b45638ace158c63b454b8a9615442a98aa2a8c316ac06b5451871e1d2a5b9d45116e5517e13f827b1be95176411890c96271984589545b8ce6197462b54598cb619c433a8ba8a8af13aca2ac7370e6a1acaa29c4eb0132004c1624e1380b2131a635c03901c931a66348c6b09a6135c70d4c6b98d241bc26f8e1298d3133c26e84d91c2931968df91eb06c649c2406c6b10d522032543ca8718ca31a42a7854918d531a6634855918ed31962af87310aaa31929e3c03901d2039c1af93c6a8a35144a2986750cce2e8aa29d451175e19bc64e54518ce219dc3358ba096e72dcca288c510cda3162a28c6690ce6314a5b9cb7716f219945b9544f8aea15dc18a940b289e4b0c47f91bf002646e2a27c20d283a47daa26c6d309f5512e3d691aca89313ac0a582c68203040407b807ea803054ca00814ea88f069ca22c2ef012d21ce4398852a8870f1c14b5441830e1e520e0c57d0382172a9c6c03127194ac601892b0a87f00dc257543d82421244109543b837e027aa1cc37501c950de02284bca86b02bca19c3dd02a550c63de87b707221bac3a3542f8d5250b613886488eb3006c8cf826b07551d5e3ab875909d950ae007801704b550a618c9427838a028aa12c301054d508e0ce85a0902720544098717151950863078500a83f1d4c1eb541d88ae4902a0dc057014150663f784670d5644fa23bc45108ed505e35187b8822f155c39540f181e2157c05e8116a82b04fc1f55413a8262de45ba865316e5504ea09866d0cc2313aa09cc570cae314aa08c2e310ed502631d9408a8170c1434390d1219213b400b81bf2815503e3d686b8a81b13c4754540ba58646faa04c67b280f2084457540588d21efa87dc03521f5500e8c585c908d21ee29cdd39b22154d1e9a3814ea803118444e53ff8ae2172a9fec4eb0b414fee0298480a7f3180c96353f78066068c04c532f80424cba9fac52923094fce2be93f18312442a9f7d17d21c94fb62bb8152a7d7071c04f53e98e021a329f3c2ff01454f960da91c8a7c7149428f8706a7c3044406153df892e0d5a9eec08711794f6e2b885c8a7b31eb42e753d7842e08c29eac88d116d4f4e98391fca7a3071c86453cf8c42131a9e6c6030b454f2e12780e8a6bf4d7c27651bd839e46f2957c037255d4c36343930ca7930a341428245278f02b41d553c5a6ee0ce407b924ea78713a456153c189d223e29dfc3e90ec613b29dec75b24814ab626a92aca7774a249dcc1d1013d4ede00b82c0a76b15ec9d9c68b09d94ec6426886d275204da957c0af24664abc04c53afa382119490253ad83a647029d5c68721dd23ce02888f2a753002c15253a78322024a9d2c83d10ca04da9d0d3a101854e8e2d185a10e421d5c38353a1800e01929cfc0a9269d4e763b084630f714e6e2308152a563012c27192b0a733073c8e05397919622b2871d0e308e94e56315822490bb21740f55393835a447a9aec03726ba4e461718094a6bb073c2be809f014613b400a830b26ba05529c7c0450042135c92292cf265d) (q (ReplayFast.packedGroup 6 0x18ac15e40d78a8a035aa67c02d299d55262299548a9770b94a5d548b8c22522aa0fc453283d56f60b29254ab77074c23380a49eef10cc7bb53358d124cd20fdc3bd03f556e607d917291171ce444549f593e626cc3ed89f4903320644138066ab6f15dc0c385a2857b1d8c15e868cab6b0f9c35b55b3852a0f321aec35d06b604ea8b0d1610d6556c631090ceab5f15c4ad6c6050b41535601c94d4801b210c00655ab89b64a0a8e1c18d238556a6271918eab4f139c8c7529b89a252e2042c57703261692027c04f00fe4a6c040404f809e013486d88fd010956962f0852f0b69568e3008500a287047c8a155a188ca0c6aacfc63b13c556762fb959b821e07aaaccc1b52381565e932806aab2b033400d458d8b1a13b28f9c91523e5564e296856ca7e34834383489d832215dc049809700221e540a984ed039a0ad49af4723a7ee068c01980af0aee4fc4919815301ce16943918461113a0ef41739146a73f05649cf5591831246f2ac7c68705855636086933b82b24ceaac5c71b0e89562614a896cab0f018cac2c0090461560e28f858b23fd560631d89b6aaff1ad435c84690d0a55f62e183e6aaf718bc256528780764a1aabcc12912394f769ee9434aaef138427f55758b1613b2ab9c03109c612ba961c14b258555c6282853aaadf012c8e0803109ce13f4ab6c1fd00fd55ae2679244aad3135c92255678dae139c27f556580964342ab1c2d9011949064729240aac310b4157955f88be22723d1c4530ea60f5444b87a2aabb02bc0a6491580b62452aadc6130a011dd63a887749dcb05840b28ed081af16b406b48d38e52038446948919122220271ecee502d238f240fc869103d1ff6388836e8e931ff41e28748aab30b4c7c954a18e1a528238bc7170e890f5e3a883d6aaaf119c3de47a58e9e1e92aaac4452aa7117c1f75551a1fe0a9aaa7c2d3200d5536302820caa971e1c2d155498ea61e92aa2c71d2a89551e071859d026244b2aa2c3bf0e95550e1df871d228d456621d85a49eef1ca407191589e8f3ddc7a381691f853dde0ad81751eed3bf6aa1815b02c23bf2aa1ceeb02da3d1aaa0c4ef1d8954fe0b28e5aa327119403f80810202464c0918265075507263d881c90b9954f61e894df246a5092a9dc435093d1fae237876f0fd554e60d39518aa6f064404c54338aee50caa9ac7890e0d54be2b8952eaa4b177c96a543582225492021c18b286901060208042aa67015c00d5531a21a084aa97c6010b9954b610b82a8aa570624475552985ae530aa93c1132a4b137c03554e9a9d246faa8cc0352a31548e8fe9356aa4300d41788094aa3f00d4049551d87a2537c00593e6aa370734057935eaa330bc404c551787821282a8ac17121bd539623794e4aa2718ec18091aeaa23099414c550f8c1213f2a86c80104254af60ac92bcaa170ef41bf55098342026234ec0570d39541e0088152aa0b0f4415455038a5e271aa80c30d283502460078090a9ff26e48878928a463003c91854fd802e128c26354fb89ae18eca5c94f9915e23d434b533380464cca8d7d1af297153de2fc89d4a9eb1a64a79c87511ed13962728051098d53c63108646a9df01a441f80c0a9db4b3c03454eb857e00640a954e98f761aeaa73c02b0129440602284d722024b3c92254e58ede1072a71c85321e60aa2a70c19b05de0242a6fc3d102d604eaa6ec191106106f605981bd029d536e1dd837ea9b3066c04854d782ee47e2a6ac37b04a5534e172913ca9a3062c8de54cf815a046c07548f1813e02840da82ff11e11a7645d88b311ea20742db85b3036a14b405284c905fe18dc34e54cd83f223ea259c0310965532e1de80e10259532636784f6a98f025400780a0a98b095c12a821f06fa1c1aa61c46d066d4b5626a80450a5e4b5425e54c182e602329f3c86521fe04e415181b527cd52fe0259193238152f627084aca97708741ee82c4a973011425f54b78c0213f2a5ac4730bf207caa0bc75d282d52ce10e82bea96324743348930a95f044c49454ad813e08440298055090552ae27084aea95302dc28854a78e4214aaa52c5f709b6044ca4184f6a947071c47d40f3890a0a241ab40d781e6035aa50c3b30e55527e0e78154a93b1e6c34b549b89e236ea2fac5f509ed52660bc816d1f55525e01b84b4a92b440c798404380862092a49c019002603aaa48c21d04b5523e2fc85df1fa9521e9ee84f693ff04341b589fea90b13c473b5483a7ba01aaa3fc057098912761e1849ca8fb03ec29f547187420e44097533f808a4c428abc00f267d265e15884ec86e3455c1b849958032096200ec7830e461c7c00e94711e821c5ca3e895b132e19b44ca547d8f061e24836836b252e4052a38c71f220500763c487830e3e1c848369471003a38d2a3ac3f51321007613b801ca8e31c8438f91b1806212d200ed19d220612d4a3884ad202a3d0400e8037107620dc265836b1dbe21a48be91b105ba00241165471a33a440c25a90151e82007401b8edf28cf05e416e808ca8cb067404b545b834a03a2a05c5970e421e2a947c5c308d21ef206fc1a70131033e06f80cf00354a16950919d807a12d2632c40d082610045ff4bb7976e0ff456883f315a90ff65db83f707fa2ee25bad45b16f219645ba4bc18a7a13225dbcad3176e10245e04bdd85aa0b6c80d4bc386c2) (ReplayFast.packedGroup 6 0x3fe2aacd5591f0d5b7e1e5812aabf357e483156a386ca5a8a885c18b22155b762468356adb70ea41cb812aadb30d7c1b18252adaf0c1416f8350a867064ca1956d58db249f2b69c27d27ad47d601c9637002e014c8fa56d189020d52b4ac35f2d295b3e3c381a8ad9b1e5c92187cf0faa2752b20c6e90de61cd4b2056cb830a0822b64c8a7286d5b1e34684ecad8b160c27655cf85d6573a8d0c48b2341345e68a8d17075549fe170927ead871bf43c556c18e6a1ae2b5fc4f90db55af6399873510295aee8cf90daad731c6c88655f385d657cab07c60d289958360ad81bb2c1d58262bb81930b45187e1bd96088433086430f5193809648148c991c0a69306342bb9348a47b0634b0642c7858e47ac91e535b8c024d6ab5bd0d523ed03be45380ef232d451e083853b0dde1414b1894cf032e451a8c8c04b2ce600bc99090d71e924642b5ac5e1064d4da62a29368ad674944050531f809659cc98f56b1831a46f2b57c16702b63eaaa44c1a529115ab622f82af063559560569654ad5706642d34fa9830e15dc7d456a984fe4402b53d27312155a9610f801aad470d7c0754f2982da056c79481cf1dd15a8618a80a4961f19b4587569f84e21932b4ec57702a95a6e1b983ccad33067c2d356978d160b02b4ac3b907555a4e2fd84f6ad230b641678fe0ad1f00d4a6c568d80ae131cb45d41b04e25682b42c37501d146ceb4291b2ad1304440b280c2a84b0f44a12568785ea5192b42c00f28755a0e04f801501ca0ee4104568186ee03a2a6cc2f129b159fe39c87350b9d59f693c942906be0ee4970567b8c7619ea8d6c315043a46b48e35441837e5102b3cc2af05ed59de3c38816a323506c47d81c523221d64138967591161322b39c02f024a57728f8c15d021a0dac8f8567182ba57a49039618acdf0684a8c566d909a4d3a904c1bb24124e7ab35c16f018559a6089810d1e49599e165902aaccb21b442c560b821e582a22ec45d0f7946b617291ad237d47ce01c91f2acc713bc7cf52a98f5a4aa2b30c7832a4554760b5951ca5534aa4963565f89da1d8c1f6565d837616dab2dc645099159660ae95e987a257a2b2bc16324a9595605781d4aca700cc1749508a223222c07680e7077a4442b28c21f0c59593e0da81f0ac9b0f4409c55dbabb6242ab25c15d03e54f362b893ccac9306d409c51a3806a0b9c8d1433385fe0ccab23c6030b3d59160d185a4ac870874172837304b559063c9880eac7f1cd439b963d862a1a1c35d563b88720962439c3a1074a0c6a09ac873026958e60c782f4ac6f0d7c1b18258ac6b069c17a56078c76581ab19c6c12b3d58c6016811b015a039aa2dc12306ea516ab17ce49257a3982142c28d050a0eaab16c18b02a50c9e297950686430c9c1908b40ac5703dc1d554d5843a5352083c11b015a041a0a3c0fd028d535617294d4ac3306ecb0c5629834a1682b13c2e5238d589618a941aac4717948cd56218a2615a2b0fc45f06350cce1668332ac3b17dc27b549185ca5242b0dc37b28b558660ae91f8a3e706348e180af01da072c0e691f2ac2f119c22c8810ac2b0c5490256138f5a48a292bc1cf24ae0552ac3c88b003548ce96182c6a2b321a48be95868e4748cc0c4857727ee456439156118632074c052560f88e6179c0f7560d8aee1692b05c16f03e5212e086939f02b202a44255551859a05741e89425246a57a2a83c1bb0b69514e17483dd031e514ca838098866711b41e883332aa221e2b04c0af031631aaae6c57d2b994e8e9d184ecab4323ecad0941aac0f0c0434c560587ba0752b01c56103a9051e230814703a958060c4955cabff11cc19b55fd8f0649c2a8dc5772a354d862bb9360abf711c40f755f982e605e477d4f49809600bc8cf4ee38616028c22d83528e831d04771816d02f63d22771c7411dc63bb29a9c25126a54c160089304abef19644ee53b980a64ee2afac0a5002a0552af9c37b032e57c6245844aabdf015494455ed8616028aaf5c05711f6070c94450d78e6e1ce47fac05709913ea60df81509def3ea40bf817b1ded3ea67d481791dfd3f8e0b381791b813f5e7eb8ff505aa3f8a811c30b038a02727ebc2dd05a6408a479c11f249d17be2eb85ef1fad01e603c941b06160c2447d804b005a570c927919f02464ddcae485638e6e132203cd41b061623ecab2804b051e158c03c84c7098a1be408190d68ac70a3ca0d830b061223ecab2804b233e23ccae484c90e6e128c2b15345815e4d1488555cf8512573a9ddc04b277557a60dd8138abcf0d941b08152a17717942fd90baabcb027c0e59288abc7073c04f55e1830e06fcaefd2570f295776146807cabb70bfc19a55d9815e062c01c837b01d94c0e2c09302abaf0b1496b82c0a92300e41bd9490aa37470c0c6951aabab1cfc2b755d3838e028aae8c63b235d573e1b98254ab9b02bc0aa55cb8e4e451a970d19125c1572639c81030755571e221813f089557161a8835307820a5a650c63b0d7e1e6c6504563809623f403c8562ab87046c92755c18d7e567aadfc0f70255551e1bd8254aa7b012c973547b805251ea998d3312329484647d921098cb0b34a9e43fd98ca0ff2078c3b101e14abe9579496a1bb0b3c86e54c1887a551a0e4c60b0391518600f94c0a8b31514a304b75a8b22dd2038c61100e1045e3858116857b)))) (q (q (ReplayFast.packedGroup 6 0x1e7c143973d1cce133c360863b0a4e46548818c110c5e09dc147807b0cf63084ae588e701d2229c0ab93270e5a396a733ceb91cb239bc26981bb2e813946293945b1841237e9dc93bb07224dda143c04b25ce5cf414388df183b13c47b548df850e1e7c31d85a92e7a012c02480792aca149c8818c1129e20a3c61095cb299e23f42a0830b013a11842788fb71f1a3d14831852f07a23072143c79f2e7a012c02482870a4e440c608828f1842572ca679288850f16a4024802d00f2012cab286151ca20a1c14d8e67015a006c11287010a76237a733ce510b52012403c804b2aca23f42a0830b1cce0272728c5a9009201e40259565249e570cb998e511ccf16a430a81d511be0e7c3264c1180963042728c09d18630c2418593789843012c29381a52c624a223cfc04b00921e7c608d24f2b86048c9444c0d89de3b3a602d10f19112c8e279909491bf18ec34d88df09e6423246fc5e513a11a6e2f0869a8e5b2194453872d269d1e7e147804b2bc91a6e2978c728b6b4e3473f44518bba14bc99388af115a23d446d8699254a16d2024c04b009200c4152c09f0096408c0e192f5024a4a22119c04b28750126b9e8233009200aca08804b2aca40047f086c110ee4e341778ff91fe618ec60295e3275a47049028f4f225e114419e83d1184108ceb9e8049046600aca08804b10ee4e341779075204e3c8483086c106d60a949dc95e3275a481446f8f68854b08cc024938d1e4221dc177906106d600a4a08902720ea3ecc83e85f70d820b240259085180a1a6c04e81b505491a6e43b82ef059200ac17f8339067a4aec03e886d0f3e542cb9988ed164630342d8869a9807128c112930b099108ce024802b2822012cab284b710ee0b24177863b04664ee4af193ad2382481447e912f08a20bfc19e833b00fa542c60886c11e56418c8158f7106d60f446014c11984253d46188c1107e64082119c63b10ee0bbc16484b7282230143608f2b2136418c815909100524c9c1b582171152218c1168669046538ee311868d0dd618d2602c877005650440259565180a0274228879f00fa0d1c4f14c0590ee26161649565061219344c248df91fa44bc19e83d100fa542c602479fa23e00acadf80f707260e440ea94dd027a006c11287010dda189429584b48e7b19344f14049ae7a012c8b380491d0238ec73380a1271a39fc31d86c100960bfc741869911da23bc426888d264e3a14af1809f21c63942024d38d00911b9e64a910f154d01268b380491d691a7e9c68eac809301249024517899e5d0210cc4cf1d925d0476b40498092459c73b830505fe3afc02586c10c763a547648e4919e233b410b82d10d3208644768ed7109a578c04f90e31cc10aaea83885511bd086608784d30c761784993852f115222bc456884d10da23d4465939f05561a6434f856d0ad6507c332879f0e7a145c44a82190dcd3fde9c68ff6a2cf13c40249205060a459a838d73b0d310126838804900965cdc050573f89de3ac2b9bd38d2aca0c243268eb50d825d12871c1b5257941c627880499d7e012480045b789e641c2152c217054a2184116865704650a9687f881d054a1a542db4f6b89e63ee2024c04b00920282396c0072489114614d864d06d301f41c995be80934e3483a8fbd0c760bfc0139749257621bc438886d108214cc446885123a623b434c869f0d7e5cfc98c9245000e0124023974b1e56009c025831d02da027c0da92bd06d2423caf18f6a86d31cb408797370182030c1ac83690a8a07b422890e2ae9714bc8485749860a40aaba3c1b5013d4c9e2699326ae8b18ec4c2c9e3067a2612a7ad4f525755d0e334822cae8314bcad292d326315cfe333867527ad5c1603e970506995cf601884e723255cee47688ef10da22341528009248959ee267967aae731bf43c65737805205bcb9ac36b01815cce07d8540ae63058cb97c3d1042e0b44a719254ae5b0dac119572b8bc25bdaa84c2ef2a114f1690291c129ce0c2c9e256f78a5e06eca83815d11ae2364426888d2dee04dab94c4f918e55c9e6848d0707555c963cd85df11e15c8e5c48c7b0ce631f2b6cc02f2db15c8674682d11d415c7e31d873f0d7e327a5f6ce9305a23a9a433c84310cd2fae95e923525752cce5f58b330cc22fb2b74c1611ec55b2e0ba96e8ad77366c6ce83aa9ddb06fcb654bc18e0a1be45e0407780ee5aea773cee702ce05fc7765379ab864de2b8ec15b02da3bbab8dcd3f05a634dab8ccd291a560eaab8bd02905a63ffab8ac0f703a95c4e0aa814f030a0fa2a4ec6bf293954d63c396088f031e04a9a5167a2ce40aa85dc5f121755c462f99094ae1f05d4793570d85c20b028a5c6f322955c2e3c697098dda1a32b83c40b15c55c1607b9703878604aab80c19706f61102b7fc5210162039a5bacb7518b231543308b769fc73f8c6ec81611b8d5abeb578f6502e63d2a20ec47108395bf621c80eaa933526478181731e395bee144828307555be6446886eadef001c98856f58eb209bc1d556f3845a001c02f80c0a9d70f74a754f5b8abe15645f447499eb61d24109413b8276002c15456f1842e5412ad6c571033256b2b77c1970916084a63cc52f0bbe1e6c63c56ed89d61692b75c2ff2575496e300925aadd3056c7bd56e7815e060407256e59f9e05a47a556e3885203b2b70d02705a6) (ReplayFast.packedGroup 6 0x39c1de80eca127015c84950e184fa01aa849d47f29fa561a42ec85d00d50a0e02b90d705060a2484950ab8a4e440c0d2857126b213b42d286230f010f8605783e12c59424e9b3809ea07b13b4819c53d205b1bf49f450298c6e1984ac984c8a04b040c29e4fffa752030a7b5c6270c913d9e3b1868c9eab5b3c2cf4ea7a132176c84f4077860a0b8403b4cf59ed633d488989851d663ef24c2ccf500923d544c2911316473ca471049859eaa33d44c284f100923a9c59149859eaa33d40248db31d4e26127aacf6b19ea00cca849113282243ec43b952b05923d9c277900d21523ffc0118f549fff40dc80690672de23dea7b3d06310ee0b24a959001004640ac8488f671ee13dae7b584f11ed633d47538ff789de3b427cac63b18221afc7c6c79b29f13dbe05880ec9ed733d40248ebf17d612dc7494f6787a254b47aad3ef10dd3d161e1812e9d9f132c8ca4ea7896e0124749c4e923293a16019950899eb01247538de51d4e3c0c67a8e931d0a3a9c7c3887700460114a0882c905de3e4c7d588e91e96447c0c88eb389de3f3a753ce851d2633d40248eb31d9e374ca088049223e00dc43b815705de3a9c6ee93a71e5313bc7154ecf809237d2759c72d271e3c32753ce112e5e37f2749cf2b009238847de8e8500420434228900091d3085c4744e8d89020d5a742d0fb19e939469a185d099eb33d472880491c41399e0e780a49ca333d47de938f1e5536de2be81cf0b9533d602484f1290a36ec9c78e489863180c5504c21891a59da608c0452ad130362b8964697db0c1417083dd057d2fae2799096964713bc6db498589e6387247ec1bb28d523be297933f0f3616ce45688db0b6523a605483d1103621bca9648e785a25bc246fc57d039e053a46cc1cf2b991cb6011872c90c302bcb16472d84fa440234fd471093916d6177818f012d114626b804504fa0866a76924480ef15dc0c994ea8093086403b9565009243842738d7b21f6114210cc0770092559487d8edd09e201dc0259565050e0a948504077809201dc87090fb09ce35e42788cf280ef0864024936b023a464402591432ce6408c145802f21c2559403b928b0612086ca788647234251ba10cc0490d3e43ec73b804921f64384271869f1d6a012487d804b050e218434f85b511be1cb404e81b5043116d602490e109c6012c430828b005e23642da88610d8218ec02490fb00961a7c17f869911da213447395e3013e06d4b1748e78092438426588610d820bfc31d869911de223498c90fb0d3e3b5c2978ec891b3012c05086c10c762612430c69f0092012c14382a521f63afa34fc4f100924384025869f09c60a1c15290748d3f012c34f8287054a23644308fbc91b3012c14382a511be426a430c69f009243840258287054a4dac08484cb2136578c04f81b51e5242447958f71004a02a4980884f10ca2104446885701864da498c472d80920a2c618469f896e01249b5810921c2132c145804b2aca16a414382a52e663ef48489327115a232c45788f50a5e18ec25b804b0bc25d042b5856d036a144c39d809d23620bfca7886990d7a5c8a2dbc787010916d6b82809c88a313c467a428f904219fa024c45100920a3c67944518062012c02486f70dea1ba41d383a92822447c31a8225292e006c069852b29ba02e2147c4f1051e35e4024428f80921bd437486352b4d0126025828700925594147938d210d0a3e0249565054a0a3c46f90c32aca012401882a5051e237c22885b50b6e13bc267869f1f0221843968e7922263f42430cecb222642aa396c1bb2aca00c415288df0b6e1794b7b95a511ae2364426888d2622001c9a78157223e3b4c7288eaa8d3f5594a958edc8b6f3b047df909d2126542488f84d30bc2418c0c496f71ee516d62da82a5aade5cf2147c03100960a9402495651e7e16d4024804b2aca404c14790c32bc654f4902809f1f020bfc0da8edd10ee40f47ec82c917d50a3eab2872d0d3e3e042db886110ee42cc7ec82c9051d218673c8ecb0f3f4e7c0dd92fa8d3f55947608fbf1ee61a7c43b82c921260a3e2f0828e8e5b559485084ef0e5a537485e472daaca3b7234fcec1282240b2147c52f00520a3c46c95068b6f16dc7659411206516de2ee852f0b6e504473c82ab1cc516de7aa8f9505570aac9cf45b58092559428bc4f121410a3e299888d1156043c2f084d30a5e12ec2b686610ca64f5a024c04b00920a1e018919e80f313bc840404980924f1403c407b89de42e203cc04908a201ec46f8079050e3accb9e84f120e50a1e024845100f601e4143973d0d3e5cfca9e804900f20a1c228807b0f3e395c2da8e6d1d1a304410b828f18425c84750847f82ba0f44a7195e8850f13c43cf953d0092114403d973d1fee009c03c8f67204a0b4c14385b688a3237c01680790096408c479847f11fa0a3c97b914680f75cf402488df00f6114475e8c0d00f65cf402488df08a23af43cf84cf0c7654f402491030c5e5cf446f8ebd0d82397c7428c111d2609dc14782170cf630844748bed1d4e21b4a82445189e2012c973973d00f6012446f8fff004e1e7c7b7971720522c8c143c2172e7a01248818c110c5e09dc14793d71842218483190ff2a0901eeb9e879f00960a1c31d8e670d8201ec2288e7080f71e7cb9e82871cce01ecaa08517037613bc72e407b8092)) (q (ReplayFast.packedGroup 6 0x183c0cc94210426082c4039375138e15944e656d989e6419ab67d27928524b829a0d39f0bca05640869340ad47181c8345677a0420b3c820567385ea21dab2fc02304f2019a9fdd0d124f24feab23c6cf294958ee380863490d71b0c435562f8c7625aab16c8f924c62582b14c6b322c2494ab0fc47320d957fe36695feabd31384abb84fd0db2185aaf3c7010dda14aaaf2d1072b164a8aae6c4e123d94b0e97c8687062a005c27680a3258646faae1c5272b7f00eca5555b18d524422637c10302a902ce2b7873f20d9016602c80b3098a040c3ca4c3f8b824b7a545cc3f1516159c63752d985ca4b62ab6d1c1009655b2acdc55514fd3a4676583151d21564eb1d8256ab0f1aac23387b8aad3112c1578444a02308a43e39010aacb329c8928ca9994e32a2aa0d565224a329caa055658f961f4c3e28c3899531f7c6544ca78fca1f3c65355418f961f0c61a4ca78fb6329aa9ec7c30f9a30b2a99c39d0e0a14f2a85c5e12b351c8e2938722aa131354a17c045267e4b3c941530ba8fe015c26384ff11f60284081930b285d09be04f80a3001e09bc08c968325c14b4e35682711ed50f862c083e0a59b56a42718051279e4b32903d31125a65692698c1bb1a62481c9cf5505815e4cc29bec031015e0634293937d176f2edc04254f9830620c2a76c6230c6953ae02884c72b620202a6cc6012c51523638385230a2151be273950ea8d7003c02d92eb0961516e3448634a89b063c92c541f834e447a9f7d5e3039e495c9f4c0552c3e028a9e2c71b0e954eee0e785cca7531b5cabb5383801e12ba9bbd133225a12d29b5d43f269f486c9ab52fb8f22127c4d852f78c0e513297ad48d09fd4b36ad492b72ae54b2e47d84fd0b8251fa963c3ed0eca597a952c01f01194a2e0c79518a2eb012c052441b9132106a8b3c26d0c52192a5dbc1a5015e5b8c9b04aeb856e08923e8c7450e9a1bb41c9864887fb2edc1fe87d115ca0fd457347d1880e0fec57540f981f21f4461587d319291f463e887e9187503e63f287e30f9630ba07bc0f701f2027a72acea51c7e059472a50ff8f8626c287ad6cd13b136461d283930259361e07e813d01a64b2a6bfc571258e45d48e44d638142119404f47538ea60f522ddc5bb09d9356e01e82569aa70654418495982ce0b6c04648758376488a42ac50d01fe02e2192c96d12be0c944ac413b90aa21d409d4d3b80ae131a686c36106ca06fc0c0814c999f085c1e8802901524e0cade489f86c60d94a9940418082227a148cccf050e01d41cd8399071e0e741af8ccb1a9a343469b829104f213c4677911f12b644640cd972706d6355a686cd4d1a760a1c665807507360e3c1b08ce509e233bc8d994d905ce34446ab8d3f07a20a6413f895c99cb0e6c1c7836306be3432667cccf1a6e43ec6724ccf9a7601d41cd8399071e0e742788cef29c246cca088d571a22446469f8ccf2e4d354600496f29a83137487a486ba1d60c044358330999f0d841af8cce9a7700dc6724d0d8532094a0eec36306c24c3203ac1dd19c901be03a806f0035246e13c82cb12ad07760ee95211a1a012c48d4d3182b2567248dcd2912360c7469b838f07360a44665891b073a0e3c0ee9167024e09e46838d17821a2472687c2e910ed0786268932e83bb43fc6ab84ef12360c741cc838f09320e746948d8b199611b46878d07024e043449341d983ba07840ec8af083bb29b40ee8a029a2b0d841af89919322266c1ff89b09a1f149c9454d0d806e467a685c2171a0700a4b964d0185de06b2671c5272d45335601884ae85170a2cb6c491b9a52246c6724cc584fa247265cc10d0226340248dccb91a9a246c662830d283601246658d4d10ee0bbc37f86f11a0e444c3c991a119c633540898d5299f718d425a4ce386c20d7c6718113124624941ff893899c713bc6bf4cb99a9a246c662830d28365044024838f073a0d8405d812721f621dc1778cb924ae365265cc36106be32e40868923124a33541b58d0d07a234c266ac4f51aa213a4268892899730d841af8cb1197232d465e8ccf86d60f444c74cc586c2331492b84ef254a361a662c36306ca33140da8ccf00ae00dc00d4ccfa822012427a838f073a0d846678cd5130a343c69d8d03024e33ec086892507a23544a238ce29a07444c671c4ef1ac5335627a8ccf07360e641c7839d1a2e35a42688cd5222613bc6c84cd5999e35a402294111a8201241c7839d06c2049c685810d265e249441483d1109a356c962944719c533161cd8399071e0e74b5d88fb09ea26146b2491b9a9a13d41cc839d0b5233140ea84ef19aa432447d8ce32226246c0dd8d15130a343a671cd91130a358a48dc8fb199e01241c7839d024e246c0868d0299ab0e641ce85a903aa012466a92cd0376179427888fb19ba4b546714cd589e23352966c4f11955333e0248ccf130a32fa681cd0b130a33ea662cd0309de3312681d143032233962788cee998b353402484f119ca3314a958d02998b33142f285a909ea0e3c1ce80bb021a049c30a892ea5670d8c1b292b2a54b06448a1528b83464b3292bc57d24ad23561d783f3229e235257acaf507fe2baa8d0c38f073a04ba8c8c10f124523ae0d088eaa1ff0d8c1b2803721fd459e1c7839d06be0d940d08033228f04bc07251438aee579a87fc04b00350a1e0258286a1c7) (q (ReplayFast.packedGroup 6 0x44961fa840f080e301a653cfab224a329c61b520387260e9409750eda4e2485240cc04509a22062835c4db02262172147c28f115d419e011827921d9419601884e300a2020a78dc17502da3c6a830d321256141060dd934097bb2f74b3b4ff384fe591a7d5c7972a813e363e7953c930b075c4c2484b8042212a7b2c1d72c4517be2f885ee81e70bac0794f1da1ae57aa754c189255d3846057939a8ea7114c3a94aeb84d62baa6bbc287054935662bc9358820f0a1c9c6404d809a041a6abc00f274d30fe0818c3e81ff03fc9b24d1f80ea347a4dbc2911aed205601094ee8cfb00849d044e5ac6e531210ccc110c763e32059c75d09d9013e901906320ca139470889b7009e23e405984d520c2506c69d95b109fd02ce2728219009e02cc99b89b7006e013c25780b3222e24a210cc9b7009e23e401b920320c612bc3928513016613947089065012644640ab8183033a543c78e852b1eca41a401085050152030c41e88a728fe4184032c4d5267d013e05989b7006e1394708804f20824194901906309961384830804504fe019483382191f56024c88c815703063c747b280210a36488210cd20320c602cc10c906900ca419c027904109ca384413f84e120c2132c4db90650bda01ac4178827105a208445391d3119630448358d570a5a20542b78513292e18bc340867d0d7a1b3431b906d0c0e4aa240ac73b0e7e41b430386d30f5a20542e7846b2c9d355e2728e112406418c2709061009e410413f84cb016601ac41388a7182241ac41688cb00ca419c83285ed043241a42b6873f248e41b2059c9b709ca38448328113022202cc7d542198996480c83184e120c213947089065267e22c4043804f24ce4102032d20320c6138483089b709ca3844032906904321494a4b871f26b508662728e112406418c270906100ca41a42b884ed2752013c820827f008a132c6ac8d571d52149c28f8f1d23fa008410c906a9d531394708920320c61384830806520d215c430089b70b42508c9ad81a31f561d5c78e938f0f1a491c83549b789ca38449019063009e41048328d591aae3aa400f89b71fe64a6c319863109be09fc9d9806b105220d404684f302ae419c938940d09c2129483085a100ca1804834540d9d521394708801f009e41044db920320c609fc83284df276601ac414883509e6419c046919523da52629d9cea92db24ea62728e1120ca044478e81131f56480c83191950a4e1384ad6906100ca41a294dc04f05fa3aa42728e11009e4ea48204ff39d5226dc027904109ca384494d8ff305fa09e497253a99fe609e44db92e4a5371394708801f009e4104901906320ca35646ab919d24be132c270827f20c249ec8808045104e41ac453931109e641a4833851f0ae24a5c8ff49b789ca013c164967728c600f410e89b7096a095c12d83bb0e520a641c182672043035400d49b7a406418c0279463007a59dc16484e51c22007c8208d591aae18cc31891c720d65aa483084e128fe52ac8498505276a1c1a272d20320c635646ab82a48167446478e404fa0ca013c27290611f56480c83189b71c22044c02284d525363aa401b887721f64e441648ff3204209f40118451042e01a48358829104e20b436b8863114e232c2808231267e174c3179069292e491c28980b2a537480c831801f255a43948348827114e13cc608906720d61b5cad14451804611424dbd20320c6559c83595a709ce4184a78863b09a626da272c04f1f56480c831906509c255dc9d486d920da1cfc2728e11006253acad344e58226137ca7f404fa406418c027906109c2528c985404fa406418c0278e1125363aa483284d509ca41a430495d327a2140417f906b0d7a5742272d20320c60194b6c404fa0ca480c8318d591aae00c427395a72ace51bc027906b20d20e841cf92eb09ca41842a0852f264b134c992529ba0ca480c83191191e3a447c0c18f650152448483390fb1fe600a428d80372722408443b82c902ae55bc7089689108a20f48798865026e06d4b7580a2a407503494d942f1c22480cb718876a40750bc70894e7253650bc70895a909c64ecc17a824724054eceb79929b285e3844ab9851f0a4a35646ab80512b52138c9e7927127661c1ab71c2ed259950be832942f1f564a6c02b96e320d64344b82964720815b8e26d942f1f5617dcb7186c109ed5c1602b90d104fe4102b71d40d285e3eac26d8113116e45f4035827f208243ec08988b722fa01ac13e8ff2a85f5b8cb795369837e23ea94dc4f11d5200dc2779067253646e47d5529b89e23aa401b929b0a2612bc27a936909d14a6e8309065099a17dc9b48e11253650bc27b559d8eae1e32a17ce1109de419c8309065099a13c475484f51ab2355c36084e920d646549b58f1d285e41a29b4d0650bee418426684f11d520124820911f2992055c830906509de419c45988bd10be229c26684f11d525c14289971726d200fcace5369897a56649b4571789e23aa401b84af09ea13a2b82d29b2e0a384294dc8b7115645f445988a720ca17dc83084cd02264a6c2b7866100d55c1645e885f20ca13bc83384f11d52012caced1131e3a5d1cace54238ae2508ab79c4ef20cd5b8e27891211d51019683295091e3a019400f91131d51019683295091e3a011426a93111162021c29784b70b524ab40328fab0212) (ReplayFast.packedGroup 6 0x194c5654b0d8cc219b45864c9ba1ee3b325cfc90f2a912bde3ec87c7163919be57b8b9f0cde4c3a5cfcb110cee2b22581c04f1d3a0b3474a4af7973e2bda333cb07160619b4563465b8cce196a4a0c941009d254e4a9804f139f05dc0b58f4a92ab466c7b285dd1f85254e0278fcf02ba3dea2d6c9530b5a25542d589508b5b16b42d789ce8cd7116c0ea40cd877a03343354b1f8f9a2c7a584cb0716121f0c5854c9980b6596a627c6d90a01271e2bb859e929f086c12b4941ad5e313a444c88912823b9c0bd96e89283222472a4419927e2504201894e880b10144d084011311101620c840512ed254e4ec89c70b62254a58ac2df29652c4e58a8b13159619645664b138ce62c4a58acacf1632197458a4c558cc2278a629c65d13c92376103812e81b30364093466791ba199c62b866518a931460d9969d0351313e730815d1ced222662788891c6e05ac723488982c62222627c1791dcd2e8e3e18b9c973f2b0c3368afa8cbf197ca09466b87061bbc05c465f8cbe1954337866b1751197e5cf865f0cc62e8a5cfcb9f0cee326a32dcc4f0cb632643388c9a8cb7197c32d8c9c989f314c627865918a1199e333866b193d279e58a8657159d277e4ef90d3193a279c64d4b0180aa028255ecabd19b2339c0bb8cda957b2af46aa81731a492af60ba817f1a352ae655c8abd15fa16c45854abd8b5e16b45804ab995762ae42d58abc9c2b015404f4e0580aa0c2404e4df180aa02726d0d3532b95037606e959484c7099c1314d8d8042146cb44481f842e207c9eb4d8990ca215ca8548d78ed25a32438c6bf0e7e3292437c6ab0635214627585d123161abc23386070f711f4634284ec8ee313f427f86070db91db62b881a32206149c2d096450c064aa23b5d65526611da602b92f528351ac63008571038e568cae9952f242250649ad43278bc20c9a131c26300351896312801a8c834dd4445853b0a16055225fc75d0f6d0d7629785df0ad10aa695092850e0e1ca412d42a389c2385211ac7b108ca1732117c8fb0fa2027a002c235000a08ba12ec7652bad07b60f68fe904fe37c20f6c27b04fa3812055d11900663a149c891132a560254164809302ae1ac49d493b301563dec3b78f830db214048ea85d31efe3de487d8f4f0092377408995771ed24b5422881b521923e02055c0332722444ca95809302ae1ac49d491191d0a025416493b3281a0f4446b9423042e50bc1ae8d891b1e362c6c690b900924ee47158023008a07b40da81b70372028c86482ff067a0c2c18490bd054613fc8ea83ab10de132c85f83ad111a206c25f876d0ed202ac12e41ed85920f440248e2b042e07b485e952d10de223460841ed8dae491c28090bf0ba611c4854811303da5994154463f90e2214409c435d842e0f44164876f0ee21dac9ea83d1059206d40db81b90092028c04f90c905fe0cf41858309007e014c15184ff10de21c4265888d10a2537c1ae80ab28de36846d18d9f1c6a431c1d594b9075a097631f864104b951be26591d5248a430aa17d40d059250bc0da946f0ede028c47d833d21124754842546f91f64202a17d423042e0f449ea5423a1f64034807876f267e405246bd3a900664e44889952b0126055c35891191d0a025416493b321f650341e885a903765964429884d21e6235ca11942f2bd23fe2a17d65910a643ccb785423ab4a54b4803540d9ea640dc3b7903f0db2475427f85012076132c2e990312aee5bdc81353b3a1f63e1c7a58f93247e3f3c3b78fdb0db247547ea82171f8e4ecc9ead4e302714ece0da8049014623ec6f282ff1f660a8cb7c8064a7533a1402753a1a22e50fa193c1bb09a60c9c90388d7000e59b29cdc529292d44c63759130a71b18941125377981e0fcc61653658b824dd29acc7010df6160a9a0c0232da54cfe36c91d4a47f013c91f8f4aa14f17cc2fc85e7214d4a7640486168c57089438086fb0c565b125d0c65d0ca22d9a4f3c65d1745277e4ef89e71742194c5d349e78cda198464c49df8ce619643328b9e8d631ac48898e85006643ec3ab93768983222c00d84c10fa304142a046b18fa227c494e86b113da4cfc4b886650cb2277c4f3862104d21384325533f8d6227b43e8867313e11ac63e889f12a5600cc9c88e850d624b1c4d0462984da18a4112529d8fa227c499f84fe8fa343ec3e88971225644d4a4b47d1a53a277c334865713da279c36c86d70fa14a7638c929d2bca279c36c865d13d91ac60198095069226c436c80932a564e447429119267e13e44eb87e720da1ac41f981e71332036449c533f806602541a389710cee26ea99bc2e9265518263619512882718240e393b90146140420884130a7d4ac635b86b304e2192a957c5712206149ca6c935b25531c7cace529b82be21d2910d4712e29453e00f92ac9e9b4f5427b4bbf8152058c06147bb821e4cea3bdc3190149105e00b87bb237d104e37e85792b0e1732208c5cb0b9e15ecac344098812104420c8413181510462048bc9082e2ee2204c40d082210245df4777862e49ca372c7770dca1dea358cf9707a23d3223dc6b1221111e61af83bb07550e2623d838908f111de1d7914f08ed301e027876f2151105660383fb082a104c5774c07a4422b9420c8c06a443100c2008ae897ff10542018bfea42b0434b3543e587ca0b1a8a2d1451fd9))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae435b86278c4e192a4a5c27d1f0d2126b52870686a3028402983511dc65bea385d2cb26150ede49e894b065a250a078c3b70e16077c078884922dd1d1e1e28746969f1d940a2941c88cb1194b15451d8e22102c1b645038a0602f428e4b47827e460238ec71d077e0e12082c10528ed27a621793bc93c3039c075837b035d23be2ef88ee86973534024834a91df135447749c9837e432249dc36106ca15f4a4f473193ca27242aa8932869735341a5873109e6362a1a5cd4d0de20e3c3a5893b1986023c381839b073a27843258d6109ae0d2c4f49421025e34846718cb9126e24d432c893293d30a446b649e1811e015cabb89e127d601d46b6493b811e0e6c1c7839d1276568c4f4889f294600f403a8d1f025e0a5c6998cc1022633124f4c08f2b460e3c382839d0a7e31a4274919700ea347c09794af198124eea99873113c224ec65f8cc713d20a4466049e98a5e134c378838f0e96023c1ce836128425b542808cb3025e33442e993710e7e32c454b9361021e32ba49dc70307362784325808f0dfe0e6449d8b452daa27a41f38d69061a1ae25a2c2911ab927a6378838f0e96023c1ce94212daa04bc68e8d6b02261cfc35f8ab286971c0c1cd864b0de20e3c3a5808f007a0a5c5ba834b09d127861ce805721a22f0249dd5330e62278449d84f11ae524ee378838f0e96023c1ce94212daa04bc693893b1b312786381839b096e192c26f86f1071e1d2c047852f13c213a46218c450cb2311a4f0c731229e011426f9311115a232c29786f1071e1d2c047839d06be0d94a1096d509fe04bc1a58d2d0e7e2a5c1ae81110a2603ac67c47318e6233ba1a5c4e707360e3c01e84a9052e0d2a49dc73f022624da398c6f10e0a00dc4db80ab21f6024c398891b0b3214aa48dc08f0a011cc638186f119f51be631d852f2e45193e7d5956518790d2e04787030de20e6c1c784e10e960a2e32589de811f0a2c6a6834b0516023c164839b071e0b6469b8b4f12350d2e04782c910ee33ba145c73119de023c4db828b0de21c0c1138635071e1b643a383990dfe1b5c3dc86f905920d8c1b0971b1b3e0afc1a083430cbe13e4b66921113d2195c4f0428b8e6226dc1c786f10db21d1c1cc86ff0dae1ee404782c907360d8c1ce836106be367c69b8cef0516246c665834106960afc69f82d5009e193c22184412e321e2c2cd81a5024e341c08696cd1275246e1b1835f007a094a398d2dd011d193e2458d14811f26dc39886f9011e2d446b2408f811e0e3c37886d90e8e0e6437f87310f72193c0278d9f0df201246658b470e06135c31d891b06920d1c17586351a6e197c13e84f916d22eb43e78ba892372f3c5f98bf109f21f345f3464f811e01246658b470d7a0e6c1cc838f073a364c3278d6521f626dc36c8d9f19de304426b863b115220d4a309719043246bc6ca82ff2ba5193e1f8808f0092332c5a387310e060e6c1c78d930c9e35944db8d85052e34dc13e863b12362cd45d583491689364e1f8808f06c20d7ca0d8343067a20344db8d858dfe1bc436c878c9a2b1bfc378836106be110c220819f0f15344630281c723992d1e398839b07320e3c1ce96ba8fc32da45d887c90fb61f8464a408f811e33bc3988d9b1a9a2d1c6b28cbd050e332a65ec01f2d512d1e5a387310df22d42047c3990e620e6c047831b0142003c04980a30dfe1c0c34684ed0282055c0da95a11a9a0a1c6658d9b1a2234fc6b28301276232f2047c877223e1cc48eb808f113e0a1c6658d9b1aca1cb469b4cbd915230425a8c4e11a752d3e7a48298968f1cc436f4b4586c20d7c5a383ff16a1246e1b0835f169e0d841af83f908162d12398c28712361c0c378839b071e0d8c1b089b719961b5c3698d4d05321d1c398827f1aca32f431a8d15237e1aa49084d1591ae26da65ec035113d268627088f88e631c0c1cd84b70c960e3c378874705321cc44d08d9324211cc61c7839b05321bc43a384b70e06192c37f83990e0a0e7431a952109361e3465e827f261e25bc4b8895f09f2129487b87db223614fc3988d84997b334468a8cbca61f21dc13f84d72c5933861488ce0a5eb00f4b1b491b923626dc36b8d4ca42325bc4b5865312d1246e18e81dd0d7a0e6c1c78cef136e1b4c6cf82870532332c13f891b007a227cb1b8d650c5e497426b882f10421a0439f8d80923734fc18e8d3705ee246a8a2c19b223d364e13f827b1969268601a963691af138446b499993320fcc4d04d1588de345262ac4f31b252bee4ea89d70f86276257cc15b1ef92b0e62a89ea8ceb2b0c5678afb0cea2c62561caf9158619c45664af98cee19cc57c50f792ce19844e850d3a8b60b0a73ece7d02ea05ec7814fe98f8625ca3d1c6950f45397605985c89c6f1d0471b8e5d1c8e05647394e4f8dee14aa71bce371c9e38e271bc17102be38da79dc1651ca53b9e827966720013b9640586e29cfb3cdc0b68fce9cab5b2cb724dad88b611648ba49099dca3dea3bac73713bd1c264bf898912ee26043ba8709131624242d58b9e8eeb1f643e38bf88e1326244bb89870e121dd26aac4590eb1346e2bb85730171339eb48914499b70e9caf74c9fae1e3bea64ecdad04fa39f258bcb1702d205947264b179daa058479d4b0d9c8a54fc76246938eb20282348c6930d222c5a4f3cacb13ce2c42565cb0d1592) (ReplayFast.packedGroup 6 0x4d7a139c51f0b4109b6136827300351fb63f6913e87cf494c05983e689a3134483354d989ba53224edc9db0cda27aaa62c1d525654866a5794c505c238228c1c5c70ebe4862488d18302b624428c1d1831e95531617094c51a9e35daa62c2e905c23a7417094bf89e2413aa5cc4e328fd51ae2e3925289871384262946b098552be17082e5293f09fc13e8feca8f7438492d4feb84fe09f47f5477388161dca8bfc01f22fe4a92a3bc7a9101d51be840863b2179519682c86c3217948761ca921ca8c73f1c0868f30a8bb3bbc027816b1e6d1dce388851d28ba1dca936d26d20c551662779058a85f10fc3c853a9872e0e8c24c4e9790024ea2744cfd71d120b4474b43718e1a0dc2626c45707d1228622688a107a92eee0279463189a2eeaa12c7330e6a203aa11d5210359500e1ca83a5053111d629f81030b990dc61d9837129410f563a8844d07f20f521dac3b5089a0fe423a5215804248528c9c4eb28052ffe5ff919290df2ffca5f47c788ce21ba1c5c7c7071545be166942493ab067c4ea40bf8e2a02fa1d8c3b122dd50663998774a82f014426248dd861e2c02304c4d70c110a8e27382a287870f0c46e4bffaada13f2207c40f17fd32a63e98ca8a6bb15c4a6c50298b6a4d72066c0f5019933562738cd4969f108c5a745c58a161712331c663205135460008d5091d30b44474541382425a0aa06c8652a3947d602a91f499531af4654533982e24ce29f8c6c12cf54f563999640a3e3008c8f8520982b24822460c2d728f5221e4608886a77b167c0d853bb855e44ba2e0c5c103a94d0e2159342a76711a4abe476188c61d8486a82e907dd4ea61a4849ea747116418d515d88c6457228ec3af0a394e462799082a69b5184932927aa6631ca41c3530f801608b28a0c277021201f2448c21704f220623e8c57b0fa1093692892b2847b08f4126801a8ffb450444887fc9ecb3d9484685db211d45de1ca9176a2734e5c2b54af59cb2390c0b28eba95df2bd41f9840b15dd2b46568970715a943862b885250a3e44f2867c6ef2e71231e2b596c9118d0c1e18390e09def4d0c9854e478d96417a71fcef71c7e05cc0bb816f1c8d3cee13891510d653a6eaa2912b01d51e3e21f878e921f0c1469b48c3862a4aca3d2c3c7219d0e2e2d5890f11861e941c59458992f325c79d8e9a8f1f16743c74ef79dee38fc71c817d1ce53c6e3ad87929d4b44e42ac856517b539ae3448fa29c7f39ac78d8e3f1d4939ae77b8e6aa61715f49dd445b88b6116405146e58dca51741b644758fbe0cb423a52f18e361c6425652d98b3a44b2037c3c7062601bc0964b4788562d1a100c20123b90d161e0834509314b46227847497f30ee42188498968f0abc5a34b0d961a05845fc52b3a69a02923fec3b10ff94716a0b84eca35f1d7c27651a38ebe02ca138c6b304e21ada71fc17102ee38fa89ed3b527e1446e8b3801a99cf01140888068973f2e7c47048e399ce3a544718e86a1ef0ffc5684bcb817a11da5e4cbc91795438634391bf2e1a435492050cf84ca1192481d10322464a5c4814521a206148495050718aea1d5c2d24d8b838e08324ebcc8d191e1f6c61449d58c22552a0b0c1611b1526a64eb89d50fb626a26c6c7bf1021344eab9851f0a4a56a402884e3006215d46cc92b3279e1c1a484d1072b1612d20b0c17b02c22422152c63b18e505860b681611e963634a10808f1bba344c152435d8e7e0d72812c64d229a09cc0504d8d82c236347bc4d9fa4e24e8a6ccc7390e6e130a6cac73f0bbe15b26c9c7870db9363664b8d8b02da05847a595cd0d623da4a848f7e9b1713c40b08f70992f05ec484c089121130be64a8c970fb630ba321c6432ca12fee8be943497f33cbc0b48eea817f02fc1b740d9877a03625fbc443101a013a5e4cbf717921f0c5e34bf78f9e1f245fb4bcb97f62f2c3ed8bf8864b09ec1924d85adfa039a6bfc03b0a4e2eda6b6c2e901bd35ae2b886031afe167a658c2e7043a32c48d14d6987720f0412c4d65834e4cda61ec2cb1879358626e90e09abb1d5c8e24d3f873e0e4414c45c58b8a409269bd441037e005404e4d3381523632690d1b92842519468fc00f067a0282385c4e10e153456b7d83549a0f144cabd4d01806253aa67dc18923c5338e90b85352cc13346aac8e76998f04c4a4b4cc58e524b42344c26706fb4b7473b4267998e099cad38cc484cf0b241678f9305b6013c16c8f87198e379418e8cd11f660df4343826686fb44f401e96432a224692133cd291a5600f434483df043a590c8d2825b0532433c1be826304ce1c1c28684c8998f0b3c7c982db009e0b647c383df1a5234ac1648cc5007a4a846638de519a23ecc27094ab0a0a141c28484c323a213b448a8f6a99a3007cb5491c71fb1331e6948d2b054933162788fbc87bf1a2c1ef92d8998709fca1a49d18c762742290c0b10a41330629a84c88a4300e40d2837b0a4203b265fc84d027132e62bc84ec9967358c18d4b1d89f22752585cb0b163a1f545834b0b8f9e1f9c5854cb1a5e2096a657c50709d9310e369927c96ef358c0ea4645873e075448544c797a2498c5bb405b80b619142634c3d860253d25f9c30120e12fc6a7990ea97cf13b43ab8582979f0c4c0954bc1891a203a5d6c5990b26167490b4bab90ee340488f4b758a4a560a5b4c1d508d2)) (q (ReplayFast.packedGroup 6 0x220426888b92b5a031446e86df131a1934b1990c2917338bc9e093570c464adca964881896e350427a8dd32b5a031446e8f3f0dbe1934b194819821e17dcab692012ac913462f288b9273d0a7e89082159a8213bc2688bab20b213446a09647042a13446a0829f223e539c17481ac853f12dc26886cf042a0b8c27794e705923e448064215842a13442778d411756416210ac4ef1ef612dc26882e309de350410a829f054349bc7158f37271e42f214fc4b70d9e0b8c6a088812a32055c79b80a9206e38ac022802104fe436440c81e1053e0a84448d313105d22066a08e2b1e6e013c81b8953266d0856277900d096e134418e84ef03da0b8c448888105d2278c01480a9042a42f49c78e2a842b1a1ca9e8215103238aa4f1cd411b9e3fcc7974881896e0c740f686cf05c6013c9f88880912313bcb188029015240dc4488e2a89a31344277964b13c63fc482c8bf31ef53fc687d900c97e721dca039037052220c40cd8157096e3fc46c7804f0d9e4c7c85e946f17e53fc67f883d12642401480585dd24aa22e645c94c8a80f0b9c80649e389de3dec268804909de4164b2584d109de02a443b82c91062066c0ab8037009e0dac854827b13c622d4a6485dd264242e2268c03709de350426894e121f650440278f7b1c563cdc81b900d008a501a268c4ef1ef613bc26890372c6202a4715905900422244806968f009e058c99bc3d121b1134601b84ef2c9602a47159059266e013c0b184d123ae4032b25c4ef2c63350479b44d184f2134416b9630ac8f508c88f56458d824172b20d1452ce54cde0cd9336a61f18bc9e052b5805205f416b836b261e0b5c1b592b4ac6b1c9ca4b563186d6278c414562d87220dfab15d14529a34b0cb3954c3835a024a002c4d1105220bc413886310fe208445380049a83444c6a05407804223a26a0c4cf280e0124a0384ef09ea12dc943862f21f650446a08876a80f13bc88c961f280e416425b82e3215217dca68961ca80f13bc82c84b709de44641718e2b1fe642a295dc87f29853e4613d92bb1f220cc295dc6cf10f621fc43688bb2c3a40bc7c892ba9a830b2481b8531a01a38ac02285311a814fc643e917d201a4ccc7154881aa524032412cc11280e4fc2298c82910c64d02227c3d127cd0d66173821d04ba13b2023c2d7009d0016367827b298619ec0028681066e0cc4397863d06b21c341d9836f089e11cc4408883104a240402394a10a6212f2b11d0b90bba42a2b0fc6cf20b1582e09d88bca9a3447ca738157059245029e3c11917fb5a049e346c99c661b24713483f808a0084086883f03c10c7e18f8bfca81f1b54a074e51a9a223642be81cf1ca1450645e885f117621fc8a0483f907e4ceab04d1a511a6483aaf7c17708da4982af5c4ef215157a60868e44ab970f4449255ad8092539ca8780c49aaf355c86852db87a24b6a364c5f71c12374c364846d09ee4804b0555ab85d2013aad2c46d2c15567e2f29670ab3b54fc82f8471009d565601593ad2226012c902831b265a0e4c1358bcf00f9561e414806d0005560e6d68344aafb00a4474557b8092447cb1c94e6a28300ac025920523820bfc0da8331228207aaab6c4cd2c39340e0058d02aad70c34a855567a8ae46d28c2d49727364612ab2c46d2c95557667a8e32aab333d485e52ad80464ab2aa5c36b0a36043c0015541ac620eac0919684aa7f11b4b0f553d862a0b02878d45521e213b220fc2d706d61dbc20f553382ee057c6ec54f385d65b72462c8c50ba153760b18f4aa79313cc7e742e389e20b8c73b4e758a5e39d29a3c5ef1fa52fce1668bf29a175d0c685426d84da192a8b7c191016e4d1a476c4cd0bba3d3498845698ca615a212ec25d05890b8e17188ed00923792476c8ed10ee447c164950f22de470490281b505fe3acc88994dd29e64f2209ac3d1026953ce7a581a702ae48fc09a8f02a79321dca878f92a6f3012c9e49378a2df0b8c6f24135815204d27c8c2ff24092636a738571132e4812476c4f511da23747d98fa329e63f6436f864d2b3d23b601b911f131a4e9c0d38f4b1f663e8c7c98fd90d92013c8b7886d11da581a4f1c06d10c64ad24c6cfb31f2213d4a99966306021b2436f863b131a5a7c4f1553389de3f427c8c4ef1f21547694b84b1095e18c4876527fa1a2005c93f92c2aa1f0ba4961550b8e6e5b02a42c2ef01bd0b8ea42951d2a1e3ecc02e84f51d664f0431793331052218ca8582c905c64d047c9550b808a542aa96c4e9287d542e7e393f72a5a20fca85552d806e008c99593f701be54dc0ab8f03009e3d2c05481112e695476a8e9484a6d713a49b5551daa1e43ec7c35513a6ce4aca1a8c2ed061a0d42a87d50f1f4554462b9851f29514fe62b893f8aa1f13c473b8fb3008a017427a950f2ad609fc9e088af0c5e20849f8550f9f663acc02e807509ea34ac7ec84e91f8e4dac8ca950ea1b3008492a90d92471543e78195091fa9542e78195ab1f8d53fe92a923522dd53ce3648fd8a9df17a426d84f6a9d7095c12a821f0e521c1aa71c0af0076006a929c1812ab9231e26a85d50a5e146c08888c6870b1ca41dd838483bf09a48a841db8d965a4a0ecc1d903c6077c0ed8a08a47716048ff513f8e4a48ea214d3ed08525822064c7c90f9e27c2062d11f2c6a21da001c0c900060312833c0af1c22) (q (ReplayFast.packedGroup 6 0x1794acf94c91cc222f4a8d885f1c9256947644403842a000494b80050e5e078426780ef03ae01d425b8cf31dae23b473084d1080523b62bb819309da1a0c8fe90ed016e14449ba814e880739241f6c1a50a4e41c429041e1800a23b474e8005042a15c48e882f900024a5c3e884cf01de075c03a84f503c25ac41f68403133a055c7648e951cc2013cb0e83d1059a582a201c1d70f1a1b8cace849f186a305c5e28403009d0786002821500024a5c07781d700ea13d44ca81a9133a56744a081e0933b15c49fc86030e724d3c2d049958fa215c48e881cf239246dc051878d269e548c18c85a5016e0fa462848ed800a3a7407781d700ea08544838001252e23b43e884cf000a33cc76f8e610a4217ec23981db1c9222f40ac885f03e6043c76449078ae24fe430187870e72485a476c571039e064c8db8795016e548a472c58127e91cf63d988e48e5f1b3c74e429b8092012c017821d104a589c8e3801b028e48da077c215096e0b8c27a873d099a0a6c02e8e9301dd0a6e148829b096e0b8c00080050e5d233634391ac907f1dbc027472f9b7633cc98f46cba2fa48e214dc00505363b72077c0051d9236ec72480452a124a0c76b80ef104d0a6e25b82e3042a0a6c02480050d8236ec02294fb0f2e34443978ed6853713d436f8215000212dc41f86cb005e012cb19969f0c8e193414d911b22ea1c041d288f3037e02e241fc6c1099e00040028c11052222346798e9d116e5aa427b80210ba6240c72446cb800a36ea2fac0111329145612d940308f1000600284f100023a1a285c5190a2a23320f7c50b0a75000600084cf2666209c45394370a5a45f445b804509e20014476883f09de17d40f78ed127f23b7a2fac6cb0be923b6000872d09e222e60028edc914319e42a38c6c911f242494848818d821b3c74f400189de0002183d0d12192005c02a81bf038a0c1a000c4f1000a00040248dba846315dc8e8400189e2001474e84f1000a3b442788005107e36ec44080012c2a238a000c4f1000a33cc148827b0d9e13d425b80011dae15c48e882f726ae4d3c34191b126e618d46b58719120e3b7a000c4cf0bba23b429784f70012000445a88b3116e218c45388ab046212ec31786532c4246c2440c6cf107e13c400284f5096e1b7c76e863b187a3a544408ed70ae2483432396329103133c2ee8f4d264d20fe278873c856f236415b9174904b012cb50473d800a3b22397c8ed1d911b266e9804f008637f235bc011280114c62bb89d486b70dac0bc8002866b5adc91442a187f2228214fc7290a55098600b82fd2a7908560028ff683df3b249888ed683c7566c62c4005899e001206bc4e92a39001606b93870009078624f86e315e5035e06b90fb03c2133c10a84ef01ae350425b94f925160b8c79b90592c3e013c9cc94e702de42e416485e5228213da0f0c0d721f6133c10a84ef01ae350425b928b23660b8c1508f371c564164b0f804f206e0114997827f059a4aec41741b9816e055206bc4cf01ad06de3da86b681af035c02480d709de12dc27a941110ee0b2481b930f0a61035e25b800509de035c27a961f2af6585446e946f0dbe1cf206bc4ef1c56001427784b723660b8c0f6961f294a42a2002c00521f600140db80d7042a35047a78eef005209f4999941110523d4ca238863042e013c1b582d1045906de06b800500923772002c00501ae3d7206fc571236a4d3a06bc1b7009206e40db80d703ae085427a84b701be5574820938f21864d5c87d94111c764f0206fc21501ae06e40ac81b709ea12dc06f80a921f6504486890c91bea37f4a23803f036a00a410b92db009d06e60db80d7042a35040dc80491ba506e60eb8d4109ea43eca088cf51e1a3c44a238f3f2666013c864882902ba0f440da8cbe836f035c0eb8291000a08546a08f171a9e06dc8298d3120b6539c025911f131a4eb49ab93b90142069c80d82f52b2a44bc14292d30d4a013c1e8895d133a19744cf41b79a82001478b80d709ea12dc70480df907e144ca9640d7842a12dc89082e2800b12dc14f82e3042a350427a81ef00ba01140029539009e11b4367827f278218bc41280df021a07840b7882f104e20b443f8821114e474c19a867b0d0250dc0f981e904c21cbc29685d30bca06d406b93ff1efd037e7778f3f1a1254e4027807505c613d4937936b1e22567c79e4005806e07bc022805d096e0a7c17182151a8213d4367827f278218bc0db804f1ada037c164800503c220a4417917d109a218c43f88b7066e53240f192bd1e9e4d047a94005800a3c320dbc27f0d9e011423681b703c220a4417886310fe208446083350cf61a047a78d3904c2035a0dbc6c91e19035e02281e122fa22dca648827114e50dc414884d021a09fc0548159107e436440a835b257a06e40db80d70766223a364c2d7000907be25b829f05c608546a081ef110254e40278eef1ef21b3c364488183de12dc14f82e3042a1b3c7a7827b1ef255b440cc8bb10fe54a4a0f804e8d9317dcab68333a40256920f7c29f096e0b8c10a88812a72013c236815d0d9e07bc26886c9103242bc025898d01420ccc81846c9896e0a7c171821500ea220418e9539009e11b40ae81ef09a2350427a8ccd1c5e4dac36441ef8d9e35046e98f310bee55b445e885f2b3207ba440c4b7053e0b8c18e821509ea) (ReplayFast.packedGroup 6 0x25546468c4b0cee2e5a61dc4e3006252e461d8d3a981304c46044ca7a13613c476b4c93a41613b2648c129126910366d6840c98bb1e1c94b803d091e2754a4586110aea15cc93888172542087c62dd5452256096261dd4fd098130e68e094e7275e4e1c11b81d480e301c48e84c378eae302e3c9912d25292bb63ab9277225a525a4ebd2d313bd1f263e08c8f08ba1f243e1891319191d567b584c888bb1f04648845d0eaa275a429c02310a51f263e087c913af50c44eb48e998163f5c75546c58d8a30e472546c582c23b4c0b28e62897f12fc8d787b68bc71b142f1879b0d39214e1b582d111d20f440b1925510a6354442747d5852a26744b645fb9d4a17ea07cc0f915da30dc3f387d5194930de57680f9186e1f346194c399e7205a47784c2f98b231743e18c5a985b26443f1d005277d1f7e3ef87e2836f0c640db4c2ba1ae5a9a60fc6c32c0d30662b9916e8853064c214491181122442605c3f11d110f9637e83e48a8700442a14307a5d20c1a604c739227d0976275825c918707744614ae589aa2b92281c5490a0527ce1cd89f298033d2498f4ba389e23fda58fc6872a792c5e21b8e9687631c541d845378af214da588c6a30da61aac8c180a2855300f415449e180722782372c7110dc90f9637983e495df17dc8354ae9a1ae47ca461d63f11851ff61ff87fc95cf00d46584ae58042339a281c7150a052b7e2528d0093e70e9466d45f5a966434a209d4a3082514de05a853686430e5c1d38298863f0c8418f8b64853f17d406a829e93e30b8c7d649bbad4a4dba11bc04b013e358c0178395075203dc95f82372555262e2fa8c6a9313261c4c487c31315150e286854293632c444dd49a986e6110a459c8b307ce3cea2a1c1050a851f9639f8c388bf728fc7ad8bd88bdf27cc2f785fb2e223eea3f1c32b20bd1f6e3ed87e30fbe1f944f847e3935e1f5c4d8425186e6090412892c08fbb26a43ed87dd0fc527ce80e8ea71f8125e692196cd21ea1f9c4f945fb8bce17647dc45ef8bf617bc2f18fcc92ef2c5c73281611de51f266488c8f0f9230a220cc3fd009d1036017849923ba5772202c3fd20c51006202841887ef0fdc206840113350fde4bb83f712f126ce55f8adf065a2b524d6c02f051a0ef403e47d3936626b43f287d313e526b64f587cf13dd1f6e4f689eb0fb626b24bad21d2e050fee1fd89748fd3215400d47e38fc61fa461c49d793ae2b9464987e518592b963ef87dd0fae30aa4facaef15ca2ba41fc8ae6819327d406490ff135d2c6e4b88fe912dd2c665d88ba317312c2623483e695ef2c2457b8b1f16352bc64c88af0962326e43e189bc8ef707343bd4b0f985e3e3464987c91855158e39c856295e3263c8364ae3815e4c0c0a9498fad9a27d2203d303035d0fee20383fb28e9101e4c784071335278e4f19377183d278e4f1840b07fe30524f1cc0107f230224eec6690cca2e624d9c9ad135e1f2c4d949db93c626664ed86730cd227724c8c99113320fe4205898e829f4c0c0a74ad3882a2b8c87b8ad295db03e48948c8d0f9e30a2564cac915da19cc5874aed963219a4588480d95da2b741fa8af0881f42ec406840f18160fec60c464f9f56193c6538ca90fae30ea86cd493299e476a85dc46b224a203280ed0bb268d402e6639275292d40163b283e89fe318544b34d5190d221046a84fef9fde2d924aad19b0bae25524bac97512ee0fcc4bc4bfb97f620da7f7cb9b0f922e727f2c73f12dd3f7e35484c890cf012c024927910ce2dda7c8c6cf09b258725bbcb77013d3d4e75c873f1d853d3601691889e5f043c2b54e7f8c521322460c393093104064608e7f1fde0b547ef404d805a040402648c191825c82788c3950e321d2a723c6cf1c8d342e16e804e91830b4c16e901c80b7138c964929900b6439a433c04b1ac60e5407b8293255500a610b82d106d600a468540c780520dac4608867018d2c1e39f8b069d3f098c1494c478a5e311a6f6c471241136a62f395fa9b430d941af839d071e451a6b5c1050a8135060df92529a730f740d94d098fa243c265fd3f5096932ce26a927a98db4974629d265254930f605c8758932b265413d8da88f671ecc3d48616982f4d642764bfd80da218c95a4bf3a50e00cc04c926327852f162ed9670862f5854a739205275e23ac18b937905e92c2e8d9940d1ee12b0e561867318a52bce2ea852f170d2b362f6811314d9037610f803923ea5a9412c80dd01a203545fe4ac9959a2b243328ace93c725b44b4866512dd26764ce8e0104f637b24cfc01b0a1e02e22e6c7ad0c0e17324cec27f04fa3f924cac27f193922e6af3949691670e7c8a89160914341c49424881a38e40da3d2d64324a2534a397d33527e9134610787a50425133e10782130f4a0d4a266c0e104b10f860568da0842b05d40b68f36800313c400041e187c24fd4aec40ef99660282002cb0b15e100060f080ef03ae001427a800119ea3b72000c1e1000a22040f0821501de075c03a8001000a13d42678ec9099a55b445d88b311ea20844538e9d19e612dc36f863b264e581c98c8ed71d2a15c4870920d233a191c31788a0899f078445c44038a4e49c49e984ec83c307840248001042a03bc0eb8075000a13d425b8cf301af00f406b41e1800a3a7410a80050e5e078426780ef08064b0c0278ed71d2a)))) (q (q (ReplayFast.packedGroup 6 0x22ec45e887f10be2c2c7f98eb2961742a47e394d708da06d4aed4adf82522a844cf89dd9ba6389c0878de4933f518c7f9856982223c0a23dc073097611ec2b4497fa6564f2ca4b44d989b2137471345d78bba175c854447b88f60ab22b4c4ef217d12ee2b484bb136e30ec322d5730a3e138c8c787251a2636648ff44bb897601cc3228e771b763fcc76448ed80ae5684b45967512291f562ee85e51f8d12ee0398569136e01ec3228dbb1dbe33cc367827f09ba184476485dd29922e5c45b829522fa240c25d464589e201ca2b4cba300e512ee6dd8ec919863922206c6e91c9d0ab602b80372366451488c8877283623ec17a82b103860ab44cf84ec84c34a5ca9c8057006e227c86b926f05ce08749fb953700362b9c1ac88550c62482c2648649016a4b4c322416baa0a470a08dd375045d031e3fd89da80e701ec08d80c702d609840838073212241d4753852f2b5a272c36190a080e7185483a90910a5e3ef42f09001006e26dc6bc8ea704f6134c63a8b8718821b0c03990a1223e539c97c963910cd098603d90a30236031c0b590011f7a388413c9091255a178483a82611c423ef484881130bc24004011827909be01ac414882d10c6474c206910327ee1c8c31782c91ee24f5cb0c95ab205510367108fbd2122044c800827909be01ac41691d31052213414a85e1136e35e4795812919b656949cf8a270d86013c7b890a10f0e2dd404242619c423ef484881130c2a015c14a8adf09be2dc451382611726129474b90cd09924a7c5c242618c5e2774b5c949682d73ef40b5810720ea424426982612a72418cb9593871ee1098608390751f7a424429785e1006e185402594e72a423aac831846d081a309a0cac505282d05ae7de8e2104fe42442f0811309be01ac414882d00da474c0b590972a72418cad296191e561c8c7b8416b82d63cacb3795ef20c505ae08980210a364cecad28f712516013a063c11b00f605ac4188d5329f24a040ab819b1e563dc402d909720c602a483a8195200200dc13d8bfd11522324848852f0baa146c26984bb0ad2031a0cacd531e5653e47b880a91062066c8319281212e21dc173909120563bc49c294de82d7046c03d8e2102d6400413c826120ea424403288b1010e2b940ca4261a242425c710900104f20a5484885d511f6447c0fc896682d701ec08d8e212146098483a816b1d2631b20b5c16b10ed065688c8f2a82d7425c83a82e72056388426b827f2d1e418c16480371616209c91c806b004204247958195250e2fcc127816b2dce3dc2130d12108f5046e03d811b11da09843ea90751d7e3ef480082d904f613cc84b90911da6178429784d326e23dc49be8f2b02da2cbc0c989448fab098483a8fbd1c4232c4848426199ce392c8008e2104f23afc16c82950faa255c36182f704c24282476c11b214601ec5e18e2118ba425c4bf8ed311d92cbe83182fd06d62cbca6d8bbc91db25fc83a90910a5e23b25e1c07b2146046c62e909712fe41d475f900104f2424403292cf196525fe83090011c4209e475f82d9052a42444bf8f2b114a149c0cc8f712916418c17e8167157d25fe3088bfb02f2058402787872b6d23b675f900105b225fc4e582f70d865854850411b9d7e26dc6bc807b17863ef467392971de641d479c8e212122178429784d326e23dc408d86c321420a6c476951b17ba418cafc8f2b0c835694012947910b1046e08d95711395046e02590911f7a00f44db8d790c823cac4828d7f0236048cb5993488c8305b408789cb2e6635ac29d85410c82283c10e86fd0742064c1f44f39a29e4242779cebf1f7a26dc72590911c42137c13f9225105a23ec8e981b5244605b40ad8f2b1ee2149c5744ce797d63afa636cc6d1e552f0e75f90a300f6317484b8ce7178531b6a849090978741d46bc89b70c22240c79580251786418c16d817918da38848488ef128f222a2778cd79264e30048504ce79af226dc30889031e563afc5e1909120c60b6c0bc8bfb1c9638825fdc27f17f64a9262ec4f31d7d131e27484c688f75a3c01e91b32232015c88f8877283623ec6b194cd03ee070c62e823f0036222c05c84c90dfa11ec8f24c5d998e402c8f2922d0f7d2f0e5e1848f0c225af462e489184fe2244a1a40ed9116339c0764ed3aae214ec74b91b09d5755c42a09497047e0412753d5710a763a96a4b8e978dde58ea6f8c1bf1be1336e14a899d19b5228694b94970c6249c401b81a322224c1c4504cdb8252336c5164adf852a26745cb405baae656a443b929900b62b7a6d6cdad04013a262a88ab29cc7012c03e4e4baae6147c271918f0e4a344c14390d723fe30ea02dc24700b5386ea0493269aa30914927440588821012680c1130bc215aa673d13701c9336eb3484171b9532c6956914f1d01105e08796691c35098613092f924520c5420b42618d0e32c413092f899631a1c97c8315249a005c02980a32c0a46fa654c04b00fd329e08188249897311454a85671901150e00c854280f7416c84d8c4b194e448403d44c7898e23e2321d1fd0c85312e653909b1faa312c7178ff3215d312e7ea8001210a4b3427790b926fe54e48578f3d20d217dc199c3331f21255647c943f1a76188495b4677a1ae015c01b807511f250fca3f8d3b279e1c9444584c10a0a14f431a824b09460e54a8e874b0c2a) (ReplayFast.packedGroup 6 0x4ba4472941b11f60e541c984911d2a3a1c17f88c309ca132447886370c921e6ca7a86fb1dbe0b2416888f30c22013c0cf8cda928313c4a5184dd21ae015c76e8e7719ce3b2436085f709ee22ec45b88bd11ea45f4455885f00d6198c34c82ff121606d40e781eb1cc225040ac90ab1c91326676e8e871cee339c7648c6f8d8235842fb94869807222c637853c873f440c1cf965492ff00f4974929721ae015c44596a524e213b434686fd0a7a040c47d48e5807a4ba486b80571e3a408ca0d88fb072a0e4c14488c30992128c969942d2212006c27680dd1a35230e2e2903c8fdb13c476847d58c0a15c487093b5227a56bc2cf8535033e1e342e593db039207d43f68a868ac716942b192708c871f5432185f71fa922e627284f6902b02a40b1836b1029190e3ea90ae8bbb13c4272cec90bba3b5a1c0c45f0fc5034601b809325f249e4a9080d1003602e46c38ea4847b4a84272418990ee23ac17a40eda50a4a84294864327e90346112938d1171033607680d1019a03544bf40ed847a4d4c99580e3292d026602b90d70ef60624a7188e501323264a3682252d42330c9394099806e062404c877b180644440768395020614a446183812c012fce01b888b0a7a006c2828bf29ab31c7c9514c978b0a325c71e4d53aad25552698cfa30226414a5cbcb971726044477a4d139a7e4cb267dc64f20bd223e0df92a71a8257b48024309806e024c47d805721a2504487d9029027a0c2400d47638ec6223a673cbeb1ced15a6a3181130ad1336e22083bd0425300e01d91110a4614f2184c057283623ec18481cb1805330e057803b26124fd48714cb382621a32658c223058131d62918d58980300ec9c44beb82263b22315d41b06124da497488fb2946015c01b90fb2232447c315801b10aa361c26492eb292d2f0e3ab92d92266525a0a7c1b5029d0f6e1ed811895db52ec275804291e74da4aa9941a911f1d9427642b78096560c6d6807c8347012c0e782b71e99047e16d8ebe80e323cc44786e3023e451436f81a300e123ce479811f228a2e8a0d1c48f0f0e18440258c0119620282038c48f033e1e1c30895b718ea01c40d148f3823e451475f888f0dbe012c08f888f0dc6123c5f5819f0f0e522c30880a104265ae48cc41a383460bdc408871d0895047e44786df111e23cc371811f009600c404780a123821a940e184ed1a36006c57688f3250230046bc84f119e63002576d1c1038649e4b0a94290c2208949c686f52362436c2418bad0425047e308811f03322f0c63a48f3911e1b7cb0a888f0dc62bb417c8233160623cc44481b1127d23ce44786e315da23cc5d1906295db470402580a110622bb4a6881f703f23004658c733233123ceb0a811f1aa623cc17c8ba3264241848e093752c2a50a4119912f24f2223c371804b006242446588d79180132c6149932307920eec20783fd23d21ffc1128a8718f7361c00d4c758a4e5aaa142c02f050a01f25a6c76f20b12b0616d804e86ff0e1caa1837f07721bac6c64647969a2b04323969f0df6513c8f540c186d605e40604c6d8036312e38082249877000475a4b0397ba2c0a60cc48310212f0e3ff950c93db32644458914911f223c82789ed00b652024f6cc3b111f41844479281178523fe39f8ec8911f23fc44786d1178645144f64bc39616223e47f86cd212200c447f87c1111d2ef662585531d1127b63e08791009e00048fd89ec88fb121c23e83aa8fd31314a7e87e8873f0e7c97549c3830a083a47fd32100f51a9e34386a711fd1c8e0548c648cef24d44e585550a9227ac89589c289b718ec2978c7a84c34414197407b80f601cc8278c5d18ea3e8c636905304c23d7469891131e2d0986039807b20be0d2c8278c5d18ea3e8c6368cb11c1200048239053022617946a78723032215dc78b8129177a13b426d94970b4a41c4311801d0f0e1c1c31a82611831136e6a7834b16ea3e8c8298113209e136c00090472c8a19dc27b88b722fa22ac5e1806a99630004083904698eb4484636d459209d31760398c41a902413a61dd04f184f00048234bf3847e525a5e1c4cb0a2612942b7866d15552ef62d18a090f0e05bc02748e5acde00dc0c480af19f63aa4b5288e526bd2e5e0898b928ed706943b54b939f3a380c0868f1496e300c4881937d0a4e06340579362898f18444528187037e5104105820f092a44ea25dc4d7286d068e17b915d088d01ce03d80730346131c25d8b0b250200043ea833310333fe4000907d25020b8c367827b10323e42199c00120fa4a0417195392226013c1998f20898f068c03984bb0d9e2c2c0008e1909ba09fc2638b2f85c63fcc83e44c7833a4cac16484c6961700044cfc4f11d69228600090808977068c039847b800201e20d1c107097611ec039807b22421f5436781a28e4f4c54341857723a254e494b91ff21da30620d1c9b7006e136486b80570e4e389c6f28f91117622f4410885f133e068c88185270c5e2284888945f263a13224cfcde51c4e04a46e995a5021e013ca9c829528be28b2393c05721ae00dc26c84f7116e45f4585945f00d604244cf81a32206149cb7f80e92262444439387070c421322585c4d9133e2b7e29388a0933f09fc4cf806a88f712ec03d807308f61b3c30a85d715be0a54a2f8b9695bf3ca42eb861515be59bc027827f29b2)) (q (ReplayFast.packedGroup 6 0xc4271805126fe56a41f9c3f3212511ee23d810700390b2e13d82ca89b3012400e42738a7a171413944378042487c03543f39a761fa48848e66862300d4173821d06210f8e0868f1e8623215400d416b826214ac3468cae813310dc17c40798d0e53a200ec09902d6026400e8079062200048908b2e8623000404c899e80f3000404c807885234b4c276409981320a4400e90d706220f8c8908de51c4e17dc1f99539009e3e4445e885f2b4a374c3b68ade87e7026418883e32242379401b8e27003a0c746fa86cf28be3e4445d887f2a52013c6b680c487c7026479442cb842e0b2c43543118132526a066c87316ed026600e829121ae139404c912109b2033418883e30c862b7c27b8569116e45f4933431189ca0264613829121ae033439383112a724b1c94b9121003a0c7427a876d2a4615a4094853527f21b8c36788e5247e2992066c4e501320c4400e831d0189026600e831109ca0fcc28685dd07c600dc02b8291063a13d426e89ed09b213dc45b917d0bc6185413f806b0ad20264b37804f019a4b1c4b38299078230dc4f145e380ae435cb67911f283621dc1ca94cd17e63f7c4e945dd863a00dc476450d803a0fcc272831d09ea0ab413f82950bc50fce86b801d0522528c2f484d90bba1f441f985690d9e09fca41850c8bbb13942f484d929460c4400e831d09ea1b7c367827f0a1a22d445d88b7117a213443f917d10be01ac2b495912cde013c4a9896d1a26242c0da85dd23f21fb22eec5dd066e1a2416685f1206d17a627294a30622007418e84d904fe1b3c28688b722fa01ac0c485688bbb079c7e385e91f9d14363ea8fc729de3f3a272c05706220074148881507c6139404f941b168e30c45d1850d0d5215a464844e5803a20541f190d705220c746138ba30bba00f4a8e89ed099609fc62e8d3f193213c476484e51c924f7427b4c5d85223174a0d86a9807a4a5c02b90d70d521a9426484ed11165a949384c5d84fe00f41f1831d09ea31743e08909175e13c447f4c998a4e06649e345dd9746007440a83e306220c7427a88e305ee09fc14a8c6f0dc618442ee8b3098df0c7447182f704fe0a5459b4815862200741488c2718622e8c94b8814987738dc0d5891898630c7447182f704fe4b92613c01d28360c445a3c057063a13d46b1932d0dbe1b3c13f896c917322e408981111e0922e6799810d1f91175e8da90e089bb588c2eb85e9215d0c4618891d709b921569fb953710a9137600e831d052a13723ead4a52bd5137613f84dc8bc7190c7f844dd863a13d4367805712da4be436f4311803a13c413f84dd0d9e33cc1488ba32c4a3b24a528e770622178c45c4311a83643842b893b50c0a34443ea83110b3e1e0c3dc45e39dae0c7427a86df0bc63b72368c31d04fe56222f1c5e300e50f8e18e84f50d7a1b44039426f837e494c0c083e304dd2c2e04f800f28252bbe0ad8ddc95d309949594a71839e23ea1edc3db24a5273e3c1913c869b5a5c58a941d069925fe4bf8e0f1bc605746ed497f939e54cc6f0494189e638aa479cfe31b4e058c6d246b78aee06449d386b70b45230e0b78da891430c2ca1347ed9e9648fc09c46a180ae23ec5bb81031cfe4afa0edcd652585007600e8e09003a1fb446188a1184e00dc86b91b90696076c94b95390e4e34c47d18f5d0d42416c56f90411e2d1a8601b90d700ae46e49ab95230eda14d409484c927f21a8472388e483b700dc26e90d7237213d41a58d311fda3e8c8298d610bee45f445b84f703b61af4723807b27f2180c2b88ce291871fb400e88a1118654e401b91b909ea1b7cb2289410eda15a40948fa311e6414a4a0c6df00f61f0448484bf0c36127c07c48f391ca17dc61848e5893e567453848c3806e46e426e8d3120ba3fb47d18c6f20a5228600e9458902b435c02b93572836548c3568cc08fdb0074a404539833e56ba0b5c0011c3100760b584ef003a38ac29c90fb0fda00dca42839f224204a46e988a1102a37d2450c037290a013a40ac36b2322389a3f6d1211bc914e60b584ef003a444c715450d807a4a5c86b80570a4e440c574863124e2100c8ff85390a1a31d40ea935328e203aa0b5c01d293501060c6816a803b13bc020801d0fda00dc40a88a1290a013c0008f21270e3da4a0890d121f6409c01f957d1ff12056000911321011fb6a80801c8f4309f451643f398ea03b200ec04109de0074a0884f510ee00dc87d82ef009e0fcc8909113274e0b8c0008f21204e3fe47b486c1a3e24bf447343f390ee0bbc02790fb282242048069037008a55648d991191ef655f479b439f870e1494b1a401d808213bc47d941b10ee43ec88f82ef06762d1c19c839f2242444c0948569009e249c48e892512960fe41f984711272248c00e8386873f447c0ab88fb21f606d431590a9201a0e7c7e7469d80460084786469984fa2052020c4f10081198e0888f4080830104a808c3a8bcb0dac51a44a38a4e15dc0c68d7f247a47449a2439f84fa2bba020c04116150a06978874483e301942979138808313bc3f684f10696250476e86c11dae13741a588c31cee179427b85e3117a217c45b88ab22fa22ec47a8cf119da015c7648c9919ce00f44bf806b09920a0433184a30d3a006c3d0869905fe242c0da839f244607c4724816f25a2010499748c39dba1b0476b80571e3a) (q (ReplayFast.packedGroup 6 0x333e8a29411009e333c69a4fbb89e642fa740c96712de155c2a6856512c62594adc891c82cb04440b28e809f734d3c92d4fb7802212cc07f4e818a363a027d6c6ef2d853e6e0388ba29ee3486c98a4f2991fe1b343404de7832e50e25e9c50725712f365e68a390aaa2f4a55bcf291f9d27de6f381111e0d23463518f570b92433c282935a86bb134c1ae41e582263dc47b641d983b227dc0f28ab6800717b428d8171105220b4468806d23a61624001840b24c13e46af3816a9f1b13cc77041e58212079c0f24e118aee06340578e11127e47745fc8c6b05f93dd63668e349ee717e42f68e2c9ee320b48e995ee9edb137c9334f6384f6255a6ccc4fd1b3213fa7adc53b2e665bfa626cf15194d00b60168123079201f2592c927134e15244d24abb8842313250bc0411d25079650b8b2503ca2aea62ec5e10bda31727abc6010ae2484ca974ce999d233ac9504f5399ba337c9504f518a5e12f27a6c10f0226369279cc9090bf21cfc5514f338eae302a65fc6850d0632fa797c4df09a63862756c4f32179366636986169967373c3008dd08adb579c65940ed9d4a1384adf8ead1b32148c07644bd897a22b4465856c9e5b0b4c69a4f2b9afe546a794c4f31ced2bb62368f6293c300ec57682e529aa52441ef8ce528060c8431892a1231a4fd405889e09e4f13cc6dd4f2582be05d46d44f1589e63782789cc1121013c3698184ec993f05b464f4f0589e64202259c4e1295612cc2584efb82da33c2261c03d09c2130ca558d9921c13bce98b83870e52525a778d2a124bd3ba61d48397025d3b9e49a8ed3925213e4497468fad4641b20cdc19b28891176347845c80e71af48b28072908f146c69988470b111aa604786a8856f10d415b46d180ba1b4270dc4d31c35302e01e8c0a9d8700849f04645850e191227bc5ed09ed2b460be954a84df3434137440988122b424eec56913b918ae890862a972f01745cb4bbd89962ef2760c1672c99107e237841e9d5b1bf475640e9a21e03a2039c31d00e53afe18e8b028dff13acb1443e58dfe0f92752c6f11d490106452804093e70e4c4f94ebd8afe52a24ddd19f13752bc64088af084a30d7c1284ebb8a4a43b275cd63729d53ace1b190d881bb1bd406e441f82fa107a756c6f324753aae01e951c853f142414f4237873a08da397c72f2339175e2b885d69d4f1d5c3c54ea58dd21bbc375852925093a3eac5910723393a262f58b0e8eb7095c977825a832b0bac24581972be65c040ca875b0f161ba437787212509065630986d903290a3e31d828e9a0f1cfc58e4a7d8c76134c9928c570aaa29f2681d58700d1230627984f486b713cc65340e9a2a6562c07442dd816e1e02060c2dd118220ec41b886910820d6c6838d0301812d1e28f920a9183009ca3340c1804e030222cc4591181105e70e8417168d3a0605484368bcb043c2f24e138bf25752261c4e124be00f426194ab0c62141429e83a50c92384a73fd545226a477a737c313025d39668af8e4f8c9e392e207906c9c8f1834a9a434d89a6137c6d842df843a0b7c1a6411fa87e166488f40018002047a202c0010809105e0008416933b00044ce4e4380023d4a71ec0012455388e000926c95eb000457a4c9f8002327a710c0011dcd387e00095f89c3b0004b344e0f800242826bcc0011af138060008ec09bc3000475f4d73800235ca6edc0011d71372e0008fbe99fb000467e4db3800236ca6d6c0011cdd36a60008e589afb00047474d7b80023b0a6bac0011af935c60008d7a9adf00046ba4d65800235ba2fec0010bf917fe00085fe9ac300047104d5f800240026a2c00120e934d6000902a9a63000484d4d1b8002428a67fc0011f7933c60008f2a99db00048274ce780024242671c0012091336e000904a998300046a24caf80023aea653c001212d32660008d70992b00048464c918002426262ec001212930de0008ebc984f000484f4c0980023eea5f9c001211d2e8e0008e1e969b00047934b478002372a597c0011c852b7e0008f2c94cb000467f49ed80023bea4e9c0011e25267e0008f2492a7000484e48ed8002388a472c00121492316000904c917b00047dc48bb80023eda45bc0011dd122d60008f50912f00047b8486b80023dca42fc0011ed921560008f74903300047ab48158002405a3f6c00120e51fa60008eac8fab000483747278002410a367c0011abd1a2600090768c8700047fd45f7800238722f8c0011c0117a600090028bc700047fe44f580023a02278c0011a6913be29789cc88bb177c3cd845c89b3452460f44cf8d7e4a4a262c4bf1929130636c955a8967579c604447ba50246e401a8df4866700040388f9a85c7435c66f4195892e4f7cb5e84ce820f1dbc97d4075809e2d3482f400189de000200ec0d103590006278801d0002041c0ca807509b200748238eb521020ccc2fb907c832b11ec00e92cd1d6a56b4840407589ea007426c807100ea11ec17186451f9d01468d3803100a2138c26284c1032a14f46538628832b138c74b8195096517760e788c51b6d143644b954889ef146c79744e5931a565223dc00108f50da6025809f03a6028499683690635137698b83870a4a46c223dc01d08f613d426c807109ba0b8c272904720fa17dc199899e89cb136426e847b003a139440c904689cb267c26ec01d08f6) (ReplayFast.packedGroup 6 0x2c41ca83a107520f8437189090942074494b863124e20ae427691fd0a6e137215cc395009201c41d084a10dc60ae43de861b13250ae61d483a507420e54a898537227a21ca0e8c395009201c41d084a10062242437183a522a20ea43178287080a17a42b8951309da21cc15c81d1020a26922f4c04919ce1b8c03887bd0c3603e4344905f184e17a44e688e4880b0e540248071074212841d282870062012c2028825014a4e3408289a509bb01ec30d83e701f110161d483a5072a4afc9b3938d0dfe47421f0c04b0c4a4be431287c101620ea401891b1050e0124038804b07c21e1c042890700f6219c1d483a507420e5494b863124e213b4352868523fa029405a95c913750f8605883952362012c20283e1299d101605883a10c4a1f8c3e08049240a101435286af00f607448e54405809202c41ca8071074212641d4828709da4c542ba8573250a56b417e84dd03521012312c7c1009218943018fc08c4b1f0405883a9074a0e841ca828700923f042b895130a6e167c4e788728b4b33fc6a28d31064e225a058d3af006246c4024804b134e02c43e086e31212027c02480710f82127c2d280f928d6167c38f915a8b4b012403887c1093e186c2e192a90c9d02c64d39573009201c468d91c1016215040ea8ebd0c4a012c5b88577270e012403880b1009e46c47e0807b23a23b943ff87e305f21694207813d26a61372312c04b0aee00c48d88287138e16843be8783027a1894272cd790e0d02c6018957323620a1c02481cf0ae2180c23a84ed0b3e16848da86230f0618d438389ed016203fc0d493f909c927b6025801b26a6086c11f8eb329ce06a24f5c5e12a0527363619036937f47748bc8498934f012403891c1134e346c4d7c787010a30340ea49a7809222dc4d3873f19cd269e01887c1121201243e086e313d522de3668cec82b305646d6816113d9056645b8da902b22cba45bc16102b622da4d2c57109da4ffc2e886030d5e02cc3dc499381f23f02199c0491d3a2064199815b0e4d25464d289af0a8e269a393c0491032231419983270e4d03c65928d89137e27344c9892d01e225426c4cd89138a15544954d898a92151c49b4c59831a38444a14c4587da0bda614cd89273d2ef61fc83ff149d2a2e00a800f01c9189e93c830d281e5404313944a94ff0084805485f809647049dc80d100051576614885f02b22d320f1cbbd03c631122adca8b0ab631642af8a7e8ab7156c2ae8ab28bef38b42fb8f730bbe378c2098e289d1b27cca1d92730396185c1448e8ca07b14bc2d99310989313e4624503784f6386a5f8c2cf17e2307a815ce2b1b1e35dc6535023821e52d272ece5d09d9407601a93a6a02f16d4027500b821a030a72ece5d232511d637e857b016611d42e440b38af602ca65cc7010d1a32e27f3cf3121663f9c713500381563c0a800cc111d6932c69058cb10e0d3ffe9578c9c9ffb0b6c16a88149ff71ea49584027804e558a7fbc4f31dfd3fceaa790309fe3333c9c54fe9835619ba7f3d38f20f93f0636f807a87cb1bac1f24f6f89c241124ccc99929e22b0a667c27f04fa3f9a476d4051021223e03888ec8007000c653462ba28a013a1edc1bf1c0a09bc447818109160f6c104400380063c543158ccf23662612667c0031e2a3dbc66781d71755333e0018f151ede18ac02487ed21f6358444b8cf11a8a357c0228cce9edf18ac88c89859a8a33d4707462b861218ac0eb8bab1d0a013c184862b02ee23ec0da941121f618fe69a88971abe0f4431f88e68c5718ac67f49539c0233d43f447ed9b9633d44f844f59812254c4c287ec82d305ec0b488b6855b0b5416884f48007000c653428590da20a20ecc2db28c1000e6768ce7055a000c14281d919fe17b40188f15223e343c43b8369087e1b7c03986150f9201ea0ecc003050a076467f4c2982e23f020ecc4170bda04a46b08cf1004205c478a8f6d105220b403691d31a664ce49309515112e029c23581b5031e07648dd8614850b000c4758f14800733b4279804f050a33fc2f6846d1bc2000c015911f10ee06b436f82b7273201cc30a8c288007013c20b8d6119e2000c7b6428589e6013c01d8cff0bda11b46f08fe91fe20624752911f10ee1b7c15b82851ede30a2142c2870096187430a93d5275a4ee404f8f33050a170c886880e9fe323748eb8e0f050e012c027846d223e21dc36f86c3056e30a430e861527aa027c9b38bc30b8600b44074fe9809e33fc0f28d609edf1b0c7074bfda2fa3db245ac11113d90ab665382ad09e645146f043df86f600ec1ef949129aa0b94319863119ca0c8438393f51edd0ab667382ad194e383c2798bfd19da3fa4027400b916a002c8754fe999e237848d98877112e0b9c0548c651a692ff688c8f14855b3f7c1ad8ca719da013c0388de1055a00dc6b08d5f04f233c46a28bfd10522b927efc35b22323782436c06d10da3ffa33ed17d108219f2299c279004645f429995852cbd325664a84f31bb53f5e7f3827d1c0501e631080789f93056c44b4fc182be22da64ec4f321512e7e16c8d5e8bff2e7c2ff4995932a32727cec3d123ae34d24dac2671f3906760ce951e820f33b467f804f08da329c0838d1a8acf05bca6e45538aa626d42aa89b88aa7159c2a989cc9f7f4e5c1ae44cda23a1332607c36b181d3ef6ac59107292d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc292851f050e075c0d1808900b605646738cf1021e079c0bb800b1af2162c64941e79ac2339c02d81a319e2000c0eb808902b2138c11b402f80b633c40d18d6100b6055c017804f0006064c0f384e30536339c11bc10f046e002e012801d0a26012407c808d107620dc87988412676030c005886a85370a1c0248ce70006022400e8513198220644e98333021e009499d90e1108603e4a3441e79ac2007402d81a302ae00bc0278003032616640bbc0030062463c0bb8ce70006079c11bc287003a35e467888971a8a43843cf8d3083cf34d400e800303ae149428f828719ce079c3188d790e0e11d42d241e78092357ca5f90dd0a2d068e017804f0346000ca0f8de08347016c6b0802f009e075c0d18de100620a1c00e911f2b5a063c206885f10cd068e017804f2a42378202dc02f009e016c4758de081f333b4070c2cf1a69016e6b0801d0a4e0d6a028c459274500be6b0805107e2007402480e11abe3d24017805b01f211b4000852702ee37840b981a319ce35e40f3864119e1079e673851f0a4e174c2fc8fc121c24d5c23a82f90d1a4a8410f875a834700740eb85270092068c1d483972c7e35949d48a6502560be40878a368347149c0178f4900924d3c7558ebb0536129410f82f90eb505de02586452b52138c1f94105a1ae1b3a07cc10500b700bc024801d03ae444c9c3911f1c7a16642ce94e705ce016c0bb8ce706d203e43934177a23e16647a480df187103e602481d70dbe339c1b4807b00e617e43e440e180a203840bb80f90bc62304024818882ef0384025801d189a447c43b80d301b63542082c0491881038602580e125f2000a070c0511abe03841f881d7020a05dc0d9804907e20be449f4105805e3d240258049003a0fc40eb8831035a4e6443b82b7000604c42068615240a1dec89683e9046e4db44d6808313c5038602482c9020a21dc07041058592471c00140e19ffa3a741668d7c810731747b2405187e2075c11383e116460074024804b00a204c4998912d01f20bd46b1887707d205dc0d98ad280a3020c0018049044e038415c800300920fc407082fd003a0144ab881d70c2a0412070c04909e1020e0eb80030092089c1f880832c2a062420240838006075c0f3861d0f5a00c40258049003a089c1f8817705fa112404187210ffe44b478d922902621a1446c86b3035e18a481083fc8107089c02483f105fa0ae40bb804b2c22075c018801d086614a40d181af08120384aa1931b01aa2b8404190652236129456541a38096462446c81a31cce0fa437d8aea88931eb4025961100920fc490e849923ba202c40183b9078248a483291730fc62b4c0d98e51035d079e001804b2c22075c018804907e226fc0eb8003050e012400e822707e211243c88721225a1ea478d86f302624c2c18b8e2305720bf40d7880d15aa079c1fe444983ae012400e822707e210cc26e844909e358540c4444987e2075c711822705720bf40d7844889bb23640d18ef68893102456a8add03cf03840f389fa8867012400e822707e24cc420281b305720bf42044405a7324e4a1f0c22707e2075c6b0801d00920f848899387223e00ac2ce8095056e10144c682f4880b0fc4113801d2662075c4c8804b080a45d422f93ba880b46040a382b300350f8600e85270092089c1f882fd07e2089c00e933100920ae41f881d719e233b4673836b0bca11b44ba8bb882ef05cc0bb8cae85730fc468582d71d390a4e36a830d21a2028c9fd8053039a34520e8d6490149048e91a95bc819711b413c91f1066e21fc42240b5a31a2462058c05711e101f616d85e10c8100760248071009600c4058801d016a447ca4b88772382548411f8247003601f409e80cb03590076058801d01f3585400140b59e2a02c4653402d993e05c4597401d806212bc0588003238202d402584e3003a1dec0e781d0803b01240588071016a4704001801d192a238c17b84e3050e00c402592791ac603e415c802d05260eac09182f185e228f45f2855f17ad0bc61788a3b0aaa2f6a178c5490a8e290a149c049072e330427882931ec500b6399802d07550ae60ac81ab15b62b642a4854713f65b7c570401d8096012488f81892af60072128cbdf17b215242a38a3f221e2fa20e8c04900e218542a081d52af60bdc4718105992a33fc6a28d3118ba4dea07cc0ff18da14fa05ad3b919ce02c402480710c2a00c405a800300a203e407b8a87072a45c43a540f9874a040c082853b104a312a05ac0b1000602d414383a90a6e00c425a80f58fa24a8205ac3a9074a0e841ca80b1050e00c402480712ae612d48a886330c2a1d2c05a84eb269607bc46680f90f8201ec0e8921d10021fd435d82b901ea10d411f82f12a824afc189815915720f8207ac04900e248741ca8031096a18cc3a580b10c2a0a1ca7380f5035610cca6740f587520e941d0804900e2012c224954104a24d4c0ac8ab901ea0f865438bf285731d94aa941d1aae600c425a82870c6602c402480710c2a0e543a580b509d603e41d2915107524d2c46681d1233248120e8c28707524d2c2758031096a0e8402587571e662f9c1f7850f00364d4c11f94cf0882539c0d540f980921b8c45940b587520e841ca804900e2012c27691fd016a144408180a50d4a48b403d87c1094203e2058c2870062012403891b12ae6) (ReplayFast.packedGroup 6 0x70420893212dea046403783cb09060b1427e85010f62129429a8b851c4e401c83e845121651ec68a6853524211e9675a8dbb1d0e114476e46b196ce2e941508b588a6b517ca4f8e0889074fac00793b929460704adc853f1d2e12d20e0c1c70c1659fc0e08535294638549dc8605295a120c10787050392130435847058af214fa358d3eb002e003c00a95d32772071c70a86b108220c6cb7a811900de475c1de82532d5a0b9492b81b08a6b070429a81c70c1659fc01e8539239a4a5c3d594a30a0b141407f9173073a014c42445398822000a29ac1c1038e182c2089321007a59fc0018571239a4a5c25a84ed0f5618c49c4868d0a6a227c89e41c1838e182cb3f93ff0b96173c2bd85790f620704942808f0a023264382853909e63382382c03d233d070616281c127d50b1630581c727fe104462780028383071c30585cf0f6207048c584112cfe4ffc2e5857b0af214e4ae9805300aa005c007831b0e0a0b14aeb836125421e92382c2e50006140404787f5295a083c06d81b08a730154007841121f60254ae982e70635104699081c727d6003c02b8053114a4e248b987051182220429c911926424fac007805727a258ac4529389081a5b3caf3805322e6574c0e388b308aa10448c58d090e4a1ca48ab48c1914a26da459c881223e080c10293eb00ae4c8400793d12c5622949c485392232103404a96cf1f7a13a4258824f048e0f32207c3c108f2103a440c881114b491c20948819bc214e41ad47058c164f62302c7050a7d14e68cb86050ae24fac0298057038e14fc8b986ef0a7247bc2cf45fda25a35643c9451585ee110a0b4caf502c205a45a640f981f2378212bc51504ad115e0018c0d0db5108e22b8423169e47443f1417f82fe05e464888a515bd0e2e2c385ab071623842fe486b90d63c1c0b98e4c90d705bc0bc8e7a90cf01743e4810d02263cd23e4c9f71f95068ea2381a28b8313aca1d81bf002a028c0aa845f2e25134e0058ddd03ae13f42e08e191c4e134c433860d0c0e40ac3e48e2e90cf389c7048e3508e61cfc4d189131371217e275885101661742418cc1f1c31170602b88fb28fe358c08185c09057180402d8c88904b57940d5481981562eaa353c6d3062a589c353480d9b920c9c6e047ff92321ffc4a2480b837630a2401cdd920d2382c1938e0c8fff14bc0878dc88fc323cc7f18dae8f93057c19347ad826249d23cfc3d102f253fa2d9c79b0b651df635e84cb0c391d963cd861c88c7495c0e7930b08c60f740518e1506351d1e30684590a011c9e3ab86570d1a188c643471fa4ae4e7498546cf8c76322a357c1d32bd916ce29785b3264d1a2669f83448c8b0cf405582ef2b4606b21c0c1cf24ae513487780a305760e022e6c57d039e1732314d57f0d06192a312c8eb006602ac17a80948ac30c5497c80a3002e014c2b0944903a900265f8800923c10ae63dc81d3057118764ec89bd09f227ba2f4c01724624c3417c45e591024032038c04900e1178e7cd80491745169636b83548abf09fc82f45378042044468145179d121f8458785df04fe415a288c4a500a6005c01e805d01761444a65812d078e0962288c0bb094a00f48ec8413285249e402e851109f21b5c28b85070936084c1088593028204c42c1449b802e35a424d8299246210c48ab45118176129400b91d91d1e00f4a14841307ce138493c805d0a025084af38131081a192c95886b9061a502c288864f1ad259f414c82588a234764288905e8a2f1294289801709da00f48ec841309c2140404786d723ce06d40df85170a6e055c1098d692d9e33dc66f952519d514de05493a51d85145e3418cd71ca63aec288c053007e005c00a91d91d1e00f420984e102361a0c93c864b0d0a13aca148111004202ec26f831d04fe01a4414882700da229c288919d0a26103428b8501011e479c1d581bf1ad2084c0ab8ec30152395c0328e5e8a2f144c00b801523b250a420983e70d0a1a1c275927900ba13e435c809b2e26502c28b89df1ad20a6228bc20902ae3b0c32780a91cc91446252851119d201947a9450f9d5612ca1f9c4e100ae00f41f9925e89e33ce482f44dd833a5a1a22cc19f0c1e1b746c989d5279a123c2ba844911da083a224c19f100e084c88796b9291510ce717900f210a114486142b7856e4c44784827d1b910ade15b8dd0880b3b5c6dd8edf1dba3ad44778ec887fb3bd47d28ddf1f0a3e64228811117250f86a95852a86d3119c1f340cd819a0282199d4050f7e0ae623380a2856f09f478542ad96321d1c7f7429b81de014c0ea831b0145079e69f926a82470f4409188e6834702ac2da8baa80cf008c022846d1056019a0bbc757234620420accc8d194603863ab940a81871c84753405b8e2e562c9ad402f855a34d2005cd61003a016c0d1800b050e00bc1ad8d791ee100be6bc835b0c8a0a1c00e934f19ce075c04481590b49002e0d1805b1df6068c0bb8003001600bc673805b19e2358400e85250a3e00940618025011a35e40f380e08187043c00e8513009220dc41c884123a6030ca5a80a711be3f0211bc63b141905de6b081770345079e8a1920b262905de02494be801735840248ce70006068c044805b003a144c0eb8159050e002c660881913a602a40878025018620f4421886510724e7c46290e101f20232005cd61003a)) (q (ReplayFast.packedGroup 6 0x11b44d54409a6ae1804ad181cf24ae4c2c70a80a305761f1a1fdc4e125950b066b083ef1c560fecad186af2daa15c48e2813b00660b1416043fb9ac20fbc71583fb027638cc70c96d51c6a38bc71385df0b6504ee36b813a87f735841f78e2b2daa38d402b95011c66389c35f83fb2e4a38ba1fdcd6107de38acb6a8e351c4e1cfc02b8d6325d2506ca8081c11bca568c300857126ae016c2fc8341068647149698b0f17321c9c41542a3a67e27cc36b830d0a020a8c05143ef80663c9a1cfd2e7002e0c1405184ed2e1a48ca1bfc0171516062c09f930d05f504ee280870b063a0d2c4f996d5061a4344a8580a3001e04ea162c3050146073c973800f25d21b6404786af038218042eb92af1eae496c9ad84b503521bbc4f482e10be90b060e08de50582002a161c76307dd0b0638582c0854716f415142c1858227cc16191d51c690b0e7198e190c9a5702160c6d9204a0b04b5f8e191c4e38cc7979580858338640e3902b0382379436c871f1bba057c81280331c4e38d47198f730e7e18ec58288251911071eb6a95a30c021b5c0e342a38c5213b213dc0331b6a36c426c932680130c0431d8008846b58b41bf41e38eae43e20edc1e32ae2156a0e8c79b0d9d06763f181cd08be028a019c0331ac2382487d80ab033a50447158df51ba637f4a2396d5270e348410b804f1c6a37746f2836b05a211c40e8419da822161459180ab21f621dc88f8df51ba637f4177870b009e3bcc5e1836b1c4e3cbc0148de5098238d47de873f0ede304a014c36b03ae17b40878ad1025229544228a5109f221a40148a58827755fc5ba9151096901462c687572e1500d62b38134806700cc01a9121164500d601981c1046a446401a91d91ba6389c6fa847b1c5e38d48d9968f2a3e475c88a8e2b0baa377402781571bfa0b2428d940d0ede233c2c44035846a00d48eb8df4806b00cc18e9641006646cc88c968f033a40ac6e9804f1bfa37743918e32806708d418e8de5001600d402888eb2a5600cc4bf8ddd012a0b240ed8df523ae013c6fe84d31c660f4409d84e111ee20c20edc05100660254a878de5001600d402888eb2a56389c0198095059240ac6ee897f063a013c6fe84d3281a0f44265889929ca138471a8e19248e5cac7174051806a3794005812900a2389c0ed951f23ae06b41c082a31c52373c08782c1023609ec70b42c1863a235a151c051006a076ca8f81ad0702374c717803500a2389c28d8de5021e002c0ed951f222a475c094831d009e11b446b804f1c4e046c70c852f150a29ac09892d91eee2aec54c8a5307fe29820edc2351be9014611a95211be900d66f2800b063a444c09480511886076ca8f91152a76076c8eb95212a3e06449638e27006a445488982c11bba002c621953f02ae161427082a3021e37146e3880d1bae0f4465985f918290a8e0058c431d1e055c52f8a73054618042cc859b100612d453a824f17790a8e0058c430a0229b404785570bf229a46698bac83b70c740ed40519bca002c889831d006e447c16084e1274e069c6ee82c323ae4b1c028803f019a02846b180ef2772180423a83a7072632e461e40519c66132c6f2800b09c204a418e82c51b920a8c7058df9021e0f44236830114be014452442c58d86002c31d9245115222bc42688f5183e37149cf86971bf61e5c300847519723d5a161cde5006e4e9c6ee911f034e055c00582c109c221dc8898129046a0c746f78cb51bee37ac65b8dc3018a37a4087863b064e23742368df30c9a15c430095a321c229bc58b859e84f714bc496423584f608d4160d121023e379427e800a84f70c741138295046a444c890803710ee03146f28d6d11ba543c005839f09c219341608dc91baa09ecb1742c1809e0c74113829506d609ec4ad41db83b60312126c31525f21a1ca8793b6846b40ac11a8de51646089c18e824d11d654ac312870b09a6389c96188dd1c3217b471982950c9a09ec361863b174e13e45ca424d846a089c18e829513ba04a413d891c846b18ac591902b07e244640e082351c5e374c6fe92c31c66093471a841f0bb21e6c363889b122e1faa126d1191ba60dac0e08e2f07e2089c18e8613052a09ec7798e270baa2d2a11ac31d044e0a74b2041d182c60f44227841a839313ac16082c3002e0f3c0e8402d8b0a07040ab8f25237a00b20e3c5711cba11d465c853f1eae0e843dc41c1838e070420941c7838e070420893210a7215c48cb84ed0eba1ee41d095bb001e015c8b99388838f1044688800283830704305808f0a0226da0e0c1c1038e182cb3f8411046a0b140018ce70ae2473c0e485cf09061c1417e8bbb0f560fecaa1824d1b1617ec0cc9330849b03ec1de824c87f71eac0e08235038e104400191cf0b9e120c3828bbb05fa013c2b8860b239a59fc1fd90d52882061c05b89cf08111eae11a81c70822000c38285710392182cb3f849527720932382c2350b9e10440018571039210440e38e150636574a2e7c60b038e104411a8003239a1eac2b882c52946574c18293b90a7e1c04b634483838e104411a8003239e0b140e0819f0f0e123ca45954d03f656e422584452cf2242a233cae907550b1611a81c70c1610449ff8002846b071c30594a32772574c162823508ce1c142e742c58c16071c9dc967f1c2a52b408495d327d6005c00780152946) (q (ReplayFast.packedGroup 6 0x214465c853e873b3adc74584511dc1050e92b925902860e7216ac04f05aa34d21cec8df0326073c2be815501460c140ce42cb936a39c2163c6fd19710b0617794c284f71274075426f81120174618412b8c1e04a466a96db16ea0e741c7812a84a3568c3008571230e23420cfc1132969048697685ac81332aa432c8aac80fb0f9c327405998224b3c87240398ec60b1a019cd630d2500961378d0d037e060458596ce800b00141f74009810a064c3c09511016e4dd43ca4005800a374c1608e091ac20164227847b00120094a8d95e126c248f47238de50e2e389c21684251c6a11cc39f8bc6804b00146e98ddd04f637740028dd3082238bc6668ccb058238246b0844f0012069403c90711c6a00946f28aef2c1a21642908835004e37d2012c0091ac200146e981a5199a332c012860f28425b3c2d084491616048471385c5150d009602c8dfd1c660b047048301000a374c2088e2f1ac2113c23d800900660b2c6fa803905ba37740128de515de06ecaa893b1009e216403c960d1c690096307942103321164b5586dd05f24b1c027880107ee24fa002c0051ac2016422782c10a72009403e8de52842159c6fe8ddd1c6611643cf804e80fb0164227847b11fa3772012c539089e009405d805908f6358416095e11bca04a40b68e091c4e02348aa85e1021e24bc0f989190c1a134a002c4111c5e10446b084c31bca573408d807d28520f9c22795e102c25084307805908f6002416080331c6a389c2ef825105f211240cf969901320012261c56700fa113c01280bb00b211ec6b084110582075c0b6808d025220e48e984c311fa377446b8e270236178408787ff03e6134e0c9953e8987104471290231c6101f66b086d32c1e113c012805908f63584a108de502da02344198865017604a43068411058200cc270807d1c0e380c26c85e1021e391c2ad407d9ac2113c012805908f650846f2816d011a20cc43280bb082238bc71384d900fa391c02743df837e270a16ecbb72a35016601980591b75010e18a92f90ac2028c00b80530086580a155c9e1032e0f7a0acc7330e321d2c1c7920a80b301644a040798c1a522202ccd6100121044160803300b205646dd8ccb199a38bc6ee8dd32b7e00ec70c8e270a5e09ec1f681a5052a01e429a8f5b1bca056c562427b882238bc6b08e27001256fc70c852f232a132c6668ccb058238240198dbb1582013c0b3972b1bca183c0cc890302360bf456d4079a546183ca10948b2d32448c22c878926e60c54a39807882b3016414e95e11bca15dc16080331b7638246e986c91afe0b6c236817318b1016600482c10066056413d8577241a36ec7048ccb199a0164560427b82b235840048411058200cc6dd8e09199638bc6ee84d31582058416c8e331bea467401e84c3043a53c47138d6b1c321b0c26d832708b237920accd610012104416080331b7638bc0ac8ddd02c223f46f2860f284257347138e1904f6046c29792c31c66409431d8c6717c231cc2ac855705fa2a4c63e9297221909ee7138d610c1e104471780092916067cb4c8e350e92177c5834159882238bc6668ccb058238240198dbb001257842bb8de5241a389c0b685e10c82013c02cc08505ba50ca004cd6107de016425b827b0ace056420885270a4a147cab88ccb199a38bc7198e271ba60aac29784cb0d860024993863b1bfa22a4457920b109a23d427693150d2e162c2c98ddd02c22bf42d793008557104402c84b707de55c42938e2723da14bc09489dd1259016670c8d6100b2379427091ed07dd01662088e2f0ace09ec1f784110a4e147c2708e271ba651fc0b6880b0a7a01f46ee804f0326016213dc0331b6a00cc6d983ef055637948f6827b09c236c213dc411006636e46d983ef2bc250840ac8dbd195632b42b382c1096e14bcab885270a4a147c22c827b204a18ec3f08dab15fe482c2c4c59309d90aae20880331b7217840eb815907de36cc65582c10a4e147c6d28f4d025216246d884e128fe14b429e82ab072a0e946d38c2b0aee4c5443982bb180516261f780331b6605646de84111b7212dc2979571152218346df84bf0f362a6a137cd41287606fc13793e88acf0b04704455b85f228fa0acc3ef02b2149c0948de5089e10446658ccd1c5e389c6e989dd175a2dd42f084ef82da282226ccddd273e20346e641599ac2056420882c10be2381c65d8d4d1c065b3c1ca92df23b2562c385905f0e7e13bc6ff4159a3b2389c71a8f7508221c2cab8942907ce562c26c85011c5e174c39f8159194a32043b38fab0b6207fc59344d9882250a41f3958b011e136422784110ba617ac2ef85f71992578429385250a3e2eb46e891fd02c213b42c88af689b3104438595712b161364717873f1e5e311c70c44d98e7e13e463b84d90a73104471744d98a5e3862269c2c1059211ec70491c705b237d2241d3591ff649d223dcdfd05820b3c7044461859226a4471445f88c2052c0ea444f806636ea20fc6eb2e1106e60e781b887d70874b1383eb2619106e01f928c882704a4300935b087e17ea1f7c3ef1c55104671381c11bca002c1f78e2b296e132cad186bd058238240198dbb07f638642088dfd001238cc6218e3500b617e468344118382379400583fb1c3215c4ad182c11c12333466590e123a24d6c71986dd204a1e1c400863b009e) (ReplayFast.packedGroup 6 0x3dac3de80050d1a1bccb7d855b10ce11262248ab3145a19845574449889228ac32c8a2e889319743398ab080ef4c5483896ed233a188c8af80770d190e1e0df8448870b06fc0a18385070e06fc0a189f30092026cae285010c2e4c549b082b51e550e1e9738f2b08290e160a381bf039606d429081430f7a27cc0248129070e0b242249315270e14047b585d3090a003c1c284b5121238ec311945b26e61ba432783ab0782156e5618b1a890b4c549738485083e1d121c2c049000a219c0078057073a12d471d807720da21ac2b3855b0709159e7ee8f8908a23ed2242d387262a148405092e709860ce419d82fb079a10ec0424449828610521c3c049037e051c0e5814313e6571404d8387082b185c2804387809227ccae283050a42050c3de9315270e14047b584c3083e1d141c38193090a41c434687010a7a13243e98049025200148628867073a247c66896e1229e3fca1c3d315083e1d1471d819d00a20e1c72783c113bd051e0df814313e6012427f8501094a129c30b859922064c540a38015002e026c9f68415033a0ad43ad95c4882b01244f98143037e072c28086170b32051c00a93ed0ec6026c01f931509fe129c04984a52206165c265870b2b1614843de800528661a3437a83ab090a03cc1a9864f06aa0b24862886704ee0e7400f80691052209c41a88a7070a3f2c0328fb4870b4a940b68f40828f050c0df85010c2e4c5427f84a7070a051c15e801a870b072c29089f3028606fc2808617262a4b9c26180a10b3213fc25384a52206165c385864d2b161ef41c28397012627cc224807d2d2a0cec4c48415009d1126024800520da21ac4338448870b562c24280f3088a0e144ef455b800a20cc41c88a723a607ac089810d1172304478f45398ca21994558452186160734051451b98aa33da162d1c5058913de1fd81c683a70d1c0e981c1085a2eac0028129052a13dc13f85198ad2247224ec569093913de02e812917263fc226cc27f12790d1e196951e868314041a08347298d025e0498d1f012d0b7e18282de865b0704196444f861a16921e9c1c106060cb61c09422860707040d5825f8286113a11bc0a306720f320e9c42d0019034627c80d1163a15144e240d18a8e15344e0400d801a070411b810f000a034447d80a3013e003c04a8093035a19142b49521086a04a40e982951e423cdc78b84d50bda0cb477341d3801a070411b810f000a034405182ff013e003c04a8093035a19142b4952105d20b2421a84390856055c094800503a63fb48068fe11e9e17b442389251246249c1e984730ee5074e00280210252074c82c8f5d0a361eec42292f32035074e0028279271500360e08237021e0014068809f001e025404981ad2a420ba401f8f4b1e0600840548fcf1f0e3e4c69982170019034606881c113b90346087911f03a607040948005021e4ee411b85a9035a54845d583fb10ee343c215843f087210d40688501052a1364a4b8e970a7e2a1c7de8719253e1f0492387f10e960e4c18d825f060609fc51383fd8a8a2892181c129000a0ff482c85ed0a3614645668a6311aa295212fca8f14462a24525827f04be1a5418144d98a024ee48b984d90b8e1a8c2b684ec89b3103404785c90af214ac38d83cd10224d9c93c86dc81a308dc0e081ad021e21dc21a843f1a1e0fec5d5952102524ee430385c30b7a13b426995e70ada49e432580d1256e026c47c84f90d71134e43b943f292e13e49318fbd093a33ea261c9f322961a3437a87032511127649a832d924e0cb448e447b8586110a208c27f1239043e0e0810f08f61044142849c88f710b40944411838208dc61d42858226044471c4237828605c41c08284821f0704087823702864e64208800509e611ec77f4237846e12762168004846f0704087823702223fda11bc1c100ba04a4087808903561d042798eff046e11ee7cf826717f508de0e089f30e163ec41518fd10c9a08da216c4e70859043e279810e882305c41f7893b02ae1042087c10f02860224227c17105091096acb92a488233edc46f410f811207043a081ab0822043c21289192db635da224c049267910b6018886e884b07040948411011206ac3a0810f123110460e0808903561d046828d77000a04a4089891887df15f427681cf1b6e174442f8607273a57d2142c1c124ae496469c93ee82e305c41428a7106320c549cc85cd028615f40e781c109da1a9442f80ff11be05541f784230fc6442c215812913ba247c49c89270fbe24d21fbd3b90a7d0aa608995e882e315f40b891d124ae49640c9819c850b073c051417187ee4e640e0857d0bba073c0b880a51216014c2749173287d05c62be814307ee13b434187d127564e640e791b712760c64969828502e20b24995818f0fc606e40aa8e2100320aa2142c4cb1a7631a20b8c1c119fe0bfc2be81c102860fdc9cc80052756073c9f985dd0a5a105c208827f19e2339c69a8ca700d605c428d80210509104666d881519c6274c0b8851b004213dc43688c887ef37840e0857d0bba050c0e7808901460c5418c80f907ee4ee492b88fb24b214fc63484e90dfa25ec21583e887ef01740058c1c87df10bcaaf41438092578c02b83ef09d2050caf1805300ae07041f7857d000617748b9938287df073c0518305061a578c029857d002a055402b84ed0ec6)))) (q (q (ReplayFast.packedGroup 6 0x1c2c4f9864d0db214043098049028e02fc3fd817b02522774224417b80de1b640a380bf0a021feca7992e70e1627cc32694e3271a277a05fc06f091a027c36c85010c260c741a5814300ee14844f9942507560eb40bd84ed017e218415e94e282f701dc2c0845f066611141df880e817f0124385806f0db2140430989dd0252051ca79848d06ae0fc497389f30c9a5b543e084ed1c7615b425a801102a6109c05f89f9141e19a450540bf809204a4002831d02f6277405f8185955e28b432b8aaa817f06141c488a3110a065452b80bf15110656328865d145106165d08a6e82f7044ca588934828f01bc24685b525ce028404f870b0db21404309814302365b5403b85210092463419c81470882117c27684c3057a03cca7195c7000a1dfc3fd87850d1a1c0429582f119a2044c0bd8e7d0f4905ee5038a050a8e28420a3d2e7013e01dc29089f300920eec261829709da00f411c814900350326b9383ab1b1e365c4638d6680df050c037830d014606fc36b813b082901be024800500de1af40648147037e4da405182ff02f642dc83f84d72ba105ee9b481430092001485790b31f2a41f20a3c18500de050c03b814700ae23eca0d92e906860cf4152853d099250b496986ed09da3a9c0a0845f088e10040274147819242d44f9864d0286061430b80c9028e3f14858907b214e27420a3c9f30c9a050c0c28617019214843de8fc7216641f485381d081930614037852102861ef40ca870b028e1ba4379878b01920f6c08d8049000a0fd40bd40c9837e028c1a187330191051e0a3807713e601bc04785210756050c0ca81850f7a504418292e70146003c00b81bf17da512430b879112120e14242813f057e0d245878e89214e177c7e64485811e483466143859c7e06cc57b414780ee27cc037808f0a420eac0a1870b023606540c287bd009200141c285df07ea05eca1d8491001e121427c81471dda1e4406491070961051e2908049000a050c3de806f030a0654385811b070a0fd40bd81bf287600542ef8491090a051c2c084f901460cf400783bd0406053480295f1281612ba242c1bf07be08443c8910f161d05ee2ef86171fb21e6c0bd873f0dcd05ee08485df02f50fd62ef8049000a075c089861709be1cfc11786e70f36421a1c2c70b032a06140a1838507b7185c7ea85f90092001408989f30c9a1cfc1c390850c76430a1c3cc05153d0e160a18185217201bc0df80a3067a50ec00a8491009200140a184df032a061429087bd070a13e40a3838704123bb40a2879120d220fc6128bd507ea306a1c3c521037e50ec00a806f028e160427c80a3067a003c0c283bd0406053480295f122c612c21c2c1bf07be08443c8910f1d1106563858194854b435c04786ef0dfa1c043468f0c832b050c862818500de27cc02480050c9a046c0ca8385054a075c08985e10c2e0e1c05585b521f65044094879120da06745528a6310ee3bcc1a48bbc854b046c1528eb723663ed2152c2a523663b7a152d0c50a5e185c7e985d505490e160c28143009200141c28fdb00de023c0c28143218a0124002908918aa0f6c85f88c71e810e16862914f2721065602480052182422c4638f4301563e320c2c06f028601dc4f98049000a57849c393151ed606140ca90c5073a0e147708fdd229e422a1cec05725d240cc2644385828643149c395e102360e141c3ceb71cf614bc31d932509f21a6a1c2d5e11fb6050c8628049000a453c8444195830a01bc98a93872bc214840a187bd0e160652140c79b09aa14bc6248c78845f01147a84219850231820cac049000a523c7978219003e065210cced71dba16cc75a41958e7e523c4f98f6b009200140ca90c31fb2044c8a78ed30432421a0cac73f291e27cc7b58049000a06547ea811300b23b4c8428219a21e2c7469d4195a91e1af43b24185828601bc35e90b50092001438590af2166086483e417b8f3631e455381131f6501de02981cb013d01be18e834b00ee027c00a800f0a0201bc0bd87950b3212d20bdc06f00ee028c182809f0a02005c007801513e623ec326852102861ef430b84b52b16051c27585810c5a502c0bd814d1a820614102820302d6103439492e1079a0ce4727417b80ee027c280806f001e14840a189f311f6193430b84b5002a028c18281470b02502cac5805300920514802848b1dda532c225833913bd051e0aa87632e2501be03b809f002a028c1828147220e140429081430f7a13fc27693150b02129430b91b300de05346a08185040a1e4403e851b26964c5c17d8e5880df050c03b809f0a0200540518305028e4c5430b91b311f6012427f84cb09da441c2e9803f13e619341178521000a0514802848b1dda042403786f50dda18c41ed8ea7288605ea037c077013e00540518305028e13b429090050286140498a861700de0f6c0ca86e90c6901be0a18077013e140400a80a3060a051c98a861709da1484802848b1dda04240a291b30afe13fc26591070ba6014c01f8017001e27cc47d864d045e0124002812d00de0e5c07981e302f701f4862839d003e2c4c0bd8385272105ee79a817b21590e160328f510a5e22c4b9180870cc201a20a3c4eb0c463d9c0aa4077828614840e581bf028e0e141c393150a0201dc09f859b233a156c0c684848ab70c1458a4485809204a4311910713e6) (ReplayFast.packedGroup 6 0x72c0a1815113e6015c139875509d905460148ce703a2050c02480050fda13d408985e1125e285c09441218aee07440a1802911f61e540a880150a86434409084f483a300a40df84972192000c0c38611041d0656a0894470d6d05ee02a96d082eb0e541d081cb256505560148c4c82a749cc959413d820a33d4ab58d708267027c051800f067a0252080c9f30dae540418680a32afe192c37d86832b6901be8618c11210900a603b89f300920c7403796d50db200a41a58d830902556c0808ec9015616d487d941102523cc44ee804f033a401c1b58ef3223e293c5268bc307f2296a080c02900de5b5464e40f3914e304405ac70b20f900a603786d902860124002870b0a02174c30980b5061a028c0da80bf016a434401f806f0db213fc26581010092001403b89f3063a0d2c186950b0902113c13b81432daa14042e9927f014606d4149861302660d4c290847901e604f45728827114e4c4485c903b201e13cc01490171dad04f696a8f3c820302d403b806f0db21404309830d02660c741a5950b052627cc24083530a42113c23c80f30e163c840248005028601bcb6a870b0db213fc26585010ba6184c05a927f061a028c0da831d0696542c1498077026627cc24083530a42113c23c80f3017e3fe4840902709e600a480b8eb481e70c3405190d101560dfa05fcfb325aa3f5205ac06f0db21404309870b063a0d2cb6a807713e6012400280bf001e005c05a8157223e04f40a9810101e605547d98fd908a23e1a0aac0bf001e005c05a815301e627cc03b806f2daa0c741a586d90a02184c0ab911f027a040438581430092055475a8175210103ce03b89f3063a0d2c29083ab00de5b5436c85010c26055c88f813d028603cc79996fb1c7e05ecb6b906682f715fc2c0833326964a8462d880e82ab0014219914f0f49054e4f9807700de1b6428086130e1619342e984ff0996050c08d8049000a0e5c0978d2b0226359c0c28d96827b123455e8480816b01bc36c85010c260c741a5807713e6012400280b5022604f46958480827b01bc36c85010c2602d402480050226044480196d5020234942798cd8820301bc36c85010c26012400281130222400c05f831d069601dc29089f307560404084806f0db21404309804913ba003c00a818b2871040605f8015002e01240028113020201bc36c85010c260c741a580770a4206740a6809b027a27740aa83570afe160417d92a123e905361aa83532df60bea080c06f0db21404309831d06965b540a180770a4227cca088305073e2fb41f284eb066634ac24083ab06aa0d4c1e482b5101e054c2fe81b2816b02fc00b870b13e6193403786d90a02184c18e834b028601dc024810102f6463405a830507ca0afc0518353066604fc2358481092627f43488d9c816b27cc03b806f0db20c741a585010e161934080817b017e14840a6848d06a6026c05a87330792119a05ac143017e005403786d9020205342468353013607442808613009201dc4f9870b0c9a05ec8c681950169074619992ed0ebe05520cac18b00de12341f880bf002a1c2c36c814302365b545e0843d085e05542bf94a701e102d603786d902021404309804900ee27cc385864d016a05ea0a6c06f0db21404309804900ee27cc18e834b0e161934080887702f6463405f819d027a028c1a9846b0902202437986f50d1a13b40a08493141a1964508413d80de1b642808613009201dc8c6800f002a5b540a1809b067e05540a6858103660ccc2fe813c82f701241ab880907861122080c0bf002e005438589f30c9a01bc36c85010c265b540a180770a420404a088305073e0b841f2813309d60ad41998153036617f40bd8355101211220bdc00f002a0d1409ece9b101d040616480bf007e1c2c4f9806f0db2140430984ff0996050c18e834b2daa01dc29080490202028c099813d06aa09dc0bd83ab2df60f240ca85b5223e2f0c0a0880f09da1d741994195800a1e9400f8c5300d10616297822f152a1964549417b80920e5c9ea82eb052d04f6326848d10120d14224413380920f0c8c68354820302fc00a870b13e6193403786d90a02184c0a1831d069601dc290804901360ce419d8101026605542bf8581027a04a409780db0156062c1cb928505f504f648e89350cba24ca099c42b033904060a692ed2ac2203ca1283ab0796283c506865d13f102fe38589f30c9a01bc36c85010c260c741a596d50266012400280a125ce02fc0ce810121f63ccc09e833b27aa05ec19c812913ba38fc0d98a01141e284c4fc8a03089a0ed41fc889307ad05ee01e80af29c63a94b528245047e4a8c57180db028e044c55b413da1f64b9c050809f0e1627cc326806f0db21404309831d06965b540a180770a423a341cb873327aa2af4261833f09da05045894101817e4b9c38589f30c9a01bc36c85010c260c741a596d5028601dc024813d05f60404a7182250dea1bb437d91e909020ccc1ab8a8d101d040609489dd020104f604f911f006e050409e801b272a13b2080c2fb1c7e06cc4fd8a0d11d218ec08040bf8142027c0da92e70e1627cc326806f0db2140430985d309fe132c0a1811b2daa01dc2908049000a16d405f81570316050409489dd09da107c261856d01e638ec0a3827706722a34178885d19a1051e0c28195145619a455440bf80de)) (q (ReplayFast.packedGroup 6 0x2ad423883ff14ee297422d90fc812b5044055801109ee074a02dc091005e0254b6a8edf11fe025c0e0860100b653dc73b4097805e0254b6a8edf1dba1afc04880491dae10143cd85df01610256768802f00921c2c04a8e770382130420240958092001404880111cc23b74017870b1d6a3044454806d1a66392445688db0c7627cc32684df022617b4b5a87a51dae3a9499f87451dbe5c7c47f8c5709f20e1a048cec9012a00bc00880ab21f6504404881c11a42066c79e903b1efe403c85c8123009d024601781a3005e504487d80ab012a004402780e903a600bc9dc94110156025400896d50122025c05b86010ae24d6c72e83fb22e503a60088049000a3cf481d8f7f201e1b047ea4091812242ba04acec9282200bc87d80ab002203a404f800f007e0254177804f200e40c47bc957d1e6103a60da8ec901d200bc0558049000a43ec34e9411002241f480390311ef23cc4022821701525cc440d804f109e511c0cd939f258a3f0a080d4290dae070428091d9020104f6a8082a2824327cc008830d21a2028c0298b6881d31c2c01740b78eae16543c6841f09d90246ad181d2810b02ac00882c1012901060088818805f00bc0488de1010a00440248005112e33fc6af80b7288e444c0278cf1008204348689501007e351426b8698816f357ca088d35042e33fc0088897194e057c05b8e85009e010416883d10daa4f9c68d8899107e107205bc011175502166f08085012343ec6f0402f9bc243ec6f0802f010b00dca70804f282200440248005112e34d46af8853223233c2017d411002200bc04290fb012200bc09e9411063a0d2c0088985112e34d467f8d5f2192434493c82170052014c1d58ee305920bbc23f804e812300bc09e831d06960044024809109ea0c3486490d106a249e40148053075619ac8938354812350440088085a1f600dc350402f802200bc02794471d0a2eaa017d0fb005e0106a088011130a225c67f88fb02ba06d431f402f8c4e346c4f9813d063a0d2c35793b907560c341a8802f21a2003c00a86272a024324008804900824dac5d540418e7a1db42fe928722a23a5c35a957f23fa1c641bc852904f61f72017c04905de5712014c39526a1004601780b700520d6c01781bf2192048401486db1c0a4da40e08085009e012400285771a6e3ea4a208187121e06f417f830b2aae0f3caaf8011014e0b5463484e912120fa48a5818d029a0a240bf8674805f048418e802906960124074814f008200bc09f80d71aea00a467f8029029e0124020802f007a4e240248041005203a40a78a17005e4bfc09084a5028631a430d8129082e074453d402f805233fc04880291bc202440148085009e00bc024800528c220dc8be8d452666357a020d50101d2010409080290092001436d815519e2072c0a18ce70c3604a469885df02222a820a7c0e90aee02440148085009e0124002830523a2053c02b890b0082399c0da8de102aa33c469881951c3e4a9467f883923a6230a0a7c0e90aee474409fc029130903a60148c4d012300a4042804f024246cc43b82ed270e54ac8148ef30f2218642f78d1b1abe329c678876f181d0216074808521a2063c1778090810b00a40428de081d304fc18480e8827f04fc04280290b6a254a09fc085016f04840148049000a07048d981bf26d230dc6bd87e921923e547004085827e272409f81f302a2128c0f981eb027e00a4024831d069633c400281930aee05b498a8d791a8a1a0c02284d71ee24cbc2d08085105a174c3c0878923a6437c05b814e83d707ac0f9c02906b507ae09f81930aee0c3402b8e6721ae00a4090831d0696186c7b885a083a317e42f38bf2827f0224074c121005207440c9814303d606fc36d81551a62072c673861b0bbe11746e5873f027e03a464641eb83a2064caef41d18052000a0e5c6bf1c1d063600f8d45008a34d46af821726520a9a0bdc1e30c9d055609080291a350536617814d18c61f2c62f414d8f8a1f5c6304121824205340aa4175882e22d20a9cc5d117a1754604414d863a00a41a5812100061b54186950b02ea07440a1861500924344a8090c924f24fec1a9817b039a054c1778813079213a43d4881724ee47a4325865a82434e1c0148049142e063420b81d1029a339c0908143000a37846988cf102da26140e585b711f6144c0da8c3f244651fc42d84cb0cf9072e0ca85d3009e012400294611c3e20e48e981eb036a23ec4c24195859221dc6f082d525d226120c6c1d102a300a467f414d83a200a467f857709da1a0c8e8804903a200a450b8129063a0d2c36a830d2a163dc40ba8d570242174c0a18005082e05340a8854101ae0024a8882fb009e387c16a91fd28c21e0c41c8a4523a607cc235840b069e536c51a41518aee474402b890b0ef606d44d7804f1c3e0b540f5915528c105360148d571bc104fe6738049000a044c6f0812909de33c2090c1950aee07440a18029024206340c9813f00ee01240948ce7029a27cc2768f6b0739053602480050fda13d408985e1125d04fe18e834b061a1b54868927900ee542c05180170902073409f930d029904860ca81d102860c74014834b0092001409081cb039a054418686d521a2540493c811b2a1605ec9398293231a11e41e484e9151630842a5804f1bb622ec4cf864302e627fa0a8c5770242) (q (ReplayFast.packedGroup 6 0x475c88a82c900b640c423680950116127c3c8895f1a7e090c616409584fe025419b887901e642ca04ac6c32165022e008846d000a09fc92390af21522f147bc952b025215a4045405b802244548eb8005222604a402d8f8f2032407c787827f0129022e045891c80b700448eb901d258e444c094805b1eb22e4cae5804e80b7475c80e92c72226547c0ab91151f8e0044002827f0252016c7758f61012b345c086846d011734fc1a2892680b70044002827f0252016c78c8d17021a02a4931949724be144c265843680b700441e8846d12ba1a244cd404d809a001402d808a809b046c026405b80b6021e83e90310122021c00f925d10523de485988352c4e256402740878022021c82a4091802232f4829408b80b6547c7644087ac4e4b0a042c2d9200d016e08d805b009b012c21684e72ade013202dc06f1b06016a037c01120a5016e0088005199e447c764801f052a3de4279805b02c2022c0b38957010a01bc880907c80df42cc037927922a252548544085802234f4787902f188a407a037d0b323a20c5434386bb0ac2028c8ec8b08809b01345bb405b80220a5426c8004809351fc69d941b11f61714148404189f23182017c525168d0046020870b0082015c673805b1c1e01bc0e08d310022346c2ef879b039623c2008c31d069601040378f1d00b6000c3088011010a33c2008c05b008201bc9748d3511f606d402b80a105fe004444b800319ce00bc024800502c202a4980884f10823b0c289948b009e0b5409a406f80b6000c0088897063a0d2c02090d7009200140178cff02b601bc698808719e202a404a851321c2147c53f8d35107a210c4328839254a0b2416a82d31abe4af401e8283036a08f404880b323950256043805b000633fc0378d3126ae02442b8802f011200443018f5527f902466738049000a021c0948cff0226016c68d86db03961cfc5598e8f0f4e1e846af408780b6000c67f806f1a6215c4020935719ce01240028113063a0d2c86b803b18ea42ac8818527009e188c0f1859f08ae180c68d890903961cfc2388ab30d3e30ca037c011112e00bc0ad8049000a016c0018ce7003e202c43a81bb19e2216442d9195109a45f42658137000e492202dd50100830124002802f003e0c7404a805b012201041a58d791a8a34c402284d5038233fc4c2815b09e64924653882901ae15c441a8d5f23a23cb4952404180de04f4020406f93e6024402d8049000a021c0e0908521861354260864d00de4314457863b0d7e1cfc410867f04fa403c74789e4810f00bc04384f300b600bc0448049000a0144b6a80ab00dd02c630085711cb9021e4f9809100b600440248005063a22bc4588821010e02c41a58fd91f663f5469584d527721abc1d5933f0c9a3f6c31d86bf0e7e19e433f862f04ee252cae78e8f05be44bc91f8c228163024402d8049000a00bc00f808921ca3c1484296d50157568c0e385710d5e0b12048c05b005e012467390af03824cfc1518fc71ffe3f9a02dc095009200142d4809119ce41f402090b3182218ec45788ad11ea236c02d8fc70982527485a405b99ce00bc279805b21525b5485a4091812a16a40178049000a0c740488041069635e46a28065229e22a467f884d060e50a486492791a6a06d498092d51d8233c42e9804f02325bba020c101008102460178049000a02446cd8d9d1c1e421c26a80650a5e453c4f988ad1fb2232c45084c125c2431c24885df1b2a4b540848111036a082479f81991d59024604a802f0022012400280911a8a000c03288a900da13a48ca8cf102c202a40888ec308a2144c6af8097807a4e22048c5a9005e01240488f2f012e3ecc45084c107ce422439f85df0f3608643be94211e09025e02480911e5e0254017800502b6044c2f081bb101621d442e84f31e42215c8409103232a149c40e96d5220e26640689506812300bc0248005229e23bc0488fdb2daa4f22048c8a10092001403288a9109a0c74017834b012a23bc29785a9023627cc26083e71b464b8432693250c7631fc04b84f918e617542d793010121025ea108fba812b00bc0088049000a3de444b8f6913e6025408d8f7f229e3d2c450810109821ef47c0864d1f060a0465040958022225c7b48f7900920014017801f03820a8c7a580591f01024685f8f410c1e02160cc943c80b71e6c2f3965c80a33c4c85e40418dae0482017c051005e0104868800f020204ec042405180a200bc020830d014606d4868803f0202540436b950b13e601240028ec919de3ad473b936709aa481c76b4051805e010418680a30202004409e8028808300bc008805b0156504402880411142066c26082c3009e1e440488491012a025c1de89f5040607d40998500812f01040488491005e016c260819b21f602ac04b83411f7a3bcc1e640978122010402d802f092213040cd90fb0156447c43b8fbd1de607e411b4095809e51740be81631ef50246017804111420c741a580510122016c04a80ab13e601240028f1d01920ea4970404180a200bc020805a80a300bc02d8095282243ec055801100920014b6a94471a42013c2b480e900a23e0479f8fd91bda431a028c05b005e348405590fb2822024404a9447009e03a40248129000a15a4b6a801100a23d047c18fdb202a1b0481f4051a58e013c25f948f0f362a9c5338051247e) (ReplayFast.packedGroup 6 0x51a072c569028d018600886132b4e04a4306800524be0bdc471829500c238fc5b9929d0e3a1fec22540d789da141c01286d3249a515430686130032569c27f92792aee1584253848300ee160406b85291b4202bc38380dd01bf004414a911d08f231aa06ec011000a037417b88e3293e255a06bd2790a0e001409495e70a56192c38d80d38ad2026604c8aaf1566194c55540998a720262068c285055239c2012c019004a13e425884ad001e00ec05086a509da162c0988617287649d2012c0110032569c012919d297a4a8c25a811b001e0a5493c8d6325f20f9c068812b0c1e0bdc471893f01a61bb434187450b1a4c5417889891dfa3b32069d2b10c965bb438b89de81a300446b1809f25f2046c30b943b03fe07f416182f711c624fc586888905e21c7422040cf8d06305a05ec6fb0d0a4ac2012c019004a1bec34284ed0dfe1d7c138870b0c95009600c95a7004a185c008858b23a2562c0678b7506be0d841c7839909420f9c1cd829925ea02f2067c01106421dd2064c011019d0096008802501c20064ad3860f09fe50a493c95772bce1034253958b07ce4ac491485c10192033c008942907ce48a416192792d9e0e5406882f906e611f422240d180220e541618257002e027c0ff807d088e417c4bb906d1606103c4d940c980220bdc471893f131225da012c0110032569c881803b0a4614a430b8745285249e41f39229004a160c16184ed016647f41b2835f06c603942668207017902ce008809586425062012c011004a515c9534019802205c400c80950c0e18043e881c12b4e562c05988f903a600dc43b824d223e445c93c93b92816189427c85232a76038c05b86830192033e1c782992c6d0326008939b230a0c8406740b78022447c30081d311d64b1c0e0860710ee54ec2d485bb0c9e264434740b3802200643038171012a562c30087d10382569c00280b30076148c29484b1099613e493c80b702ae06bc06d80e301a6502c0648277052a34fc190829905560e3c1e082c308c247f438385bb2d4a193c01f80d6819300440e0860102e206bc30380c906c20e3c1cc81dd2c6e128428a40c9802207043008171035e4ee493c8607019e116c21a84a1019209541cb905f23fa16ec91488e31311033e1e6877523fa06dc1d540c9802207043008171035e181c22d8435094209541cb91fd0b7648a4471826f13123b7a05bc1c11b4202dc27c86072b16276a05ec01128160bdc2228e4e816f00449dc92791a7e0c8488e847923fa2a2c27685bd013d02ce0088607012a562c30081c12b4e043c58681ab01660a5401e925f09c2033a059c66f09f22b2204ac0110c020704ad38005233a525c95181ab1c6e043c05b4019802205c40e095a7000a00648ce949725460a540948095035638dc08780c8812b00440b881c126ae496c9ad868703521e1c38b843f087a238c2fd8f31199e286459480bd1659006692380191236037a00cc0110166129c27081710382569cac580cf0a52006404988770a0223ac1268ea701c654ec58892c715e1006600895a702e202cc27084a7019e14a4291958b0fa2070406880f3093e45dc7a28ea7012a03a476f801900220484aa3899481d30b240804095838205c4ad3800501d2046404a40e98022569c0e080f322ee3d1424f80d102e202cc27084a7019e03a400cd53b084210c44c580e505ee006498640e9ab4e05c405984e1094e033c2948ea701e60344291958b0a26132c3e88005020203a413f812196622cec3ec8b38820300440e081212ace3ae447181dd02010486008808f08b612841cb8eb911c6040618a8cb081e7569c0b880b309c2129c06785292b1603cc753810102321f744c786a30d561ed4a3580a282330044164905f05b20b3c81f91c72029040676f80112b4e05c405984e1094e033c29480f31d4e0344ac581c102021f744c782cb1ce639a435585eb063d03ce00880d12b4e05c405984e1094e033cac585130996070400280f3023204047388e731cd21cfc2f5827f1731040600895a7000a04847628e990be611cc0804121ab4e00142fc81130022562cad3873f1732321c55189950cae480c2669167070d0466008905f193639ec76a8e65022609fc0af85ed158e036c51340f382e2070400280f3012b326c04a801120be007c089811917fa20da08cc08d09e62be2079c0e909e605c40e08fcf08e603cc7a385f9020309fc5b240f3a54a20dc41c917d23a6067c92e907881d300440b881c112224a9441b88ab09e63e7c82881131c25034600895a702e202cc27084a7019e14a4291958b09961f440e0800504ee0a5469f832101a2055c0d780d30556098c75382c305320e3c1e08cbf0e0e1184b2896a5007e03a48b6898f01ad03a601f87dd01af45fc76f40d180220704ad39403231a0c8469f8295016613843e88da1197e1c1cb28826908f22a2c280914d0141033eac581c103a6043caf38b0d03560324067916b129225343298946819f279c14f826c8193004400280b7852a333c49e40b3802205c40e095a711f2497c25884ad25ee13ec14a803b2b16023c06f810f161a3fa2055ca3f1482291c51a8a45147a16ac8084061957e2b5c03089fa812b13cc7e9407f80220a1c018804b17fe569c66a8397074e01fc874823b019e2f3a045ce751cd9016e00890531f8e013c008800504fe))))) (q (q (q (ReplayFast.packedGroup 6 0x569c008811b28520f9c00280f30192333c4b3896f12e625943e685ab218903ce00894292a8a562c88789130e2e12d4108800f037e4be416182f717ed03260088e8114f209fc17e921905ed031e1cd80c8815700441648b1f1ab6238a045c03d1ad101a600880250032569c0029279230e1c2c08d808b01564a8c29495e51d4e04640638109223a03dc7a2898f218a3f6c080806912ce176c85640c78022046495185291d4e579405d9279000a031c07982770202263c57d845b09420ee48538e6b12962624a9d898a820300442af40f38236040485a8011131e03cc58d41018022044c7ed898f0202116c25083c10aca153c5c6411996120da405141018022263c15680f388b6545a063c11b018e089c07980dd0022039449b892f123a24e439b94031a7e11e43ec8371124503ce49b866d1261031e06e80d68157004400c80250e16046c8c380432b4e00140948569018e1e9caa2958b1d1e1d3438b84b50722003c1f392f905ee238c0558a18818f569c00280250e1615a4094808b0032046c93c80c72bce192c072c9371262194c49940d780223fc400240c7802200148ce8a871fe1022e0088019004a010cad38005220604a4063808b233a16842b082f711c6036a045d5a7000a0094021870b220615a406b80c70032046c8c385132b1604a400280e50116037472d8e4510963b1a045ce71011639ec39f8a9681cb04a448c8937125e24b42a68efc81bb24dc497854d1259036e2b4891e81af004406380250a02023c8c384fd0086569c00282310aee4c542d085a323ce1a8c35284a72b163dc46ae81cd01420e5c1908015002e1284214825912f2004482f826f19ed031e0089103004a461c2808043018e08c42bb93150326067435186a5093e0be458180a1001e005c25a89090eb616749988bc91c95031e00891030b0a0064012870b0236461c280804303520fc4063919d096a003c97c8d63013e028417b88e307ce0b0c01486a50e9a13b42ca8708818f023c2c980d68087009400c80370a02525c88f808f0086031c2c993a701af2eb48f383a907460752063c011223e00948c38877008654eca4b8019134255c4280958b162249e4ad38005285e263c86290b500d2044c7ed40698022417c00280690baa09fc740911d125d01a67e989eb2105010e008911f02ae525c28988f9004a461c280958b1622132c12680192b4e0014b2081832242451488c8f33258e331c93a84ed23ce1a940fb80a1131e00fc862906d0abe3d0401090b5022214dc03483671052278c03685d5177e3df2012c0110032569c002802511f22684a4b824d223e49e427c8599008659040c19145040a4464a1491d904063a3c79980cf07ce193c32580991e82044485a40438022009488f94970b3223e427c9279049a268443b80370032569c30b804305ea032479980c701c654ac06780d7002e455c62d8d3f06420d1440787b32309035e008952b292e027c5bb8029075248749e294772309031e00895a70032009447c88771342525c126911f24f2010c2cc82f51e66016c27c80050252579c325806104ee051c059c01104fe2e5a030c0112b4e23e4094911f292e166430b84f90996268443b85d3000a146469f912b068a203c3cb80610226044477c8f01008a40f2030d5a711f213e40948098808700442cc84f9000a23aca9084350252579c14a864b093a004407440258032018406b802500864b0a012c0110032018488180d70c2e00ec258927909f2138401295a701661fdc94e80bd018e062c24480cf05320a2a063c01108b649e495195a703ce12649d4838f01ba4fd2059c01900c2440c06b8617007612c493c92a309c213e4ad380c701661ccc89587f3278a32fc1c880dd256102cead38061007612c427c9279018e4a8c2949103004a006406d87570f26062c06780b327e9036e00895a700c200ec25884f924f2031c00c910301ae185c01292a301c6036ca12880f0f661ebc9fa8cbf019e13b40c5807702820be41d5809f285656ca063c34b0192031a06bc01100c200ec25884f9004a4a8c0718529220600640cb8181040a50a48ec81f9066a1f8c1f395e51d4e0be47274061802200940ab80192b4e0014030860f040a5334a1491d903f249e41f3809f0146003c00b803f062a12c425a84cb09f2562c09895e7081a4ac407085c10c9e06c482f80c72b26095c13b82c901a7326c8bf91d90a223932063cc310009018600880252b4e01842cc858f233a474417b829501ad02561f18fae80c3004400c86170da6569c094800500c20a5492f919d09c244acaf3916b01a5018601281b30356025400c86170da6569c0309545018e10ac12a80d78022238c094800513ba527c50c40c7802206cc94e95450c2e1fecad38129000a110c17b803d24be564c270916701c902561ee91d1028247da030c0250356006430b86d300c2579c04a84b109c249e41454095894e2dca030c025096a003c050809f0282275c27640258022569c00280250c261b4c3068061233a52f495184b50252003c14a927925f2028404f82f711c6039449f87370d5a192c71b8e3f09da1c0c3bb84890296031c22340618022009436986132b4e035c030803b1b42025465f4061804a184cad3812901ae1a1c34186d30032001403084e124f2192c079912b01a503ce30981290da6039400240e9972e) (ReplayFast.packedGroup 6 0x4a40fa827f037e017c0f6812b0085017e2d395fd0b41010e0088c970ccd004e0088035096a003c050830f013e06d46b180132546525c27e80190a02138481293352b4e00cc14a86dd0f82023c26580052a8a201c3f887f90126010c06483f12ad2110c0ab83cf0576036cae3876309da0eb43a187070b8a49c42bc81ab03ae037c04281111dde04e4427888d026a04dc02f82b6826f2d2c5ce8b8116ca1c5423b413580220a540958132810b0044764808520a504ce2ac854f16fd037e008829501be04ac5118a1b145228c411585870dc904ae008800504fe3fac0f685d51fad037e52a8a9d144e29b45528aa704521d3c3b940db80220a5400292e12b924d9c2b480d701b62a7454f8657144d036e06d80dd87fa288a06dc011129617847f540c980222eea049c3cb08c9010e00885010dba1fe440380050086036c0df821304ba4ef2021c0110a021b743fc95450e1e1fc440382950f8200141f88443057613b42e2804303ae1d1c049897d130200442ac8ccf16522cac5e58b3c8127004414a8a19147e291451d858703d9010e0028569147a28fc51d854501ad00d600884fd2b4e00cc14a80190a021b742709025000a00d400780370076129c6b1809f01de238c17b8d910086201c3fc80932a8a0482049c7e30125010e00885fb199e2ccc59c8653166900d600880192b4e00cc14a85010dba12d401a82f510ee2c0c02183910fc60324049c01116060bd4aa288070ff22fda021d3c5019100d60088019096a569c0198295006a027c05080ef04d60e4c00d93c51b0e024c02140358022006401985010dba569c002805501ba0e44244831b0146037c01a812b11c60bdc090872903f63e4422c80da8257004488f80c52c82063c0e9829a81bf004402a80192b4e00cc06e83910636028c28086dd091223ac1ba82f701be1fe4090d5c708f5037e00882f711c60a5406440dd8022037414a85010dba023c9e283ab007200d4475804391c60bdc064403988b6048201ac0111b261c847c840338022006428086dd011e00f48ce8043006a469406e8039278a03541bd80df0066015491883ab086210ec090d617102211a405140df853e142472380b881ab004412c9157043603ba01cc01107260dcc8ab80ee806b0044021919d007a006427e85010dba1384812808f2b4e001401a9609241e087499a95450e5200e41bb83b9011613b4345802f0f26204419981c10241022e28392710a5500e6394838301aa00e400d805324a100d60088043233a00f427e80190a021384812808f006a0374045809305f2253c91880ee8117022c6b18cc522ad037600883a500a603ba045c3ab00aa385413a8d870eb100d60088043233a00f400c84fd0a021b742709025011e1af4ad38005072a0e4c1c8917301de0c6c00b9157246247d40518c5b01161ca41de82c905f206d488f94c110221e5c055875d0ada0ccc20484dd006a016a055c4ed2ca22f4a021c011233a00f400c84fd0a021b7427095a7280634fc895917300d2447423c82990782010c055942b01be0be40bb8011223e467400c84fd0a021b7435e84e12b4e001496c88110f2e0ccc0e0805b0256044c06e412b9f6653ec7ec4035802203745cb811311723d2ca7d8ef91f4e3e2c180803481bf004406f80ab002e569c00c84fd09c246740348299078244748958501204a023c0029335007204ac109812082570044280808f233a02ac00b80df09fa00642709025266a00e405195a7007a01a414c8043078244ac69f86dd024646ac345802f25b20f4c6c641238ec6505201cc5230a5200e49fa40df8022569c27e94031a7e01a423c80ab2856005400c84e1007a467414c80430a024094047831b01360abc15891d7266a115427680df18a2164c294840681bf0044ad384fd00d20a6422a80190a021384812911d225634fca01800501be04862b480e4821f51ec08740ab8022569c27e806905320f04a018d3f08f2467401e80190a021384812808f013e0284077821d266a096c00d82b10a12361c27684d102922ddc05c847527e901a602a82650141010e008952109fa500c8b9912b1a7e09dc28086dd0d7a132c002839307820eec1e3964301de005401f942b0592010c0348463058e0b0c0558d93087e037ca5340ab902211143cb81570155034e0088e9c815745fc0558ecb29f63aba055c0dd022639da034c0110536391c30f95e7026205ac3df87211021010e00881c10e8e084c6f3843f004b04c46c640198022569c0028019004a010c03484fd2852476428092790e16132c1f3808f015609dc14a87a728060c8488e8479053200f48ce8455078206fc10981571b0e2eb4067916b119a0b0c0908de7026249d427686a5014200fca1582c90f1e263c069412180220f046ae82f9131e103c83640ab802200940348501011e50a402180ab007a467409096cf02464b0c3f1926911a60be42f4837707724c14a1d96a504263aec0d84121802202ac8ce851300d247640128e8f09fa132c38580192b4e0014090905f1a86351c6a480451f7e4c42091c0ab007a469403491d9004a3a3c8ce8501011e50a400c96cf06e6121c12c915707be5a6c10f809f01420b0c0fa8ebb0d4a11147d68be68243360c13f8e808193260c4ab866d130d02ae0088043019202ac47180f3802e4be2064c01900d2009438591d90086)) (q (ReplayFast.packedGroup 6 0x3ccc8eb80190e16022c02f80610022003c8ce91d700be447c01e80192b4e54ac07180cd01aa015469f829a80bf004c88f8599003244648d9803f8ada1eb427640338022184c0ff845b013e385424d400f8022004c00786070c2600fc01995a7052a0064385808b13be551440487fb00be4a8c9e2839507260e4404288eb2a5621dc02781d501465ab44c840858022004c0078613007e569c14a80190e16022c4ef803300be4a8cb5c814709fe001404281131f45021600880192b4e001474c905501223dba02fc011000a04a4074400f802200fc01995a7052a0064385808b002600144ef8fbd2a8a562c88795e512261d1438b84b5028e1bac0078b97013e0284a1d81f91aa64b5c17e8418807f0044ad3829500321c2c045801309f212b401f958b0cbd00fe00884f9052a022c402865e80670044ad3829500321c2c0458013006613e4256865f100a562a019c0112b4e0a54002827f00be021400c80130e1600cc01f809f036a028404589df2a8a02fc88795e512261d1438b81470dd615a4307943b03f2354c44483b6817f174c3098607017d00fe00c870b0116277caa295a7000a137c009800f007e12d4b5c958b028e184c2b48a8b02ae39dc133917e81175a7c580864c8067525c01c80330116024e3618fd8811709fc5c58f8709be3ecc7ec80250aaa1142042c0112b4e001414a80190e16004c13f8969011613e481289610caa25aa02fc0112b4e001413f829500321c2c009805f011613e44b084d70109022e13f896913b61b4436186cd0ca242dc804896b10125a7c19240858022569c0098295000a09fc05a805f83ae001426f811312c2247427c80f7025e0f2c4ed40338022447c2cc8877038246cc88c964103f21eb44cb80a2802700440098d4f002213f4ad3801306421ccc00c850109c24094002827f242100961478c108027004427e80190a02138481295a700660a540098039004a21dc033805f010a414c823905d0126416a042c011052a0014042808b1dae3b2475a8edd012714bc31d8b8881170b644ab40859ff23a1c65e901280bf569c01980670382017a033c0110a690136008949e804b004401995a7000a527c0124035805e1622012c01109fa1384280808f006a006481293350026009401982fd223e01340ab8039053a569c14a86dd0f82001403381d70306448488c87ad178604c411a84ed06660ad415880a1014601540e281f503ee4b8404283ad0126013c06d808b20f9036e0888f370baa3cf2045cf312166401c31d836b0c8d019e00884fd09c2140404780350032409499a8013004a00cc17e911f009a0b2401c829d2b4e0a5436e87c10d7a132c00280db0dd61d8c3ab868b09da022c2ba875f222e038c042804f01ba037c8298fc700ce401a06fc1131faa2bcc7e740dd9f66044c83e40db802213f42708501011e00d400c9025266a004c012803305fa447c0268039053a569c14a86dd0f8200149fa833325b204a411a93e3035a0374276814501b503760088129053a0a5400282b501b715a4042c085146228741ff8a1a809b070423a90e107024fd40d6402589fa13840098039006a569c00294af004900e68b993b92ae10096008803507e2004c27e80190a0213848129335053a569c01982950dba1f0404780250072017c06d86eb0eae1a2c276808b0ebe160405d804d010a5ae407b8f451021013600895a7052a006428086dd0f82259c28084fd2b4e00140268113022a153c2b28b8f16aa2e34150880716c50136270804d12e225744b9843908a61ff44ad40db800a4fd41998569025202165198a27144a28742d5850d0ea5017e008801309fa006428084e1204a00d499a95a700660a54047800508ea4fd42b49578807300d417484fd0026129c00c850109c2409499a8033011e569c00283dd0ec60f64157842b05664fd405192bf0ad204a40ea810f01ad00960088013006a006428086dd03821d1c24783df004a0ad43b1927509d90096008801909fa140436e848f07be1d1c0e081d7006a0ba41f882c900260a74ad38033052a1f042658005004a084c0ab8439087e065c09887ad066613b440882b1278a02841d6803f0d62024c02f803922fe3b2201cc0390222153c5a48b630e2611da02fca1d143e0a8451840399722153c51940258022006427e85010dba123c1ef87470382004c01a95a700660a5427090252d7207ec02f843f032e00e4012405f85d20fc499a829d0f82023c00c804d088a1d5c3f793f524ea13b415880db00be2b1c5a08b95010a2e7202fc05f0a9a2e445c487a3167d036e5678ba917662d0c042c6950d89017e5aa854d16b5004e0088035053a13f4ad38033052a006428086dd011e13840029497254612d40078d63013e0284187801305fa0abc15884ed0b8a52bc02f81c125c206fc3a38085079607d45c2804c810b00441d684950382075c1f882950f82084c21c843f079a1fc4042809312e2036c1508b5516a60e2c5af40db96c62d841c58b6a81272d5c5cd82a116c902160088295000a010c0888135026d017e0088295000a15a409480d7008703745134013a54613f4ad380190a02138481280050026010c0e0856902520392021c011002612d4007809f2546525c27e80190a0213848128035266a569c01982950dba023c002811b0086333c908404380220a540028a87170a) (q (ReplayFast.packedGroup 6 0x53c41f7809110ee447c8eb824f2a7602dc7d9868d0eba193c82f8f970c123f72021c06109f2010c008804100720014019806109c2003c08d94f10c6612941be808b00fa024c7d1407d802201f413f8fa11f32136c7d2407d97062e2c2a48547145a44345d74043807200140198e7700c21384007927922a2046c27c85d3008218cc25284cb00720014a9080432226185c79980770f2e3ecc022903d1fa901de35c8f3b063213ac983807680870044007804110ee093c01c92632a42447c03084e124f2454408d84f90c6612942548129008602f435c8f3b0632025493e859b121254ec03e87c909a5025630b8c0b035a3af403bc077284a203ca2891fc80ef00449d48499071e47f2021d2790072001439a81190fee1fcc62187af079a06b403b83ab1a46349c68e88c719f10106008800f00c212942708039000a252c14a804110ee447c74b913100fe3f1c01284f90086025412680c50c4a0bd430b8129031e10d421c843f0b06033ca1286350de21c6440783cd0f5e48b4a62805301410256008804300c2003c2528039000a252c14a84e100823a5c03f8fc7004a13e42e99131099653c41998095025200144ee8fb3030a3f5204ac00f22623a5c312801110ee0ba400791131d5217f430b858309da0564158880f2496028a021c01100c2003c2528039000a252c14a84e100823a5c03f8fc7004a13e4898911f10ee1804303800d1f7a54ec31288eb049a1e4415c8084804b2e1438c910d008604cc0128b8080ff0fdc08d4061807200140198061006e39da030cd2b09fa13fc007807f095e1c94020811f011e0254276806123fa148c1a38d9880c3004427f806100ae003c02a915100fe13f425787250082475ca90811f0c62014c8b980390dba1a3440286fd0a56016c88b8fb314fa3f6204ac4ff00c2015c007805522a201fc27e84af0e4a010488f9521023e18c40299173011e00e428393031de206b42bd8fb3222e366430b805b1fb2201453e407f895e00e400280331cee01a600884fd001e1c94a7684ed0b16141c88f92b7226201a4051807f0b06074c3b883150c4901fe007872529da13b428383e080d316f40344061801e12bc39284fd013e0184a7684ed0b7a162c020911f256e01a60a0935880c312bc007809f008221dc88f823f18f5010601c8005006639da01cc04b2ade139c018807f010100ce01980390082017426f827f00220704385811b001e018404a896100d244d488e85531251025600881c10e16046c00784a5012a01a489a911d05320f045438d8912a213e419589ca80c30704385811b001e0184252808b012b25944b185450a92151c4b3891d12de184c887408b802201a49319135223a0bc2030c01112c2498c4bd405f8022017409485691472498c51040418e1600cc26f803904ce34a46958fb304fe32f4022925d1fb245fc279882702ae3f3c45380651f723f5201fc03d21ae1384a3f889f0a1d00e60198039007e137c008870b001e49e48a881c10236476408c910720be004486581c11a9a416c8238d4f1a96177c032852f008a5b3c39f88ad190a31dc25e83ad18fa232c3ce87990c1e042c31c863d06ba0e342859058807300cc01c803f80223e8a01cc011006a070402e800f0c5e1c2c045811b0072184c27e8501208e416c79784a50d7a0194297863b115e31cc63388210aae19e201cc011038200d4007910720b600440e0811920be1e6c2ef84df0e7e21c402084c4806b004482e4033816a01bc92e882f104221fc13f84d7096e00cc7e3800f24f2454431781c123b20464b1e90b520621b341678681066e1f9c3e7861c806702d40378cbd216500962a48b86803301946088ed88027149428f80351b3d003e00880130032569c002870b0116003c01e925f233a13e401f89df1a7e01a414c83c1223a02640198025172e070430786130262417ca05807c804b004401995a70026003c92f84f900321c2c045803d233a00fc4ef806905320f0469f802500c2184c82f80e100f900960088013001e497c27c80190e16022c01e919d007e277c13b80332b4e01a488e8099099600140e0860720be01bc00881130e7e3e947cc86bf004900ce0088013001e497c27c80190e16022c01e919d007e569c4ef8069223a0a6402f80332b46181c01c40919cf239ecb8f8e6c8073277c8ce803901221cc433b86512bed02464ef83c1233a03843ed8c9a8067004402f95a70026003c92f84f900321c2c045803d233a00fc4ef940300720014019918d0132018406888b90d8632f433b809480c30044ad38013001e497c27c80190e16022c01e919d007e277ca01918d00d20a641e083211a7e031c88185290c2e018440787570e5e0a6c30f8c0a80c31efc3ae80aa807f5514895920f01a900ce008805f001e4674009925f09f2569c01e80c700321c2c04580050c1e184c0198e8f097e277ca018d3f064201a488e84790532026401f964301c2193c64d906d022201843978763132101867a18f23197a393201fc01128060c8469f8479223a344c07780a3002a06fc0fc8c6b007d017e007919d2b4e54848eb806100b6070402f40618022003c8ce8013223e1664a908f3323ae21dcad3800504fe497c27c80190e16022c03081c10c0e0cb4747953b222e277c04c8d130226028c94780858c9e3f6a030c00f233a004c88f85992a42) (ReplayFast.packedGroup 6 0x151c803815d1e61010e01c8005001e010c0308e97145e14ec29e805709c234ec1d28103014a28843108649062a56c43388c6e808700f4a55811a8083009c01981d7007200142b48129001a007c007935726b6496c311815726e600f4a5584af099601ac0af8829104e20b43c38193106a229c8e99107011a0b3c020852d097641f40cf908880834d6c3ab85710c02172c0588a8707d640c2013c00d006600e400291952b86149c265802724b64d740ab815e804f00348ca84cb0a4e570c0198039000a010c056810900d620a4417883510fe0764027804100f235fc16c80272bfe056c7c140ad801a00ec29389050072010c03091950996570c01981d7000a03fc0d280e7002a02b45bb40ff81122b04048815f1432056c0b981131ec1010e021800d232a132c29395c30076022401981d70072001407f8121120a586cb57815f9582007c046917f106e01148be952720f9048600786310c66149c01d803303ae00e490180e51cde0e5c1c783bd24e20fb412984ed260e482c05540ff801e0034293803b0066075c01c801704820874a4982dd2442027a021c00d0a4e570c01d800f00a2010c6b597330482524a021c00d00a2003cae1804309da188c07f91950996149c01d8039000a1804957925b26ba11d4923815715821a3420d917e80a3003cae1804309da188c2938e9726e64d6c29d40438ae207ba006c121006600e400281d7001e18bc2b4804300a2015c270947f001a3604803803d0965003601981d7007204a4002800f001a137c4458a2104960182090c0330072001402884e11a7651fcadf86370a5a144c64e803300720014007862f0226549c26f882f105a208446584f30cf63404709812121724bdc85f4051803e075c64e95271052209c41a88a709e64204028914f217205c472a8027011a0b2416785e480870b6413c802300860854046415d85b209e4011816d021a010c013401180222c0a0acc01127dd055600884f082a3004428b414f80221a9a07cc01101f105360088fc0829700443b841498022333a0a3c011111d041e008810680eb004403a414580224e8a0a1c011031105060088e9e827f0044b20407b802201ea09ec011116d04ee00883208273004467241378022267209ac011062d04ce008959c818b004406241318022500a095c0110f8d04860089464823f00448734119802234fa08ac01117f1043e0088200821700448ee41018022417a07ac01117b903be008887281d7004493140e9802254ea072c0112239038e0088f1681c3004482c40df8022411a06ec01119d9036e008905a81ab004437140d180223522066c0111a8d031e00886de8187004437040bf80220c6a05bc0111ebd02d600884988167004424f40ab80220be204cc01105e5024e00882f48123004417e408f80220bda03ec011053101860088294808720ec8ac883680833fe4803914f201d00ce0088043001e0184252804103821c2c08d8039006621dc93191212232001403e802504fe022e008905920b6411c4638f1680fb0044021800f00c2129402080332242451488c911f038200e4002861309f2080c1028fbd02321e44327866309a5010e0088061099601043858039000a003c317807d2ab6476435e905320fa42cc13f8042810b0044822804320a901f6008804100c20704385811b001e00e4019887724c6447c89091b3228a00147de81190f2201f428086dd28524b0c897808b010a09fc829408b980e42d2042cb8f17362d745da8bb10b5617fa03ec79109f2081432790b480c300440208033224246cc88c911f038213f427f943f0c2607e43d691e70db900ce01c800500663b2400880410382018427e8613023201f43b4800f24f24544b1e811b2852441c8f68039000a00cc1a6808b010a265408086331d4e26c2045c011052a0924931911d053218cc5e683c11d4e2c0c09084611dda028c3b19552810b07045bc8b7d16de151c2aa8b6d1442030c0fe8b7b16421f0c2d890c480fb0044020806109fa184c36e84fe80c3004401c800500663a740078039000a00cc03084e1099601040e0862f1d923ad476b8065115e20847948edf0c2647642808edd0d7a386a030c011000a09fc74e4043a8123042020c039000a00cc73b801100fa010c280800f008218cc03084a509c2132c01c800510ee447ca9091d724c6021408d80250116023c543873b0e960e4c1c8829b113a54ac059827f00223e847cc8f9f0baa08ba047c0110072480c09494712a560a6a045c011001e00e49318025000a2c443698e8f2a762a1c0949113285e145c2af40858022003c01c887724c601048eb9521223e01f40218501011e18c43198061094a13840028475010a15e416386a30da63a3c8af953b131e3f6a042c01100fe1c1c012827f1a3101f60208039000a00cc738805baa42016a021c06109f2003c0208633094a12a42708039000a00cc02186010c0e4ee40068ea71d1e01f439c80ff0b7216fc9b2853f0c0a13b405192d3010a0b1c8eb8090810b4ee49b6837701d63d14042407d807200140198e7700220184270800f00fa49e48a88041008605c446687d10c0e3a3c31986011d4e00e400684f9094a21dc88f824f2a7602dc27593070116193c9d9922e811734bc69680f480fb004403080410086181c747800f0c66180475384f90c62138401c80050066)))) (q (q (ReplayFast.packedGroup 6 0x11cc4b7895b0cb21c341b786d1110613e44808e810e5500560198039000a0034030827f123a044c16480270012003c3178e8305521c2c011803b1b0a3abc00a80a7008a4404050881f1d21009e01c8005001a09fc030803303ae003c43b911f0e163a5c00984a500fe258c4b2802707e223ac21c812912b624741d888870a05009e01c800d00c2001413f8033001e3a5c385801300fe2594252896310ee009c4af846d009d009e00c87c103ae116c08580b5022a24741e2895b0226140c4b788bf1202528200cc1d7026602cc4af4013806e01a4257400d8012003476480118066075c01c805a801b00e4002827f0066075c007862f0226137c7b6882f104200342f680110cf61a0477386370e76480c072812916a2004c9d0896d09f23a02009c00f0c5e00e400284df04fe00cc0898f6d105e2084008867b0c6e2d44340873f104e229c01c800509be002475a8edf008a491403280131db900460088033007200140898f6d105a474c00695ef00121b0c366804f2a42398476e8edf2536004e9238ed6802300cc01c800502263db441691d3001a57bc2f68827114e137c13f800f0c6200f400480110032004c7738139004e1b34014813b1dbe013c30381e11dae00fc0328eb4803300cc01c800502263db441691d3001a57bc007863103ae04a477491a103c2013a006c033007200140898f6d104e229c13f800f0c6218cc00481d7001a004401a920301ca04a48d0801909c234ec076864880334684774930309da04a40f080af007a0014020948d0ec61a149b088d900323ac2020c4ed28e204a4a3e973301f606e48de80d90fc60ad48ef40358072001426f80330226003c01391350e1624a449b81df094a24cc49586590aae3b9a014c00f004e08ec89a8039000a09fc008803d00121af436184fb1dba138425281711ad62a1a013c039000a00cc0898410802700cc01c800504fe044c00780eb123900460198039000a044c0eb800f10ee54ac0759578801b00cc01c800502263db441691d3105e21fc13f800f0c66075c006801310ee447c8eb80110e160b2407581572bfe247443a8129221a444c74090390c0e40d2009c00d00123b440198039000a044c7b68827114e20bc41084df04fe003c318803d001218bc6778cf31e523b7c74a860d0026053ca5590011db90036004800d1cc200460198039000a044c13f81d7001e21dc88f952101d624740949471021e444c576895e801b00cc01c800502263db441691d3105e21fc13f800f0c6600340088877223e548438582c901d6055caff891d10ea44343478e8080230024768800d053a00cc01c800502263db441388a7105e2084414884d09be09fc007803d0012075c31780110082009c01a94ab0051010614e8ebf1e521e1c76f40358eae00cc01c800502263db4417887f04fe003c318800903ae57fc01a935724b61a349239107255e104c8364035a0d21e1c76d402980ca4e7c1718ea119ba0fb47204011801a0042013c4a50a4e04a451c80eb144100460198039000a044c7b6882f104220a403684df04fe003c3188633001218bc0278cef19e63ca41f692711dbe3924306802122f65632006c033007200140898f6d105a474c417887f04fe11b41669565066e174c35e8500801300e4002800904fe00340088527004d004600695bf01be009c00695bf001200e4002802900220132014c03300720014066914f0dee1cd47ab80d08023003c318863300720014006803b095e132c1a5803301120fb40278173005200d420192c30a5a004495296c9106500a600f805900dd00360048039000a09fc071800d00720014004827f00dd00360198039000a0434004827f001a00f40eb812909e600a49c7914f006a038406d8601248e0552014c039000a003401f800904fe037a006c0090072019a004c03300720014006800901c604340eb81290052018448e4029807200140198029001201bca938827114e075c006812901c6043400f803d007e037c880914f097600d406d852d0c024fe40aa403f807e0fca006c00d00530024013c4f301c10036004806f2b8600240198039000a549c4148835001a149c01c800f00c20144012860d220e3f94080400d8a4e0d2c0eb8005001a0fb4774961a801b007c027946101be0b2407a9101238e00d2004c00d0b0a00cc0eb8039000a003c01381290012144c25284ab0a3e15a4014952709be20b4510805f119604ec030824901d644d416c8ac105b6384c3188a5102722a043c083b30dca2a0a014c03300720014007862f1b02360c798815d200e3aac1f98fe68013009c0198039000a007c0eb856900122b04a4c804f011a11b441d8837107221fc8be91d3065e4974a9381e905fe41f40da890a80130104013803303ae00e4002856902520034044800f001218343c38e470b3e15d42b9802900863c4429e402983ae00142b4812900f21c6489a874b004a00a47bc90af0376285203cc1d7025218bc03c8a870c6618c46c08d830e0d002602080270066075c01c80050ad204a40068089001e18bc883804300f200f431894ab095e132c0358829106a247409d808701d604e4004971d1231021e01c81190262003c124813b007a52ac1f88033000a007c0eb81570326023416482cf0272075423383c101e200e4043800480f3075c0028569025201845128a23145e) (q (ReplayFast.packedGroup 6 0x2c0138035021a004c0108ce709be014441691d300c6013c236816f000e57bc0f4801127ca329a031c0352a724a2c6538165112d00860058027006a04340098d1b027a001ca90804e800f0084236833710f621f4036917d00d6018c2658007287e144c90a4077a5a63fd2039c07300ed021e96e800901f100060e7817103820034027802300fa05640519257055e000448f400f838224640078942810b0e4c1c880be80bb0174274408180ba049a03fc05d025901f602e812880f3017403e406180ba0182002cca900090106020800480ef398c0024075824a0012039c28d000901c6271800480df0474002403180620012015c02b0009012e025800480d31ce428240678b521172032c8910025007600e809680bf1b44009405b97f6004a02cc233098d01460139434804b0094009404d801a1572023c073002500060008012808b00340b44043801a3872020c04b010100fe0e085e280770c54ac7403980ae51b201ac00d19e100ce0068cfc80530034532402784fe004a011c00d00ba05d200fc00b19fd00663a188108027002406e400f88b6042a006c00f06b60032008c6bd027a01ea006c00d1bc1003e06e8011001601747498013001a00440eb800b28360bfc02b8d6311f6003c0828019009e37842368ac104c2076200cc03b113e42ac3b54013802209fc00540118026004413f937f0009004e007801313e10046006800f020a004400f81c100e2149c00c80c900c2522c06a95e500f604f45d78b9f1c85007e1338dac80230044007810519fe357c00cc527033241c401d889f2206015c94b83ed120618c4308915f0ac500469bf800500763b3c008862f22050046113805d113e14cc43e8061001a255c00781050122023c855941b05fe0c540398330801b444c06e800d00220684a8c813726560b24b299119000a003c0828cff1a8a329c4db8d351abe015c4aa8023042e000c67384cb0226489c2f68829105e20b4431887f11964f5c11695ff0c5e0d9c68d94970a26148c2b7856b0cca14b419b946d08d64fd48d48763088900360078105050e0032008c0dd009e446467f8005194e0794673400f801e000c013801119fe00ec25b800b00ba13a425785230a2631a4943800f003218c400f8ce70226054c0f88d308033050c00c4027849a0062012c0471abd007e75287d1136e139200cc0191bc1003e0088cff001e002a00cc35b01ba004467f800b008a4654265801904f20b649a6917f009e056c6bf88968033357c06e801119fe002c044801906b6128c00a801f004a1b2c41b40258016007c7e4808c8033004467f800b01ba32f470740158592471c07c4013a32a01c427440119fbe149c03884b71801003e8ca805d26a9003609a800280130034037870b001e0054008801924f24544126803910ee03ac88f80090066075c0028113004a031431280930252063c21f80cf00264e0422440258066003c00a8011003209340048877223e075ca90824f009e009c79980130a02009430b87f726862642013c0330072001408980110032005488f8877001a075c8898c4302523ef408080e902661cfc53940258066075c00480150a02185c00780110032366425295211e6618c4319870b24f2454408d911f256202f435c807706320252009c0150066075c008801900123664007803910ee03ac88f800d000a13e43698b111f7a040407481508023005438580390996004c797801080330024385811b001a009400c80df0012003406d803300720014089800f0e1653c400a911f02ae21dc075800d0bc208bc29781f1064e1cec28980b70df250fc31d9728804b002400a870b006e003401c8005274e54ac0458019801a01ba004c009001a034c013870b001a0d2c01981d70072003c43b911f07024ee40a584a50052074c4758025058e024c29f80111e6600643038475250a1ccc7748a868033075c7de810101d204cc00c4025801a0e0401481d311d6003c013814b094a132c9dc911f10ee1c2c01981d723ae4ed474b91330a7e009427c86071f7a040415c80e90c9d0096007803910ee03ac385800d000a18bc28086bd006a0134012403582920212014c00f004e052c252870b0c024d5c9ad84750c464dcc8eb868c804f1c2c00a911f004e069c1284027801a005492381011f7a00cc0eb8877223e03a4126838103a623ac312806f02663ccc00cc0750fc90056006800901a500360138039000a003413f8061006600240148963002a1c2c00c800503ae3abc750811308da24744af9471021500660198039000a0034030827f0052258c00a80190e161f04013800903ae00d40898f6d123a209c07b812f114e3d141e5806512be3a04236868e806b3a0c751872d05ae3b2c4ab92c3013100a60138039000a003413f80610012003c25289610e160d3426b8eae802b00e4002800d04fe0184019851307e2009c00481d70e1600a400a84af12c200ec1a681290552035a00ac039000a003413f8061006600544ab81d709f21b44195895f006a03dc7a2403580720014006827f00c200cc0138009006900a6002827f00c2259c014803597d62472014c1d701ee04a47a2812f0176257c1d683cb077a11cc4b7895b0e1a45a408b401587e200e4002800d04fe018401981d7001e005490180f70e1604a47a2812f22a202ec01d895f075a0f2c1de896b095e) (ReplayFast.packedGroup 5 0x147c017808501de14f403f807719ce011c002805d018e4f140ed401b8042007c01e8015233e0014004801119ce00a401981c1003a12d43189109018e05347fa87c11116555c883801b122a08740a2902d02f5008600f803d002a467c002800919ce00a494b8021096a18c497140218b1255d428f8015000a00240088ce7005200cc006801f007a008404280ef00fe4c5405c87591aaa071410640218a3e00f48cf8009001a087400d8021262a02e407e820a80430874189925101720ef41e38fa9055e477a00ac0050012339c0148033003e00f40e0805700a6026c00e80310a3e0054017925109da15d42c585932542082c22a9608802b002400f8057003a00cc04d805500a600440068005028a021403f82110b320822008c009003e0704002801100ae00ac01880148023007c01e8009000a467c008802b002b00a40104011803e00f48cf91210012005401992970382001486b86a9002200e444596a500363aec25a824b047e009c59b4039a1ae3fd401c86ad25c500cea0d8009038200ac01a8009000a00cca848d30806700246a24029838201940144021801200840024031806635cca848b4480570024673402180ba3aaa00fd12100120014009803519ce37846af827905b2007c027802101aa14c40b0805a804300240e080050022017a00fc1110182132c02840058062012c8cf801f001200ac25a8525000a0354063861125f249e404f80a10256070c35284ed0b2616446bc8c19004254c2002c005003e01c401584b50a4a147c0e0800900220034025919f00f61f04484803f2bc2027c0508369038602e488d86b31af247f201fc7c1007e07040258ce7028e019c267928f2aae0272015c00500e2007c0e0800900220034252801d22623a5c29d8041018e053401587c11211010674b801f00964be493c95e1013e4e340e180b9003500ae3e0803f0382339c0a387b70f363294641854718e1001600f81c10012004401f800d009600ac25784b100920104002851f2b7244d40ef806f00b201b4035808719ce351497c84db028d01b61e38247023e0504047830f1be202e2035cbd117c601ac5fa4059803e01bc004800d00960354063805924f202e4125811e80d72fbc2a884b90fa9007e004801e80cb0414a848d6e80c724841e0826500f101460bc8111084900ae01591b88043116c24a92e0800f001c0048013136e34d46bc803519fe00dc8a291b3224204fc0278897194e3e74054965718ca213c70788412d9e339c699807500e5001e004800b006a34d40098087000e383c361830100ca339a003c0090016075c006807d0012002c043800700c2009c68b8034800f))) (q (ReplayFast.packedGroup 4 0x9e000835a8047002467f40218002000a00fc2e9000d00560048001194e005478a401d81e62c7a00ac877002a447c00dcf15003500560008ca7002a3c52002c00525f1005600080130f82001c17492c3009e1e440e580c308de00540e0801b107e30d41028c8f0bb234c200dc001194d005600087c1020d00466878006800b005c986400180120014008801b001a01f40008013002a007448e82791abd007600280110036003403e800100c2005648f8087002600148e380c7126a0ca41958323123a018c4934001800a0054008801b001a01f40098585003a007c113800101560fc421f8435085610e449c8927124a248c38887510a3a208c4868778800300440098005001a01f400d8015003a007c17292c30352339c0008047018e24d200fc0050122023c1f8843f086a10ac21c829d1272249c49289230e220ebc1ea8895110a0db413c8061123900760088005002a006c006807d123233fc6f0816d0069006e021802311750056008800d002a001403e801319ce008c0308410802b004401b80071ada0014006807d252e478c1738ae70322339c73f83590d16005400e805d00d216642a54015806e001c6b691e303220b9c1ac821d00ae0c4403b890b02460afa008c01f03820014004803d001a00cc0088ce7005200548cf80210036) (q (ReplayFast.packedGroup 3 0x584c44b8d5f004a1af406540038002000c0008011002a00140039453009a006c00f932b276a00740ee8315163e00ec8e8963f002e08841118423085e15e405293670e0e06d42de85c703d2216442681c90032215200ec0050086002a007c02b035600444a1801b27720704006800f12321224040401b802a053400e801a8023008c009846d009e0044014402b8002097a014c00100460024005800d03ae000c021807d00520c0c0b88045123100a6000802303ae0024006800b00fa010c30a8083125d008e0048004803b093400340058046009c00a81c1029a37848d9800724f2001400e962528520c543b0801f2481) (ReplayFast.packedGroup 1 0x120054000800d003607040138005001600740018caf1af600b40074003802a000c0278007000a002c00d80131a3600d4010817124de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35871 : (runProg 6 (evenMask 217) (s35871,get4 s35871 0) p35871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h71 h72 h98 h103 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3305,(R (R Z7543 u54 54) u118 118),(R u1 Z3 1)⟩,⟨Z815,Z4909,Z815,Z815⟩,⟨Z1508,Z5591,Z1508,Z1508⟩,⟨Z2463,Z6821,Z2463,Z2463⟩⟩,⟨⟨(R Z190 u72 72),Z3563,(R (R Z7784 u54 54) u118 118),(R Z190 u72 72)⟩,⟨(R u52 Z1009 52),Z5018,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1641,Z5832,Z1641,Z1641⟩,⟨(R u52 Z2673 52),Z6951,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1152,Z5171,Z1152,Z1152⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6206 u108 108),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2942 121),Z7197,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z698,(R (R Z4806 u8 8) u72 72),Z698,Z698⟩,⟨Z1355,Z5383,Z1355,Z1355⟩,⟨(R u101 Z2322 101),(R (R (R Z6642 u54 54) u108 108) u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,(R (R Z7395 u54 54) u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R (R Z7585 u54 54) u118 118),(R u1 Z37 1)⟩,⟨(R u65 Z868 65),Z4942,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1528,Z5698,Z1528,Z1528⟩,⟨(R u121 Z2516 121),(R (R Z6860 u54 54) u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3615,(R (R Z7815 u54 54) u118 118),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1053,Z5038,Z1053,Z1053⟩,⟨Z1657,Z5865,Z1657,Z1657⟩,⟨Z2833,Z6983,Z2833,Z2833⟩⟩,⟨⟨Z603,(R (R Z4737 u8 8) u72 72),Z603,Z603⟩,⟨Z1203,Z5198,Z1203,Z1203⟩,⟨Z2150,(R Z6322 u108 108),Z2150,Z2150⟩,⟨(R u121 Z2978 121),(R (R Z7262 u54 54) u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,(R (R Z4847 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1388 91),Z5404,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),(R (R Z6707 u54 54) u118 118),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3231,Z7429,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3415,(R (R Z7640 u54 54) u118 118),(R u1 Z90 1)⟩,⟨Z918,Z4960,Z918,Z918⟩,⟨Z1547,Z5761,Z1547,Z1547⟩,⟨Z2613,Z6908,Z2613,Z2613⟩⟩,⟨⟨Z480,Z3713,Z7842,Z480⟩,⟨(R Z1091 u69 69),Z5075,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨Z1811,Z5998,Z1811,Z1811⟩,⟨(R u52 Z2865 52),Z7014,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z648,(R (R Z4756 u8 8) u72 72),Z648,Z648⟩,⟨Z1234,Z5333,Z1234,Z1234⟩,⟨(R Z2221 u108 108),Z6442,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3075,(R (R Z7291 u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨Z754,(R (R Z4869 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1425 91),Z5443,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z6748,Z2415,Z2415⟩,⟨Z3264,Z7467,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z161,Z3488,(R (R Z7702 u54 54) u118 118),Z161⟩,⟨(R u27 Z954 27),Z4994,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1591 91),Z5787,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2656 52),(R (R Z6929 u54 54) u118 118),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z501,Z3758,Z501,Z501⟩,⟨Z1123,Z5099,Z1123,Z1123⟩,⟨(R u98 Z1845 98),Z6070,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2909 u118 118),Z7036,(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨Z676,(R (R Z4789 u8 8) u72 72),Z676,Z676⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5364,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2240,(R Z6574 u108 108),Z2240,Z2240⟩,⟨(R u121 Z3144 121),(R Z7346 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z784,(R (R Z4893 u8 8) u72 72),Z784,Z784⟩,⟨Z1483,Z5483,Z1483,Z1483⟩,⟨Z2442,Z6782,Z2442,Z2442⟩,⟨Z3280,(R (R Z7498 u54 54) u118 118),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3309,(R Z7550 u108 108),(R u1 Z10 1)⟩,⟨(R Z824 u72 72),Z4914,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1512,Z5601,Z1512,Z1512⟩,⟨Z2470,(R (R Z6826 u54 54) u118 118),Z2470,Z2470⟩⟩,⟨⟨Z247,Z3570,(R (R Z7795 u54 54) u118 118),Z247⟩,⟨Z1026,Z5024,Z1026,Z1026⟩,⟨Z1645,Z5844,Z1645,Z1645⟩,⟨(R u101 Z2745 101),Z6957,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨(R u71 Z1180 71),Z5176,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2100 121),(R (R Z6224 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z7206,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z702,(R (R Z4811 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1363 27),Z5392,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2352 u45 45),(R (R Z6661 u54 54) u118 118),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3203,Z7410,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z7607,(R u1 Z43 1)⟩,⟨Z898,Z4946,Z898,Z898⟩,⟨Z1533,Z5734,Z1533,Z1533⟩,⟨(R u121 Z2529 121),Z6869,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u1 Z411 1),Z3644,(R (R (R Z7820 u54 54) u108 108) u118 118),(R u1 Z411 1)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5042,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R u98 Z1754 98),Z5872,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2839,(R (R Z6989 u54 54) u118 118),Z2839,Z2839⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4741 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1214,Z5314,Z1214,Z1214⟩,⟨(R u98 Z2163 98),(R (R Z6338 u54 54) u118 118),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2982 121),Z7267,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z718,(R (R Z4852 u8 8) u72 72),Z718,Z718⟩,⟨(R u91 Z1392 91),Z5409,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6717,Z2382,Z2382⟩,⟨Z3239,Z7438,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R Z7660 u108 108),(R u1 Z104 1)⟩,⟨Z924,Z4967,Z924,Z924⟩,⟨Z1551,Z5767,Z1551,Z1551⟩,⟨(R Z2642 u116 116),(R (R Z6914 u54 54) u118 118),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z485,Z3726,Z485,Z485⟩,⟨Z1095,Z5082,Z1095,Z1095⟩,⟨(R (R Z1817 u97 97) u103 103),Z6012,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2869,(R (R (R Z7019 u54 54) u108 108) u118 118),Z2869,Z2869⟩⟩,⟨⟨Z657,(R (R Z4763 u8 8) u72 72),Z657,Z657⟩,⟨Z1242,Z5344,Z1242,Z1242⟩,⟨Z2227,Z6476,Z2227,Z2227⟩,⟨(R Z3101 u108 108),Z7301,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z760,(R (R Z4878 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1429 91),Z5462,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2429 u103 103),Z6755,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3268,(R Z7472 u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z165,Z3495,(R (R Z7724 u54 54) u118 118),Z165⟩,⟨(R u91 Z971 91),Z5003,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1598 91),Z5793,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2660 52),Z6934,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z508,Z3794,Z508,Z508⟩,⟨Z1129,Z5125,Z1129,Z1129⟩,⟨(R (R Z1869 u108 108) u116 116),Z6082,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2930 121),Z7180,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z680,(R (R Z4793 u8 8) u72 72),Z680,Z680⟩,⟨Z1321,Z5370,Z1321,Z1321⟩,⟨Z2244,Z6594,Z2244,Z2244⟩,⟨Z3162,(R (R Z7367 u54 54) u118 118),Z3162,Z3162⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4897 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1495,Z5491,Z1495,Z1495⟩,⟨Z2446,Z6795,Z2446,Z2446⟩,⟨Z3284,Z7506,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3313,Z7560,(R u65 Z21 65)⟩,⟨(R Z828 u72 72),Z4918,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1516,Z5643,Z1516,Z1516⟩,⟨Z2477,(R (R Z6836 u54 54) u118 118),Z2477,Z2477⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3589,(R (R (R Z7800 u54 54) u108 108) u118 118),(R (R Z294 u69 69) u72 72)⟩,⟨Z1036,Z5029,Z1036,Z1036⟩,⟨Z1649,Z5849,Z1649,Z1649⟩,⟨Z2813,(R Z6964 u108 108),Z2813,Z2813⟩⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,⟨(R u71 Z1188 71),Z5180,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨(R Z2112 u97 97),(R (R Z6282 u54 54) u118 118),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z2953 57),(R (R Z7224 u54 54) u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,(R (R Z4827 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1379 91),Z5396,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,Z6666,Z2361,Z2361⟩,⟨(R Z3208 u118 118),Z7417,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3359,(R (R (R Z7615 u54 54) u108 108) u118 118),(R u98 (R u65 Z65 65) 98)⟩,⟨Z906,Z4950,Z906,Z906⟩,⟨Z1537,Z5743,Z1537,Z1537⟩,⟨(R u98 Z2577 98),Z6877,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u65 Z441 65),Z3651,(R Z7825 u108 108),(R u65 Z441 65)⟩,⟨Z1072,Z5048,Z1072,Z1072⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5966,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2850,Z7003,Z2850,Z2850⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4745 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1224 u8 8),Z5320,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2179,Z6350,Z2179,Z2179⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7275 u54 54) u108 108) u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z722,(R (R Z4857 u8 8) u72 72),Z722,Z722⟩,⟨(R u27 Z1397 27),Z5415,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6722,Z2401,Z2401⟩,⟨Z3247,Z7455,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R Z7667 u108 108),(R u65 Z118 65)⟩,⟨Z929,Z4981,Z929,Z929⟩,⟨(R u27 Z1560 27),Z5775,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2648 52),Z6918,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z491,Z3743,Z491,Z491⟩,⟨Z1100,Z5089,Z1100,Z1100⟩,⟨Z1825,Z6026,Z1825,Z1825⟩,⟨Z2879,(R (R Z7024 u54 54) u118 118),Z2879,Z2879⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4776 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1250 u72 72),Z5352,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2231,Z6498,Z2231,Z2231⟩,⟨(R u57 Z3112 57),Z7324,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u71 Z768 71),(R (R Z4884 u8 8) u72 72),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1455,Z5469,Z1455,Z1455⟩,⟨(R Z2434 u103 103),Z6759,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3272,Z7477,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z176,Z3522,Z7770,Z176⟩,⟨(R u91 Z980 91),Z5008,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,Z5813,Z1622,Z1622⟩,⟨(R u52 Z2664 52),(R Z6939 u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3822,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1138,Z5141,Z1138,Z1138⟩,⟨(R u38 (R u37 Z1909 37) 38),(R (R Z6091 u54 54) u118 118),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u121 Z2934 121),Z7186,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z684,(R (R Z4797 u8 8) u72 72),Z684,Z684⟩,⟨Z1331,Z5375,Z1331,Z1331⟩,⟨(R u101 Z2304 101),Z6606,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3177,(R (R Z7374 u54 54) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4901 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1500,Z5500,Z1500,Z1500⟩,⟨Z2450,Z6800,Z2450,Z2450⟩,⟨Z3295,Z7516,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R Z7571 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z849 1),Z4937,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨Z2485,(R (R Z6853 u54 54) u118 118),Z2485,Z2485⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3598,Z7807,(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1040 u116 116),Z5034,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1653,Z5853,Z1653,Z1653⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6975 u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z592,(R (R Z4733 u8 8) u72 72),Z592,Z592⟩,⟨(R u71 Z1194 71),Z5187,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2129,Z6304,Z2129,Z2129⟩,⟨(R u121 Z2974 121),(R Z7241 u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z710,(R (R Z4836 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1383 91),Z5400,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,Z6686,Z2368,Z2368⟩,⟨Z3214,Z7425,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,Z7622,(R u65 Z69 65)⟩,⟨Z911,Z4956,Z911,Z911⟩,⟨Z1543,Z5750,Z1543,Z1543⟩,⟨(R u52 Z2597 52),Z6902,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z455,Z3692,(R (R Z7834 u54 54) u118 118),Z455⟩,⟨Z1081,Z5065,Z1081,Z1081⟩,⟨Z1773,Z5978,Z1773,Z1773⟩,⟨(R Z2857 u103 103),(R Z7009 u108 108),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4749 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨Z1228,Z5324,Z1228,Z1228⟩,⟨Z2211,(R (R Z6391 u54 54) u118 118),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7281,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z727,(R (R Z4865 u8 8) u72 72),Z727,Z727⟩,⟨(R u91 Z1421 91),Z5432,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2409,Z6726,Z2409,Z2409⟩,⟨Z3259,Z7462,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3470,(R (R Z7675 u54 54) u118 118),(R u65 Z129 65)⟩,⟨Z933,Z4987,Z933,Z933⟩,⟨(R u91 Z1584 91),Z5783,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2652 52),Z6924,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z497,Z3753,Z497,Z497⟩,⟨Z1107,Z5093,Z1107,Z1107⟩,⟨(R u52 Z1835 52),Z6044,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2905,Z7029,Z2905,Z2905⟩⟩,⟨⟨Z672,(R (R Z4785 u8 8) u72 72),Z672,Z672⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5357,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2236,(R (R Z6524 u54 54) u118 118),Z2236,Z2236⟩,⟨(R u121 Z3137 121),(R Z7336 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z778,(R (R Z4888 u8 8) u72 72),Z778,Z778⟩,⟨Z1475,Z5474,Z1475,Z1475⟩,⟨Z2438,Z6768,Z2438,Z2438⟩,⟨Z3276,(R (R Z7486 u54 54) u118 118),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z183,Z3545,(R Z7776 u108 108),Z183⟩,⟨Z1001,Z5013,Z1001,Z1001⟩,⟨Z1630,Z5822,Z1630,Z1630⟩,⟨(R u52 Z2668 52),Z6944,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3830,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1145 u118 118),Z5153,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2054,Z6174,Z2054,Z2054⟩,⟨(R u121 Z2938 121),Z7193,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z688,(R (R Z4802 u8 8) u72 72),Z688,Z688⟩,⟨Z1349,Z5379,Z1349,Z1349⟩,⟨(R u101 Z2313 101),(R (R Z6620 u54 54) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3183 u54 54),(R (R (R Z7380 u54 54) u108 108) u118 118),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨Z807,Z4905,Z807,Z807⟩,⟨Z1504,Z5507,Z1504,Z1504⟩,⟨Z2454,Z6809,Z2454,Z2454⟩,⟨Z3301,(R (R Z7536 u54 54) u118 118),Z3301,Z3301⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3306,Z7545,(R u1 Z5 1)⟩,⟨Z816,Z4910,Z816,Z816⟩,⟨Z1509,Z5593,Z1509,Z1509⟩,⟨Z2464,(R Z6822 u108 108),Z2464,Z2464⟩⟩,⟨⟨Z191,Z3564,Z7786,Z191⟩,⟨Z1016,Z5019,Z1016,Z1016⟩,⟨Z1642,Z5834,Z1642,Z1642⟩,⟨(R u101 Z2738 101),(R Z6952 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3861,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1173 u7 7),Z5172,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u57 Z2067 57),Z6210,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),(R (R Z7199 u54 54) u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z699,(R (R Z4807 u8 8) u72 72),Z699,Z699⟩,⟨Z1356,Z5386,Z1356,Z1356⟩,⟨Z2325,(R (R (R Z6644 u54 54) u108 108) u118 118),Z2325,Z2325⟩,⟨Z3196,(R (R Z7396 u54 54) u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,Z7586,(R u1 Z38 1)⟩,⟨(R u65 Z875 65),Z4943,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1529,Z5699,Z1529,Z1529⟩,⟨(R u121 Z2519 121),Z6861,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3616,(R (R Z7816 u54 54) u118 118),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1063 u5 5),Z5039,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1658,Z5869,Z1658,Z1658⟩,⟨Z2834,(R Z6985 u108 108),Z2834,Z2834⟩⟩,⟨⟨Z605,(R (R Z4738 u8 8) u72 72),Z605,Z605⟩,⟨Z1205,Z5243,Z1205,Z1205⟩,⟨(R u98 Z2152 98),Z6326,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u121 Z2979 121),Z7264,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,(R (R Z4849 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1389 91),Z5405,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),(R (R Z6708 u54 54) u118 118),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3233,(R (R Z7431 u54 54) u118 118),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z7652,(R u1 Z91 1)⟩,⟨Z920,Z4963,Z920,Z920⟩,⟨Z1548,Z5763,Z1548,Z1548⟩,⟨Z2632,Z6909,Z2632,Z2632⟩⟩,⟨⟨Z481,Z3716,(R (R Z7846 u54 54) u118 118),Z481⟩,⟨(R Z1092 u69 69),Z5078,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6002 u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u52 Z2866 52),Z7015,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z650,(R (R Z4757 u8 8) u72 72),Z650,Z650⟩,⟨Z1236,Z5337,Z1236,Z1236⟩,⟨Z2222,Z6460,Z2222,Z2222⟩,⟨Z3091,Z7292,Z3091,Z3091⟩⟩,⟨⟨(R u71 Z755 71),(R (R Z4872 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1426 91),Z5452,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z6750,Z2418,Z2418⟩,⟨Z3265,(R Z7468 u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,(R (R Z7709 u54 54) u118 118),(R Z162 u8 8)⟩,⟨(R u91 Z964 91),Z4995,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1592 91),Z5788,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2657 52),Z6930,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z504,Z3763,Z504,Z504⟩,⟨Z1124,Z5100,Z1124,Z1124⟩,⟨(R u98 Z1848 98),(R Z6074 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2911 u116 116) u118 118),Z7173,(R (R Z2911 u116 116) u118 118),(R (R Z2911 u116 116) u118 118)⟩⟩,⟨⟨Z677,(R (R Z4790 u8 8) u72 72),Z677,Z677⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5365,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨(R u121 Z3149 121),Z7347,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z787,(R (R Z4894 u8 8) u72 72),Z787,Z787⟩,⟨Z1487,Z5484,Z1487,Z1487⟩,⟨Z2443,Z6787,Z2443,Z2443⟩,⟨Z3281,Z7499,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3310,Z7552,(R u1 Z15 1)⟩,⟨(R Z825 u72 72),Z4915,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1513,Z5606,Z1513,Z1513⟩,⟨Z2471,Z6830,Z2471,Z2471⟩⟩,⟨⟨(R u38 Z267 38),Z3572,Z7796,(R u38 Z267 38)⟩,⟨Z1027,Z5025,Z1027,Z1027⟩,⟨Z1646,Z5846,Z1646,Z1646⟩,⟨(R u101 Z2746 101),Z6958,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,⟨(R u71 Z1182 71),Z5177,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2102 121),Z6226,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7210,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z703,(R (R Z4812 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1372 27),Z5393,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2356,(R (R Z6662 u54 54) u118 118),Z2356,Z2356⟩,⟨(R Z3205 u118 118),Z7414,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R (R Z7609 u54 54) u118 118),(R u65 Z62 65)⟩,⟨Z901,Z4947,Z901,Z901⟩,⟨Z1534,Z5735,Z1534,Z1534⟩,⟨(R u121 Z2532 121),(R (R Z6871 u54 54) u118 118),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u1 Z424 1),Z3645,(R Z7821 u108 108),(R u1 Z424 1)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5043,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u98 Z1758 98),Z5954,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2841,Z6990,Z2841,Z2841⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4742 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1216,Z5316,Z1216,Z1216⟩,⟨(R Z2166 u108 108),(R (R Z6340 u54 54) u118 118),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7269 u54 54) u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z719,(R (R Z4854 u8 8) u72 72),Z719,Z719⟩,⟨(R u91 Z1393 91),Z5410,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z6718,Z2388,Z2388⟩,⟨Z3240,(R (R Z7441 u54 54) u118 118),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,Z7661,(R u71 (R u65 Z115 65) 71)⟩,⟨Z925,Z4970,Z925,Z925⟩,⟨Z1552,Z5770,Z1552,Z1552⟩,⟨(R Z2644 u116 116),Z6915,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z486,Z3727,Z486,Z486⟩,⟨Z1096,Z5083,Z1096,Z1096⟩,⟨Z1818,(R (R Z6018 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u52 Z2876 52),(R Z7020 u108 108),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z660,(R (R Z4764 u8 8) u72 72),Z660,Z660⟩,⟨Z1245,Z5345,Z1245,Z1245⟩,⟨Z2228,(R (R Z6481 u54 54) u118 118),Z2228,Z2228⟩,⟨(R (R Z3102 u108 108) u116 116),(R (R Z7304 u54 54) u118 118),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z761 71),(R (R Z4879 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1430 91),Z5463,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2430 u103 103),Z6756,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3269,(R Z7473 u108 108),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3517,(R (R Z7730 u54 54) u118 118),(R Z166 u8 8)⟩,⟨(R u91 Z973 91),Z5004,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1606,Z5799,Z1606,Z1606⟩,⟨(R u52 Z2661 52),Z6935,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z509,Z3799,Z509,Z509⟩,⟨Z1132,Z5127,Z1132,Z1132⟩,⟨(R u101 Z1901 101),Z6084,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2931 121),(R Z7181 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z681,(R (R Z4794 u8 8) u72 72),Z681,Z681⟩,⟨Z1324,Z5372,Z1324,Z1324⟩,⟨Z2245,Z6598,Z2245,Z2245⟩,⟨Z3168,(R Z7370 u108 108),Z3168,Z3168⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4898 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1496,Z5494,Z1496,Z1496⟩,⟨Z2447,Z6797,Z2447,Z2447⟩,⟨Z3288,Z7507,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3314,(R (R Z7564 u54 54) u118 118),(R u65 Z22 65)⟩,⟨(R Z829 u72 72),Z4919,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1517,Z5650,Z1517,Z1517⟩,⟨Z2481,Z6848,Z2481,Z2481⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3591,(R Z7801 u108 108),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1037 u116 116),Z5031,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1650,Z5850,Z1650,Z1650⟩,⟨Z2815,Z6966,Z2815,Z2815⟩⟩,⟨⟨Z583,Z3884,Z583,Z583⟩,⟨Z1189,Z5183,Z1189,Z1189⟩,⟨Z2117,(R (R Z6284 u54 54) u118 118),Z2117,Z2117⟩,⟨(R u57 Z2955 57),Z7230,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R (R Z4830 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1380 91),Z5397,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,Z6672,Z2362,Z2362⟩,⟨(R Z3209 u118 118),(R (R Z7420 u54 54) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R Z7616 u108 108),(R u65 Z66 65)⟩,⟨Z908,Z4951,Z908,Z908⟩,⟨Z1538,Z5747,Z1538,Z1538⟩,⟨(R u98 Z2587 98),(R (R Z6881 u54 54) u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3689,(R (R (R Z7830 u54 54) u108 108) u118 118),(R u65 Z443 65)⟩,⟨Z1073,Z5051,Z1073,Z1073⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5970,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2853 u103 103),Z7004,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z618,(R (R Z4746 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1225 u8 8),Z5321,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2193,Z6370,Z2193,Z2193⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7276 u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z723,(R (R Z4858 u8 8) u72 72),Z723,Z723⟩,⟨(R u27 Z1398 27),Z5416,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6723,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3251,(R (R Z7458 u54 54) u118 118),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3447,(R (R (R Z7670 u54 54) u108 108) u118 118),(R u71 (R u65 Z125 65) 71)⟩,⟨Z930,Z4983,Z930,Z930⟩,⟨(R u27 Z1566 27),Z5776,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2649 52),Z6920,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z492,Z3749,Z492,Z492⟩,⟨Z1101,Z5090,Z1101,Z1101⟩,⟨(R u52 Z1826 52),Z6028,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2893,Z7025,Z2893,Z2893⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4777 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1251 u72 72),Z5354,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2232,(R Z6506 u108 108),Z2232,Z2232⟩,⟨(R u57 Z3118 57),(R (R Z7329 u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u71 Z770 71),(R (R Z4885 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1467,Z5470,Z1467,Z1467⟩,⟨Z2435,(R (R Z6761 u54 54) u118 118),Z2435,Z2435⟩,⟨Z3273,Z7478,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z177,Z3524,Z7771,Z177⟩,⟨(R u91 Z982 91),Z5009,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1626,Z5818,Z1626,Z1626⟩,⟨(R u52 Z2665 52),Z6940,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1142,Z5144,Z1142,Z1142⟩,⟨(R u38 (R u37 Z1914 37) 38),(R (R Z6092 u54 54) u118 118),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2935 121),Z7187,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z685,(R (R Z4798 u8 8) u72 72),Z685,Z685⟩,⟨Z1344,Z5376,Z1344,Z1344⟩,⟨(R u101 Z2307 101),Z6610,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3180 u54 54),Z7375,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4902 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1501,Z5502,Z1501,Z1501⟩,⟨Z2451,Z6801,Z2451,Z2451⟩,⟨Z3296,(R (R Z7519 u54 54) u118 118),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3321,(R (R Z7575 u54 54) u118 118),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u65 Z859 65),Z4939,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1521,Z5670,Z1521,Z1521⟩,⟨(R Z2486 u108 108),(R Z6856 u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R u71 Z343 71),Z3599,(R (R Z7809 u54 54) u118 118),(R u71 Z343 71)⟩,⟨(R Z1041 u116 116),Z5035,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1654,Z5854,Z1654,Z1654⟩,⟨(R (R Z2830 u39 39) u53 53),Z6976,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z593,(R (R Z4734 u8 8) u72 72),Z593,Z593⟩,⟨Z1196,Z5190,Z1196,Z1196⟩,⟨Z2130,Z6308,Z2130,Z2130⟩,⟨(R u121 Z2975 121),Z7242,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z711,(R (R Z4838 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1384 91),Z5401,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R (R Z6702 u54 54) u118 118),Z2371,Z2371⟩,⟨Z3219,Z7426,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3378,(R (R Z7624 u54 54) u118 118),(R u98 (R u65 Z70 65) 98)⟩,⟨Z913,Z4957,Z913,Z913⟩,⟨Z1544,Z5751,Z1544,Z1544⟩,⟨(R u52 Z2600 52),Z6903,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z459,Z3694,Z7836,Z459⟩,⟨Z1083,Z5066,Z1083,Z1083⟩,⟨(R (R Z1786 u33 33) u39 39),Z5984,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2858 u103 103),Z7010,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4750 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨Z1229,Z5325,Z1229,Z1229⟩,⟨(R Z2217 u108 108),Z6414,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3052,Z7282,Z3052,Z3052⟩⟩,⟨⟨Z728,(R (R Z4866 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1422 91),Z5434,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,(R (R Z6728 u54 54) u118 118),Z2411,Z2411⟩,⟨Z3260,Z7463,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3471,(R (R Z7679 u54 54) u118 118),(R u65 Z130 65)⟩,⟨Z934,Z4989,Z934,Z934⟩,⟨(R u91 Z1585 91),Z5784,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2653 52),(R Z6925 u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z498,Z3754,Z498,Z498⟩,⟨Z1109,Z5094,Z1109,Z1109⟩,⟨Z1836,Z6060,Z1836,Z1836⟩,⟨(R (R Z2906 u116 116) u118 118),Z7030,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z673,(R (R Z4786 u8 8) u72 72),Z673,Z673⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5360,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2237,Z6526,Z2237,Z2237⟩,⟨(R u121 Z3138 121),Z7337,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z780,(R (R Z4890 u8 8) u72 72),Z780,Z780⟩,⟨Z1476,Z5478,Z1476,Z1476⟩,⟨Z2439,Z6773,Z2439,Z2439⟩,⟨Z3277,(R (R Z7487 u54 54) u118 118),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z187,Z3546,(R Z7777 u108 108),Z187⟩,⟨(R u52 Z1002 52),Z5014,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1632,Z5828,Z1632,Z1632⟩,⟨(R u52 Z2670 52),Z6945,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1146 u118 118),Z5154,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6198,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2939 121),Z7194,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z689,(R (R Z4803 u8 8) u72 72),Z689,Z689⟩,⟨Z1350,Z5380,Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z6624,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3184 u54 54),(R (R Z7385 u54 54) u118 118),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z809,Z4906,Z809,Z809⟩,⟨Z1505,Z5508,Z1505,Z1505⟩,⟨Z2455,Z6813,Z2455,Z2455⟩,⟨Z3302,(R Z7539 u108 108),Z3302,Z3302⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3307,(R Z7546 u108 108),(R u1 Z6 1)⟩,⟨Z819,Z4912,Z819,Z819⟩,⟨Z1510,Z5594,Z1510,Z1510⟩,⟨Z2465,Z6823,Z2465,Z2465⟩⟩,⟨⟨(R Z192 u72 72),Z3566,(R (R Z7788 u54 54) u118 118),(R Z192 u72 72)⟩,⟨Z1018,Z5021,Z1018,Z1018⟩,⟨Z1643,Z5836,Z1643,Z1643⟩,⟨(R u101 Z2740 101),Z6954,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u71 Z1177 71),Z5173,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u121 Z2093 121),Z6212,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),Z7200,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z700,(R (R Z4808 u8 8) u72 72),Z700,Z700⟩,⟨Z1357,Z5387,Z1357,Z1357⟩,⟨Z2329,(R Z6650 u108 108),Z2329,Z2329⟩,⟨Z3197,Z7399,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z7597,(R u1 Z40 1)⟩,⟨Z878,Z4944,Z878,Z878⟩,⟨Z1530,Z5715,Z1530,Z1530⟩,⟨(R u121 Z2523 121),(R Z6864 u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3620,Z7817,(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5040,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u98 Z1752 98),Z5870,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2836,Z6986,Z2836,Z2836⟩⟩,⟨⟨Z608,(R (R Z4739 u8 8) u72 72),Z608,Z608⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨(R u98 Z2160 98),Z6328,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2980 121),(R Z7265 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,(R (R Z4850 u8 8) u72 72),Z716,Z716⟩,⟨(R u91 Z1390 91),Z5406,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),Z6714,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,Z7432,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7653 u108 108),(R u1 Z92 1)⟩,⟨Z921,Z4964,Z921,Z921⟩,⟨Z1549,Z5764,Z1549,Z1549⟩,⟨Z2639,(R Z6910 u108 108),Z2639,Z2639⟩⟩,⟨⟨Z482,Z3724,(R (R Z7847 u54 54) u118 118),Z482⟩,⟨(R Z1093 u69 69),Z5080,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6006,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2867,(R Z7016 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z654,(R (R Z4760 u8 8) u72 72),Z654,Z654⟩,⟨Z1238,Z5340,Z1238,Z1238⟩,⟨Z2224,Z6464,Z2224,Z2224⟩,⟨(R (R Z3099 u108 108) u116 116),Z7299,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z758 71),(R (R Z4873 u8 8) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1427 91),Z5460,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,Z6751,Z2421,Z2421⟩,⟨Z3266,(R Z7469 u108 108),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3491,(R (R (R Z7715 u54 54) u108 108) u118 118),(R Z163 u8 8)⟩,⟨(R u91 Z967 91),Z4998,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1596 91),Z5789,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2658 52),Z6931,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z506,Z3773,Z506,Z506⟩,⟨Z1126,Z5115,Z1126,Z1126⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨(R u57 Z2915 57),Z7176,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z678,(R (R Z4791 u8 8) u72 72),Z678,Z678⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5366,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2242,(R (R Z6590 u54 54) u118 118),Z2242,Z2242⟩,⟨(R u121 Z3150 121),(R (R Z7350 u54 54) u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z789,(R (R Z4895 u8 8) u72 72),Z789,Z789⟩,⟨Z1493,Z5485,Z1493,Z1493⟩,⟨Z2444,(R (R Z6790 u54 54) u118 118),Z2444,Z2444⟩,⟨Z3282,Z7504,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3311,(R (R Z7554 u54 54) u118 118),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z826,Z4916,Z826,Z826⟩,⟨Z1514,Z5628,Z1514,Z1514⟩,⟨Z2475,(R Z6832 u108 108),Z2475,Z2475⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3574,(R Z7797 u108 108),(R (R Z268 u5 5) u8 8)⟩,⟨Z1029,Z5026,Z1029,Z1029⟩,⟨Z1647,Z5847,Z1647,Z1647⟩,⟨(R Z2748 u118 118),Z6962,(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨Z576,Z3879,Z576,Z576⟩,⟨(R u71 Z1184 71),Z5178,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2106 121),Z6238,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),(R (R Z7212 u54 54) u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z704,(R (R Z4822 u8 8) u72 72),Z704,Z704⟩,⟨(R u27 Z1377 27),Z5394,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,(R (R Z6663 u54 54) u118 118),Z2358,Z2358⟩,⟨(R Z3206 u118 118),Z7415,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3355,Z7610,(R u65 Z63 65)⟩,⟨Z904,Z4948,Z904,Z904⟩,⟨Z1535,Z5736,Z1535,Z1535⟩,⟨(R Z2537 u97 97),Z6873,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u65 Z434 65),Z3647,(R Z7822 u108 108),(R u65 Z434 65)⟩,⟨Z1069,Z5044,Z1069,Z1069⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5956,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2845,Z7001,Z2845,Z2845⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4743 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1219,Z5318,Z1219,Z1219⟩,⟨Z2170,Z6346,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7271,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z720,(R (R Z4855 u8 8) u72 72),Z720,Z720⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨Z2389,Z6719,Z2389,Z2389⟩,⟨Z3245,Z7453,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3443,Z7662,(R u65 Z116 65)⟩,⟨Z926,Z4979,Z926,Z926⟩,⟨(R u27 Z1554 27),Z5771,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2645 u116 116),Z6916,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z488,Z3729,Z488,Z488⟩,⟨Z1097,Z5084,Z1097,Z1097⟩,⟨Z1823,(R (R Z6020 u54 54) u118 118),Z1823,Z1823⟩,⟨(R u52 Z2877 52),(R Z7021 u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4765 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1248 u72 72),Z5347,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2229,(R (R Z6482 u54 54) u118 118),Z2229,Z2229⟩,⟨(R (R Z3103 u108 108) u116 116),Z7306,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z764 71),(R (R Z4880 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1446,Z5465,Z1446,Z1446⟩,⟨(R Z2432 u103 103),(R Z6757 u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3270,Z7474,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3519,(R (R Z7731 u54 54) u118 118),(R Z167 u8 8)⟩,⟨(R u91 Z977 91),Z5005,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,Z5807,Z1620,Z1620⟩,⟨(R u52 Z2662 52),Z6937,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z510,Z3820,Z510,Z510⟩,⟨Z1133,Z5131,Z1133,Z1133⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R Z6089 u54 54) u118 118),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2932 121),Z7182,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z682,(R (R Z4795 u8 8) u72 72),Z682,Z682⟩,⟨Z1329,Z5373,Z1329,Z1329⟩,⟨Z2248,(R Z6602 u108 108),Z2248,Z2248⟩,⟨Z3171,Z7371,Z3171,Z3171⟩⟩,⟨⟨Z800,(R (R Z4899 u8 8) u72 72),Z800,Z800⟩,⟨Z1498,Z5496,Z1498,Z1498⟩,⟨Z2448,Z6798,Z2448,Z2448⟩,⟨Z3291,(R (R Z7509 u54 54) u118 118),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R (R Z7565 u54 54) u118 118),(R u65 Z25 65)⟩,⟨Z830,Z4921,Z830,Z830⟩,⟨Z1518,Z5656,Z1518,Z1518⟩,⟨(R Z2483 u108 108),(R Z6849 u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3593,Z7803,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1038 u116 116),Z5032,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1651,Z5851,Z1651,Z1651⟩,⟨Z2824,(R (R Z6968 u54 54) u118 118),Z2824,Z2824⟩⟩,⟨⟨Z585,Z3886,Z585,Z585⟩,⟨(R u71 Z1190 71),Z5184,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2118,Z6286,Z2118,Z2118⟩,⟨(R u57 Z2956 57),(R Z7231 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,(R (R Z4832 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1381 91),Z5398,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z6678 u54 54) u118 118),Z2365,Z2365⟩,⟨(R Z3210 u118 118),Z7421,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7618,(R u65 Z67 65)⟩,⟨Z909,Z4953,Z909,Z909⟩,⟨Z1540,Z5748,Z1540,Z1540⟩,⟨(R (R Z2589 u116 116) u118 118),(R (R Z6882 u54 54) u118 118),(R (R Z2589 u116 116) u118 118),(R (R Z2589 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3690,(R (R (R Z7831 u54 54) u108 108) u118 118),(R u65 Z447 65)⟩,⟨Z1077,Z5056,Z1077,Z1077⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5974,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2855 u103 103),(R (R Z7006 u54 54) u118 118),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4747 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1226 u8 8),Z5322,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2207,Z6372,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7277 u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4860 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1399 27),Z5417,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6724 u108 108),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3257,Z7460,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3449,(R Z7671 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4984,Z931,Z931⟩,⟨(R u27 Z1571 27),Z5779,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2650 52),Z6921,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z495,Z3750,Z495,Z495⟩,⟨Z1103,Z5091,Z1103,Z1103⟩,⟨Z1827,Z6038,Z1827,Z1827⟩,⟨Z2894,Z7026,Z2894,Z2894⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4783 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1252 u72 72),Z5355,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2233,Z6512,Z2233,Z2233⟩,⟨(R u121 Z3132 121),Z7330,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z773,(R (R Z4886 u8 8) u72 72),Z773,Z773⟩,⟨Z1469,Z5471,Z1469,Z1469⟩,⟨Z2436,Z6762,Z2436,Z2436⟩,⟨Z3274,(R (R Z7480 u54 54) u118 118),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z181,Z3525,(R (R Z7773 u54 54) u118 118),Z181⟩,⟨Z985,Z5010,Z985,Z985⟩,⟨Z1628,Z5819,Z1628,Z1628⟩,⟨(R u52 Z2666 52),Z6941,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1143 u118 118),Z5146,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2011,Z6096,Z2011,Z2011⟩,⟨(R u121 Z2936 121),Z7190,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z686,(R (R Z4800 u8 8) u72 72),Z686,Z686⟩,⟨Z1345,Z5377,Z1345,Z1345⟩,⟨(R u101 Z2310 101),Z6612,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3181,Z7376,Z3181,Z3181⟩⟩,⟨⟨Z804,(R (R Z4903 u8 8) u72 72),Z804,Z804⟩,⟨Z1502,Z5503,Z1502,Z1502⟩,⟨Z2452,(R (R Z6803 u54 54) u118 118),Z2452,Z2452⟩,⟨Z3299,Z7520,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3323,Z7579,Z35⟩,⟨(R u65 Z862 65),Z4940,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1524,Z5682,Z1524,Z1524⟩,⟨(R Z2487 u108 108),Z6857,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3613,Z7810,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1042,Z5036,Z1042,Z1042⟩,⟨Z1655,Z5857,Z1655,Z1655⟩,⟨(R Z2831 u39 39),(R (R Z6979 u54 54) u118 118),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z596,(R (R Z4735 u8 8) u72 72),Z596,Z596⟩,⟨Z1201,Z5191,Z1201,Z1201⟩,⟨(R Z2141 u34 34),Z6314,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 Z2976 121),(R (R Z7245 u54 54) u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,(R (R Z4844 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1385 91),Z5402,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R (R Z6704 u54 54) u118 118),Z2374,Z2374⟩,⟨Z3221,(R Z7427 u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3412,(R (R Z7630 u54 54) u118 118),(R u98 (R u65 Z71 65) 98)⟩,⟨Z914,Z4958,Z914,Z914⟩,⟨Z1545,Z5752,Z1545,Z1545⟩,⟨(R u52 Z2604 52),Z6905,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z475,Z3696,(R (R Z7840 u54 54) u118 118),Z475⟩,⟨Z1086,Z5072,Z1086,Z1086⟩,⟨(R (R Z1787 u33 33) u39 39),Z5986,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2859,Z7011,Z2859,Z2859⟩⟩,⟨⟨Z645,(R (R Z4752 u8 8) u72 72),Z645,Z645⟩,⟨Z1231,Z5326,Z1231,Z1231⟩,⟨(R Z2219 u108 108),(R Z6422 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u52 Z3066 52),(R (R Z7284 u54 54) u118 118),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨Z751,(R (R Z4867 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1423 91),Z5435,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2412,Z6729,Z2412,Z2412⟩,⟨Z3262,(R (R Z7465 u54 54) u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z141,Z3472,(R (R Z7685 u54 54) u118 118),Z141⟩,⟨Z935,Z4990,Z935,Z935⟩,⟨(R u91 Z1586 91),Z5785,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2654 52),Z6926,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,⟨Z1112,Z5095,Z1112,Z1112⟩,⟨(R u52 Z1837 52),Z6066,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2907 u116 116) u118 118),(R (R Z7034 u54 54) u118 118),(R (R Z2907 u116 116) u118 118),(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨Z674,(R (R Z4787 u8 8) u72 72),Z674,Z674⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5361,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2238,Z6570,Z2238,Z2238⟩,⟨(R u121 Z3142 121),(R (R Z7340 u54 54) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z781,(R (R Z4891 u8 8) u72 72),Z781,Z781⟩,⟨Z1481,Z5479,Z1481,Z1481⟩,⟨Z2440,(R (R Z6776 u54 54) u118 118),Z2440,Z2440⟩,⟨Z3278,Z7488,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3547,(R (R (R Z7779 u54 54) u108 108) u118 118),(R Z188 u72 72)⟩,⟨(R u52 Z1005 52),Z5016,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1635,Z5829,Z1635,Z1635⟩,⟨(R u52 Z2671 52),Z6947,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u91 Z550 91),Z3837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1147 u118 118),Z5165,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6202,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2940 121),(R Z7195 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z690,(R (R Z4804 u8 8) u72 72),Z690,Z690⟩,⟨Z1351,Z5381,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z6628,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3187,Z7387,Z3187,Z3187⟩⟩,⟨⟨Z810,Z4907,Z810,Z810⟩,⟨Z1506,Z5535,Z1506,Z1506⟩,⟨Z2456,(R (R Z6815 u54 54) u118 118),Z2456,Z2456⟩,⟨Z3303,Z7540,Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3308,(R (R (R Z7549 u54 54) u108 108) u118 118),(R u1 Z9 1)⟩,⟨Z822,Z4913,Z822,Z822⟩,⟨Z1511,Z5596,Z1511,Z1511⟩,⟨Z2469,Z6824,Z2469,Z2469⟩⟩,⟨⟨(R Z193 u72 72),Z3569,(R (R Z7794 u54 54) u118 118),(R Z193 u72 72)⟩,⟨Z1021,Z5022,Z1021,Z1021⟩,⟨Z1644,Z5840,Z1644,Z1644⟩,⟨(R u101 Z2742 101),(R (R Z6956 u54 54) u118 118),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1178,Z5175,Z1178,Z1178⟩,⟨(R u121 Z2096 121),(R (R Z6222 u54 54) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),Z7201,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,(R (R Z4810 u8 8) u72 72),Z701,Z701⟩,⟨Z1358,Z5390,Z1358,Z1358⟩,⟨Z2341,Z6654,Z2341,Z2341⟩,⟨Z3200,(R (R Z7408 u54 54) u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,(R (R Z7602 u54 54) u118 118),(R u1 Z41 1)⟩,⟨Z883,Z4945,Z883,Z883⟩,⟨Z1531,Z5725,Z1531,Z1531⟩,⟨(R u121 Z2525 121),(R (R (R Z6866 u54 54) u108 108) u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z406,Z3642,(R Z7818 u108 108),Z406⟩,⟨(R (R Z1066 u5 5) u53 53),Z5041,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u98 Z1753 98),Z5871,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2837,Z6987,Z2837,Z2837⟩⟩,⟨⟨Z612,(R (R Z4740 u8 8) u72 72),Z612,Z612⟩,⟨Z1212,Z5307,Z1212,Z1212⟩,⟨(R u98 Z2161 98),Z6330,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2981 121),Z7266,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z717,(R (R Z4851 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1391 91),Z5408,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u102 102),Z6715,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3236,Z7435,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3420,(R (R Z7657 u54 54) u118 118),(R u1 Z103 1)⟩,⟨Z922,Z4965,Z922,Z922⟩,⟨Z1550,Z5765,Z1550,Z1550⟩,⟨(R Z2641 u116 116),Z6911,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z484,Z3725,(R (R Z7852 u54 54) u118 118),Z484⟩,⟨(R Z1094 u69 69),Z5081,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6010,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2868,(R Z7017 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z656,(R (R Z4762 u8 8) u72 72),Z656,Z656⟩,⟨Z1240,Z5341,Z1240,Z1240⟩,⟨Z2226,(R Z6468 u108 108),Z2226,Z2226⟩,⟨(R Z3100 u116 116),(R Z7300 u108 108),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u71 Z759 71),(R (R Z4876 u8 8) u72 72),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1428 91),Z5461,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,Z6753,Z2424,Z2424⟩,⟨Z3267,(R (R (R Z7471 u54 54) u108 108) u118 118),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3493,(R (R Z7720 u54 54) u118 118),(R Z164 u8 8)⟩,⟨(R u91 Z970 91),Z5001,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1597 91),Z5791,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2659 52),Z6932,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z507,Z3793,Z507,Z507⟩,⟨Z1127,Z5116,Z1127,Z1127⟩,⟨(R u98 Z1857 98),Z6080,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2929 57),Z7177,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,(R (R Z4792 u8 8) u72 72),Z679,Z679⟩,⟨Z1307,Z5367,Z1307,Z1307⟩,⟨Z2243,(R (R Z6592 u54 54) u118 118),Z2243,Z2243⟩,⟨Z3158,Z7362,Z3158,Z3158⟩⟩,⟨⟨Z796,(R (R Z4896 u8 8) u72 72),Z796,Z796⟩,⟨Z1494,Z5489,Z1494,Z1494⟩,⟨Z2445,Z6792,Z2445,Z2445⟩,⟨Z3283,(R Z7505 u108 108),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3312,(R (R Z7558 u54 54) u118 118),(R u65 Z19 65)⟩,⟨(R Z827 u72 72),Z4917,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1515,Z5636,Z1515,Z1515⟩,⟨Z2476,Z6833,Z2476,Z2476⟩⟩,⟨⟨Z290,Z3579,(R Z7798 u108 108),Z290⟩,⟨Z1032,Z5028,Z1032,Z1032⟩,⟨Z1648,Z5848,Z1648,Z1648⟩,⟨Z2806,Z6963,Z2806,Z2806⟩⟩,⟨⟨Z578,Z3880,Z578,Z578⟩,⟨(R u71 Z1186 71),Z5179,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R u121 Z2109 121),Z6258,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),(R Z7220 u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z705,(R (R Z4826 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1378 91),Z5395,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,(R (R Z6664 u54 54) u118 118),Z2359,Z2359⟩,⟨Z3207,(R Z7416 u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,(R Z7612 u108 108),(R u65 Z64 65)⟩,⟨Z905,Z4949,Z905,Z905⟩,⟨Z1536,Z5737,Z1536,Z1536⟩,⟨Z2541,(R (R Z6875 u54 54) u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z437 65),Z3649,(R (R (R Z7824 u54 54) u108 108) u118 118),(R u65 Z437 65)⟩,⟨Z1070,Z5047,Z1070,Z1070⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5962,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2847,(R Z7002 u108 108),Z2847,Z2847⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4744 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1222 u8 8),Z5319,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2175,Z6348,Z2175,Z2175⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7272 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z721,(R (R Z4856 u8 8) u72 72),Z721,Z721⟩,⟨(R u27 Z1395 27),Z5412,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,Z6720,Z2392,Z2392⟩,⟨Z3246,(R Z7454 u108 108),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3445,(R (R Z7664 u54 54) u118 118),(R u65 Z117 65)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨(R u27 Z1558 27),Z5774,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2646,Z6917,Z2646,Z2646⟩⟩,⟨⟨Z489,Z3742,Z489,Z489⟩,⟨Z1098,Z5085,Z1098,Z1098⟩,⟨(R u52 Z1824 52),Z6022,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2878 52),Z7022,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4766 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1249,Z5350,Z1249,Z1249⟩,⟨Z2230,(R (R Z6484 u54 54) u118 118),Z2230,Z2230⟩,⟨(R u57 Z3106 57),(R (R Z7317 u54 54) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u71 Z765 71),(R (R Z4882 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1447,Z5468,Z1447,Z1447⟩,⟨(R Z2433 u103 103),Z6758,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3271,(R (R Z7476 u54 54) u118 118),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z175,Z3521,(R Z7769 u108 108),Z175⟩,⟨(R u91 Z979 91),Z5007,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,Z5811,Z1621,Z1621⟩,⟨(R u52 Z2663 52),Z6938,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z511,Z3821,Z511,Z511⟩,⟨Z1135,Z5136,Z1135,Z1135⟩,⟨(R u38 (R u37 Z1907 37) 38),(R (R Z6090 u54 54) u118 118),(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 Z2933 121),(R (R Z7185 u54 54) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z683,(R (R Z4796 u8 8) u72 72),Z683,Z683⟩,⟨Z1330,Z5374,Z1330,Z1330⟩,⟨Z2249,(R Z6604 u108 108),Z2249,Z2249⟩,⟨Z3174,Z7372,Z3174,Z3174⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4900 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1499,Z5499,Z1499,Z1499⟩,⟨Z2449,(R Z6799 u108 108),Z2449,Z2449⟩,⟨Z3292,Z7513,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,Z7570,(R u65 Z26 65)⟩,⟨(R u1 Z836 1),Z4930,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1519,Z5659,Z1519,Z1519⟩,⟨(R Z2484 u108 108),Z6850,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3596,(R (R Z7805 u54 54) u118 118),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1039 u116 116),Z5033,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1652,Z5852,Z1652,Z1652⟩,⟨(R (R Z2827 u39 39) u53 53),Z6969,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z588,Z3888,Z588,Z588⟩,⟨(R u71 Z1193 71),Z5186,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2121,Z6288,Z2121,Z2121⟩,⟨(R u121 Z2973 121),(R (R Z7235 u54 54) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z709,(R (R Z4835 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1382 91),Z5399,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R (R Z6680 u54 54) u118 118),Z2367,Z2367⟩,⟨Z3211,Z7422,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3375,(R (R Z7620 u54 54) u118 118),(R u98 (R u65 Z68 65) 98)⟩,⟨Z910,Z4955,Z910,Z910⟩,⟨Z1541,Z5749,Z1541,Z1541⟩,⟨Z2594,Z6901,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z450 65),Z3691,(R Z7832 u108 108),(R u65 Z450 65)⟩,⟨Z1079,Z5062,Z1079,Z1079⟩,⟨Z1765,Z5976,Z1765,Z1765⟩,⟨(R Z2856 u103 103),Z7008,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4748 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1227 u8 8),Z5323,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2209,(R (R Z6390 u54 54) u118 118),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7280 u54 54) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z725,(R (R Z4863 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1401 27),Z5431,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2406 u39 39) u45 45),Z6725,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3258,(R Z7461 u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,Z7673,(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨(R u91 Z1580 91),Z5780,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2651 52),Z6923,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z496,Z3752,Z496,Z496⟩,⟨Z1106,Z5092,Z1106,Z1106⟩,⟨(R u52 Z1828 52),Z6040,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2895,(R (R Z7028 u54 54) u118 118),Z2895,Z2895⟩⟩,⟨⟨Z671,(R (R Z4784 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1253 u72 72),Z5356,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2235,(R (R Z6522 u54 54) u118 118),Z2235,Z2235⟩,⟨(R u121 Z3136 121),Z7335,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z777,(R (R Z4887 u8 8) u72 72),Z777,Z777⟩,⟨Z1470,Z5473,Z1470,Z1470⟩,⟨Z2437,Z6763,Z2437,Z2437⟩,⟨Z3275,Z7482,Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z182,Z3540,Z7775,Z182⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨Z1629,Z5820,Z1629,Z1629⟩,⟨(R u52 Z2667 52),(R (R Z6943 u54 54) u118 118),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3825,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1144 u118 118),Z5151,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z2036 u8 8) u39 39),Z6100,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2937 121),Z7191,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z687,(R (R Z4801 u8 8) u72 72),Z687,Z687⟩,⟨Z1347,Z5378,Z1347,Z1347⟩,⟨(R u101 Z2311 101),(R (R Z6618 u54 54) u118 118),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3182 u54 54),(R Z7377 u108 108),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z806,Z4904,Z806,Z806⟩,⟨Z1503,Z5506,Z1503,Z1503⟩,⟨Z2453,Z6804,Z2453,Z2453⟩,⟨Z3300,Z7531,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3325,(R Z7581 u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),Z4941,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1526,Z5691,Z1526,Z1526⟩,⟨(R (R Z2511 u33 33) u53 53),Z6858,(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3614,Z7811,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1047,Z5037,Z1047,Z1047⟩,⟨Z1656,Z5863,Z1656,Z1656⟩,⟨(R (R Z2832 u39 39) u53 53),Z6980,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z602,(R (R Z4736 u8 8) u72 72),Z602,Z602⟩,⟨Z1202,Z5192,Z1202,Z1202⟩,⟨(R u98 Z2148 98),Z6318,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2977 121),(R Z7258 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z713,(R (R Z4845 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),(R (R Z6706 u54 54) u118 118),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3225,Z7428,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z88,Z3413,(R (R Z7631 u54 54) u118 118),Z88⟩,⟨Z916,Z4959,Z916,Z916⟩,⟨Z1546,Z5757,Z1546,Z1546⟩,⟨Z2606,Z6906,Z2606,Z2606⟩⟩,⟨⟨Z478,Z3708,(R (R Z7841 u54 54) u118 118),Z478⟩,⟨(R Z1089 u69 69),Z5073,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5994,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u52 Z2864 52),(R (R Z7013 u54 54) u118 118),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z647,(R (R Z4753 u8 8) u72 72),Z647,Z647⟩,⟨Z1232,Z5332,Z1232,Z1232⟩,⟨(R Z2220 u108 108),(R (R Z6438 u54 54) u118 118),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u52 Z3069 52),(R (R Z7290 u54 54) u118 118),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R u71 Z752 71),(R (R Z4868 u8 8) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1424 91),Z5441,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2414,Z6730,Z2414,Z2414⟩,⟨Z3263,Z7466,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z149,Z3475,(R (R Z7686 u54 54) u118 118),Z149⟩,⟨(R u27 Z945 27),Z4991,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1590 91),Z5786,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2655 52),Z6927,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,⟨Z1122,Z5098,Z1122,Z1122⟩,⟨(R u52 Z1838 52),Z6068,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2908 u116 116) u118 118),(R (R Z7035 u54 54) u118 118),(R (R Z2908 u116 116) u118 118),(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨Z675,(R (R Z4788 u8 8) u72 72),Z675,Z675⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5362,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2239,Z6572,Z2239,Z2239⟩,⟨(R u121 Z3143 121),Z7341,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z783,(R (R Z4892 u8 8) u72 72),Z783,Z783⟩,⟨Z1482,Z5481,Z1482,Z1482⟩,⟨Z2441,Z6781,Z2441,Z2441⟩,⟨Z3279,Z7492,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3550,(R Z7781 u108 108),(R Z189 u72 72)⟩,⟨(R u52 Z1008 52),Z5017,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1640,Z5831,Z1640,Z1640⟩,⟨(R u52 Z2672 52),Z6950,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u91 Z554 91),Z3854,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1148,Z5167,Z1148,Z1148⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6204,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2941 121),Z7196,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z691,(R (R Z4805 u8 8) u72 72),Z691,Z691⟩,⟨Z1354,Z5382,Z1354,Z1354⟩,⟨(R u101 Z2320 101),(R Z6630 u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3188,(R (R Z7389 u54 54) u118 118),Z3188,Z3188⟩⟩,⟨⟨Z813,Z4908,Z813,Z813⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨Z2460,Z6820,Z2460,Z2460⟩,⟨Z3304,Z7541,Z3304,Z3304⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35871 ok35871)
