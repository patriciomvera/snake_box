import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 1044938474622779434) (lf 57349)) (node (lf 1044936279962452104) (lf 8264898033328603856920) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1941709) (lf 8412616113201252728878) (lf 1941709) (lf 1941709)) (node (lf 16040911023) (lf 1153011673688178724) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828892453707914) (lf 1026927927625547800) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 7379481341585722294300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 9371909869724328706120) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024345) (lf 1044916486806503444) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 32437673631771) (lf 837764098019508268) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723839311925) (lf 9150485867354883948574) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862815) (lf 16577036376) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106334) (lf 846758103336058900) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 794649) (lf 1144019867797536832) (lf 794649) (lf 794649)) (node (lf 1153027620231151800) (lf 6862999537914772619308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 1153057309192093790) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 1071984264193359976) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3195245) (lf 8707854098070271393852) (lf 1335435)) (node (lf 103915460010125) (lf 7896044216647034552344) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972559) (lf 8486529190285791756334) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 1153024867827712060) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 954848892238331932) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 9297996768450533867548) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 9372062998708729348180) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 891802895568650276) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 864786795295408174) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 7084333443002902364200) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338137) (lf 108863664799814) (lf 6510338137) (lf 6510338137)) (node (lf 14167680482238152835136) (lf 90169483280420) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854519879) (lf 8265006130714777223212) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15638257833) (lf 127552745177192) (lf 15638257833) (lf 15638257833)) (node (lf 3408183) (lf 1044916484390453268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3375481) (lf 8781695123058330501190) (lf 1105927)) (node (lf 130853629116558) (lf 9298122867041077215256) (lf 130853629116558) (lf 130853629116558)) (node (lf 51133264076821) (lf 8265006138411358617658) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 1062970467466182748) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 878304192522305566) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 9150539909450900865052) (lf 12416622761) (lf 12416622761)) (node (lf 105180088500219139439820828) (lf 9372081021903331885156) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658288700) (lf 103363488972860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121508719730837) (lf 878307492533633076) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697948) (lf 8265006128515753967656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 1044933530847346724) (lf 15772475619) (lf 15772475619)) (node (lf 17249018081) (lf 130851414065194) (lf 17249018081) (lf 17249018081))) (node (node (lf 8412526040113757855906) (lf 1135030260728823904) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012103) (lf 8265105209906579554348) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 693635715602530324) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 8707709964190497603610) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187370117) (lf 3408255) (lf 9445732885811436437596) (lf 110511187370117)) (node (lf 1466531) (lf 9150341751067296202780) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8412679173491640680512) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549845) (lf 108861181755462) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546515) (lf 878297596123529256) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811278492) (lf 135805256401000) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104664395965) (lf 140746884644952) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999886538786652302) (lf 1026927929907249210) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 9150548923247225389096) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 1112511167039520838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 1153030365788504134) (lf 3326229) (lf 3326229))) (node (node (lf 15503581351) (lf 1144050654123114616) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 7379508373079091216430) (lf 1925325) (lf 1925325)) (node (lf 15906726061) (lf 84671522865178) (lf 15906726061) (lf 15906726061)) (node (lf 3408215) (lf 9445624768634053771300) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 90119) (lf 3375457) (lf 140746079010858) (lf 90119)) (node (lf 90068884532267570048622602) (lf 9371702677753190219800) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480269) (lf 9371846805035894243374) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 122054918258730) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927828394254614662) (lf 1144021517937393688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123072213014) (lf 9150368772665060474908) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426865689) (lf 9150620998433449492552) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 84671790923802) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87421711769747) (lf 954857688331354156) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661785629) (lf 9298167906335885885470) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 127555362455656) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 999880490666934292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2885984291) (lf 1008916280780783688) (lf 2885984291) (lf 2885984291)) (node (lf 140750441906360) (lf 7084387488397454164012) (lf 140750441906360) (lf 140750441906360)) (node (lf 66527500754985) (lf 1112519965682810988) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 1153052356021059694) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3342701) (lf 8707863105269526151228) (lf 1597603)) (node (lf 103365704188044) (lf 8412580072309605793816) (lf 103365704188044) (lf 103365704188044)) (node (lf 1679561) (lf 9150620984139798331438) (lf 1679561) (lf 1679561)) (node (lf 2007219) (lf 1044943974328762438) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 1026906486276390940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 8486367050803601473564) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 9150593984532266614870) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 1044925282899525668) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241361941) (lf 954870335063883822) (lf 6241361941) (lf 6241361941)) (node (lf 106115557138605) (lf 8412499016312405999656) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 129754385727596) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002337) (lf 990882087505199140) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905424130211) (lf 1008923973604081750) (lf 125905424130211) (lf 125905424130211)) (node (lf 118210990497927) (lf 9371810775139363586092) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 81373391028244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522871) (lf 9445723839029763080212) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 1153042459476590680) (lf 10134560903)) (node (lf 385069) (lf 6346391615862070296604) (lf 385069) (lf 385069)) (node (lf 134705007206549) (lf 9298167921729048674362) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 1153043559525384286) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 963857191004717086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 9371909845535072895004) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715324264476) (lf 12013633672) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224768189) (lf 1062952875548573756) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 990895282651873428) (lf 1008913530995081268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 103366105989162) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171569856) (lf 990895281644732476) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8412526040113757855876) (lf 1035953271707844708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127556839325832) (lf 8412724198492798189612) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846282987) (lf 891794099207192596) (lf 16846282987) (lf 16846282987)) (node (lf 3293509) (lf 8707854079378573721626) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900812293645844612) (lf 3309953) (lf 9445804943405474496604) (lf 900812293645844612)) (node (lf 93091568025198314593337380) (lf 6641602571436743295004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 9298167925027583557696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443416757) (lf 127552879427688) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642887) (lf 900827139132686376) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 6862945487022662680606) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 12013650060) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345000124) (lf 1071977666989375580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612377) (lf 1135014320964337722) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 9371954888128416448552) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611172) (lf 135804584968280) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244315) (lf 129751902421080) (lf 3244315) (lf 3244315))) (node (node (lf 7046766629) (lf 6346382606463792283672) (lf 7046766629) (lf 7046766629)) (node (lf 1925327) (lf 7084387489496965791790) (lf 1925327) (lf 1925327)) (node (lf 15906676909) (lf 1062934183582466074) (lf 15906676909) (lf 15906676909)) (node (lf 3539287) (lf 1071946878650351652) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1153049056546455594) (lf 1106053)) (node (lf 3020251173) (lf 7895981166252251250712) (lf 3020251173) (lf 3020251173)) (node (lf 1695943) (lf 9150539919346505515054) (lf 1695943) (lf 1695943)) (node (lf 1958121) (lf 140746616209450) (lf 1958121) (lf 1958121))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 7084360458003596869660) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297584173128) (lf 8265105231896812109908) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284664) (lf 990876589812842522) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043492070650799079562) (lf 1026927928967725100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 95507501207548606221221916) (lf 7822194198753371848744) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 130853897338990) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841345) (lf 1153002877997809684) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1017911383462019235) (lf 1117002671837872200) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 6778691657) (lf 8264979109117012951084) (lf 6778691657) (lf 6778691657)) (node (lf 57731139051561) (lf 84671791693850) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178801) (lf 81369766379540) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3260783) (lf 990900775847395398) (lf 172037)) (node (lf 1062952877763625100) (lf 9150485864056349065240) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 9297996781644673400884) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 120955406614616) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657363) (lf 1116978478823964700) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639541) (lf 8265042150715703230492) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 9150612004428334268512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 108861046964266) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86322065875085) (lf 1026927929101942830) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 9371729708147047514152) (lf 139101174472877) (lf 139101174472877)) (node (lf 17248821471) (lf 806234503185203220) (lf 17248821471) (lf 17248821471)) (node (lf 17249067201) (lf 1071946880798015524) (lf 17249067201) (lf 17249067201))) (node (node (lf 95119098552453) (lf 1117010368419266646) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 9150485875051465343020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638012073) (lf 103363623583804) (lf 15638012073) (lf 15638012073)) (node (lf 3506491) (lf 7305649328194964455450) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 1153043558988234840) (lf 11208351879)) (node (lf 368681) (lf 6346436651858344083484) (lf 368681) (lf 368681)) (node (lf 134154714497172) (lf 9298059838636526469184) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564565) (lf 1071986462813962348) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1026907585788018718) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 9371954881531346681884) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 98416223911956) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 1044943974597197894) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6375596059) (lf 1116999922052169780) (lf 6375596059) (lf 6375596059)) (node (lf 8523358271) (lf 9150485872852442087464) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 999902483382517820) (lf 7852630117) (lf 7852630117)) (node (lf 3514795) (lf 1071960074937548860) (lf 3514795) (lf 3514795))) (node (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 630795) (lf 8486529189186280128556) (lf 630795) (lf 630795)) (node (lf 13429788191944845590604) (lf 1044916486538067988) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293511) (lf 1044925280483098660) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 878294296514854936) (lf 9445804944504986124382) (lf 221195)) (node (lf 103916265447589) (lf 7822194192156302082076) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 9371981922920320254016) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040503) (lf 693635715870965780) (lf 1040503) (lf 1040503))) (node (node (lf 84122774184073) (lf 1026913083346157608) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064504365) (lf 7379472335485979164702) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 12013633578) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 1153043559793819742) (lf 2089087) (lf 2089087))) (node (node (lf 6509813785) (lf 1008913531800387648) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 9298275998224501112872) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 1044956071842349148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 1062970467868835932) (lf 3490077) (lf 3490077))) (node (node (lf 128104447402121) (lf 9297870665461944008728) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 9150422825756193669166) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 846766899026427940) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 9445732855025110859812) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1044938474623008828) (lf 1597573)) (node (lf 59927477723179) (lf 7084360455804573614104) (lf 59927477723179) (lf 59927477723179)) (node (lf 14966972615) (lf 8412724199592309817390) (lf 14966972615) (lf 14966972615)) (node (lf 2105581) (lf 999902480496836668) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 14161191059) (lf 14161191059)) (node (lf 1466519) (lf 7822257242551085383708) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 9150593983432754987092) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 1071941383105658906) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 1135001673426501676) (lf 1286173) (lf 1286173)) (node (lf 106115557187757) (lf 9297933724652820332584) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051161) (lf 140754065391744) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926889590881) (lf 1044919785475604506) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 55528894308389) (lf 1008922874092453972) (lf 55528894308389) (lf 55528894308389)) (node (lf 1459221260487163908) (lf 9371783753541599313964) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15638257893) (lf 108861047504966) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 8707709960891962720276) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1071965570348023878) (lf 11074084997)) (node (lf 131403384938639) (lf 8486457120597125791768) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 130851011412056) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 1144021518205829148) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 9371846795140289593372) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 9298276029010826690656) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 127552744914986) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121506572230797) (lf 1116999921649516590) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 9297996775047603634216) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181492323) (lf 98417296883748) (lf 7181492323) (lf 7181492323)) (node (lf 141304224751809) (lf 120955809267754) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 99517413499013) (lf 1026943869671735392) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973286983) (lf 8412670155297269645356) (lf 5973286983) (lf 5973286983)) (node (lf 7449976939) (lf 127552879394920) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 84668301262874) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92919001325703) (lf 3441021) (lf 1071986461069115480) (lf 92919001325703)) (node (lf 434227) (lf 7822176177757792567324) (lf 434227) (lf 434227)) (node (lf 52232775721031) (lf 8486457142587358347328) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 84671925944346) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1135014319085289502) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 9371972895929856196636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 108863664750662) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 122055186694232) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592731) (lf 900827140340645946) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 8412670153098246389800) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 1071960077420576828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 999907978457628742) (lf 3195157) (lf 3195157))) (node (node (lf 15503532199) (lf 1135033563021803622) (lf 15503532199) (lf 15503532199)) (node (lf 12175328519692063703050) (lf 9298276000423524368428) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 110016824868412175078228012) (lf 738675010411200538) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3293515) (lf 8560136017098110894116) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1269899) (lf 900827138058944536) (lf 1269899) (lf 1269899)) (node (lf 134702859460757) (lf 9150359765465805717532) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 7896161336625625464904) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089207) (lf 891794099475628052) (lf 2089207) (lf 2089207))) (node (node (lf 101165338640532) (lf 1135014319756378152) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723570860077) (lf 9150359766565317345310) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862875) (lf 135802303643708) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457138711704186634616894) (lf 1153052355886841966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362313753) (lf 1116998270033264704) (lf 4362313753) (lf 4362313753)) (node (lf 1056833) (lf 8264925065921484406828) (lf 1056833) (lf 1056833)) (node (lf 9076843046387410583718) (lf 1112516666208354398) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195173) (lf 1062971567380463710) (lf 3195173) (lf 3195173))) (node (node (lf 828755251310133384) (lf 7084306412609045069848) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 761933) (lf 9150449847353957941294) (lf 761933) (lf 761933)) (node (lf 16040943847) (lf 999889286357303332) (lf 16040943847) (lf 16040943847)) (node (lf 3277149) (lf 9445795905419894161444) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90117) (lf 3244383) (lf 108857557303338) (lf 90117)) (node (lf 32438747504683) (lf 8412471985918548705304) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679501) (lf 8486403089496225153070) (lf 1679501) (lf 1679501)) (node (lf 17114718415) (lf 103363220308010) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046286980775231620) (lf 1035935126880305176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332377) (lf 9150593976835685220424) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943320) (lf 1062930885316018196) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85232590831888008332066826) (lf 878304193461829676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221912093) (lf 8265096195010743402526) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699612375) (lf 120958292688988) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 891794099609845780) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 794689) (lf 1144021520621748288) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 7084360466799689891884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273498697) (lf 1062977067421630568) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522857) (lf 1153049057486176360) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3244397) (lf 8781641074365243818044) (lf 1597579)) (node (lf 130304812884133) (lf 7822284261949826400280) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714383) (lf 9150611976940543574062) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 108860778676294) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 2023591) (lf 7379562406379015110684) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 9372081013107238862932) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 90169349439524) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 878307492130979886) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399599773) (lf 7379481348182792060968) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838175) (lf 12013650008) (lf 8657838175) (lf 8657838175)) (node (lf 14167680481138641207360) (lf 846766899429081124) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 88255274414894044227608580) (lf 1135023663659057236) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12027664488512367419398) (lf 8412580083304722071596) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16712016101) (lf 129751768432748) (lf 16712016101) (lf 16712016101)) (node (lf 3424567) (lf 1062930883168370708) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764917767) (lf 3408249) (lf 999920069864292440) (lf 4764917767)) (node (lf 130854635823246) (lf 8412724187497681911832) (lf 130854635823246) (lf 130854635823246)) (node (lf 5973385237) (lf 9298023806540972556346) (lf 5973385237) (lf 5973385237)) (node (lf 8389599349) (lf 1071977666720940124) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 878307491057238046) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726983196) (lf 9372081032898448162936) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 114852565098911132447113276) (lf 990895281510514748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730829) (lf 900827139937992756) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401632412) (lf 8412580081105698816040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 1062947929356861476) (lf 15504007331) (lf 15504007331)) (node (lf 17249018049) (lf 140747018862634) (lf 17249018049) (lf 17249018049))) (node (node (lf 8412490009117514285188) (lf 1135030264486920288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512009) (lf 8412679162496524402732) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 738671711876317204) (lf 15906726115) (lf 15906726115)) (node (lf 3195205) (lf 9445579727140221845530) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110512261243017) (lf 3441023) (lf 8707908158857985982556) (lf 110512261243017)) (node (lf 1466515) (lf 9297915703657241051164) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 9150548936441364922432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 9530605656) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 9372080982320913285148) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298154428528259072156) (lf 129754385678444) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104127525053) (lf 999920072951316572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459926) (lf 1035935129162006586) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 8412724196293774934056) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040484) (lf 1071965574978715718) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490073) (lf 120955809267800) (lf 3490073) (lf 3490073))) (node (node (lf 15503515783) (lf 1144050657881211000) (lf 15503515783) (lf 15503515783)) (node (lf 1679499) (lf 7822230230848925761582) (lf 1679499) (lf 1679499)) (node (lf 139104127639781) (lf 990876589544407066) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424599) (lf 990882084149723172) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1062970465587003434) (lf 155655)) (node (lf 90068884532266470469812234) (lf 6641602569237720039448) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989319) (lf 7896161322331974303790) (lf 6375989319) (lf 6375989319)) (node (lf 16040960233) (lf 127552476479530) (lf 16040960233) (lf 16040960233))) (node (node (lf 927837190347636870) (lf 756690508633669660) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1515699) (lf 9297942725255005323292) (lf 1515699) (lf 1515699)) (node (lf 66526963769417) (lf 9298194951023394340936) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 846761401736724506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102815008792731) (lf 1008900883859898412) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810925) (lf 9150611968144450551838) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194702) (lf 135805256433768) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2105473) (lf 1044916486940721172) (lf 2105473) (lf 2105473))) (node (node (lf 11208532131) (lf 1026930679290298440) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 7379535393577343860780) (lf 1630403) (lf 1630403)) (node (lf 57731273269289) (lf 1153051258992459884) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260715) (lf 693635712381304852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 9445732868219250393148) (lf 7158066364012550996100)) (node (lf 129754989961380) (lf 9298023787849274884120) (lf 129754989961380) (lf 129754989961380)) (node (lf 1843405) (lf 9298194936729743179822) (lf 1843405) (lf 1843405)) (node (lf 2056439) (lf 1062958372838277190) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237074) (lf 1026927927893983260) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362543157) (lf 9298023790048298139676) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 9298167937122211463254) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 1062939681409040420) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624093) (lf 963877534318641198) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 8486285992607378423848) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838169) (lf 130853897355374) (lf 8657838169) (lf 8657838169)) (node (lf 141304359002305) (lf 999889286759956516) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517413499043) (lf 1008923977362178134) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520135) (lf 7822320301741961707564) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899561) (lf 84671925911578) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 9445732846229017837588) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 1044957166320730200) (lf 11208302727)) (node (lf 4362461225) (lf 7895918118056491204636) (lf 4362461225) (lf 4362461225)) (node (lf 134155184283858) (lf 9298185936127558189114) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566565) (lf 1062977064535949416) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 963877533244899358) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 8412724189696705167388) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 9396355191) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180253) (lf 1153024868096147516) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282651873420) (lf 1026919680415924276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 9371810772940340330536) (lf 4362592315) (lf 4362592315)) (node (lf 7315726437) (lf 127555362160682) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 999902480899489852) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 1117018061242564708) (lf 1368103) (lf 1368103)) (node (lf 647245) (lf 9150593961442522431532) (lf 647245) (lf 647245)) (node (lf 1126030764565946594) (lf 81372987981844) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162439) (lf 9445777885523826507802) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793297612932) (lf 878287699444989976) (lf 8781695136252470034526) (lf 7379454317793297612932)) (node (lf 93091568025198314593337364) (lf 6862963500321660567580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 9371954901322555981888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 129751902683244) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 954870334661230632) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 9150341752166807830558) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 98417297686564) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513899808129212) (lf 1153042460282191964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253981) (lf 900827140743299136) (lf 253981) (lf 253981)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 127555362160728) (lf 1892455) (lf 1892455)) (node (lf 3277083) (lf 130851414065240) (lf 3277083) (lf 3277083))) (node (node (lf 10920940896786378440740) (lf 7084252369413516525592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695883) (lf 7822257252446690033710) (lf 1695883) (lf 1695883)) (node (lf 16980484301) (lf 1071941382837223450) (lf 16980484301) (lf 16980484301)) (node (lf 3178841) (lf 1153011673150980132) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8707755018878469062716) (lf 1138821)) (node (lf 4094009387) (lf 8264916047727113371672) (lf 4094009387) (lf 4094009387)) (node (lf 1827023) (lf 9298113871936450363438) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 891816089439748156) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 878297595318222876) (lf 1812111379) (lf 1812111379)) (node (lf 2023609) (lf 9297969746852769595420) (lf 2023609) (lf 2023609)) (node (lf 103971162662587912732344344) (lf 9150548947436481200212) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933496) (lf 999883789067599898) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539944263818) (lf 1035935128222482476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 95509714830349899919622172) (lf 8264916056523206393896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371954918370892693662) (lf 140746884644915) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023808609) (lf 846761401870942234) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1351717) (lf 1135017070347386952) (lf 1351717) (lf 1351717)) (node (lf 1459221260487196744) (lf 8412553061706957799468) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 66527500509225) (lf 90169349832740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326257) (lf 1153002877057581076) (lf 3326257) (lf 3326257)))) (node (node (node (lf 303109) (lf 3285391) (lf 999907975236354118) (lf 303109)) (node (lf 1062952877763625100) (lf 7896161310237346398232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12470404365078758055954) (lf 7822284277342989189172) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 2056419) (lf 122054918258776) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 1116999920441557020) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 8486403079600620503068) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 9298185957018279116896) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9395961898) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186389) (lf 1035923581135798318) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 7084360464600666636328) (lf 139101174472861) (lf 139101174472861)) (node (lf 17248821469) (lf 98416223518740) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 1153011674090831908) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692598437) (lf 1135024766928781398) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 9371846803936382615596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835670185) (lf 9530572888) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522875) (lf 738675007189975066) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 1062977062656868440) (lf 13355835527)) (node (lf 532525) (lf 6420223628153316507676) (lf 532525) (lf 532525)) (node (lf 1098999269653364884) (lf 9371846814931498893376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564533) (lf 1153051256106778732) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 1026927928028200990) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 8486529180390187106332) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 98416626565146) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1062958373106712646) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87421577519247) (lf 1135014320561684532) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 7315693605) (lf 1112511166368432188) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 1153024868230365244) (lf 3547567) (lf 3547567))) (node (node (lf 11342766243) (lf 1144039659006836836) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 9150611975841031946284) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 1062930885047582740) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162443) (lf 1153011673150603300) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 878297595049787416) (lf 9445795942803289505896) (lf 352267)) (node (lf 103916265447573) (lf 8264916049926136627228) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603545) (lf 9298276011418640646208) (lf 48934106603545) (lf 48934106603545)) (node (lf 974951) (lf 738671712144752660) (lf 974951) (lf 974951))) (node (node (lf 101715094446217) (lf 1026927928699289640) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504349) (lf 7822194193255813709854) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 9396215850) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 1062977064804384872) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 532511) (lf 1026926277485690944) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1062970470351863900) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178785) (lf 1071977667123593308) (lf 3178785) (lf 3178785))) (node (node (lf 101716168319113) (lf 6346436649659320827928) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794187) (lf 7379562416274619760686) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 891802895300214820) (lf 69826438291503) (lf 69826438291503)) (node (lf 3178845) (lf 8707908128071660404772) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1062952873400926268) (lf 1204359)) (node (lf 4094009381) (lf 7896017195049270280216) (lf 4094009381) (lf 4094009381)) (node (lf 16040714439) (lf 8486511175887282241582) (lf 16040714439) (lf 16040714439)) (node (lf 2105577) (lf 1044938476770623548) (lf 2105577) (lf 2105577))) (node (node (lf 14161240211) (lf 878307490923020316) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 8412553052910864777244) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 9298167936022699835476) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 1153006176398475290) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946378261) (lf 1135014320024813612) (lf 1946378261) (lf 1946378261)) (node (lf 106115557187741) (lf 9371720700947792756776) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 98417297702948) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590849) (lf 1062934183985119258) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 55528894341157) (lf 1008922877850550356) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459221260487196676) (lf 7379562415175108132908) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 128108608659657) (lf 9396355160) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473717) (lf 9445579723841686962196) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 1153030364848652358) (lf 10000375941)) (node (lf 131404458745999) (lf 9150539907251877609496) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 8265105214304626065460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859763) (lf 140746616209496) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 878294296917508126) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 7896161312436369653788) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 9372063005305799114848) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 129751768203306) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730843) (lf 1135002772938129454) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 7379562412976084877352) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 846775147242684452) (lf 15504023779) (lf 15504023779)) (node (lf 17249050849) (lf 122055320911914) (lf 17249050849) (lf 17249050849))) (node (node (lf 125906229502117) (lf 1026943873429831776) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 9150539918246993887276) (lf 7047028807) (lf 7047028807)) (node (lf 8255283307) (lf 129751902650476) (lf 8255283307) (lf 8255283307)) (node (lf 3309885) (lf 1071941381091835930) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110511187370119) (lf 3539325) (lf 1153051255569743960) (lf 110511187370119)) (node (lf 483379) (lf 8264898035527627112476) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151126) (lf 9150539929242110165056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 90169484083236) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1144001176099864606) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 9150620974244193681436) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344076) (lf 12013600856) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 127552744915032) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 954870335869190202) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9150539916047970631720) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 1153024870713393212) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 1044943974731415622) (lf 3227925) (lf 3227925))) (node (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 1695949) (lf 9372062976718496792620) (lf 1695949) (lf 1695949)) (node (lf 13429788191944442740780) (lf 84671522488346) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3342667) (lf 891802892078989348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 774704907278172292) (lf 954870333587488792) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882121) (lf 8265096218100487585864) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023655) (lf 81373256417300) (lf 2023655) (lf 2023655))) (node (node (lf 101165338640520) (lf 1144021519011135528) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 9297933719155262193694) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195679) (lf 108863664783430) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457101795695841518534718) (lf 693635716005183508) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 532509) (lf 1116999922857476160) (lf 532509) (lf 532509)) (node (lf 141300197744829) (lf 8412499018511429255212) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266164902) (lf 1112518865231642718) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 1071978766635221086) (lf 3227941) (lf 3227941))) (node (node (lf 1044936279962468516) (lf 7379454317788934766616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 893005) (lf 9298023799943902789678) (lf 893005) (lf 893005)) (node (lf 17114718443) (lf 1044925282631090212) (lf 17114718443) (lf 17114718443)) (node (lf 3293533) (lf 9445804912619148918820) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 120952453791786) (lf 155653)) (node (lf 90067113590792198824411146) (lf 9150341748868272947224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906611405) (lf 9150485876150976970798) (lf 15906611405) (lf 15906611405)) (node (lf 17114718383) (lf 9127526442) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911367) (lf 1116999920173121560) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 8486529204579442917448) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943288) (lf 1153002877863591956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85232590957989897477251082) (lf 878307491996762156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723839311917) (lf 8412670147600688250910) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245099679) (lf 135804451127388) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099733975230) (lf 81373390635028) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207314882584) (lf 954873085252239432) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 140750441922748) (lf 8264952087519248678956) (lf 140750441922748) (lf 140750441922748)) (node (lf 57731273498665) (lf 1153049059969204328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162411) (lf 1071986463216615532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3260781) (lf 9445723861019995635772) (lf 1335443)) (node (lf 130303739076749) (lf 7896071238244798824472) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695945) (lf 9298185929530488422446) (lf 1695945) (lf 1695945)) (node (lf 2007267) (lf 990900778800218182) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 1008892087766876188) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 7822284264148849655836) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 8412724221582542372950) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 990882087370981412) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569883) (lf 900815592314437678) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 7822203205952626606120) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313305) (lf 120958292705372) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304359002361) (lf 891802895702868004) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 95119098552483) (lf 1135023667417153620) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736546106405347334) (lf 9150449846254446313516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15638241481) (lf 130851280060526) (lf 15638241481) (lf 15638241481)) (node (lf 3473719) (lf 1153002877057957908) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 1044956066809086040) (lf 4765048839)) (node (lf 1071961176664227982) (lf 9150593950447406153752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820693) (lf 8265096210403906191418) (lf 6241820693) (lf 6241820693)) (node (lf 8121131109) (lf 1153042460013756508) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 900827138461597726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 9371900838335818137628) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726917660) (lf 16577036339) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 114852675792886373586534460) (lf 999902480765272124) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846763051944411276) (lf 954870335466537012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298010295745849426076) (lf 8486367057400671240232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772442787) (lf 1071955128611618852) (lf 15772442787) (lf 15772442787)) (node (lf 141303956119745) (lf 891816089842401340) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8412526037914533249156) (lf 1144037459983581280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147913) (lf 9150548925446248644652) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 81372987605012) (lf 16846266603) (lf 16846266603)) (node (lf 3227973) (lf 1044919782925336602) (lf 3227973) (lf 3227973)))) (node (node (node (lf 756688309476966532) (lf 3211649) (lf 9445777921807710224476) (lf 756688309476966532)) (node (lf 1482805) (lf 9371702679952213475356) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 8486511185782886891584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 120955809661020) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 878304193193394216) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 6346436652957855711262) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976408625308) (lf 130853897306222) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872513900345131228) (lf 1044956069225103452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459918) (lf 1116999922454822970) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 120952453791795) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162395) (lf 122055320911960) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 1144052853146370172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695939) (lf 8412526041208705155118) (lf 1695939) (lf 1695939)) (node (lf 139104127639725) (lf 999883788799164442) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473751) (lf 1044925280483475492) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286727) (lf 3457381) (lf 1153042459476590634) (lf 286727)) (node (lf 90068884532267569981440010) (lf 7084324427007554584600) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8265096203806836424750) (lf 7449731143) (lf 7449731143)) (node (lf 17248936173) (lf 129751499767850) (lf 17248936173) (lf 17248936173))) (node (node (lf 927837191354310794) (lf 878294296783290396) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564857) (lf 9371729701549977747484) (lf 1564857) (lf 1564857)) (node (lf 66526963769369) (lf 9371981927318366765128) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284712) (lf 891797398010511386) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194837147) (lf 1008913530458210348) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 6862963506918730334248) (lf 68723570810909) (lf 68723570810909)) (node (lf 8265145767599913156766) (lf 129754385711212) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841401) (lf 1062930885450235924) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235063971) (lf 1035937878545055816) (lf 15235063971) (lf 15235063971)) (node (lf 1728707) (lf 7822257251347178405932) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 9530605704) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309867) (lf 738671708655091732) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3211631) (lf 8707908141265799938108) (lf 1089541)) (node (lf 129753983254668) (lf 7822320290746845429784) (lf 129753983254668) (lf 129753983254668)) (node (lf 1843401) (lf 9371981913024715604014) (lf 1843401) (lf 1843401)) (node (lf 2023651) (lf 1071965572093034566) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 1035913685531148316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639465) (lf 9371810766343270563868) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 9371954913417183887446) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 1153011673956614180) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472885) (lf 9150368779262130241576) (lf 139101174472885) (lf 139101174472885)) (node (lf 12987084341976450695256) (lf 135805659103342) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249067257) (lf 1044925283033743396) (lf 17249067257) (lf 17249067257))) (node (node (lf 125906229436579) (lf 1026938375871692886) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044231) (lf 7896107278036934131756) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016073) (lf 90169484050468) (lf 16712016073) (lf 16712016073)) (node (lf 3391803) (lf 9445777882225291624468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 1062971565098647640) (lf 13355786375)) (node (lf 385065) (lf 8264852999531353325596) (lf 385065) (lf 385065)) (node (lf 120960574963860) (lf 7822320312737077985344) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566549) (lf 1071984263790706792) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 1008893187278503966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 16577036424) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180221) (lf 108861047111750) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282651824268) (lf 1026927929504596020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592303) (lf 8412616109902717845544) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 129754385449002) (lf 59930430971941) (lf 59930430971941)) (node (lf 3252619) (lf 1044938477173276732) (lf 3252619) (lf 3252619))) (node (node (lf 3154452519) (lf 1117018065000661092) (lf 3154452519) (lf 3154452519)) (node (lf 745549) (lf 9298167914032467279916) (lf 745549) (lf 745549)) (node (lf 1941613) (lf 990873291009523732) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 9445795899922336022554) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294652502150) (lf 878288798956634136) (lf 9445777922907221852254) (lf 900812294652502150)) (node (lf 93091568007182266614972436) (lf 7084324429206577840156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348821) (lf 9298185939426093072448) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 130851414311022) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 963877533915988008) (lf 5972893717) (lf 5972893717)) (node (lf 35738222026781) (lf 9297915704756752678942) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 135800693030948) (lf 69825498701855) (lf 69825498701855)) (node (lf 9335178535360133824700) (lf 1044957168736731230) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362330141) (lf 954870336271843392) (lf 4362330141) (lf 4362330141)) (node (lf 12819226783) (lf 9150611973642008690728) (lf 12819226783) (lf 12819226783)) (node (lf 57731273482279) (lf 135805256138840) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293467) (lf 140747018862680) (lf 3293467) (lf 3293467))) (node (node (lf 92919941079177) (lf 7379400274593406222360) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 8412553062806469427246) (lf 1794243) (lf 1794243)) (node (lf 16980484269) (lf 1153006176130039834) (lf 16980484269) (lf 16980484269)) (node (lf 3211609) (lf 8560280132286187012132) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 9445624781828193304636) (lf 1204357)) (node (lf 7315234859) (lf 9150359763266782461976) (lf 7315234859) (lf 7315234859)) (node (lf 1958095) (lf 9371900848231422787630) (lf 1958095) (lf 1958095)) (node (lf 17248919785) (lf 103363220537404) (lf 17248919785) (lf 17248919785))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 7084387479601361141788) (lf 1564851) (lf 1564851)) (node (lf 103972048137830297449857048) (lf 8412724220483030745172) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1153058410315186360) (lf 1044919785341386778) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618171440365453450) (lf 1116987274916986924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 8412490009113151242280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371950412022486253726) (lf 140749501988992) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023808577) (lf 84671925518362) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270788) (lf 8486340038001930223660) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 13282128667113555558440) (lf 9396355114) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375413) (lf 846758099712180244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 1044943972181147718) (lf 9463472261)) (node (lf 1433647) (lf 8265096191712208519192) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7896071253637961613364) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 127552476479576) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 1134992877333479452) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 9150485866255372320796) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605909) (lf 9371972933313251541088) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 120955675050026) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 121506572230805) (lf 1035935128356700206) (lf 121506572230805) (lf 121506572230805)) (node (lf 103915996946589) (lf 7084387486198430908456) (lf 103915996946589) (lf 103915996946589)) (node (lf 140752589668572) (lf 990890334245060628) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050873) (lf 103363622961194) (lf 17249050873) (lf 17249050873))) (node (node (lf 125906229469349) (lf 1144031962425442390) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 7896161321232462676012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 120955809628252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178813) (lf 8560027925209495666714) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 1071984262045827160) (lf 13356032135)) (node (lf 532521) (lf 6862945485923151052828) (lf 532521) (lf 532521)) (node (lf 134155184283796) (lf 8265096213702441074752) (lf 134155184283796) (lf 134155184283796)) (node (lf 7852433461) (lf 1153052355618406510) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838675991) (lf 1035935127282958366) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 9150611967044938924060) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890928797) (lf 98417297653796) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719037) (lf 1153030365654286406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031887) (lf 1144021519816441908) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 7896161319033439420456) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 1062952878165819452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 108861181329478) (lf 3383707) (lf 3383707))) (node (node (lf 11745435815) (lf 1144039662764933220) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 9298185928430976794668) (lf 876623) (lf 876623)) (node (lf 13429720636300764741676) (lf 1071938084302340116) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195211) (lf 8117414159328276348964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155211) (lf 878300893584719896) (lf 1155211) (lf 1155211)) (node (lf 103915996881045) (lf 8412490002516081475612) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 9372062987713613070400) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 81373256040468) (lf 974935) (lf 974935))) (node (node (lf 828746454143238280) (lf 1035935127954047016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570860085) (lf 7895981169550786134046) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 16577036330) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747998) (lf 1153049057351958632) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 794655) (lf 1026927930309902400) (lf 794655) (lf 794655)) (node (lf 532541) (lf 7379481350381815316524) (lf 532541) (lf 532541)) (node (lf 9076870068535266394310) (lf 1112518865097424988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244321) (lf 1153042460416409692) (lf 3244321) (lf 3244321))) (node (node (lf 128105521160357) (lf 6420223625954293252120) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925259) (lf 8412580084404233699374) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 90169081004068) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195229) (lf 8781695104366632828964) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1153024867290513468) (lf 1335431)) (node (lf 7315234853) (lf 8264952076524132401176) (lf 7315234853) (lf 7315234853)) (node (lf 13893165199) (lf 9150593962542034059310) (lf 13893165199) (lf 13893165199)) (node (lf 140753462198504) (lf 1062952875280138300) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7748434236364146507923) (lf 900805696709787676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 8486340029205837201436) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 9371954912317672259668) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 90169349062692) (lf 8523833403) (lf 8523833403))) (node (node (lf 4093878299) (lf 1144021519279570988) (lf 4093878299) (lf 4093878299)) (node (lf 139101174472891) (lf 6641611585233067819048) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 12013649962) (lf 6510338141) (lf 6510338141)) (node (lf 70926889394241) (lf 1071941383239876634) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88253503491431971867082756) (lf 1026937276360065108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 7822284272944942678060) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 120955675410524) (lf 16712016103) (lf 16712016103)) (node (lf 3522869) (lf 891794095985967124) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3539315) (lf 8707854103567829532742) (lf 11074117765)) (node (lf 104465350049934) (lf 8265105198911463276568) (lf 104465350049934) (lf 104465350049934)) (node (lf 1744981) (lf 9298185932829023305780) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 999920072682881116) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 878296495940796446) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 8265096193911231774748) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 9372081019704308629600) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 140746884644906) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386137229) (lf 1135014320159031342) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084401006900703232156) (lf 7822284270745919422504) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 98417297260580) (lf 15772459235) (lf 15772459235)) (node (lf 17249050817) (lf 127552879132714) (lf 17249050817) (lf 17249050817))) (node (node (lf 125906229436549) (lf 1035951072684589152) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 9298113870836938735660) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742763) (lf 130851414278254) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1153006175592464410) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111943) (lf 3359103) (lf 1153052355081388120) (lf 110512261111943)) (node (lf 1482931) (lf 8412471988117571960860) (lf 1482931) (lf 1482931)) (node (lf 103367511405016791359471638) (lf 9298113881832055013440) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114357) (lf 9530605610) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 855787295844221082) (lf 9298194926834138529820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8265136760400524181660) (lf 120958292656220) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527069) (lf 129751768203352) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592719) (lf 1008913531397734458) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 9298113868637915480104) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 1153057306910392380) (lf 134706081079461) (lf 134706081079461)) (node (lf 3277077) (lf 1062958373240930374) (lf 3277077) (lf 3277077))) (node (node (lf 15503515811) (lf 1135043454868357240) (lf 15503515811) (lf 15503515811)) (node (lf 1679555) (lf 9372080991117006307372) (lf 1679555) (lf 1679555)) (node (lf 15906726117) (lf 846761401468289050) (lf 15906726117) (lf 15906726117)) (node (lf 3162451) (lf 8560181053094384680996) (lf 3162451) (lf 3162451)))) (node (node (node (lf 918820095354028164) (lf 963877532842246168) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 9371720694350722990108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106505241) (lf 9150539933640156676168) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023639) (lf 990873291277959188) (lf 2023639) (lf 2023639))) (node (node (lf 101165338624136) (lf 878297596391964716) (lf 101165338624136) (lf 101165338624136)) (node (lf 35738221977645) (lf 9371720695450234617886) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 135802974732358) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358756543) (lf 738671712278970388) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 794653) (lf 1135012668542779456) (lf 794653) (lf 794653)) (node (lf 141300197728441) (lf 8486285994806401679404) (lf 141300197728441) (lf 141300197728441)) (node (lf 9076870067985174806694) (lf 1112519964743286878) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 1153043559928037470) (lf 3309861) (lf 3309861))) (node (node (lf 1044928033423917192) (lf 7822176175558769311768) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315628109) (lf 9371810776238875213870) (lf 7315628109) (lf 7315628109)) (node (lf 16040943791) (lf 1062939681140604964) (lf 16040943791) (lf 16040943791)) (node (lf 3342685) (lf 990895278289027114) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 127550328864810) (lf 286725)) (node (lf 90068884478223274941366282) (lf 9297915701458217795608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738445) (lf 9298059828740921819182) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 120955406614570) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 783713206178758790) (lf 1135014318682636312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516119) (lf 8412499009715336232988) (lf 516119) (lf 516119)) (node (lf 48933972287513) (lf 9150611991234194735176) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950812216) (lf 738675010679635994) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85232590957988797898440714) (lf 900827139401121836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 9150539910550412492830) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612319) (lf 135804585345118) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881518900173848766) (lf 990873291412176916) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1335331) (lf 963880284506996808) (lf 1335331) (lf 1335331)) (node (lf 140750441922744) (lf 9297969755648862617644) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755017) (lf 1071986465699643500) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195179) (lf 1153051256509431916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3309933) (lf 8560289152679581302844) (lf 1597587)) (node (lf 130304812884109) (lf 8265006119719660945432) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101173961) (lf 9371972905825460846638) (lf 15101173961) (lf 15101173961)) (node (lf 2007251) (lf 999907978054975558) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1008913529384468508) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361316282518) (lf 8265006121918684200988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 8486511197877514797142) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 999889286625738788) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093878293) (lf 900827139535339566) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021021) (lf 8264925063722461151272) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321753) (lf 127555362472040) (lf 6510321753) (lf 6510321753)) (node (lf 17249067261) (lf 90169483657252) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517145063587) (lf 1144030866671910996) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023060679) (lf 9298023798844391161900) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 140746884710528) (lf 15638241449) (lf 15638241449)) (node (lf 3506487) (lf 8707854076080038838292) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 1062970465587003480) (lf 9597689991)) (node (lf 3154485289) (lf 6198817663272125448220) (lf 3154485289) (lf 3154485289)) (node (lf 121510330785941) (lf 9298113878533520130106) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 1062971566977810526) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 954870333990141982) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526441) (lf 8265105201110486532124) (lf 12953526441) (lf 12953526441)) (node (lf 105181121517887267174711324) (lf 9396355123) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224768221) (lf 1044938477039059004) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990878240020267148) (lf 963877534721294388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298023808193998979228) (lf 9150449844055423057960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 1153019921904435236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17248821441) (lf 103363623190588) (lf 17248821441) (lf 17248821441))) (node (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012041) (lf 9371909854331165917228) (lf 15638012041) (lf 15638012041)) (node (lf 16040943843) (lf 846758102933405716) (lf 16040943843) (lf 16040943843)) (node (lf 3260741) (lf 1062934181703254042) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900803497552822404) (lf 3277185) (lf 9445795936206219739228) (lf 900803497552822404)) (node (lf 33538661720085) (lf 6420241642551826022428) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 9150593972437638709312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547829) (lf 122055321288798) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 6420223629252828135454) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 140749501956224) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 1062970467734618204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999903581552427150) (lf 1135009370007896122) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325103) (lf 9298167911833444024360) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 120958292295768) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195163) (lf 127552879132760) (lf 3195163) (lf 3195163))) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 8486313017503677579310) (lf 1794255) (lf 1794255)) (node (lf 16980484325) (lf 1044919785072951322) (lf 16980484325) (lf 16980484325)) (node (lf 3490135) (lf 1062939679261392932) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 1153043558988234794) (lf 286739)) (node (lf 1417261) (lf 7822194189957278826520) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8412670156396781273134) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 130851011412010) (lf 1958125) (lf 1958125))) (node (node (lf 7600842271574514024582) (lf 774704907143184412) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515687) (lf 6862999529118679597084) (lf 1515687) (lf 1515687)) (node (lf 66526426767385) (lf 9298276015816687157320) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445854497302812360888) (lf 84671791300634) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6862900449933387776138) (lf 1026915282369413164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570745373) (lf 7084324435803647606824) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194654) (lf 135805524869228) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841377) (lf 1071938084704993300) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235080355) (lf 1117002668079775816) (lf 15235080355) (lf 15235080355)) (node (lf 1859779) (lf 7896044227642150830124) (lf 1859779) (lf 1859779)) (node (lf 66527500738601) (lf 81373256810516) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326251) (lf 8560027921910960783380) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 8781695117560772362300) (lf 2483200005)) (node (lf 129754989961356) (lf 8412616101106624823320) (lf 129754989961356) (lf 129754989961356)) (node (lf 123159128408264) (lf 7084387492795500675124) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023635) (lf 1153030365385850950) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371656237060) (lf 1035935127148740636) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 7822320292945868685340) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 9150621006130030886998) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 103363488743466) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164998020038606868) (lf 1026916381881040942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557073053) (lf 9297942731852075089960) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101321437) (lf 140749502005376) (lf 15101321437) (lf 15101321437)) (node (lf 17249067233) (lf 1062939681543258148) (lf 17249067233) (lf 17249067233))) (node (node (lf 99517413531813) (lf 1035945575126450262) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 8412616112101741101100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016041) (lf 9530572842) (lf 16712016041) (lf 16712016041)) (node (lf 3440955) (lf 9445795896623801139220) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1071978764487606360) (lf 10134610055)) (node (lf 532527) (lf 9371657643955939688476) (lf 532527) (lf 532527)) (node (lf 1098999269653364884) (lf 8486403099391829803072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566517) (lf 1153049057083523176) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 1008913529518686238) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 12013650056) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067049149) (lf 990900779068653638) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8486403086197690269736) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 140749501890602) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1062952875682791484) (lf 3318163) (lf 3318163))) (node (node (lf 6912548903) (lf 1135032459752079460) (lf 6912548903) (lf 6912548903)) (node (lf 876621) (lf 9371954890327439704108) (lf 876621) (lf 876621)) (node (lf 68726792429613) (lf 999880490264281108) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227975) (lf 990882084149346340) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900812294652502148) (lf 756688309610414104) (lf 9445795937305731367006) (lf 900812294652502148)) (node (lf 93091568025196665124454420) (lf 7379472334386467536924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106603593) (lf 9371972915721065496640) (lf 48934106603593) (lf 48934106603593)) (node (lf 991351) (lf 140747018961024) (lf 991351) (lf 991351))) (node (node (lf 10330573028832560988180) (lf 1008913530189774888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 68723839311931) (lf 9371702681051725103134) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 9395658794) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 1062971567246245982) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 253977) (lf 963877535526600768) (lf 253977) (lf 253977)) (node (lf 17114325167) (lf 9150620980841263448104) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 140754065293400) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326235) (lf 1044956069359321180) (lf 3326235) (lf 3326235))) (node (node (lf 128104447402149) (lf 7822122132363240767512) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 8486340039101441851438) (lf 1925315) (lf 1925315)) (node (lf 9298226494919463764140) (lf 90169080627236) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3227993) (lf 8560289139485441769508) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 999902477678215228) (lf 1335429)) (node (lf 59926403964965) (lf 9371720692151699734552) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695887) (lf 9150548926545760272430) (lf 1695887) (lf 1695887)) (node (lf 1941737) (lf 990895281242079292) (lf 1941737) (lf 1941737))) (node (node (lf 10403094675) (lf 837755301926486044) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 7379535384781250838556) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8486511196778003169364) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1062934183850901530) (lf 2056315) (lf 2056315))) (node (node (lf 8043618172539877081226) (lf 1116999921515298860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 9150359772062875484200) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843297) (lf 140746884644983) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 999883789201817626) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528357437477) (lf 963886881576763476) (lf 55528357437477) (lf 55528357437477)) (node (lf 1459221259950292996) (lf 9297996777246626889772) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 13282196222757233557544) (lf 103363489366076) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391797) (lf 8191201126827155750932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3342703) (lf 1062958370959065158) (lf 10000343173)) (node (lf 7449468971) (lf 8412670144302153367576) (lf 7449468971) (lf 7449468971)) (node (lf 14698602707) (lf 8412580087702768582708) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 129751499767896) (lf 2056371) (lf 2056371))) (node (node (lf 86321931657349) (lf 1135014318951071772) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 9298059818845317169180) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 9150621011627589025888) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 122055186694186) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 103914386186381) (lf 1116988374428614702) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 9150422822457658785832) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 1153057304628690970) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751841) (lf 9530179626) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905424130181) (lf 1144031966183538774) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 8265096202707324796972) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 122055321256030) (lf 1925227) (lf 1925227)) (node (lf 3244349) (lf 9445471640749164757018) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 1153049056546455640) (lf 7305658333200028598407)) (node (lf 1369129474180087848) (lf 7379454319987958022172) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 8412670166292385923136) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 81373391061012) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1116999920575774750) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665770) (lf 9298185919634883772444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 12013600810) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224653533) (lf 120955675050072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 878307492936286266) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 8265096200508301541416) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 1112518862949941308) (lf 130307497681061) (lf 130307497681061)) (node (lf 3178773) (lf 990900779202871366) (lf 3178773) (lf 3178773))) (node (node (lf 11342766215) (lf 1117019164512288870) (lf 11342766215) (lf 11342766215)) (node (lf 876635) (lf 9371972904725949218860) (lf 876635) (lf 876635)) (node (lf 13429788191944845393964) (lf 1153002877595156500) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3260747) (lf 8191201135623248773156) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1171595) (lf 878307490654584856) (lf 1171595) (lf 1171595)) (node (lf 134702859460773) (lf 8486276978811053899804) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769431) (lf 9372081002112122585152) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040055) (lf 846758103201841172) (lf 2040055) (lf 2040055))) (node (node (lf 84122707067016) (lf 1116999921246863400) (lf 84122707067016) (lf 84122707067016)) (node (lf 33539064438813) (lf 8264916051025648255006) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424395685918) (lf 103366106644540) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634747966) (lf 1153051256375214188) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 237593) (lf 1035935129564659776) (lf 237593) (lf 237593)) (node (lf 8657575997) (lf 7822203208151649861676) (lf 8657575997) (lf 8657575997)) (node (lf 9076870068535266394278) (lf 1153057309057876060) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178789) (lf 1044957168870948958) (lf 3178789) (lf 3178789))) (node (node (lf 128104447385737) (lf 6862945483724127797272) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226382986) (lf 8486367060699206123566) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13503584176538449985582) (lf 990882087102545956) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3244381) (lf 9445777891021384646692) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 8191345264005464424508) (lf 1597575)) (node (lf 7315365933) (lf 7084387477402337886232) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 9298167915131978907694) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 1071960074534895676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 900827138327379996) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 9150422815860589019164) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 9298185950421209350228) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 846766899294863396) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241361947) (lf 878300895061114926) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665325) (lf 6862972514117985091624) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329689) (lf 103366106660924) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926620958785) (lf 1153006176532693018) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88255274378863047984037892) (lf 1035944475614822484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 7896071249239915102252) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257865) (lf 122055187038302) (lf 15638257865) (lf 15638257865)) (node (lf 3359031) (lf 990873288056700948) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 9445732873716808532038) (lf 11074183301)) (node (lf 130854635823270) (lf 9150548914451132366872) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241853525) (lf 7379562422871689527354) (lf 6241853525) (lf 6241853525)) (node (lf 9224480056518695862450) (lf 1044956068956667996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 878300893987373086) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 8412670146501176623132) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983244) (lf 9150621013826612281444) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658419772) (lf 891816089708183612) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 1144021519413788718) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808194401697964) (lf 7896071247040891846696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 990890335318802468) (lf 15369789603) (lf 15369789603)) (node (lf 141304224555201) (lf 129751902421034) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6641602578041397330052) (lf 1117015865977405536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 9371900847131911159852) (lf 7047159881) (lf 7047159881)) (node (lf 7449960491) (lf 140747018928256) (lf 7449960491) (lf 7449960491)) (node (lf 3547567) (lf 8191201130125690634266) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001325701) (lf 3383707) (lf 8707863122861712195676) (lf 92919001325701)) (node (lf 1532083) (lf 8486258964412544385052) (lf 1532083) (lf 1532083)) (node (lf 103367511432038939215052822) (lf 9371900858127027437632) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549861) (lf 103363623616572) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 9298275991627431346204) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811344028) (lf 127555362422888) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527037) (lf 130851279847512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 855771350710796430) (lf 1026922978950807610) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 8265105207707556298792) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 135802974306374) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3293461) (lf 1071965572495687750) (lf 3293461) (lf 3293461))) (node (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 7084360467899201519662) (lf 1794253) (lf 1794253)) (node (lf 16980484331) (lf 891797397742075930) (lf 16980484331) (lf 16980484331)) (node (lf 3359063) (lf 8781541981979301953572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 6862972507520915324956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882073) (lf 9150548940839411433544) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 999880490532716564) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 878300894926897196) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 9298023791147809767454) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 12013633624) (lf 123710025162911) (lf 123710025162911)) (node (lf 140203773386943) (lf 81373390258196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 532505) (lf 1135014321366990912) (lf 532505) (lf 532505)) (node (lf 106115624304824) (lf 9150368781461153497132) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1153043562411065438) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1062977064938602600) (lf 3326245) (lf 3326245))) (node (node (lf 1044936279962468488) (lf 7895963151853741735960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1810637) (lf 8265042160611307880494) (lf 1810637) (lf 1810637)) (node (lf 17114718439) (lf 1071946880395362340) (lf 17114718439) (lf 17114718439)) (node (lf 3162463) (lf 999902477677985834) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p27959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x201c4134513859a03ea287c51307ce143a89ec3e907e2143227cc6a90cf21cbc27c870093cb180c2fd83f68f3f038c23247058cf20dac3cf431f8cf21c1216ec3250d4a1b9a13fc25f063e0a0413f82dd007e06ac04b802a9303097405c82c3050125f612f913c92f325e44f2897d0e1a26024f2c7150e36279289fc61904591f6e3ed83d8a27b0da416e46918cee1a4289dc0772231140e33b8502a26f19dc2d690ba8d2b19dc34a4897a26e225c17c888ea26f0bec1878900a21b0fcc1f58511226e142a42ed10d10b920864288820a11f19dc847423d80f201dc11e513985a2423a89bc07900ee0d8c073815ea26b16bc897513386ca1cc41c342d984b6040416c513184b60b6242fc85f10b944be33b82cf0d1d44b614e83868f8721443e145038b66140a895c43508cd08f61b6823d0542057a3ccc8470f3144a6052826a8f57217c3d5512783aa08f414681faa1f3169c87c51258b4207660ec8578a2330d8488c445d81ae10c422e512382ca09aa875c677059e43aa890c6770b561a3a88fc67721d5447632f85e70dc9446e1b18386a233075411e50fb8cde0ac487d51178cee0b3c32b85af0d1d1ba631a86e8a1ff197c87f5115858e0d941c051138182137249dc66f0c8e116c34487dfa21a1f7a3cec71b12751d4e3a9879c84d7096413551118cf21a7c380475180f201d488840ef8ea203ba888c11b02523a42887c25d065a0afc3318280a21b217c420478190721e02885ceb5023e3a22884c5ed0dd521164238844a20f01dc88347518ea2212a142c25d0509441e3028240a20b01e487ac25f21e9440e3c088391091440612e82bf050143fe2f386e6a1fb0aec33782590c92065487dc68904d205963cb884282c3058414e8164a1f3197c2f3855f0c661b9287bc53b0abd43d61af82dc902b20e440a50f38cee1974162868ea1e302940cc8dc2a1df14ec2bc479790ae1e5a3cfc6ab0e091d563aa879f0511204642f8810a1db0784300857aa1d7195c34750e98c6e0a9a3b1c66705051d463a8876293c3097c33c86ab0c7d277612e827e85070974141497993ba27843888978a1cf0d4c101869b05af096c16b50e590be1f7a121c69f0e050906120829b0485438e86f80a8a1c328542408a0ea1bf1f1c3aec8330eb9437621a84508ddf1294088427d84ba09f2375c6ef0c461baa86dc25f0d4a0b8a86cc6770cb228fa86bc25f05b9434e33b90d28ddb19843764b47968e2cf42408b40a11319dc84445698cf607742a185768ac72d1c59f84711679113e3118635089d0e262b186250ad103f621f84431e0d03de07e829101ed0e161c4828d070943565a58b410e262d1a869c2cf0cb61a4a868cbc308ee2f22867c6650abd43365d08715179d432e39983650e09432616681fea18f00f43e550c58176430e03a803b00f920763e485950e9f1d3c40e50c180ea0894204803d00fd42fe41187c5907e1f1222fc67508bd42f6203803b027e01f285dc2cb0d2942e624a87ed8f8621443f643b387160eca85bc6770a070b3c34a44558cfa17ec1fb84370a061aa4232829d0e091136226862708a942d63118635089508060ec857a83fb07f41478200947f0b3c3494a3d947a28ec51f846d148942ce0608450a1530b4434a508985a21a4a5b0d08716c22d942368b5aa10f421c5af847116ad421e23b848116a928f68428a3d08e228d2842c477090228ca83fc0770115417632c868ca07701dc044808b00d2019c073836d059a41fa3e5c07521091d361cb87c50e9a208c2ea420780e6081a3a5c84f0f090f4671d908720b642a482e85b921120f441db83c70786415c81d856f081a0fec2a590b1103e208c3a5874d0f961f141d28001072d42a6843905b2112061c80480730b7a42a411a82070f0a1d2c40f8e3b210e416c84483d1078e42c482b50a9882a008400e90a8a1630fec2a585d4a15f0afc1c150ad90661fe2855c553072d42a60458f6ca14f0fec2a98033072d1e363a7878ca10f421c770508d8b820fda843d00900e6185c82b860f20ba421c8468fea8efb153c1cb87c90e9e1df485041a180660e5c0d090a58f921e1e403877c8ef721443c343d18ef6429c1e890871fd50f4677090a90c2e415c307905d0ef60f44846c187211a429485050a9a14e1dea852c7770e961e1485250a787f6416a852d0972011428e25583f6a12f16fc11b8206a11f195c348477ba0121dec82d860f20ba425c844818700e6423c2df82070f0a1d2c3bb90a10c2e415a850c03303d2153c0cf477ba12e00cc2a9877b211217542de9008a13f215c41d509d909e1f2a84ac01d002e01a23bdd0972112061c00e801710461d343bd819f03ce425284bd0971fd5426e2de85d4a1330a243ca885f0f3d425e01480250042007400b8ee1210a06c484ac0691c75424e1b6823ea12307dc034508f8042007411a90811ed9421e84382251dc102de1b8869f016d42361078021002e4212845c84f0ec9422610790878042005c7709085880601fa841c83f0ef5420620b808a8e5312dc32686c088b710c422d40b78cf214043948704816302c405b802aa0ff19ec0ec82a6836f0dac35582e0835306a40db802aa0fb0b2407c46078cf2181c83dc1e10af941e60ec8576a0ef037c2324caf8ce619d46574bf186960d345f850758a6e15c20d8c1a5036200aa341c66f0d05) (q (ReplayFast.packedGroup 6 0x2a28f6c5b90ba947ae20286dd0892138a851c5c100f2428a42ac2c301f5106e20d8854a3d3146c25f51e7806a01f28f2c75b0ed1033e32e80cea3bf11648ef51e3834e00aa8f0c0c50cd2031a8efc40d0ade0e828eec5c50b8618fa142c667050902b60128091037e099405651db8f9e1fda1d1c459074547668d3863f0b8a0fda8ebc58d14c147563ea8800a3a718e423240cf858a1a42064c0cf002a03228cec6dd0d96469c8ce863ea3a30d9c3df51c787f2471a8e7c42322b1473620e907ea397110c1ca51c98bea20b4417877b0f9e202c1d2c00d0749471e2228394a38b14ec2bb51c3886a11928e0c76b07b146fe24c84c0a36312648d851b5a36a46ea87dc03121f546f60268066a377024c0918102a3730384072802aa36f0ff435b85daa36b45ec83a51b38312081a8d8c5190981428e20f90a2a35f0134015517187fa1adc2eb50b3a166081a8adc7f3098145560248064a1f7175485f9074a1671e3c3ed48139056204a84bc43f072942160c5802aa0eb11141cd503b906a17d2515c49b0f4d24ee2b783a490d30e942fa88350fa1219e04b811090af1074029808e90ab15cc1d9485188860e6a427c41d00a60222046c4230119211e21091548c07011c81d44558c06115241fc21f233520f632490fa907711c449d445d8cea117241cc669216520ce2469084840b01cc102420b80e6082a339c67320e915c63398570841b01cc106420980e60822405c073212d116e33a845a8d0f19bc343468b8cde1a2a342c66f0d091a2633786888df319c437c46f58ce21bd237dc6710df51bde33886f6820f01c4083410580e20412081c071020509be12c826e84d30964134426d84b209b23dfc25f22e11ef62108a2a8f671efc3d947838f7e1e0a3d1c8470f451e3e3de878e8eff1ef43bf476f8f7a1dba3b0c7bd0ec11f5642887d48ef321443bc47e790161f9a3b8c80b0ee1203641c880c9057215c41d480790ae21523d6c8570f591ffe40388688f77201c3dd47f19066219a3f7c8330fe11f7641f87ee8f9f20fc3e74433909e10ca3d3c84f0f4d1f66427882a8faf213c3ff461f907a187a219c7dd08650f663eb83d88fab1f541ec47d38fb20f623d3c7d307b10a263d382888f4b1e9414447a38f460a223d0c7a1051144e603c807702c11d361fd874ca26f19dc89c51258e8644da0ecc67b03b1448633d91248f3f10e43cf42438cf2090a167c2cf224143b633d90eca1df19ec87751158e624452865c67921951bbe03c86eea0bb19dc82e50bb8cee42ea51fc677147d080633d8200822701e4089410f80f2043a08ac0790229045e03c8116876b0e2c1da43af87160eba043c077010d023e03b808e8e0319e438042e584be0b92171c25f05c51c2633c87088e0719e4381411180f2044221dc38d0875020603a8080810701d4041407b80ea01ea349c6770d251a3e33b868e8d1b19dc34647078cf21c1a04ec26301390a0612e82808af319ec2bc507b8cf641ea2bec67b0af915d633d8574a0f319ec83c45778cf615da2bdc67b0af50ec61c583b08a8f0e3c2a3419184c20642044c0770111420603b908080ff01d403f407d80ea01f283bc67d20ed118e33e846288d719f423544658cfa1192234c67d08d1022e211808aa29f18c48a75117882e456a86cc735222d16ae2d590d8995f19bc6574805906620128d3c4a3234d46b622c83d907461f5442887cc906b201c41a406f8de617da024c04900960a9a036c06d002201ba84fc6bd098907d6144861f213e1e820e4c1f5054d07060e480170381022e03b80510472022a8d5c2bf059203128d4c153054d469e250863ea34b0b2415f80caa3471e343b647a985121efc3d4476790a21d9a8d0c2c706fd28ae03b84ab02ae28aa8cfce8b023e3b0a8cec38d07ed466e10a8eaea2af01e48ab41b784be06da8ccc97113061c4c4bd47f98ff220cc3e35197893e1372515ca2b0221465677181251d25464e354831ea2c71af42eb4b7396e22d9c3898b728f0b458c3c25191808e00dc032518b86c6462c0b351818592460407a518f823a04ac74850bd87aa0f4c1e586bd217942a633b90a8811b02343028510a31b14a426242e184be0b828c5c29106fd462635c86bd1ee90b7e12f82de8b8f18fc2e3838f07ed119e33e838d08cd458633e84668f271ef43c950bda2c2175a41dc83b0c3d2bfe00e81c29457006c044416f95fe05bc515477380ea42f23b2c7650ee606128c3c5270981461606d9142a307007c1fb475990a21d628c0c29d06fd19ae335863ea2ff075411f517d8a1619f407384668eb720fc3ad517b8eca458e42787c08fc7211c3f1515580ee45542868089086a458a3b9c84f0ee545e6023907ea2ef011c01a8068a25719f489545c78b92171c31f517580ee02328b9c22f14d945c635282dea2df0e3c31f516d85aa0c4a8b5c2c906fd45a628d84c4a2cf1d2c40f5165904a0c4c3dcc8330f711e463c2884f0f211fd642887f4a2c7013c2335161904a42b4262515980ea45628afc12b0989457603c80970ddd456e03b9159808e02228abc097095604428aac67d0cf214528a9c3df07b6454633e86790a15453e14b863b0aed45360f9806a903b20741cb514b8e9e1f223b5c8330ed51b2636486d50c7d45262eb9147904e1fea8a2c26304c200aa8a1c06900ce450616680f8904f) (ReplayFast.packedGroup 6 0x4b6e20883c325b301341d952d78a7615d296ac04721014b4e01a87caa5a30b540928106a46b101c91a52cf858209f2966c275037d4b2e029841aa59304cc8ab52c78aba155c31f528784b60d543d450ab86621baa13bc1c30382063413b863e8ed701c42de821905aa0f643e9876b0f1a041c0079286834300cc85587c90f1a209c2a983fb0312085c2de81a1250e176413282d30d660d12962c409044e0202961c047230a445a960c49b023e040a84fc12b0a3a12641fe909ea4af422c3a58105040a053c92b4813808e46148ac45bb8a6e152c2dd88130ce54afe20283f10bbe138a95ec52f085d4aee1b0823ea5731f2441385d0a56f039c23252b58786019c1d880df2285026e04d843aa5671fdc3e2839288b7035c22d52b185621a1a957c40323cd4ab64268688a5571a041df8c7ca53b0efc7254a19a53a286405180a1186528664f58a19014e288a0fac53703e94aa6029841d07614a9e06f9160a3e700448f952a582ca09b2951c02503894a868f98064a53f16c40fe529d93d62a440528aa4a53711641dc8c78a4ab1404796c3710e0d2e265c48f2d0a963cba5c4c54f0aa63dfa5c0c4070286020a534d16124aa119205fc0bf016a00aa184c46510650c0e181830905ee30ba17fc2ff05da29a41748a6c85db0bfc17682f317050bfe5358b8105fe2e225c3d29b174e2e1c1748b96a5374a6c5c482f517054a6e177830117014a6606b883aa463030491845db873e40d22e9c0dd01b200aa1e7c5d3079e176a94bc60107654a5636d84de834707a413381a2a52707a46e8529187f60e5a946c0e3005548c633482829fdb3fb4764821b1d553aa675485531de548b6274845a9fdf07a46fe4fed843a087c74f4fe58c9248b2362c64f061a09ac362875310b53f663d58852947b00fc0624833947a20cc7ec847908e632627eccc93090632a2419c489106611fc648459b8b3643ba272c157222d137e26f83df09c93ed6201807c9f1f039406d80669bf704640624313a51a0c4c7c78fd91fda37ec7548f2d006a445c023814f230a0edc7f2922924663ed49118feea37742b42644ff5822a1efc0884ff3882e10ba7eccea91fca0ffc1898f8f251a37ec01a807d1e5a011c88b91850272053c1db92291f693f4624d91ba8f7711048d844c78ff2131a301c3c3085d0c4e6fd86031fde3aa43b98fed00764a349488ff308124a2c03f813d0262083c7ec8fb51fa20dd424d92311e5a0b54209810522f21db411a878d0f76082418985bf0d763fd43098ff6a5233aa42e6924780761f2c944813d045548c60a78f2d1fbb10848ac46039fca180c6fd4d418ede1ff2301cea90806430c0988fb50ee63fb401d928d1a82491c9488005087e48c41dc8fdd0c063cb2948cea9218604c47da87731fda4a341fc849902a2040c84587f3230d491e1db83f9248d4a3e1ca87f909814a36754928d02324a22946c1191f1e3aa40948fed080e01f401a8dfaa517102486152898806430a943c5bd04154a160e7858503d528fe0df81c30b4643ca2d9c5b3147d4a0e3228682a503180493fc1e10aed49f634f84fd21951bde27e90cb0c6a41da351c02b228a076c15346a18d421a8c1fb435b86b61bda93dc5810ce549e611b8208a4ef0f14026841aa4eb192434452738d3a44c2938c64d097a1b028e6c053239949be393836f0c0a090a936c6230c4e13f4232829d063d321e2ff8706990b2794381498188e2116a19cc33913012d466428b51169e16045a64c85990e163c2c48c84990f32242c28c86a4d71a7c18f5169893245a2934c49f083e0fda933c56f0b2a1d3c3e8526586e21c22931c139010149863d3925f903e175a89ec3e9227a142c1b88702a44b1e043cd4867a44a219a3dfc3690f7d497601d813f0105496e0988866a4b318e42e55257846a45d23bfc77f1051067e0c4819e8a1b1084286514d81e645323c2c0330f0a42aa3bec0330ef9495620c83b2a4a712ac0b350ab87f642aa8abc15722ad490e3339242a4a30b7c35683f6a47308dc91c42e18d4a0b8291cc0710b7a1f6c3b7878f2471493e852819ea42b085490a524d82b6022291cd2390205492e2108088873700cc2a9839aa49316f43d35247887e48c4002915aa48b00ec098807ca48706ec4ee5241a2b20db48bc523f884205748ac42078b7a0854103523d8b7a081a91dc14900f948c61fc92310729180e20e804d0c0548d601a9234a473003c1035237880e48d609c807ca4670fe422291c724631fe48df522f8d6e14a4264522d85621a12915c54b0e9948a6049803123de483c3ab83cd2116040a8fcc09323f1489e355836b86d61c0a912c3690229471e01891c6a44710840ab9158a443201c35f43af80aa15dc1d7521fa15a0f628c2d18500cd461e21f9186a43b154c8f6521b8f8a0e5290cc2a701e6464290bc0e708d11fb61ca87ed0925456e24d91f90a3a422c8ad52158b7a42c2909c40f0f4d180e1d88603076548461618280a41f110c8f790df07291d863b087fca41b0d9c16f520b872225d211cc23904760a9a904c44723b9481e21c9160a37f14748df5205826a480e04b8114a4030fdc08a86ad05bd47fe24f84daa3fb06b401551fb851a058a8fcc151093a040a8fbc5bf040d24ee206893aa35305548d451f581e601228f9c01d038947be22191eea3e3024c05451ef81da))) (q (q (ReplayFast.packedGroup 6 0x4afe0a6931d02954936027924ca2f719ec33e80530769359e20292bf0bdd34d68e3917b1fa134ce69a8445087e34ca69acd350886359a4e9c18913a547de0c491f6a3b310148ec47a7893a1e9a909c4990b7e484a082c49d02a2041299ec26304be045299dc0e101b628f299cc42102ae022299bc01b01114cd604b8133007e09d4066533387be4cc61f885eea65b006401481be8a2b458428a531d812e045a98dc3db07d217ba4eec66713b94c6631186330ac94c5e33e80e7054d4c4e19f810b068d01be207806ea61703c48c8530981b603e2907c2750381274e01989d292f31c3c4bc41a3805e068a8dac031236943ee018920e908f0ff487d408d80ee0232181c84f108d0bb618182eca2b7047c8ad5229823648a28b7c3f922dd05961588164a5a3126c96849a38232268a97dd05d263548b6236922ca03b0fec80e5075806241d241ec25910793b2e2048eca84df0ac413752cd86ae4c5a95ac40301010e6e1fd839aa4eb0ac493a527386ae49ca92ec40724b9493e20392fa93830cac4e047378e6e44da918c2c324610ce63318338a257037c895479f8cfa1e7a167c659059d48ce8bd8396a43b0eec49d51f981b6059a8f8c361048947be0fb806ca31f126427951878b7217d28aec6670abd424601f92cca04b04d48ae501d843a487280ac4a50276138a7e1c12924653b2e113807e9ab7356c7654f9ba22e424c96a4f5380724242710c2d10d2135762b7881c9ab7356c710901d255e04646ae8f9b076e463c7a98fc29abb40743b99025087e0fe46ad83b7231e3f0c71083c323de461c80a87cd0fe61fdc84587c5072a000400283a31aba4b027a9d229029e445c7a951ef9c4240749578119231e3f0c3fa8759230e3e6c049803123dd461e710901d255e04648c78fc30ee64094815c49b1fbb0fe48c34d5da05638840a78fdd1ea5356e7a98e21006a35746ad8972a3a310441d851b1908a1eba8cfc035009a104495a518f9ea638849578e21082e456401a80471ab635748bc8f8f076e488c8158119027204c481292331f351e2685090830f1145be21f91b0a27702cc015513987ee449e1c6916e8ddf04e4252840300ea105c7da801500321bbc0aa9200a233046c8fc5115823647c2882c65b0d19434e24c840b0f4d4216280831e93a7493c1cb49cf8076020a4e5c43508c526e624c921292e7011c88b8f8f25a90c9619291d082cb09bc0b28fe492bf025c08740558716015484243a388160e8a4a5c69b0d8122a632588a8925f463c8cf48f18cd2030490848d18c8a163c342c2bb0d0922a62e7869b05f21afa3a8c31d21b51b161ab9312846317b411845b38cb616ca306c64f04d5004e00986190c1a23444e5460d8c1a004c1fa83e300ee1b144e785ef0ea2257c45489730c1e1864120892f049a23c488a930b13a6252c38682f51ea522a6307931c8ea344149848973049e24ba362c0130bda4c62306c0132632434c4e5822300ee18344b9931d0c16093c12a892f224e23c2306c5ed139e18343078077048224bc12688f1058e4cb4386913313a518362e683f307c61c2c36c89cf0c1a4c744b9832f0e8e0ca445484e11372252c3a884bb05621b12869c01311a21d0c306931d12e523464688eaf8b5e42da468c8f10026185c85d825512e509be3248268847b1ce4165908e8027004c1378973049e24bc11e817311a109be1379318921f1a04779426fa276243c1738077223224bc163894b00ea0cc418c832f045a273c4af88a903261a6c1a9913313a609bc3ca87ab10be0b5c898823702021bec46884e7227109be4e7864f11520fcc1f1826904de0ac43a889cb09c616bc869490f80ee44644978075220a257c117894b00ea243c10182f11d5d44ee03a913b121e06bc116532b817203e2010c0b90289004e98c8013265625ca009c0750042004c99881c5065208ba998c07504594ac632492b0a65f195c346532d80ea01dc737532b84aa23c2994c075045d4c2603c9308a64f3af477b82171d594c9634d9130a6470dbc38353218d321be298fc36705c94c7603b824f048224ba98dc0210026033c85b81c4a27709241298251125e44ec4b95319921e4c644b9824904a224bc89dd13b11e14c66129890ea20f085c75149798d320d443ca875310be216c37c851d0d81082603a80771cc508163a5908b041208141eb800f020d24de4038842915b1624456492186de49aa3cec979220e24843ce8936a62f1a7437c53158cd24372989c69d09da1be220dc3c108354c3e32e930ea6230d8c1c1530f858a1a4a986c2c50cba2772985c075035e08a24e0c669018644024d1c9a3138212f44cc530986ce435a983c42d00d14c160a88f6493474c1425c84bb13454c1645084b71169232627484ed119146161c5838d254d3e3e1b6806700d23e3c8c280f303aa0a9a981c65b21114c06150823ea5ff140c8548064a5fb0cbc1c252fb82864ba297cc13901054bde0c4880a8dc31b8431f52f3893e104c97952f589c213741fb86e10d9e111c8b752f38a5e1442974c03d25d14bc601e822100fd4bbe01e8fb4a5db126c16a92d1001e495a975c3ef0c114ba61108082a4f316fc93c52e7858609f28a6c03922994b960268068945701c42df8a2aa5c716941c452e187de00aa5a7c56f169d2bfe0088afea5bf00742b483b2a5bb17d441bc78f106d) (ReplayFast.packedGroup 6 0x2c9a5bcc24d04a22de2a12d07f06da0222a11cee502523a023c7c69d05ad10e621c80e301391dbe32d8690801f1dbc3c7800ea143014c20e83b2801b0034850542183d2274aa0fc26104ba00f411281bea83b17042029268a8370854a0254198c9e25e64bc8268a6e334ac11b8d1ca6d307a46a5536580be0164015533d806a18ec314826104ba08840e381bf03ee157a6a4c21b04223522841d083033946be03a803504c2098c1c591aea66f12ac99b4aab95560bd454a4a2b8276129499e420ba1160ff410c820b1455496604b82db26e120be095882ea38718d492c4577a386138a2a0c5410aed4b5e9b28d908ad34f8c9e0800126d2207a100c20125ae15a40e1541787ce138a670cce1072948f63c6923c8a1b12ac0ab850ca79710149e544f582a2446424e84f4a63b055c98e5415812e4dc2a09c81f0ba94f5e1fe93d6a82304b4417c6bd09911dee29e85ca874b16e420685f5105a20bc3bd87cf074a48f28eed1dd27e1503e00083a2a5bb01941479308a3bf0ef48ef51f78b7e4b748fb4bd18a9a2f42a06c8ff033224423b3c6350dcd037e06f846889e7085c0cf44b5896a0e4a1eac45902a213cc24e811d0207200440187670f9e0f54081540b905a20bc3e187cf072e000449d4ca7885a329aa04c1490a5e058a926c4212499501ea038ed1077e3b32a03c3bb07723b6aa02ccf519e20a9a27ac767100213d26aec54f1ab94c2e31681909b1314849ca4bd197a22c542c48bd297270b545c94d879b0e362415346e98c4e1ba290cd30b2431500e06d8162a7971b8c9e5540189fe1192370c6db27951b3e36786e0a7ff0c7408a50e98c5643a29fec6e727f718942e55253a4a60452868d0d117a542e6340852b21714fe62168832a3a301341e191d0a7ef0a8414780f89eb33dec93b8f5887ab002c1d141df8d46077c153420b85aa082a1e9c48909062f2a105c3d307aa003e083800f041532b622c851f0de632b29fac3f109c5465e2979196a7e70c8406653f18dc610142f7462f8c5e112a6b3c6e31acd47d601b806923ea01b29f7c2d101f14fb606786910cb207129f5c2a5052603e29f4c25d04c206fa972c3c325c94f9e84786910cb6138a3dfd025240a1efc9a953bb84ba4eea9f2c70d02c94f8e2dc922aa7c312c41fb5363a7a64d8a9c8c6b927214f7e1dc8e2ca7bb0a6c2be4ff78aa6152c7fb53db9c760ee47174e299c520efc1dd8e229c5338d41dc8e28a7b337d41dc8df2a7af1adc9c84ce18f8e1d74057401d803a005c0334cdf99c2337c15353d589121a229e9c5530a960c4a2e8c5b90ba14e162a99385214d4f4622c918ea79f0f149724e279c660ee471353cd9c620ee4712518d8d6e46329e5c4a5027613829e4cdd5088a390a9e3c03712e54f168bd8053071601dc01b914512e528f613a8a3ca6a704d49a951ff87fe14bc8ff40ad802a02b29e1c52126dd3f9e829854f1fcd4a560a09294a78316e485847a788161e9a9dfc0471ea5215e8d48856831b0e3c0c6802aa77b07842bd408d82ae02329ddc2bf054d46d624d91b4a773014c20e83b3276f47340f09092a76b103c3d351cb8062472a9d8c099089549862079260a4f30b5493c4fd18b72471c85f935a9a834ec46a08fd0a767451c1e753b18936111409184c0a75f16fc70653ad846a459a9d5c21f0d7a0f3a9d4c2370b7e062485949d38a9e08444e953a78faa20b2924c07324914e9635e8125098920364068554a7471cac12153a18f3e0ed29cfc1d503f54e761b083808bb342fc2ec49b98b7226e29cdc44322294e663a38384a72f087c35e92608e4714a439152ed824a4bb29cac45926f146ee8e38445025246ec3e353938d5a0b8a391c3790d6e1c8a2ebc5bd042a175a909c073242545961bb9164a72316e42eb52038262480a9c7c81510911d36206874ca71b4d743e447858f0a4d9a9c5c55326b94756038849d23aa13ca9bcc0ed26f14e26049811b21f51d362b7874ca0770cd40e2474d8a9616e41fd83970e9a20743e4824720754b06002908b25814e1e2dc937ca6030a7498053858f92209c1e7538386c60cbc1bf53818c72157a9bfc30102c94df60198553043a1d329bdc25d04c207129bcc03108861fb29bbc14304554d1e2b79346a6eb097413086290c76157c0e25373889218fa9b8c13302294dbe22c84f2a6db036c153536b80024da684e893aa6cf16f410b91b2a2cf152c2de821522ce001c3a65365a35240929b1c5b90e991dae24d81250ed54d8624d811f1fb9459e90a9167040d4d7e1b3823ea68f16fc9a3517b883a45ea9aec82721354d6e10f9162a66f10840ab9337022d426e10a909aa6ab126c9aa53598ff6209c8db52618b7249828b2c21f0d7245942eb5357807a48da9aac11f09814be620392f8a34708742de91a283df434c3f9909e839307bc0e451a3a3464d2a9a9c4a509c54d3611b82152699468e8b391b2820b084c08e82d524f2468c0825351904e1762279c151093a13ca8e0c071093a470488c5149a13e1af48a447a18f5a1e829a7c129269d28f604b813314794d3e22291be8f4f01c43d3534da3ee459c80e531d89564c729a5c553043a1752849c84f212647329a4c23523994d1e11b85f4a68b053c42b5343826e058a902c4a524094d0603b8047007245128fec04700a60f220dec1bd23f94cfe12e8261038d)) (q (ReplayFast.packedGroup 6 0x163c52d4ae3a7322b8a1edc3db282d2b8e08c92b306c62934478838516de257c5848ae3125d327e65984b90976327a659cc95097a32ca13dc27b016602f412e81d7031a0fb41f7918508752c2608c928916dd2c0e0b5817d160612f458452c196ae12f45b352bd87b60f7c28852b385860dfa929c2c306c20dfa571c73d09bd2b3e1b18162813b0b0c059809c914322c44508208956f1c4c57148a5959a2b3c3868ad09143228424088a48387080c79b418b8316070a559c3dd07da1372558c0b301f10f861f093f489df29c454c82f91585116e277845a92cf1a4411e874509bd24665578ab7096e2ac245acab7152e0be4537410f86c6043a44bc50f09d6174217bc8971232259c17b88b494af295c2c3859314bd295e52b8589156510ee21d86b10c7d46562f3855e998319e41b293ba997f1c4c38c8cc095b70d8433d81e12775043e087815e956b2ad4530858b15b503d605c80f496df0b0c07c4b6b817241f259cc70d16d10c3e1878a5514c60be4528430f8a1e465457a830f05ee2ce25a8cb6b16a10276140862701392dae5b585830b2216345b74b6b96d6161c2c58b6c96d72dac2c98cbe975f4d3c5e98b150b262eba564cadb0b0a2982087d253021d2b1e56b8a9b05f229d2527c1dd03c6075a526c2c306be0dfa525c35f05bd13ae52584eb158e13bc56844eb89da13ac5644a4b949a292c2748a4ea27729cc53d84b714e106f60de89dc83af02f489d41d383ae074a3c7c69d0f56217c3c7823706b5476e1dc916f23b60e8a94ec61b0a6a3fca94bc4d5085d48be1fe922ea4b7181411f52518d6e45a2910c05308224a5c8e650838c321f523dbc5210205074e0e9802a8623062416a942b0622093484187b6a40f1a9c38052018282359a8dac4590a3e12428d9c3f92425423603b84232119460e4278089009e11a289cd3051e29448e382837102c2059c8c980e1022942ce26b83330dd53f963248fe52442210a83ac1e91c7d0f5620583d4820712740a883bd0816040c9b7502d87160f22814c4ff242d409e1fc843f25661322618d29d1c6d27c63118c3082df27c40b750218052064431c86330a8a4f824f8c17302fe27c280fc0db0a02058a80dc417230642027fbc38b1fed405e2c789ce9fef10441fb4c318c66159a1d6c79f00560eb40748468985f356c7e582d520212f060ee854303212bde2c889cf83320c4a3fec13d139d1dfe007882889e713cc3bf909a8dbb003c3fe41598956496c9018159285a4942365c6cb0bbe1b7489c40a98126048405449cf8812089c4e749c58d361afc7ec9130936b163c0cc922493533fdc83948db83aa50fa160c25d05820a9a185c30b05f230ba466c64922463f92464c8c9138a26a427788cc919323244da84eb11b52bd657a8bc115ee13bc5e74af598622bd42748afc986313ac2768bc685fb0bac18282fd1861404e70d81e91be135061fc8d4098d31c546344569877615a27ffc3c327893f5e1fc91b49f83084497b486785964dfa32ac09710cd09b632a826c8f1f0d5c3c74fbf87fe4af27ccc3c7277d3d3e00892369e970fe483a40e381c6481a2ddc14125e915462a885ba9d9301e49004ec580e642ca13bd37b04ed204e01a88129c3b1a9c1fb4e19a4aa4c8c8ba4d578a623fca3ead01b0faa0ee41df8e1d202640b47648d55a5b600d42d092e48fab3b2480d87d5204238747a7840323ce046401a852707f2355c6aa911712e6053c1e190131aa63f0427292450ba24e547cc4d538a4e10fc1fc849b1fba4a3c96087f28fab406c70e92350ee63f047a78f990faa445a6a8c1f7279d17466a98d511e9617441db8e19222e011c96a8f8f006a3b122e8ce191e96354c6a892d5046a3b1401a8973078e409c2e880331fae430481491671ffd17462e8901f1aa635447a58ec5006a25cc80b843f0a4e0f1c81392af02324b4c10792d5046a0fe4947839507ae1f24915878d205243047eb91b31ffd274e0f483f913a53e5e1bc8d5a8ba317443b98ec48ba33b1470c8f970ba23efc01a8f4b2586445c80b83b70fab053c91445d19e961bbc76244b58a9616e41fd88210f861f5425a85d0a7c700c49f14bab97562ec42388bac867b0cf41a386a505c9514e06780c4a8a3459c75a45f58ade16e420685f4a89f3d541dd8f66a89b459c759503ba076070a649c60506de1c0a648c2ad0c5d11d6648847518f2122c649447588ea11dc63e544b87724df2a24caa504aa2962648cc9118f611ec64c5447a84a08faa22c443087e39f27f3d3d31fcd510e31c9076a8830db4122543f86da4c5a634c70d0e2631a27d2d049088a3e92754cea9269f152c2a78eaaa5030fe49a751d3a552014c20b83b3109e420407391d3250150f6252813509b949662579258a8774fcc80a5439826e1ef2a1bc13d21854d7e99c8157266e01449af9174a86b16e49adc3fd26b54af620992bca867196c3495431806a3b2aa17c84f1fe613fc95444678a5e127c926807725aa18142fe850b08ce49a2a16c13725d150ae16a820528531ed4188542783ba150c2bc53f38282025c9f99204a75308449d452ad81a6123c94392aca6ff1d0c2d1868ea44b1c6c9bf462f84d248940f5426d855e029413642ff8c4218ba176c2ff05da509c54782eb1521509e17e82f115292de601f8275038d037606d80dd01112c9e5bc8b130492) (ReplayFast.packedGroup 6 0xcb40d6827707520fd4755843b842a3a721fac3a904a2087476e852707c74b0452d43a9a276268c1d483db89760f4625c8bbc87532c9c48686a284ef01ec7738ea5043a399496a861b15b62f4477241ad835a0f1c68541ad8cf606b46828c9f1a1e153467641a187ea4b820c7c3f307da00aa02cc4750e8e0b0c23a80c110aa2dbc010832b04f2259c13a80b30752129424f8acf0946432c250907707da016419481a1065a09dc08983c7222e063c9b2838706c20f44124932707b610ec1f18c090e1a301a21dc43b1d650f8e242847b18150f6e1f18c05182e3044237913887a315dc1ed854307a244e43994543890a11ec5da418fa22e0f1c2da8adb0a8215dc2a1818e8e672bf43868afa8aef2bc45d591388a8709342a183da831f063c5bd454395ca2c4424291388a8309241288b29164a0e44591443ba20e3b721f1cb0716150f6e5dd8bb107222f4a1d4c021065a030419583ff09c5063e1c88b7680b30b0c558847500420cac19680590a5e0ffc83b84370aed016623a82c300b20a7c299838680b311d4060802106560cb402c83650e6614bc1ff919309c5016601082c3031e01620d0c0351701063e13c80f880b30084196832b018209dc42a83db07c2044c19483170586097421d838f00b20a0c05e925d12ce0ea40c7836106f60f8c02d804d03422ebc9a79407049230021f1c38f0056150c304861c83430c4c7798eb9280e06820c7c38f04ba4eec024818f00550ea60e981fa84ef0f8c2a040598c660e3c31c803904ee0ea402c854187e6138a21dd1a7087511d6010832b065a030426f43a987ba0f8c02cc03900b2478a060c2c3018203e2089c2c300420cb419483a9084a0d8c98d836122ea0cac18b933302261d1c067888f1982215430784010c2e10b42f785c30a824b6c23a888b84ea03e223ad2c505ce0b0c91881fb1ace4a241898f1908ea3ae41088a5488eb047c77243a980420cac161832d062e0ca44478cc110aa4ccc44b888b26360ea41b1811308ea2dbc060827524021004217902100b6075a456c23f22e922ae0288866913b04044e2489787c60fd42f7486785360a8c433488f85860a6c1d4488b87ba0fbc2f7486780ee1a8c83f485d80a2022223ad31b257a4cc428844258e8e0e1a1d4c619070d0c3e18784bb0972311c5de83a918250c3e1878c45176e30341d4c47503850c3e25e8cb918922f3460f8cab08e2070a17bcad7157e12dc56540218586008414d837e85b303fc939427b86aa0b6202fc4ed06ba4c8202bc2fb1295008617b857f261e2b8c584809d156a008417b80570afe0b0c0fd90c900be016403181b5034e06f4009858d116622c401540139156004c01541bd913a227c015405785ee2c2455a802115c64acc1b192532732015c56681bd04f605d4523427b8b1e093454341bd9512093453041ad835a2b2456a41ad835a29742c08a5e835b16242c78ad280af2c2455a80210f1e23c49cc84df05ee15fc04e8ae325660d8c14f925319822934161924310ba06f443381ad00b610948ba80570752225c532830f0b122a7456e82f914ed06b61618667050227740d688f104f5219e45888ad11150eae1f292ea837b199c12e90ef0a7647141c583ab074e17e40de83f30875217633382f70afe2c2455a802115c6295c87b860f23890bde17b878f8e7a0e12394c047010d156639f838489df2af438c8ac085ef219c5268cc125662b8c5848ab505ee4e6442a8b6f09de08cc30c838489df23c414f81ab0042228413d804d070a00841b184eb09de143c7768615045d13be1b192a701be10dc209851089d7139c06f84ea85ef29349298ae316122ad40108cc10e524bdc12482f711e229345718b09156a008466092530e5213bc32892b306c60d24524855914ca1e3c9cc8a728f1f29ec53e870d09da120442e472991e2219c4478a7b14e229f45358a6714f21a6c3868d5b0f1e214c394932a911f2a1453a9399111d2a168cd87d494eb1854763488f9ab609245468a890e262a12433c2c30cba1d0c3484559a61a0b0c32e8281111e2244533824d14a2069c0eb80590b5e07fa17bcb09156a008457192531982293417b85590cba219c54d8a8714ea080c12390010b5e29722acc8f105861564543824914e915664ee81b514aa466c3ea85591d8d295653d8a7114fa29ac5338a7914a21934386878f10821a1217bcb09156a00845718a4d158e0b0c4ee8667050206d40d683850e860bda45ac5a9261d0bde1c288f1149a2b8c5848ab5004213bc17b92b306c60d2414f925319820b0c5b58a5501f609ec532805b090a22d2532ca9f15be0be453c4a558e164bdc5328a5514c6091c53d4a5594aa292453e84ed26571d1c5394a5585f2091c52a52f794fe2a2c17c8a6694cb21745328a7f05f22a2a5b5c6470c9a2b7a532c85d14ca2a7c17c8ade94cb1a0c123884114aa299442f92cc90bb29ec53e8a79264221743414ab596d62ad2881d10323af0aec0e681ea960f2c041c88b06956b2ad4203877326552b8638c870f15c1412625b904895b32b1455c839115b12ad616191d701f5295e52b8ab4a3af2c2497b92ae8b234dbc2c891d6a6df2b542c98a5ca6574b9c982c03d00f94bde05c8148a5eb1f541098eba96130b0c9958b08a51315fc2bc8b509967129426d4b09949a4acc1b182c312be03e2566cacd1596)))) (q (q (q (ReplayFast.packedGroup 6 0x2db20d0c297052a0a2c14c8cdf03d233520c7c68119b503ee145829703fe03ec31d8629283e159207dc6290c76157a05ec03d26f502ce518842d1489016668d8d25249e347a02bc50906e2039c18f863508d5012e1ac80d30ea900860108854809346c4344402180420b0c44580fb0042015c1bd804b03e20164333832906560cb4161825d0ec648c494a818f034202cc024862d017906864508209134611d4484890b090224520c7c38f017b159430a856681670b0c02c8763016602f4333802b0a7e063c03485a70ac9063e1e38564821f199c2b240fb80420ca419584ee80af0b0c010888b00b2199c02b856500420c5c194805905860d5402b832b0ec60f6c05980bd246203ec02581f1065a18b431c838f0c6614ec29f911b021e0d940c7805b008e0134953850f0342295c2758eec8343137c0d0830f08e9063e010832b065a012c26f81f1005622844d1910d20ee2324771410f84ba4eec02481e480af016407d85a5212a0b0c02c8763016602f4025838706c644cc33380570a1e44348c2802b009a4a9c31c86170acd015e12e82c300420c5c19580590ec602cc05e832d0652012c07d92310b4a0e1c14f872906c644cc2cc84df0cce043c0c7804d00f6037c02b83a915ea3b8a02bc32b065a137c30b80568343137c1d483e31dc5063e0c781a10d62449c01583eb00ea268c1d984751dc6037c1f1410fa462043a097c6b1224d043e26f807b279e13ac1e881ad08e903ee02c82c301f5012e02c82c30e8e012c07dc1b50b4e0e1c14d81fa8097150402540c1878e0e22025c2c3009603ea02bc2772216047c74382171d2d012e2168b6f017a0084194832b05860cb43a3835500f609d405980c105ae015c18b80690096011c660810f12be04bc1a4857702d62ba22bbc10104062bb4577870d1d790d2658f810115cd04be74382111d11030616180f90a8207c4010832d16e2015c17380c116b60c5c59b82d7097a0d2459690e70f621dc43a382c3013e04bc080911b15d51506128805687b71ff41c4434985861d1c1aa42d78e8e0b0c1aa805700420cac1ed8a5305ae10b454042d780420cb41958a8b062e29fc34d81f11512190c0608a830e8e0b9c16187331082210c3d58807070e0d241b282d7151a085438686be87b7092402bc02106560ca402b8a510e8e0b0c1aa824d14cd0d561b0838680af1d1c161805722360084196832902d62bea02bc74703e2008419482c300ae446c0b58af880af15dc0108329062e015c58683550ca22e621aac2bb00420c5c19489011206193402c82e705861c3434c927110b2211439986850d0e2e2c2c480f908e22e545c78a4f074e166a02bc5770c9a12f40108329062e0b9c161869b00ae44cc58d870d07b649c442987ab10be150202bc69b04b619bc32684bd00420ca417382bb0b9e0d5413d87af0f66211442d80570d861c342e687330f42330437b81cb0f46035c2168bac8f430164010832905862ecc07c827525c51cce15d84850b261a222e7c74700420ca419682e70586194488d869b0e662bf49388fd90b9d19463a382c306ca0e1a2e7c69b0c9a1c34938885910a6211442f86850a82164c2168af08aef1d1c06081f100420ca418b82e705862c445dd8b8d05761a6c3288bbf0e1a173c25985770f5a218496684e70a6919460608021062e0ca45c6825b03e22eec337874705ce0b0c66086f72236072c5da8af306aa09ec06b87a08b9f0304010831706522e3434d81f11776190c3a382e70586015c42987ab0aef09ec88d8af287b72c341ed8ae48a8349cc96680ff09ce2b3a0f8c059116a07c223acea504223ad21f1c4e715ea0bde1b2831e822715dc748811b1cf9021e210885c80b30304089802116de09d404380bd06520cac03d82f708ea016418b832d0586219c1f1874705860084196831706560ca4089808716de09d405e805900f60bdc23a825d01661ca4067838706ca0d842a0811f1d2e154c743454195b21504537839114e1150632882490b9e2a243868ef687c70ea45818ea90c360e1c1b083e30b5e1502433c25d0586008418b832b017a02cc3948363021e105c9dd8acf00a20e1c43383dd1aad11d6687855319d90bde010832d0656016417b8b6f017a0ca403d808701660c5c161825d01f611d4087895f112e223c21f8e8e912f2afc0b58b04911f047c55f843f1cc501660438b6f017a008402c832906560b0c12e807b1a0a03ec4b98e648e53257ca0a810f23520f9c1f688aa8ca309246098391180d15de094811f1ce110ee10e843a8a87085475a44ef806a01ea245c36306c21ca223ac747070e0a7c4b943f587222eea1f1c91907222af45618a991582122c277858d115224dc94143db8d3609ec7ec805687a30ea45398a7b14fa1c3c83041f18cba19dc01082c304ba4c3c348837b01f203ec9dd81f123e9021e1618087261e0f1c07d42f7993e0bda1d4d13b07520f445e643a9897a12ec5db41ad84a206b41f184bb096e29620d6cb5d16ce12e45314087835a0164010832906560c5c19682e7058603e407d8387017a018c02d834906c60d941b0807b010e0ea4124825116622c945738a53165e2ca458f8b2d0ca21c342e7889c87533994216913b07b62c9a0d6c0590226008416180f901f602f4059806300b61d1c0d642779dce087475241ad86520cac03d827506f6) (ReplayFast.packedGroup 6 0x100c96981ff0362068469d8561010250dc0a193d308a634c469f844516b1098e10b821500b1085e02c820f052e0a2c6a18d0d03624b4c0ff41f180ba07c469c90c119e107c614a829700ba183c11f81f1042e4b54674421780ba33240f8c57f051618a430c868f052a183c02c820f052e08fc96981ff218235146a381a1046e2cb43408d3c80bb01746a4805880bb15fc14581f10c320a5431b860f0e0601641078297047e453c0c981fb04be09741c3833f0bce017410b937080bb097402e819703362c7210bc1f10c1e0a5c14a8059041e08fc20092d52102004403f8cc883e301640f882111a9907c610e8058836318ec314825d0abe07020b7c10d02c502f62c289ce80bb0a2c314868f16522fd46118c2718421c542c48d8480b30a5405e8059082e0a5c0d88295017a016414b81f105160a540b78619070e185c31b80bd0e06453c200829703fe01740d08cc900fe3b2c11f8ce70bda0de410b405d80ba4dea122d0d516e61c4438d871d197505be05e805902de0a5414b823f25aa33220fcc54d09e505be02c841700ee02f431d8637052e0a5414c840303f208fc2e5908122ea406c0088fb5021a09140b78059082e0a5405e8297047e45d484080111f6a043408c8497029e424c6728cd319ba335c66c83fd081a48e2122c059017a07e4671421784be09745908b35168a2ccc5a58b490be60bd46ac41f9852e0a540f8c23f25a906c6008823f20fd05be24f816280bb17a49f440598362333c96d816f00ba0a5c14a80bd048a34849b880bd1a5615bc12f825d16562fbc5f38b7d03d2346c0f885490bd234a42fa882d104247b41e783fd05ea016467441b180ba02f48a785990c2e34ac6948ccf03e207e20b7cccf02de06c469341f99a364d3468e41b180ba185c30d863b0c52159c1e3862905161a442da416f80ba02f401c81f127d217a40b79375052a18dc314828b0c36168c38183810dce064c14b8295048a4dc412f825d036207e45fe8bdf17d22fe417a93e483f3095458e9225165906c6597825517f505be02e803927d20884674405d83f2349c0b780bd042e0a2c14b81f903fe4b6c0fd8039052a0914131842900ba4bc49b881b084c705bc14b81f9017a0a54122937105160a5c0fd80bd042e18a4131861d05ae0c3c5ba8c05180606cc1a4430f861e0ea42c38b7f0366308a1d4cb7d03663082187c5830b1a30a216bc2e70326097c12e87430e6a1cb43a0833f03660c3c16b858317ce2fdc6168c2b18360aac329897885af2fd46128c19184e0b5c5f2430f97c22fcc6048c0717fe0b5e155941884c7186489782d682df02f410b829703f20a54122862902de186489782631a4e4dc416bc2d7061e2dd460285e906931604600430f8b06161c5bf85e918450b5e6018b7d185217a42c68c2084c70a2c0b781f9017a0a5c0fd821703fe4b6c01c805d21820a5414b824526e2349c0d8c1b11a2215bc67d41b1926624d48a2416f817a085c145829703f207fc96d81fb00720a54122863b0c5218f414c826302de10b402e855f0d26458499f932903624dc449c8931126a24b4495858108ee35aa0b7c1f9017a1874145829703fe07ec14a82451a4e0b5c0d992d3036602f410b937116ea2df42c38b7f0e861cd40b742d7817a07e4145829703fe085c96d8d27052e0a54122828b05320b5c6c38d630a960eec9b88c0085af34a42b48d2083f302f410b857f0b4e16bc30d861703f207dc667427788064bc20fcc297051607e496d827719d633ec6888d290b724df41dc8d2284ef34ac68d8297052a18dc38181e7048a09dc9b88d2904be09741fd85b92696154c4148c2717da308c5f287930562095c1748715119909de14b828b03f24b4c95793771a4a18a404f863d08a618dc37282950e060a5c122828b04be09741c3844504ee099c9b88c0f17d6304c6088c150aa61a6c3868fe484ef2f8c1278c32842f16848a741f180724dea0f2cfc10f22095a0c7c1930455057e25d86c0817b057c3078d0d02be02f4674416f84be097419f8b8719ed02f630880bd02be184c0b7860f1a120a2c314868f0c76157c67593411a2a33fc2a58681139905be30886290c1e057c31d81930ac20fec116819327a60a2c14b81fb02de4da458a416f8b7a05bc2ea8235103e1d2c9b3416f85160a5c0c981fb162a09345bd415f8c1e02f4308815f0c26362c14586290d1e46bc6c1863b052e15e401a8075052a18c414c82630abe0e1c1bc8d2925aa011c351897512f616044bb415f817a184430981e502be4abc0c7813d02dd063e31e8629089618ec2af92d3255e0a5c145816f267a0cbc0fd8d3327a62d6412a8c5682df18a431d855f1a5e349c0c78d1e82bf4abc31b8629052a0a2c14c92350ee6050c0af83870dce03e40b7418f8a96063a0b7c16f1a5e1ae468f41e58806184c20a91af052a0a648e781e5246a119c0b141e58c5218ec2af92af25a60a2c9c18631053201d414a8263006a011c96a86a3046a1a3c14b91af0af218dc37281f10a9607944e482098b0e27320f8cd851ae21adc1bc897e83cb152c8b3897506f2353a0d6c5bd108d063e31b8629052a0a2c12f825d05ce1ae41c086e718da30f41748c4a817b184c05e8cc881f732a42168c7e817b02f43078ce2817b1844145829703fe03ec05e81a10c521a3c14a829919ce337c66a854d031e)) (q (ReplayFast.packedGroup 6 0x4fc61780f50c2225c4980940894631af472240f5985e18440c0930101ea21da454c339115221dc32ec18112e119461ee838f005200641f281c512820bd44bf865f1152157c2d2842e85af06b43bb855b1352204c1ee83e50cba356c10f8905035e06cc4a089750a960b5c4ab82f505e625fc44d86eb0272135c61785b1085d0b5e6ad801f07ca194416b80891b7d19461f6802711360c34328897e8cbb19743bb455b87de0fb41ee802900320e14974822106560c6c199932d038e0b1c1c3829f052a0d942d086b10ab6449a4d4c1ad1ca5204e3bb83dd06ea4bc46ad4777835a1ddc1c593da8eef06b43bb8e5307f6154c85387c926ba38423bbc1ad1c010c460f48e00835b0f7400c92af25a6083c3bb8d5b1d96050c1109437102606b41c489a927a60c424d4c44d146226720d6d01120e626a483281ad1f59204e40987771ab60f74a1b92af0286006400f83c70c2201a43ed8241089a28c4127892890271ddc6ad8a5707ba50dc957814314c51dde96992af07ba0b9c97e87770c2e08941ba88131f06445c16b8957185e491491a8a6290270e3c1c5860f0bd215d44ba89770a9e3f842b78ffa8eef1ddc95792d325fa0e3c00c801f07ca0e2c1ba8a6114be019c034896b1ea642a40ec897b12ee161c4098f8294bf1ddc95792d325fa0dd45308a5f00620edc1e38a63246a29944b6844320b6415c2cd900894cb0b9c1c684d908a225fc311866905c6250417a895694c71134518896c94c34abc96992fd06ea1ddc173811907ba007c3b992450dd625fc53183c714c1298e1ee8019003e019c034896b218a06cc905896c94c30edc53186bd14c24192531c3b71f0e419c7e6905b222e053c6a94a61a3121af484093ad2019297e00f83e51e223ebc7c990811f32204c11a8fad14bb0edc8b34777a55e4b4c97e83dd0032007c1f283750eee0f1c0338069085e25ac2d38975072225b452dc4d5017611323bbc38912ea0be69e9877685d70be417582ef12350be648282f912fd296652c890505e2250252cc2eb05d223fa52bc3dd003201fc197807c8eef26a4188c54f1ff108163348450833b0b540c4831104aa093c0ce82050eed29561ee83e514a740b42174a4f933629244d04a4d8032007c97f4a49871a0e2c246847710f64a9c4cb4a4788ee220c95389ae948b197c2af4a319f4a110c21f8fa893bb41b44e7d167201d2716307822e85f7226c4ab82fb12fd03be06a82bd08fe03bc34349a3852244b24bccaab05d20c0455047678c4e1d9a1eac52107a9259e26d80c309c1257e06493b10189252e1fc91ba905720ac09581271cf91ce61fc84c71e951c9639c83b284871c9488f828d048524de340852b190524ce775811f1d3524662f687350dd521a6206886886930b341a4428789d2217c8729321050e48b20afc6430d32057a48ac36306fd242e163913292134384241848d1775240e49e871b127124063938242905720ac76148f186c60d848ba48cd8c8e4f52464c6430e321a1a45ac0e7280122c619d88a89157189c9c048a989ae1cec88446ed89b21bb212fc10b06d2097a450c4772561227619182d6912f0afc194837e911f073c2c581ea9117127c27048678cea0a243f3845e90bb387464242af855e183242dc0a7014621d242cc653033218ba2b8d38f0ae1034e069928690ab0afc1948380905704a40958e768af3509c2bc838f0055171e22384490b8d067e019819e8fb74b540ea8f9a8f67083c969843b88763aec1088eaa8d831b7c36047b19bb63f046f5434983aa0d22287c22323b90f8628783e08f4307a46ae47918d0246d22bdc57b21da078c84047718dc61b6c30e4763997632f438d8c6a8e5b0a4414681668e53029c13546f78a7a157a07ac2c301e91b7e36f8ba70e1a2e9236fc7150e222f62360cbdd17521c6c5ed46bf827a4ba2347c2bf058e071232ec2210c7919467fa90da8c7b0f7400c807e8c770eec2cd463185622332314c6610895175636686df224d174e24c86b723d1173e331828089a7084426945a185360a340ff459b8b7a085491545778a0a4ada2b0c1d10be619ca24ac0ed092915061fe86b72766494229fc099007e050413a84470199129e20984a707ed14ee1df91ca8a1f0fc48f5920889df50940b144eb8842204a26fc56f09a708dc8fb43a58ade08dc1d244bb8072354222dc5d301f10fae2de821922c50f8e7c7808887b750bc8e943d18c8e11c422d87df0d0d0ece165868e8753191c218882a86930db49b643278c9e0c04134430f8cb63882170c32922d50b5e085897c852f1974162828284c71914247868881d303a494642618cb6437212fc32705c1085e0a192c483e3134c22541b180e616fc20687da80bb0a5c14581ff26e9016602e805903e206c410886171a9506c60f881b100ba185c18941f1836201640f8821d042a34e20f8c1b100ba016410786370c520a54145825f04ba360c6a18d0d0c36100c10d87d50102050c3728387067d06c60d890c10c2e017468441b1834206c402c820f052e0a5414582610532097410b85a703e2071a10bc059041e0a5c14a828b04c20a6412e81bf03e300f4a0d8d0c836301641078297051607fc0d841a180b2083c01c93e903ee017402c820f25a6342202ec57f052e0a54145829900ba07c410b8263280a016410f820f0c7618a414b828b0c7a) (ReplayFast.packedGroup 6 0x5b42ad82cf085a29dc35a8abf06de181464992550e0e188c34b86ab09ce388489a81f5097a0d3c32688eb133e21ec4cb895b0566073c06a847d069519361c888f3139222044d689610566073c06a847306970e7c12d886683eb23a44c2898b10f2261c4ac898d0566073c32680d50cea10c412d834b03e91ad64ca89d50722269a2d1c5a313760b3e35a82ce8b4715244778029003243cc4d481c5129202f44de455b871a196c2718a9b08950b3e16785a30ab51ad62f48a9e89c70e3426a8aa0897b234c1c888c6869b05b41278eaf04aa2382183c38f0716263489088e882db05b407a871b02e6235a0b6c0f514c628fc1b9871b07160dc45308a850a02015c643860512ca26c41888caf0b762fc412d82ef03a205b444282b501aa1e8c3d7932501fe05e6555816082db03d451f8a630a020dc406d8aab02cd028e07a871b01460c1c0b68179110905b608c80f5060e28fc5318acb0e3608140b688d6860f046400c8027060e0c3c06780cc860f046400c802728a508161b8901e82470dc484240a38146048c25e80f50e361134183820512a10c1e07a8a6306e60c1c38d838f071a0e2c12c82ab0c1a1e540bc8a31225626c422886750c46324c2dd834d04960db489082cd06221b9c0e88754897b046407a871b07da0f7427189a1097a1b0a091c0a3024615fc0678119159e113418380f50b3a16bc2d186c30d6e1ad425e8945133e23ac4ce82ab0c1a14dc0cc880d0f351b0e1ee801900fa39f21b5c99b0b460e444dd4123814604641c5836b02461b0c74092af1ba11b0e1dd8e79255e37221b5ca4d2059048e854817910f1028e09180cf01ea1c6c1b98a3f040a0dac4d080a314621b0c33389cd10a70e4456646c38586298c08c8373071e0e344f0921105060d0c0d7825506d90dae1c683278cd2114a102c11907da0f741c6820482470c1c08c80f50e360dcc1f683dd071e0e341c581230966138c5678a6312a20964155864f014228c489589b108a219d43118665192627342dd834d04960db489082cd0622074437387550f521e544298817064e154c2a786c30ce61a6c2f8836b12c91b9e06880f882470c1c08c80f50e3a00a400c838b0dce2b54226885b05a22b5c5658abf085a38848548ab50cb23abc9f6859d097a048c4cb899d128a2614475899f03320e7c7d84ad79292029c4cd4ab590b60e2c2168e212152190432c8eaf0afe167456b8443014e2ad48184ad7933a2514475899f055606640e7862e95ab1c6c4a880a7089a268242dc85b128a028443d46e7889a1b9a569ca71130625fc3878970959f0fb41ee838d09c6196c2284acd885a040a561cac323312b2e1f68027022a2a140884a6394c61c6c38a89e6840b08142714ac98cf21a7c02c91268dcf269c05389548643198c35283210dcd2b1e1c7915c953f0e3c54f4ac39586271c38a89be95871c7c38b89e2958300a400c85a30b5e40ea55fc38d0716240a55ac38d071625244aa894f12860e7c481894695630dbc302917e9557007c1f2808920fe181492a4aa18cb6112a54fc6590b46157a54dc0f507da0f7400c838d004e22dc271871b11660c3c067865b1533031422841ad8052006432f81ac951b0cb48574383826204cc09a838326220d7c95f4a8b80fa08ba544c0f507ba00a400c83e514fe0d941c0842f0b4a1a3c1154a87916e22cc38c88a6950b140438249a9871e0e2c4d44a8391f2264c4e88af712a52a064968247121929fe53f8a81138e1c344e14a818e261c644f34a7f93be278c38789be94ef0e3c1c5860120f529d60cc891e832f50340ca8197129929c653889e70e2e270a538c71d0e22271a51fca3f13be1c7c4e14a6f88e226aa535c8ef0e2e49bc47d4a65857a098a0f8c66103e1298e4f1871113bd298607a8a3f0e361c4492a89e294bf03d44bf897b0e1a1c644c1925512e1291e2f6807e947f1c6c38e89be9463221438d8876935317fc2ba41d9871e0e2c4bb81d911cd24ce1c7838b13920764479490389fa118a454c6790d3e449a409c97b0b0225d2193c2ab064d1dde4e8858313250f8e1f783e512160b1c1aa860884130f8c104898a87c7160c1f146518b12162c4c8463d9322264c38689948b77240c491436d86da23e22adc38f0052006451f86590ac90f8e2c0899086230c444ec436d91ce1c6c47b431193ae1c6c4bb410392d6264438d899281eb040c07a8da6820703d41c58ed5020603d477042d7858e0d52081c0f507ba00641f2838b1a2a34641dc82d70622040c2908ef11cde25cc1e38a4d08ce0f8a081c0f51cde03d416b83b906223a6c68c8d1500320e2c4b992d5222e0f1c1b6814f1dea48a4742855b0a5e40a4778816308b2040c078817710f9156e07a8d191a2a0fbc1f683dd00460f942dd8d5b070a0dd44b842d781ea0b5c73743e381ea3bd41c7838d07163be42ba856f13ae060452342d781ea346468a838d003e0f941c584e520fe3bc423182d708b2148421689aa86233bac74d89331aa6053c88b8e6e85af006400f83e507c506b633181c481eb03d40d681bb87ba006403f92fd00f903d607a863d044e0dd46ad41ad81ea185c1ee801900fe03d40d6822503fa239c1888e4e81eb204c0d687770ab60b5c4d483dd0032007c1f2807f00fa4bc46ad8dbf21020224a12889d12ae19440dd89750a9622a44bf8a310272))) (q (q (ReplayFast.packedGroup 6 0xa400c8027070a0e1c18c831b058e0b2448b8083116623dc0df8885018a06540508e7281ab03d438689510d3219c41f6838f003e0f94013838b12ca0d5c1c282c5065e22cc08a80d511ee0b1c89083e306aa0e1c4eb893906c617cc46b808f02023c7206ac9a305ea193c12c838b055a0d2c49c81cd01aa0e1c1b188d704f61ebc3cc87a302d21ca406b8885134244ac4d840d584b20a341648885014218343ca804b01aa1d521a5c2ad05ea09641b08a7706aa275c16481cf110a028430687950f561d5413d80d581aa235c4d8831789fe058a162c0f50e1a25944d1895105ea0d5c32782590d3219c41c6838b122e0c5c49c836114ee0d544eb828f05520b1c16482c5047e23dc44287950be2073c42f86fb0eaa139c06a846b13610c5e07a870d122e25944a882f506ae193c34c83ed071e009c1c590e704061ebc3d6879910c20b141c3836311ae045c18b912107c6275c2f986fb02a23eea18bc917048e23da162c2a9058e09a40ca88f684db034405180f504961c344bd826d06560e12136c2bf01ea1c34459838713460d8c01088d702d22212125c0f501a21bc453f842d04da2694051897f04960afc07a80d10de2016453f863d07222744333812f084909b637880f501a20164051897f049619a40978a7f085a096c15f83ef07da0f7400c801f0702215418b807f00ce1ac46669126825f0fbc1f6829f06be04ba12dc38d1071092e06889df014625fc07a86f1071e0e2c4a982b104b6269413682c722422764162857f0b4e16c44e8863d04962104408856106aa24f2162c0f501a21bc41c7838b04da44844ec825b134a277c53f8019003e10b431e85871c52019c895834b058909b606880f50de229fc136842d0c7a0ace00c801f07160aca136c0d101ea1bc453f826d085a23e42da8a77069b093449e426d84b6269406889df014625fc07a86f114fe0fbc00c838d07ca009c1c585990b4a19944ec863d08a2112c26a80c5059244ac1aa89b3127a182423d839f0be640e212dc0d113be03d43788a7f071e006400f838b04b64484136842d0b3218f4159c0691c5109b61c7838b224223e44a98029003227440e283910b1e06644c9859f0625096e07a80d10de229fc4ec825b04da27441c8842d132509b606889df01ea1bc453f8019003e0e2c21685a70c7a38a42428587058a019a12dc9d912a603d406886f114fe23e4216863d01a2277c324873310861e5c42487810562028c4bf888f032a246c12d834d04d5096e051897f014e4bf445b40d18566449416780d113a20acc165899307221dbc4d240d1859e0acc16586f101ea0fbc1f2838b0e1e03444dd81f5085a033c4ce898b04b642a41aa91850b3a24c430489ad139217cc237839f2071096e167894d085a262c0fa899d0032007c01388810196121c05290bb0b5e01ac6e540d18566449407a870f05660b2c068825b04da1dbc4cd426d85660b2c378802900320e2c0fa80cf128a09b485483551d5e46149f6859d075624a44758997133e17cc0cc839f1fbd09b60fa82cb128a00a400c801f07163abc9f688eb00d606649ec425b931207d44c240d181ea1c3c15982cb0ce20e341c58391131242ec2bf859d0b5e263447481cf019e250c12c82ad0332096c4c39161230a40a40688879118a09b41ae909884b7066415680f50e1e0e444c4864b0d3210c412d875304d20b9c9cc425b8a6e19c440b861f0ac2096412d89271286256418b939c869b0b9c1c242b38de2028c07a8ad304c707d44b682cf01a710b44ba80bd872225aa051c0f506e6028c378871115a6298c21681f5059e264c4d2839113a1028e05189e701ea02f451f837313be0adc06989d1159a277c07a838d071616341c889a504962104426881121ca098c92a88d9244e25a4159890313650ace337847b01ae4a1c0e5c0f5071e0e2c0e5857d062207441cf85bb08be139c99142638be218142ff85bb06220744339424b8b1a19141c582630d12221c23d912b1365034e12580f506e602f405189e705d60c4451f89df056e0acc069836d056a040c1b7860519261c1c92a86ab09ce13f446c896913660d3c12d847b073e035c433424b81ea0dcc05e80a313ce28fc4ef82b70566034c1b6824b0b750bae2cc89a8856b073c0e6831114ee16ea069c0f5071e0e2c890831101a6074455885ba81a7277c07a8103071e0e2c89083110b0e169c06982eb134a44ac15a834b88f626ca175c587090a0b161c591850589034e4ef80f502060e3c1c591210622161c2d3866f110e123c15a89a5119a213406982c58bb626ca069c38b09fa015c38288d901a625a215ac5a7071e0e3433290cf13c215942f48969032606d4175883d12a50ace05e80f5085a28fa05ec2cf017907d600c838d004e0c3c32d876f09c60b1454c40bd8146279c15989d913a20e3c1c680bd0b5e16b447c89930722269432d89e103ea25a205ec0a313ce0acc4ec90f3056a264c281895313a200a400c88f9038a02f215ad0f313a200a400c83b70722269432d9135038a2a0a159c59d135107d61878887056a07d4067895283eb16140e782e910b105b632d834b21e5028e07a838f07161c74051816d069a07d44538a710c0e324c16789bd0c461aac4dd913512ba23bc2d182ef0566073c2c285ad13120dac42c894906970b14061828115820a0a0fac34d0146) (ReplayFast.packedGroup 6 0xd4e52b916a836b0b1c0c0810f8c86004c385838f06a6218c42286832562160443a8881036a043a1a9c69900261c2c02f886d06b621cc1a988db0be221f427486f486b717cc1ad435986b205fc32e435990ee060c43f408386b20b1c30d8013010644cc4f343598c36028a1a9c1d528810d3ea23907e8147028c009897e8697004c04189e6864f018c816431191820bd445f430f91c60c04473430da61e07120e5c12503950c2e1f8913c860b0ee46c442fb8e5e2aaa175c48114910a1e3878286858b084c93c42b987fa174a15ac38d094d0ace1fe83ea855f0c1418542a988164f0a025c0ed0095017e387805e81b30b24984409d81b20272144c6470e650a0e1ff919684f71cfc85942598cae1c92125c4370aed091e1b293a280271acc009420b882e119a102d08b25d907d62dc855083b301cc9d441cd806233820e5c74b0415068e1fc928e832f0ff47e8416d87fa4522091c11f1aa5040e1fe882e81a30ff48c640a187f64d2a035c3fb2345012e018939a8093086c0d14013809203d4081801314fe44cc147804b12160d9492d806b0e32034447b406b950223ba025c04901ea040c0098a7f06ca0fb41ee8019004e4bf442a9133070a2a1c27081bb05920c6406281150225004e21681030092020c07a83ed071a007c1f280270716004c163890b06aa268c1c389e30c7a0d8c1af88dd011e045c28a846b136e11ec89c401382060124009806b05d605b447b88e911ea161c321866f06ca0e3489989a3070a04bc15482c9057e0b9c470887111c6074424782590d122104421804b0f2e22ec15791290a02048c04f80a111d6058c311888d0276114a0b6c16d025e0934493416d82da05e6164913282db0bac0b689d7110a162c15c82eb13ae073c8998385025e0afc173893912a2193c123862f122e064c2f481bb045905b612685930576190c8998385057e0b9c097891f10e6123c34490fd108623f43cb832f055e0284449412fa2660a3c3028aab23e101ae00981030092020c07a89e30c7a23ec32182bb0b2601ac4aa812f127e0d541c282c905ce2224247868921fa210c48e8797065e0abc05088b8825f020c12688fa80d7016402482bf0cce04ba009c0590206012404180f50026278c35a89d50c7a23ec0358355127e05b44aa8669025f04bc1c3416d8b1a0e2c0cc816d111244ac52d89b7117211ec186883c82db16348818a6480d727544f1858d11f600a400c82c9057e1a3c444895514ca2bdc0cc88490b6a1e0453b91d7127d004e0248103070a0b9c00c801f22660b24035838f07160a3c94480290d1e0afc0dd801311ee23cc47188e910e229944218d930f2e066c15788df01420cbc4464013870a364c009819710ea0cbc0bb8894802700a400c801f004e364c0cb8199065e22040bb80128207012404182cb020607d4167842d22661ad20b4c19711e6238c0cd88de8207092c0244057839a073c49a40498146012402b80c392e209b40c0887680af012405182628093028c1c6838b02d20124231896e809303d405180831306015c4a0864f12f60ac438c897102d21c144ab82f5085a040c34d847b02da030c52f82050c0a17fc07f85bb06220d4c2c380492261030e0b680a312f603d4041898300ae250432782b10e3225c4216810308f6230c0618a5b12da0e444ba82eb06220e7c2c3845d0fbe1a220b6c0f50146020c4c1805712f61c644b8842d020605b44b680a30106260c0b480f512f61c644b8853509aa2aac89180c282db21dc4bd847b12820064013838b087a02941c880cb1f3a25d41cf82eb12ed05a605180f512f61c644b8805712820ac432782590106260c27384fd0a0225bc461816d12ae1a6c0b48877159a028c4bd847f04b20ac40b6895701ae19bc07a81790fd21f9c943884b056a49d42bf858703b105e6051897b08fe035c33780831306117c1cf83bb12ee4ab42ff81ca82db035c051897b0cde03d40418983071e0e3435589e1244e324c2f885ff0b760c441ac81d10f4a0a2440a87e724f626044ba866512d905a60518083130603d44bd871912e213f44b785011186035c273805712820ac433782590186296c4b6898110761f843f4857f07524a1c4d4856d0621030e05182831185015e04180a3130619e407a838f071a0974067897b0c861c644b880c3113605b489389e10d2e255c17d805712de05e42738501118609ec06b81690f5e21dc3f1825b130225b20bcc0a30106260c067897b0c8603d438c897101862b2c159817911850ace05180cf12f6190c07a871912e2030c141c16b1135015e1c680830146260c067897b0c8603d438c89710186226c1c584fd00ae41dc461816910ed05b605180cf12f603d438c89710cd2199c4b6885312e9030e07a8acd0146030c4b6838f076e0e440b689750cce15940da82b281870e3406184d5064d05b6051897b01ea097404189830cf20e3c1c6839112ea0bac33385a70622449c4f0836d12ae0aec39988490f0205b443b80b905860a0c0c9888e82db03d42d3836d056a028c4bd82bb0afe19bc95681eb1186064c52f860b13e102f687982cf0b5a05b44ba80bd12d909b6167897505a20c3c4b6839112d616b434a424b87ba0f94892842e8203205493d40d582023962068c24d1271020e05180f50de2034453f824b0e1a25ec13680f50e1a03541af895107ba)) (q (ReplayFast.packedGroup 6 0x6400f801300d2184c30c873102f219fc097870b076e01940c980c103ea07fc4dd8251033207b44a441ffa30a0e3423b82eb135a20e40cc894683eb064c8299055006608749b14195857605e4337867f0106006400f801300ca461409780a300d20edc4b8874912de094412684771246232453b8605109225dc3c081cf0b1207ac0c9819520aa1864019936320a506560e7918512de25c41db83ed07ba0e3430a85a512ea06644a0883909b625b425b8431208e35940fa937c82f3020c00c801f260e004a097c0830032007c0098069085a04bc4bf808304aa23e2097c9c3010623e4051870b0032007c00980650e621d0c16489e713be0c1c187812f06fe0b9c0bc80db0042254c95888411086217c3cb92cd04de25a40ca8319123505e64e1817511b104be04188f906c20d32051c0830032007c0098065014605e41a54013810607fc00980a3069623e4126893d025e07fc156834b0026020c47c824d127a181430e857f01460d94128891b10aa254c64983ed07ba0f944e1842f0b5a16944ef89d103320824173832f107a138485a82ea84132a2405141ff83fe15fc104832886a71d0c54f8974865307fc2bf808307ba0f94529838b071e15fc309857511ea1d0421688f70b0e23a20dac8e711f215fc47b844b056e160434388f310864b8c56387970326238c0da826883ff07fc30d8db883ff020c0ff83290c360f9400f907f0106060c0c08da111ce02e4438432b89ce13a423588ec865323bc1c5861b085a0c9e71488e8863724b43a3892280bf1c2c1ee801914ee25dc48987310e86276c4eb86430d0a210442f805f11aa0c6c966896306322274545431b89ce13a423589ae861f270c23b811713650c1e27384ed09d2236423589b283ff0c1c12a838b0c3607fc2168e2912d50c1e3a381fe82bf0b9c197815f112907b615f890d122e247446888411086217c403805f117a07b4173832b02be224215fc32904550ab630c85cd0106004c051834b11f20d94128824d123624f442a85e914ee254c4e889d9055a066432985850a6e073c2aa880f0f0607aa12dc58111e50826816838b071e15fc309857507ba0f9421787410ca226342c989d683ff186c52a41ed86c60afc1bf41b5861e23e20d9c38f0aca43042af40ef8cb2006400f806900ca16a484440b986c20d4a041c0ef0172020c8168063085a221c0c089c281df02e4041838f071644844c980ef036626cc23e847b08de221c4ef9303134906ce00c838d003e06ca077c0b913260e3c1c5912113b2020c00c838d003e03bc1cf89b3036746145348067036903be4c9838b206a1ddc2c385ab13bd02e6041838f0716448402c81e700320e3400f80130c3203bc21687410e8e14cc298846303da02e403381ff1c5205fc4b540b987160e34231844b00261c2c16681b3060e08244b582b702e605ec34388c5113e210c9848797013e02e412d8942860f004c3858977056e05cc0bd868711aa22bc42193090f2e027c05c894f04b70c04306420980320e2c2c38d6d1c5225cca2741b383ce0e2c4eb899112f626c41cf81731abe40d446b835b04a6093c1a48389036623f20f6c0130e8e1d040f681ff041226444bd89b108de268452d817b1165082600987470e821c2c1c78327060e25ac4c38471130a096c867844d1286082418d432780261c2c23d848512de26bc4cb858704b611344a3831b813e0c0431841ff8032007c1c580671c5221e20f6c1ed132211f44d841ed88fe123c4c341b585220a840ff40ef80260f741c683e5071610bc19380ef03da06d48b080e70636060443b817310d90c6e4b88173119d0c4652783110912120c4df431190fe0bac44241b5836a16cc188887d070221ea188c311070211e44cd43119356120c4cb41ed8e861cc408b81b5836a0ea44d5848d136106d643f888508ee21f208bc3ed071a0f941c58463021f4584073851081df0c9c0098083071e0e2c8908059003e0f941ac82c70e861cc407785a103fe0dfc0ea907f021e119c0c0832f125a092448640ef80260c9c1ac87310e860b1c1f286130c32020c1c7838b224201641f6801f004e0c4422e81ed01de0dfc1b1942506be144408b913911ae235446781b511b907b600987310e860b1c30c838f0716448402c801f07ca4e7c83f87b3122e243448981b5123903be193835900260dec04186190c260f741f2838f071644843a187310622117422582c70e1601641f680290032007c01381ed08be41fc087846706560c6c0e390cf09b6032c0a38117262e06044df89ab1336252405280ee88cf06040bb88a688bf004c1bd823e88bb1cc43a18059058e0fbc1f683dd08ba0dfc197831909c21ac4116838f00320e3401381b3035e03142268d010cd511761bd822e86230b1c1ee83e507da006400f807d00fe295c9c1837f0112144414d836106be117c0fd8467036606bc89c845d0622233c46e84e90ba10c9e1ee83e5085e020c193448785624a94958446b871a0e2c073846a88cf0fb40138915022d117e1c6838b08c511764d789b7135626c449589ad119617cc2c084ed20d5112e1c786410c86192c2af89cc884b0e2c6bd8d7d1af215a46b043eb93c613a44df410f9106222443f810f11090eae1278938875311fc23c89be870311cc236887e86db093c496436b89d212dc821435b841224cc4c6858d13ad) (ReplayFast.packedGroup 6 0x454406389770c36184c6b08d790ade35f20b5c021002603d40b591370025020e009808301ea44dc0cac021002605ae5648ac282bf19dc33c8ac2810702ec00983ed07ba0e3c1c683e50db2016436488a905464544217861b0c26020c03190c8810709541298083084902ee05d802700260fb47fa4101814e3e7a05dc01307ba0f9405d842f205a186c30b86ea818f25bc27489828107020c47d40bb8202018c010892f113609544464021832a02ec1b1835f003e0f94a128295053e0f7400c80c700fa0084009838f071a1b3c0da40bb87ba0064063807d00260fb41c7838d004e065418e8331022a02ec1c38293051605ac0af86cf022622420dac629004e0fb408a88a3118e03544ad41958f1e004a0bcc2a3047d05ae00c80272355057e198832d05260b1c2ea932d087504be00980d7871a07c205dc73d0025015e05d8661071a136422940218042004c196878e8043008402b843d00260fb41ee8019004e031c03e8ab3019a057c06b811327fe20aa06bc73d088a079c0148019112a029443582c906aa224c06b81e70052006418e8331113206fc097889104063f3a0afc0130e7a006421e8027018e03340108ab307ba01f402b817902be0cc40b5417982f220aa0afc15f002505e60f3802900320cc40df812f1ce5057e884815e81af44240df812f1d49031e009873d002602e61998384804310f400983ed0032009c39f80210666135c06b81bb029646941c14021887a004c00c802702f2443c05c80c7053a00820bcc0130ab2006421e8027019a0f7403e801300ae079c1f6838f00520e3418e8331022a06fc097816b0226016467686ce82d7015c0afc251112104be0f38029003206fc1c781690cbe03be2f3856681af004c39f833309ae06ec0a640b98e7e2a3202bc0b9071e0e2c89080570e160f8c009805701720b1c38580ef01ae0a7c1c340ef8b4e179c30e40d780ae02e4385801301de0cb406b410187ba0f9421740ef8e160e1206bc059002600a400c8a57066217540e3861d087616c44888391120d02e6009838f071a02e447d86790d3e091c06b88ef00b217fc077863f11ea204432f86570cc6210447988f711c61604240927481df17c434f8679071e0e3402c926f0bfe18fc47088f50cbe195c0e888f324f623da06bc013017223ec1b280570e1649ac27382470be21a7c33c838f071a02dc93e88bb11da035c02c80a324de17fc31f88f711c223d432f898103a223cc08087e48173004c02b80b911de03bc00c801f071610b4034832681df015c00980b911de10b42bf80570e16028c47b8013071e23a41c8848511e6197c2f3827b0ace22340c980ef06c62a34471932d107a0bcc16e88e481df22340b588ba81470b3c21680a311e502e6385871311ee0b3c12c88f30b5a028e1c888e881070cac27688ba80bf26ec4df89490c8a121a02bc0130e7a03d2009c12f0146020c00c801f00260194034918500be057c02b87410e8603bc2d6930f211219040bc80b908da23b412a896e817323bc4dd894912e2073c2c28199017105e60418019003e004c032806900ae16b498180a30e8623ac12a896c81730c04648405782be015c0418019003e004c03480a30c3201948c2838f136202e421685a5137e433c23689a08173015c041801911ee00a44e680b903d6071205cc08300ae23dc02f8585025e192c0e78019003e004c051861900ca0944126825503d6245c49c897b12a202e40cc8c9105ce08ca0afc0a30c36017c02b80830032007c00980690146186409783b700520e2c309842d02f207d40af81b5032a15240e288f703d709441268255122e24e44bd8361112d06d6009808300520064077830c832b0fb41ee838f137e273486784db036a26820bcc0a30106006400f801300d2184c21680570c3201948c283ed07ca05e482c854b032a09541a9897b13621cc41f5850b209d06560098083032905e602f80830032007c0098069014618641c58057076e15bc81b854b02f2065647b80ef11e505e61c59037049a459c801405f80ae020c00c801f002601a4051805f11ea275c3a1825512ed017e1c7838b0b3e184c2ba405782f204bc0418019003e004c03480a300ca015c30d88ef230a23b423b8619071e00a400c838d0716184c2ba88f500be057c0ca81eb1072433c0e241eb91de0fb41ee88eb09b606d625b9044832b0e2c1c786130aea23d447788ed08ee19fc30c870b07da0f741f28581036a23cc39890cf0a1623ec47584db06d5057e1898fe90ade3f6a02fc38b071e15d447a83b7032607d4971825a80af095415d8179025e190c051870b0106006400f801300ca01a40ca80570afe167c2d2868510921e04128824d00be24344de89bb06364a140cc836105c2252202fc0a30e1604bc32180570afe1a14421880710921e040418019003e004c03485a50b3e18540bc8065032a0aec126805f039e07ac0c981ff0172057c116891082bf064c05187310cfe04bc385819903da23fc117815f12a907fe0c988fd12620afc53a405f825e028c02f893480af05e41f683e50106006400f801300ca461405181950e62142c1c7838b0c32184c2ba80570b1226f44ed89af04a213a423b904d209e15a4819405787160e3c05186130aea18640ca82bb02f204bc321870b0d0a21243c081ff03d6073c02b89bd04a2017a0ffc0a30106))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3504117802649a2088c0130d4504060098ec881eb004c4f240ef80261152072c0130351035e00983f68163004c058402b802600aa06ac37101a7141c02f40cd842608dc2df91c8818f111426040c38d5e0b8a05ec02f04ce067205dc0330f41003e2df849b05aa003c0d840b786ca1cac93540af8026025c01d9203022219540b3872d01b603948f0827f018902ae05780050155028e20287bf0dc64d4a03ec01303ba078c015405f8026464c70e831e80af12648d640299c9a07a46ff40279e9a04f478540239f1604747ca40218a3a148476b401f9d06085473a4019873642fc05040138026008c02b80210032436402f82550145006605d802100ae03d407780bd00321ad438a80c713410066077805707ba006400980230186135c03e8059071e00a41c6801f004e19e405b82fb15961b3c0db80cd118a06f406a8958819b008c00980b70176035c05ec02100b2015c07a80130cbe02f42d388a904aa23dc38a88fa818702ec077802100ae004c06189a1018e43e412a88f6818702ec077802100ae03d438a80cd01861ad2066c021056e02ec077805900ae008c009869f016e22a4936911d019a15fc08086112221033606681e701a603bc02b80130d3e447402c88a9004649b405b835b0a6a02ec01082b70203139c0808985130e4a6446241018176035e010817309790336069805700261a7c88e8059115203bc0d685b516a2033418940d380260e3c1c585ff27ba2402066c05700261a7c88e8059115206b400c866300460f740b488b10bda01f4116405f8176017c01040c793220e444e640c38026197c05e85a700b222a408b80218046008400980c30cc225b432f80d28187008c21680d70042008c009896b0186239c2d380cc8187008406b896b020225dc02b802304c625ec00981e7057616d40618193111e1e0c4268289018d0406010802300261664066c0cd12e9035e06b80ef885a008a06bc021017a25d4011801312d603361c880c781ae25b205ec013071e465205dc12f0045015e009873b0047008400980bb004603d439a897b004202ec01180f50026015c36386d312e20fb41c7838d07ca0164393863f0cfa45444b780c701dd008e01180210176015c009838f071a1c2c0af80590d9e02f4561897b0d3e22a493790ff0cc2198c491897512da04044a0839112d625d44bd838f0716093447391210b6225dc30e88130a6e07442f8857124e902f638580bd004202ec4b8817d113502f601080bb00264364473826d10ee006400f806500462a7c4ba80570052009c26c80bd12da25040e280cb21e1008e02b802100260fbc1ee838f00460f9436b80f502be01648ce40bb81760084009816b049e4364561926f125a1c7c49c40bb80ae004c1c7838d01ea1b4c36380590c7e02ec26c80cc81df11dc6b440cd82f6060c45340bb80ae2acc07a80ef031e004c1f683e50cfa0a9414f86770cf2454405d81831292266c4e389ab137e0aac95883d11082233c3d5825f12ba058c17482d8817719dc33e80bb019a293a0c7c01300ae1b1c36986db00420e3c1c6825d0c7e0a4c2e7835907da0f7419c9112822f095447d405f84aa23aa02bc01300ae0f7400c805f00fa0ce4077c02106b1015e010805700320f7402f807f002601f419d8117130603bc39386ea822f00641ee805f00fe004c2f686f10042015c0c78957128225c4009801907ba017c03f807d06761bac385819510c6211408b896f036622844bd41958d3a0d5c37886c50df20654461418f804225c4009801907ba017c03e825f02ea230a02bc01300320f7402f807f00fa0cec0c18949055606d40778919137e192402b86ed02021a1c4218797031e2574192836c831f0aac174818f04d1015e0c181b501ea004c4a48727138e0d4400c83dd00be01fc03e833b123226fc32482ab0c461a5c352895d05d2015c080819b1082210c3d58797226209ac07f809f0291015e010801300ae0d620dac01300320f7402f807f00fa1c2c04141b3802600641ee805f00fe01f419d891883371a1c958868b0c8a15fc0d9894c81df004c00c83dd148e017a061c38f01dd020e19d910880bf017c04180130e16008402c88a915864364061801302d7093c12a8a6b11c1030e01080c2810703d404180130e6a06d2041c05f02d6020c07a419589ce11ac063416b8cfe0652041c013010600841ac80570cfe02ec19c870b02d6060c4b6894102ea191c15892b11186210c12f879712ae066c0a6809f090e09ac0c9822914b1066e010801305ce0cec36c826f120a064c21d416b802600841ac80570cfe02ec19c8971129205cc95888cf1086097c3cb895d05d2094c137890d03260cec118405f8106008400986410cc2197c32b866306b206d405d816b0e161b54368814d013e06ec0c189bb1292017c0c9819b046624320ddc9751282121c0c9819b046624120dac02112f6060c4df416b81ea004c330865700420d6405d816b0a523b5a0b5c02106f225c2080c3110177293c8c280ba819b26fc23689b081771204537408380420d6401080130032009c05d80830cc21b5432b866301ea2b0c066816b036a226c4b6897b128212e42408100836b1c7c93783aa82d70084561801312e249bc1b640838042020c4b8817b114d020e05d802100260fb41c7838d07ca0e2c041816b00b21b24454867d0cf6) (q (ReplayFast.packedGroup 6 0x119c25d84671cd60fec2dc8e63078e398420683b909c2399c2908459060a475472b8e5904c6409472f8431045e462c1ba8b9a89c3398c2338e6107720f1c2f8852f0c3639bc2958e5d048208dc5ff446b8a661b82233c0390be2398c7348467077e11ac1e182411cba08dc492818e88d739a47318e61081a11ac2b7840d077e0ffc2978e5d268e03344168e5f0eb21b8c9e5888b1cb205040258e5688cf17c42708e6908ce3982276c3790d021bcc39044e387f60c121e5c3cb1b1912166cc83bd1b410f2e1e586171cb6398c1e583c71cd6186c737835f203a4e1c1bc852b090a20943f88fbf0e421bcc73344d387724e1a1e5ce631cb639a40f484e325b615ac1df80330a9e20741e584d31cb9138e7348e61081a0c7472e44e187fe10441e1842f0a66187226fc52f11151366a219078831f10448e892db07864b7c7df818e898f16e4752826d003113066cd83b91b3112f66d693871b7512e622c8c80894f019c96f80b0892b0efc6cd448d85aa3642245c49f01ad121e0f4854f0b2e452c1cc44818826142a233ce631cd60ef4124c4670ad209242fa446f85aa3ad2235c46b0fa220d49a38e5c88d7477c73344678a960feca05445f87923efa22ec2d5187d116e8bd8cfc831b01e40c640c7888a031a22ac445087e3e32229c4412821112e21f849288931adc4a54439842a3a22218c21f1cbd1096023924b0842057483f917f25ba08fa211c43900a9107e09590bc88330cc411743f78956035a1f7d30105750fb624c8332837b129409a81bc87d70edc7e141cfa3661fcc94041b5836a385c08e8de282af102403a842103ea055ca1c9337241a45d2057c13f039e497203dc03b00ea04c4922807b07be02ba1a6c5bd06990f9e3408c1c87cb198486e43e382ae4cdca1c917506ce0b720d6c053083a213c8e69093284a054c08481ac869b047c24d821906990c9e7058de7064e386a0b8c6ad02e10b7616f86ad05b907c635b81f0869b0d340df43e1a6aa1d8488a434d85aa1b720b8c6af01ad031e04980310936047c0638f4b1fae05c487141c7808e071c1a6806487bb0fe42a9839b07ba1f241eb935087bb0fe4263839a878b10641e292d9009a0ac21eac3b9212d0f4e210804700ee1024911923f22f2479c103823f22fe46440ed80b087a33cf411b8f80813b027412d4191805618e40c843ada3123d221d5c49b1d250ea641f92f486571bcc19541f983d207e205dc3bb01750e964878edc819f42a406790b720ba4a821cfc6210dc90e3e35b86b91e910e361fd92b91e950e2e1df91668707492440f85d68557152c155438180620efc915436d87f207621b5d11923ca012a1b1c00123b5097e1df825e84c704ec2528362831b025c0c6826286c7409432a91f914790d862a9938d07350d7e2dc801885c704a4171435b837e451c9d543599ba603b471b435780a6107484993b7274201521a9cdb90a9a36b21a8d21723050d36245916a8697499c8ef4339a40e1c0435480d6865708dc195433380e6103c2df8237274e01ba195c5bf1f8220dc2fb430192120c0216ec2dd21ae01e406b4329a2f6215a069c3e701a5097e1fe825e849f149c12742639456098a0dfc3fd037d0c9e1fe876a864b08541d2431d8422137a0e0d05d038109761fe825c86370cc43c740d580ea100c07a86130846181406a917486230164365415980f20562187c0470112509403b803905220a9406e81b1034a4552186cbcf17421c445e6430789b6259c98a41c1a1e642dc0e0430194260f4c5db42fd8062363a17dca7d14f21c4c53942ef92f22a3c54982ef15210bce5b98b3916c90bc61b8805e85d722945708ab715bd0ba63b18c6919721c4463342af85d22e1c1578c3905e2310a174c37305fa2e1a0cfc211033d01262a7804885c7153c06342e18252031a16ec6af05bd0b3e1678b4085b30dc493542cf96ce1c445b442bfa842365215dc4ef01110ade1df8292809301247a540c787f2031a158cbc1055b00dc13f40c79e961fe406342ab888a1ce214fc24b076902f609080bc85030a046d042958936068a0cec19d03f502f610880bc8527149c13d428b87720f52024d0a5009103a607484688513102c22c8519231d0a060f48d9284ff01e404b802a84f710fc0d1426f86f23b82136d4451dae111473d426b88924822134d025240a055416f42638a7e4cd492c937284bf10fc2a5839284bb126c9d2425b802a4a8a0fac5c503e9034608f849b01a101f603e857884b310dc231424f88821252104c2090fa9093614682808467050c8f3423185ce0dd41c28b3a841315bc0664207806a1024765923a84070b5492b41ff8faa3cfc9688f1a83d7107c0f541f58952035a0f8c6bd1ab5003e092800e83db088c90741eb8952172406b41e39e1e04c478e41df806a01d491f84210ee6011c8bc823f22fe0a3c0ed81a900c9077679e8fc11f01075e8ac917924824c040b141ad851e06b20e9c40700ea074624f842101ad073e2f283e0838f122c8d041bf8d7a457a0dec0970caa04020ddc237040d06de1ba8f96836b04ac08f8ddc836704748b64013802621720d8c013237106b600981de81d3004c07441a98026116a0acc01302b1067600981d28337004c0eb4195802642320c7c013075905ce00990a282d7004ca0e41698026476205fc013017d057e0099144825f) (ReplayFast.packedGroup 6 0x32020bcc38f008e105ca1292d50be205e402c838f0be21f6c1c785f10106131c2a1856903ae3b94156804700ca00e43248ea5063a153c0f4834b20090ab60238417284a4b5488b80dd0692058c15693f7047d0ab60238417284a4b5415681db2431075e2008047082e50940eb92d48c9310040238417284a4b5477181d7806a1f6c11f81d70c9201922b4c54301060e3c26385f107a63b946828d031dae0e3c2a185f107a64b5404184c7073a4ef42b784e5222e053c74883cb1cfa4f1c30c842d1dd60de4340852b196e44946324543871e4b5404184c70be20e749de9117029e418c2b783bb1dce100c32790470a86417c2728fc907963e9ca1b87d5019a402a2a1c39d09ce148422c9217194d131e1e386171ae635d44b980351dcd0e3e04185f11ee2399486084a71e723ca47ab831d0c2e3dba041c5b90b9a020c1c78e651dca150c326438f8be2020c96984a7041e0e3c2b48f6e871f4abc01a8075008e105c96a92410fb608fc980806503b602c4325408380b2186c26392d3255e020c96992af25fa17c425383c7071e193e3ed9176871f3dd47ab8f6306f2134c1dc8f2918a208841c744c7878e39946828f99278e131a326c64d1ffe39f41c08ed68ad315a47ab464d9d9e15a4772464b808e0a3c3ed80f900c9192692293f68143100c2dc83fb2782028471f8df70c364bc472293911c2d150e10792d30a863b9a323c20f043a36748638df68a17142c06b4557878e10ba287c6390c4a155c2874645897a04bc9fd46418d7a3142285c30b0a6e142a31ec21114cd12a66fa934d1c6d043e31a84a90a6e043c285453789521a9c06b407b880614dc03d43b187760ec490e44a7894e467a303c1290c0d12d62a98f4a876312d43e643af875e0ec2318c52905d118be2228f4b0ff20822314c3ff09b506fea1a9147037d1856081914728690c8e1919337028d012e094804b0ec240aa0d6c07722f606b2194c23506510c46038849b062118361ad8d5a8c1716f492494128c1316f4924925e8c0f08749ac922e8bff04dc95745f99c6a07a46fa410180f2105408083ff094a170406b45f79b3a364c6d089d31b2917d620194368be7377c1dd8de68b930fec2e48394889337b429484488bd7152c94840c78aa6031a2edc549071915c61ff85708bab06dc5d145d386c238122e7cded0d7237722e4c7f9245d171e31c85cb056916ee393850a890f1a0424340c3a726030c06b45b38ff6209c2eb8d94822f0ffc08b45af991e322c2c48b528b57184c07a85870a161d9c21a91fe8b534abc09f919e8b4f0ef43c845a380f2129406b45758d022c02080c1010ae9028e252807901ae09ac051459d878646f2235c3ff08d5166621f83608b2b0fec1b045938c260e122c7c3a922e5162e29585271c890f7635e812b087e0f722bac3ff082a06f22b6c21f1b2d15661ba86bd025629b453d855914e5117e20a856d085d07ae308845e820310542528a2b020215d40f543198632292a1f2c3ff05060f9426f45878a5e127c8be92f28b0b07a42a78a028aeb14bc8a8432187720efc8204167a17214ea09ac3ff028214fc36784de82030ffc20a8079094a04d404b9025240a1954080816705b647e415285c70aea03249a98533064107ae29783ff082a01e40f5457d81da363a224cdc1089237b22bcd147245d15de41290ad01a107ae0f58575894a01e42e3943c8ae3045c2fc92da8adb184c29a45679b9a14bc6e7456181da37522adc3ff0379129e957803b00ea355420883c3009a129a2aace07058a385a2a8c3f9243e3f7229bc41302b1145609f92ae87ef104c1fb4511a7e209ac90041cd87f2040c0e687f7000e486a280c42d155d07360818219247a1fea0b2c12901da00c429383f9087e0ee41ea894b039a1f1c35b86bd0fde0594127445388a6451c15944d9807212ec26c44fd878e47ba26cc3c3009a474496d92e509b2019a0e3c32f038d121e019848686970ef41a544ef87761d32229c3fd08a5033e01c80ce87e7102c9e8420b87fe082a1eac3f907a9034e1f980d2899310349a3409b895a026a0cac401032905ce200817280af102c02b431187fa4e5a066c40d019907be1fe81ee861f17ac188429985320c3a1f3c52507cd130e24a8da0897b04bc372420989920f34261418f81da370a006c00d041236cc7b3803d00ea17c496987732182063c1078f051ed2513c9f14209841217c46dc803d00ea4abc91a87732182063c08c8f191e163dfc7ad809307f60ee487d420984124304927803d1b7616e43b983bf097a0e046d444bd841e4be410f8f011e260c961fd93888413493c01e80750be24b4c3b990c1031e083c1928f5d1e7e0efc2068208864b16e419281dd07023c0a192c3811dfd07761de8324801b00346dc800d1b6600340fe81dd03d20efc3b980f709da27ec2168a010a5612f430c8dbe89db03b46d441dd9b5a00362f8800d06263d9c91a87731e323c2c025875f0f1a0772006c03500ea17c495792d30ee6063c0a1820f09da3c9c7aa854f289e0032276c4ef09fa3c0c2768f4489fb0ef42a7800d8ade07a42ca881b10321de484e800d127513be7928f23077e10342b780cd1e410c76206831c89db153c1df84e1806603b4093826708860e6486f80aa87970efc91442639cca0f2c1318d8c88cf14842764431855e356a131c4670c2e))) (q (q (ReplayFast.packedGroup 6 0x17a42f68385036e04fc0ac86bb17f605b411b8f2082b305647a1416d84822fec636854f07a104fe09f8f2282b33ccc7c1831d1ec104fe79a8f4d063a3d1209ec617001904061128dad044e36c408081e90c2e36e2080c101046e36ba080c20f1b5e0dd40f240e9820204fc09e8131080603a42dc8db11b5a04ac35e8375043e50d401e816d103e20944148daf1b6e1d2c3dc8793046e104c0dd831504ae05640c3826503ce36a42ed81c4827f04f409880e91b6236aca1a881f039636ba09ec40325e203a46d64131820203a4041800d1b5a36cc9278db1043e0fec3b984ed1b5200c422192ef027236ac054875f104e4e4430d8dbe820303a49a68dae81d34b4c10785f1094e16e40808083026203a409e884707fa3c0c7808f0507721af407e85d9072504f6969820f0be2129c110813d1e063c142698efc827b16e442340e98262040404184030b9a03a41db83c717124bc42a58f0b032e3d32098c10101064abc08c85f1094e04f4098813f0a4e16e421f8263205601c43fd840d104e50d47a242638c2a3c4a038c0710936154209fcf551e8e3c54206831081d3040404192af02324b4c1078403006a01d40748413085e14c42a9813f1e0a3db4222855c827f1524041854b01fa157479982631f0503a62a481010106100c2f884a7006a01d42a980e925e2098c09f8f671eaa513c124413f8a4e152c07e86151e990406969820f255e17c4253803500ea04fc09c800d078e3efc10081010a92098c2a980e884c70f1c0fb84fd1ea642540d482c323e508062dc8f551e0a3d9478a83fb081a4702080c5b907f647b440f88230f8a04047818f090f4e3bea080c03110a103a67928f2b1dfa138c793402f87122d3200ec13d255d002e731800b1cc20404736802f1cd6007473283b901d239a412f84ef26d61f02074c01d1cca398c30d8e6f005e39ac35b8d8d078e002c73083b9020239b41bc8e5d0482085411b8b75180e42ac5f9400b81d2363425d800a82031844074ce69005e39ac731801d1cca0ff42a582bd04bd037e65c842d191d033633084bc809b1fe412f402f805e183c736402f9b1a00747328e63087e185c73483bf0be2002c01c8619019e39bc340802f1cc210441e191d1009a167426c92df131e4aac23080bf228500be73186171cd21864737800b019e00e400e8e65077e17c41ce856f1cba090411b802f085a0f9a022c3f907d900be73085f1001608dc06682411cbe300c1118200803b12cc0178d8d020239840228e69001600e473183bd04c6399c22c860f0c2639ac737851f0d02033c00e842d1952152c23188ab196100764c78c7f01be0074074426387fe397429780451cd2398c3078e6b042a184c73781610d020de42958c6717960e1418d832f09bd04060228e691cc639740808e570c1e39ac2de8215070104060808d8c82c3441499791fe8203011473481011cc60efc297800b078615c4309859925f624da080c0451cd2002c7338d8d078601340808613229a39640b08e6f02a2398c34a83bf0ae9002e131860f1cb6002c7308e6307720b8a131c00b1cc2396c73682631cd6134c73142639cda396c0058e6104c60fe405d82b085c739ac1fd8553214e0af63e4935d1cb90ac630b8e688017002c6c6404589661844017c2631cd9002e72d800b008a39a472b802f1cc5076624c851d05c500be0f4854f005e0efc22183990f921e1c0cf8e5c808b0f0c20892d90ae639b473182631cae1104736835f0c2e39aa005c00b009a0f0c20892d9008a0ac472c400b9cb6002c1e1841125b215cc73683f9057a399c24c840f03b2397215ec4111cb60f0c96c85731cda002c731843f07f2149c1e28e5926aa39742bc87fa808b398c72d800b1cd2010e24d811f00660ada005ce630786104496c856b04c639b493b80331cd207a41df854f103a0fec3078e6a8013116420583b9087e146424c83f90f821f1c84e87d70fde42b41d183a107e613c4248844b097e00240058043008a0d7434c8643057a434c21987a90a72187a1b1c49906c6068a323c3f9023e456c00281a28b33184c73745798f1a3f022aec57927ad14fe151930a8a1f143c288853f0aba05a22b4c56f0199074603b81d08aab44640a885230ec9150e20392628a1b16f4159849b0efd0cae207832a891314345088bc509122ed2286c50d141e11fc5dd450d88e611c450a419181c606448b044f58d5e4c7a279c3fd0b31131e01983fb09e50e3e379840f0a4613d21b3c36722e9028600d80110189020e04181791c8238c41c78e25014238fc0ee8e068143020c1c78e251b3a100c71881791c82191c6da84c70ad2186c2c5855509a6028422b8df7103e1434978874b0a8515a604184c70a6239141bc838f1c4a36742018e3102f2390421693cd09a637dc98290c725e222c497e8e170d7231422aac083071e38946ce84031c6205e47208647279a0fec26980a126f237dc40f8dcd25e21d2c92285438aaa378a263c083071e38942068d9d080638c40bc8e410b7238f422c852107f60c148ea8dcd248a378a1c7c0831b3a100c6da838f078250bc94e438f810636d48e682351c6205e47208e3f077e459c7034179810636748608df70c2e38fc703821103121e247e04083810617c40bc838f207a129c773438f82f20e3c2f884c707864ee2263cecf06970f4c0eb42ad885a) (ReplayFast.packedGroup 6 0x431c98285cf070a22c462841a38b9a02ac6c88dab082e100c7f981031bce17cc1428de30346184c6f684490d6e0de42fa86eb070a31420d1c5f31bce377c1248dea830b0ee46f0410380a6213c954942501ce0c5a055c0ab1bc60fe41db8dab1bc210fc29381031bd2364486080291bb204ac019839503461f2424b878d032a1ec2081cd910156378c6f08527087e06146ee81030ff6209c1598dda830b378413b85f51bb20ad46e040ab876e06146f482851bce0f041fd861b1b2237846f6852b07fe36ac20b80770ee602ac6e081eb0a5e07449bc810f08ae0c2a142cd910ee63704018859b1bb506166c890c10ee600a430c82171bb237041ba838504ce185c6f381fd0a9e07a45998285168502ae6f287731bc2370407685211b56105c15882bd1bd200a486083751bb2110c13380ab0eae1d6c84e8775030a053c42780891bbe01041dc83a2857b36ac03b8dc11bc20af46ee821f07f60ad41828dd91bbe00f40298ddb06ae16f420d83811bcd0af613b8dd9056b110c15a42b182320a7c7da803d056237846e08dd90886049c0148de9056b16546ed42b1853e0ac420b81191f6a004483f82350806046c08e81970052374c0358dc4856336ac08d8da8853f364408d8d8e852f37246e087b71ba109866ee85d11c26098470a426584ca0dd470a426586ea37742e88e1304c31edc70d4257882e01dc1878628848b08542de857722e1090603b81170bfa47340f542258542013c1a74221815e36320ddc403082e0f8a0aec70302ba06ea0fac4171c31065e98290c31b8505b605780e91ef105ae16a850c82132c3487a8b0e8153024c01880a90eae1d7484587c7020e0f341ca408f851e0d3a042ce4f02da395202fd301010a0aec1a7810903b600aa022c36f00bd00a605784090b9a01d401485c5011e05a40b585d1082e035c841860f1ab6065c70b8e1f008a380a0b5c5c50812089c36685ef2182185c98c4169884207d2047c0290c66188c31b86350c5602bc03a841702d1021e98f82e506d2023a014c0af0052085c3778773010e00d4023860f084a074a043c6170c1e02bc8608029042e404c0fe84170c320e1404385d11ab61bbc204807503ca05ac06b81d300223ed426884cb0a460b3a0e9c41707de42020b5d01303fa356c1c2816b085a4ee40db8e29167505ae1f885df048a441426d4087815e085c3b990c1082e102403a816b03a614bc24f8fbf0c32185c2ef929f09b6142c6ad8385202609841818509048900a604385c10052185c11282570442386c0578157218237746f880431c29089601480870ba2090411242638fba200a120c5c104ae12648608241081e37c41b68e0284af17849694241815e0d2c70f42258b820886041902283cb499438481bb86de45d2014c0af010e17041f492c51d9604dc008908107de021c1f480af1d9600440449081284a50c43fe82272182170c2e080290c2e49fc22680f7076a13fc284909322fe18642ef828f22361a540dd85f904a20c020ddc245037638ec129830083772d1c5a08b3d20922d22014c08707d202bc7658011258a04dc840931f284a50c43fe8227218217041f8840900ea06ec1a7917f051e186430b85df00260d5419f82971c5200a472a837903ca09120ddc0af1d9600448408087258a04dc98f80af1d96004484085c107d202240a79425258a04dca1887fd044e43041f8840900ea0d3c8bf828f0c32185c2ef801306aa0cfc14b80831c5206ec1bc86c10c6209440f2c42d167506ee0b68fad1a6a3f2a0b6ce2f1c020c747084087815e102403a841701ae021c15a84ad037607940b641e79c26476c70a410180a604020f2c5d1086e18e431380af2182105c30c860f0c2e1ba46ad81970e0207f480985650a3607940f3842d075e15ec3468b5083cf0bcc1d982ce83cb0c4c800832b205d072e1a7804f02c622b20ddc0af082e3b2c00882bb0542105c307834e82db102403a8087056a43042e88fd51ffa18643078d5b0656408a043c40900ea02bc20b80d70c1e021c0b681971c2d021e30b840900ea02bc20b80d70c1e065c04380af02da065c20b8e1300a6213c9db829e832f02bc20b9159255e011c8bc83d3021a0fba043c40900ea02bc20b80d70c1e05b486081fd2026021c30c8d5b070a06dc2948b40810f02bc2048075082e035c307816d073a0f242bd840900ea02bc20b80d70c3243040fe853509f602248ba8087002208fc3e5828d0bd21a545a88e1a82db02bc20b840928624b147658137002212c404484fb0a0a3fcc30b816d079105e60418e4282db02bc20b8101a76e0ed2057c60f020236f408080af25a60894113860f1ea23cc47a0803502da185c7c0416d80923dcc91b80bd1e3902be307816d020234b47bd8f0f1a56104c0578f731ed604046de84a725a6185c1128f411f020c844e98f30815f102403a80af091505b6080860f1e1e1ff47a88dbd094e4abc7af81e305163daa0accd5b0ba20e3c789413d80ea01dc00541018202056408092d302da36c409e8da902f211142f882411b5e08dc109844d16ed05b608092d31b52100c0b6817902861b8c927861909be36b46d78dbf065636da0b6c10125a6100c2f8812902da36ac6d7942d026e08dc6d682410c7905b60258db282b300ec3e5413f8886288a080c101027a05e42f884a70482089411386170c32)) (q (ReplayFast.packedGroup 6 0x429c9c387c9104e4d748db8e110c26383a00cc553080608c4a1b8125082e01240c9842f0a2e090c11e8611244207f41c48019088a37449498dc907762d3200cc553043a0e6c00c87c907ae209c17091b71bad090e30d87470312113407b8389087e28dc0bf8c56847b154c11e8dd52792181c72a423d8aa608742dc934d108e3712118c21d0092064c1188553047a387c1af843f031108f6308861304560e241c285d4846308741184125843a04946d8823187ba0622092c403286e36a41fe8daf017b11141b04049817a088402484170052086c1ba82030c320492101c029023204ac093928b1b99049601482e7070a0624092860f02f104962c584090052088421f8105015649140ab844d0a6a3152082c2050fe640aa05ec075044201240c4841700520b9c20484b30ee6186437780c3070a03dc1ba80ab05aa183c50f80bd0302158462081050acd0126014821b00921dcc6e28267005218641738e1106ee0e1430782210ee6186401482e70dde38446e28ddb081201d4707838f1c1205a40e8849f0a5e0c2c2ef85e1060e2e0a024c0290812183c0bc8125248a01246e241258066183c0bc80291bb6049424d8189056e080a024c0490407185c70541899b66366c20b82311c6e43040148e051bea0b9c1098189047a0f341fc8e310c321dcc3778e3b1b9637841bb826702420b541019428847b08c471b8e05218237d40c48213047a0edc3be86171c6908f66d986170c1e4ee471a8e390176388a118cdb3046238c43b98dcb006208f470a86ef1bc20484702821f07f636cc2de82d522ca38ec30d8e3504920edc915423d846238c43b98dcb00620fec2e682771c0a37d425481f91c72184471a423187f6100c0cb8e1504ee50dc6fa8dcb088a174a0cbcd9b0d7a0ff40cb87fb104e175c70241979b66100c20b82310a2e3fcc1db86bd07fa01dc10f81971c0a175c40f82051bc20fdc84f8e32846304ac11841978b6e4d6c41187c5043e100c9be91c7032e372c08c92451c0a05ac6f042319b661af41fe825d098a378424c81bb1c650786057800a81eb0ffc209849f0a16043c2e380f522c20a7438141c3810618447b940f588263efc30e83c10b0d03be6d1909b1b29034e25b84e9050e202429640b7816e10b450040b7816e078450440b7816e034c50385ad140a1c7c4fc8611048d034e38c85ad140902de38580b7140e1c6438e8a05217627e205bc70b10de4cbc1188a05082a1c7c214926f0c1e03bc4fc80f513ea27fc05b83650956034c24f84770ea245d485589f7038627ca118c243048e281438f89f883c31c3c3898717140e281411e89f883af416c8b39008833f17a4971411b8a3209ea081ce4903ae41bc0818ff121823bc2081c11b1f56414422181d720de185c8368103207e0eec018854f03d20e643e48787033e403a081cf7d03ae41bc30b840125aa445c8e892db0206183c93f86391169075e08d81d7207e467c77841d79efa075c8368f991fe2184482884d320e1075e7be92d5046a0eec4e7411b9efa36046bf811b20de392496a93c7046a0edc1e389dc82373df47248ef1022b183c0eb41038822180a00ac3ff0966098420b824901fe02ac2d184a50dde04e47a79237042e41fca1280150c3a0d3c8bf8115051e078416d93e70ef616d207fc3ff04c23fcc03a8fbf082e0ce43b980f701fe040c1a882311c66389c6e7811b088603b451684d513d908c60a8823104ca48a46eb8dd51b921bcc25c4265a7b60ee49ef838f1b9109860c280e91b7908c620184e701fe36cc7f982610a6a38c430d82311c69098607f8db3082e100c7f981030a661dcc71d8dcb00620e3c88c8e390ed218443e280851c5217ac71a42498c2605e41ff85331fe508c605580850a96047c11882490c2636942dc840f00e2366a124cda7048a3652118c51d015605446a0811f010a08c420b84031fe6040c12482971b95092605580850462105c2018ff30206147408f849d09ce17d4861803b00fe083c45885410c1a1d1c714826104ca1902118c2311b6e12740a88d8d080603a46de84150c2210bc6dc85170a9609246da8d4106b636a42fa8db084931dcc6d483cb1b6508c60058fbf1b6a047c0748dbd1b661844815804d1b7107ae2e68084834707f46d08da51b3212141408b4e810b02ac04286170c22186c7288e53034638ac2068e371b4639440f581791f7e1dcc723838f1ba507ae08f93af00e1068e6dd841702063fcc2018da2810b02140d182211b75068e20b8c3108023fcc0818e28810b02140d186191b45068e042800b010a368c20b84011fe6040c6d3860f0af6105c1bc81a311e20e1c16582c71b4210047f9860f082e01dc5a885dd0bce035c2d784f91b4a36642b78c890e1a32320d1cc4f1b4236942b78d98810b02ac20181851fe6021428b85330c32184c29881791c6e391c24d843f0c8d06160578dba810b100c03a80ab082e3fcc08180851ca60de40c292f10faa0e1470680c308b9061672581fd07123fbc6fe854f169902162018ff3082e01d486080290c1e07f4173811d06ea08c41c2825115462e6c2f685e118a2035c04286bb099605e2055cdab082e02ac6c884031fe6040c0c28de90c2e186486080291bce17cc6ec81fd03d208c20c2c0ab1b2236ac20b84031fe6040c6ef81a30c22186c6f58ded06f206149c38dd925e2) (ReplayFast.packedGroup 6 0x3542f080790b46047405540d583822e92059c0151b4e36846cd86810016105c6648ccd027a088c28781c1016502de00a800b082e185c6d086191b4e3324666813d0146083c1098d970a1e07046cd8681016700546cd849501ee14ac2be80b28147028c00a8d9281530eec2b440a38c2e18640518401032600546d38d9d0c1e02a403a852903fa0a041bc8079016e2c4c1088d94816f0054005842d1b3650bc2bd81a2815300546d38d9f0c1e02a46d240a3802a183c6d286190442100400a8da70146178405b40a3802a028c6cb81930502333402c81fd0442100406a85dd1b2a14441088d9b0afa03dc4f940d5802a369c05bc1d11b3e02a61958d9481470054005819303fa183c1ba80151b4207a410d854f1992333417384170802062424a84e11b1e02a41fc817901463654114848d021102a600a8da1092a0afa03cc60f002a369430780790152100400a813d0016367c20b86f30a460ce405b842d18d64bf456840b78c2e183c2f085e900f202a400a8d9f0de6100409e800b082e0ce406b8da103d602dc5568c6f18a604342c19175109e4ef463840b7870a4bf4478822315720e1c0fe82cb0b2102a600a8da680f300546d384010bc2104c2f6860f0c2e01e424f81d102c2137c6d780d71b7a4bf411b879c80f310042f0807903d610b430781790a5202a203cc07907ed02a620985e10c2e100400a842f076e04f41fb80a9044617da054c38502962a9a03ac015001604a403a8d8e810b01dc20b80d680eb005408c811f22ae3642024c17326bd010616e815506cd006610c8b92802b00548608019008237dc11084171bea00a41018375009237646f782130209012686080411bee37d4293843f00520b9c20492451b86113407b818f016e4e6451a4041844243046fa802905ce17343b980850dde370c1db8dd9088637bc09082d5031e02a200ac403002a01242fa9245007603fc0da80ab0f96083c06a812504c2105c09b8019009217d400a8403248a03fc01d80d50a4e02ac24d8125027209840da8075027e380c70f8101046e0104298861b1fe6297470d404183a60d5c2e8804103cd04fe24d834d037e383a09ccdfd1be206fc6ff4125882a005402485f50806491407f803b0f96083c06a80ab036a04940c281378faa041470641258156126c07f8527036a0ff430981f1098a1fec3ff8101069a3844391841f0d02184419341019c0609146ad40d58156100c03a8db502f2385c20b83750186381c16a86131c2e39041c286eb1c8a1ae46214049802a012406a861302f103560248101002a100c0929305029204e401e80ff0a4e04dc6d48dd319a237146e380d5035a473422f8235087e0edc0e641398376184c1304137802a040407f8527026e382472384530ba104de00a810101fe11040768403024a4c140a4803d218e03dc09b818519c61f5420b8375027206b41f5845e82731f5407f83511c5611645198a25089e1bb44e083191482286c17a8a20826f005408080ff088203b42938125007a03dc03a813704c20d5c20b8351027211642268a328273384c30a8e2c826f005408080ff08060494982811907fa1eec3fb87c508be0edc8e54125802a040407f8049003237f46fb8dc31be2149c22086150c2637fa080c04901ee0054201801925e237f46fa8df71b86063c1fe81290a4e11046f78215020204dc05583e126aa001c3fd878d0c26202c6ff4101889a27ba024c0150806006402492f11bfa37d46fb8dc31c020ff409484410d6e48bc3fd88270bae37ba024c0f7002a06dc1c286eb009203fe7188e37032e385206acda91ba637346e28dc71b9206ec03985bd03de373a024c44d016e374c6e68dc7087e1af462e401588061dcc07b8015082a184c024930525e2431c08c813925fa06dc055818901aa03fc05b83b7252d03fe0db811901aa03b491480b702ea135451340d59ba637146e38dd707f616f416a9164816f03b409f40498ee600646fe8df51b8637bc10a85bd0702184418940158ee600641308189009237f46ff8dc3031e0fec0188015076e4e246ec85430376083c6fc93630a42110c01883b707824e243f68df31bb211640dd8df88093062413084170ee603dc03a8277007a4d5c055802f0092186c07f84170c3610b42d285b10b5a03d41a881d3106601448f981cb0cd20932024c3c9002900be84984230201006600c802f009202140c284170ee6064c71b80f706b2035430d8e5306f214ac94f80b704a210b49718a13144e290c47888550332287206ac1931c9607f41c48584810b061420b8407010a00542d18f4f0bfa41fa017c0190ee601240c9802f04c218440fe8db906a607a46d980f7071213b4501402f805e00643b980490326154c0c480f7002a184491081fd071238a45a68a2f01da4a4a017c3b7005e0fec1db90a70f924e2c3a78553046201240928193071208743098e111c1607a49c28597085a03543598cbf0e1a32d2118c125076e36e41fd94211b5d04961db8611005f0fec85393870f924e2c707401980920064720802f076e0fec85387c92716381a017c01902f236d40248e410326184491081fd1c7e41d4712854d077600ba00cc049003200cc0c28403031210fc2938125248a06ec6e98359089a03dc7238a3503b214d430d8e4a824b02ac042849b023e0edc149401987fa08742a98019076e)))) (q (q (q (ReplayFast.packedGroup 6 0x4abc19792d280eb0efc08040738cae1a4a02bc6390c4a114202ac0831ee500b61fe80bc802b1dcc0054007800e00540054019a84a0444840400780ea00546cf801900aa369c0038d9d0a6603ba003c0150032363c09480071b460ff402a8da71b2a01cc03a8d9f1b361eec3f989b90059015600a80191b1e001c6d18d950b7a085403a8d9f00aa36741fe86b722e22094856812922d1015602b80150032363c0038da31b2a085402a83ff00ee046414f8379202a366c07b857d01262834507832d014e282a049c419066e286203bc057002a00646c780751b3e0de403b8d910aaa15f46cd407787fe00540038da31b2a085402a90150276366c07b857d13d210644f54057802a00646c780071b46365410a80751b3e08bc6cb80571b4e1ae41bb8077070a148c093858f174e135c5d04077802a365c0038da31b4e1ae410a80751b3e36741fe8499025a146c85e860880af01dc00a80571b22365c003822f0032363c6d18d95042a01d46cf805507fe14cc65986d306ea024c2908d9a812701545db8ba12302440450980a5170901de00a8d97000e08bc00c8da31b2a085403a8d9f1b3a053428e855880af00546cb80191b1e365403a8d9f093a024c16a8121020e1db43c682c5005b184c6d24019802a001c6d18d95042a01d46cf841700ee01540168d9b00ae36741ff811b1b22028c1178d9705aa00640618b970d72369c29985211721006600a8d9500aa105c01680571b3a0ffc08d8d910146365c003822f00ea367c24e80ff00a6368c03980770d6604bc04380d1083636842a580190c2643fa051c075002a367c02a84171b2a00b402b8d9d07fe046c6c8849d000e368c07f83fb00a6028c6d383331b4a106c6d084c32692459a08dd43b037903fe00a80571b3a0ffc6cd8d95005a001c6d185bd00e6105c02a8d9907f603fc08d8d9127e606f208dc0151b2a01cc0038da30b7a366c02b8d9d1b320fec07f86b300ea367c205849d070503fe03a80151b3e102c1ff805526a6364424e83d9100a0aa202bc0151b36001c6d18d950b7a01cc03a8d9f198e332c1fe80ff00ae366207fc0ff002a366c6ca80071b46014c20d8da1242a042685f825e81ff00546ca80071b4601d46cf83fd1b3600b42de8073198e332c03b84f300ae03fc6c9402d802a001c6d18011005a00fc6c983fb0aa64d349c581f91b4a1f246d0841b09820e5a026c04d22dd040624c811a81df00546c780551b3603dc0768521088628d2068c007002a368c6d283fb0ada4982051c5332529015600a8d9b020200541ff80d11b4a002c20b80751b3e04f402a909d014636644e5845923be368430d84c11b4e0ce437982ad1959028e02a87d9002a03446d280751b3e103c0038da30b72332400583fb276a364405190a1255215ac21a8465230e0a4415083288147005408080071b460fec03a8d9f01a236942dc8055276a364421e83b7078236842a583930f92209c3ff90b108ce15b42358da680ab1fac00a80d11b4a01d46cf840f02020ffc0038da30b72002c20b843d0a420fec1af8d9300aa3664260830508b2363c24991d501d636442d19205147a1ab41344055802a10f40038da301a236941af8d9307f601d46cf85210f82103c2dc800b020203bc223805525520edc1e080a30725015601f8075002a367c6648ccd001604f422b879f08ca475402a829125ad03be00a80071b460fec3e0875702020ffc005841701a210f417e8d8f0afa44541ca8d91076e03bc2d1410181a200546d28007002a368c080843d01a205e403a80151b3e0fe48df87f324263652080c075002a11346cf80150016105c20780d102f212642dc843d06be0fe400a8d93007e04ac08f8d971b2228f413a8d9501ba085411b860b1d8a15240c38513038903be954808d21b9015e1dc800900ae0f52068c015000e368c1fd843d0c223684261854b07261f2441380ee811b188c9fd4003881a13bc0008003076101d60808015024a367404685311b4e1adc6cd852700ea0ff421f85b3041102360848613002a369c0808015024a367435b8d9b0a4e01d41fe8109001618446d086810e4621943fa84c501a2125c0468d90824b042400a82410015042600a8da51b36002c0808d95046e04246d081dd1b3229749dc4109802a002c08e81091b3104761e093b882130054005841326be36440808da50b72366c09e8007073a10340848d9d00ea01c2084c52f0c3603d2080c007002a368a02bc00100ad0356004825e816f2f2c997830c815705c417240a38a963682003c007002a365203cc5c50109001e05180150c2e368424a80790c1e05e400a80b701aa366c03a800b082610fc080800701561e2a080c00b0826113407b857d13de4d7c0a34007802a01e430781791b36002c03a8413000e1f1c055d0ad205601246c8400780f2183c0bc80150c2e36846cd81011b3210fc1fc800b046e16fc1ca8393000e1524106880b05a6084c98e8d97015607b409185a122fe4d12080c2370b7e15bc2648869105a00043e183d481ab183c06a40b78c1e00546d285bf00f2183c0bc861700e600541fc80b70932073c20787d3106a04f40058da11b1e132401f80ff86ae366206ac0151b4902de00a8d9e81670efc8134079802a186403c83791b4d01e630c86170146100400a800b1b4e368420b80b71b361a0405983851b2e) (ReplayFast.packedGroup 6 0x11547f14091a08e3f9c7eb406ba7a6315c61b80a5145203e41668b4303d201ac803407d9f663f1c3c28fb880f7018403d8091013e01f430d8fe6813f00140c1817f249a018412a807d0a62290c8a08b62812301841c4861b00fb00141bc800709d63b8203dd2e3089a01840c1807d0126024403d4093800a09b40038035084901f6002807d25aa001a048c007078e3f9a03ec235076e01841bc8007078e184c0eb905680f710b464a4061827a0014003804700c2467c01a924d00aa4abc0a48277084a022c0c886132586113403d813d000a01840038055255e0524969833b066a113413b8207006a4b0c06084250c26011c8cf924d011606440e3807d078e03e416882cd012209542168b60812311342b1809118b611b42168c66812311c4619901718ad01f6002803525860f1c95792d3038e493403e80f905a20b340488c63167e30d480b8c608123060c2168b611952329461d89b5195501f6002804700f7019428193f880eb11b44ff406381560cfa030d445000a018c9268055028e044c226806101f241f4166944880c700140318055028e044c003911709fe1134a228abb08fa1402031c005249a01540a3811300ea018c226944503022af203ac0f920fa0b3422694452891018e02a814702260186226944513dd016e0dd800480ab00142728006809749348b04027a6720012007c0050a5e0ffc210849f028a137c1f285ba801b04f400283ff03a214bc210810f01ea172c2e380570b0e47fc37e89008017001409e8571041500160f0800f000a002c0068f62802b02c405f84dc801f0054007800503863dba007c3bf001d00761e18006801b1dcc006400f8016003c003857f000a003400e92d30ee601547a4854b06ea184c2c98f750dd60eb4295804b18a2067c636400f801a001c0028f710a2a002a002c007001e016c006800b0806007495792450232009c78d83bf093640ac14987f3000a422c0ff402780164b4c107801d001e016c07480270d7a07c43098f50804f152c08483ce801f001c013800b080600340308f2f0d7e1f541fc8f7f0c22129c9698f85248a3d741078f3f001e3c6a030c05b087e003400580270a4e3dfc2018033000e184425380f7248a3d7478d83b90529009e030805b0016003404f821d00c60f7401392af000d018e005805b043a18440748007003a0f747a840618016016c006840300c20c4c29386bf1e9a3cf41a6807b1e31018607480610c223d02030c0e9001a027c3088007003a4abc2938f51069a078a02dc00b1ed2001c0068403003a4b4c07b8f47248a083c78a816b1e6d012e3858681019e1bac06f401d803a003200ac015001b002c025800d1ec6016c7b783bf00aa3c1c0578f710c260fec0518f7480b7012c00681c28097001c0f0804b0c26016c78680a71e1d016e025861301ae0034226804b0c2601d4298809300b63dfc0538f8080b703dc1fc853b0f8e1fbc1df84410a4e03b487d9379049e266463d8a350122115c1e1806100b6018c843807d0b12325a025c093017a034402580b31efe0efc293894a8167024c05e804b01ee02cc292862f0a96154c0b280ff1eb502ce7c180ef0a4e02ca025c3f9009603f435b81f11e3e17fc00540fd9efe3e1c1df80a281a302f404980d11ed21adc7b640d181a23da42a58f6681df3e0c2a58f8681a303dc06885291f063e1c1c683d70555034607b862e817b024c7858f0d1e22152c35b852901ee02cc78240938016001c95780750826100c2ab8531078e4b4c97e919f0c2202bc04980f7001a11340188445017a3da47c38f5d06f20ee462640bd81d23dac7af8f8907721722049c00b015e02f203ac00b015e01d404980bd9e1a03a43088f0e812701d400580af020e0fe40498031017a046c3dd81010fe60ee40038611233e034407740bd82da18447bd4075800e002c0498107015e03f4018811b00ea03a48cf81211eee02f42cd8f3a8243040402683b91eb501d67bc80751efd046e07b800681fb002c0578107001a024c07e8f091e163c3412f80e90f8e3c3c85682b90c263c42083c00d020e046c3088f6e8237041c0068f0701260efc0188f390b36183c7b84107801a015207bc119255e002a049c10701ee3c140058611015e3da40188092820f001c07fd19f001503de0f080d681df0fe424c8f851ebe102c9248f4081af3dac0538f6881a303a47ae40a781d2002a049cf551ece18ec79b400d801a3c1400580931e1202bc78680e91e1e001c91a92af0b52184477d81191e061edc785400d800e024c00680a70c1e002c91a85a90c22184c06883b9077e3d6a068c0d106d63c6c78c8f1f07f6028a068cf79064a3c5a05ec3b9077e3d647bb40a79eca183c7b4800b07f600c491a85a90c223c547b3944f2232152c919400d83c2024c006800b1aaa48d405380bd1ebe3e142718f7a817b4abc0a192351aaa12cc098816d0c3605647ae828b1e35029e7b582011ed1003600585a9001a3d7c7c28f7b09c63daa051c44301da059a049c52f08260ffc09e800b015e024c1ce80070aae48d4957800d02863efc1db80a31ed63e1478783251e39028e297849f08260ffc2d54093801614bc20983ff0126001c8cf85571eb5024e005809301463c0a049c00b015e024c7ae80a38b52001a049c49f07fe104c09e80d70b6e002c003919f25a63d54107838080ef)) (q (ReplayFast.packedGroup 6 0x1476b83f9001607e4759406f817a011c077400180023a8c3078edf0802001476b83f90c2e019c00580bb1d9900063078edf00de100400280bd1a02088c02386170072019c077812700163b34a0382350ade3acc0b680af22fe16fc264828f03b601948488869105a00640758e7b04da00043ac80ac831345fc059412fa80e274a054d1a100c901be7598ec10802183c76f8617001602a40338ecc800b0ffc0028109076e02f4023801d025603bc766800b00de3b7430786191dbe3b840618eb302da02a41478ec10d2a1dc4053805a80df08d4a264005817a001402380ef046a3acc216860f025e184476e800b280e459a002c52f1db214cc77083ff017a3b7c002818b1cf60e3c74785a30b6e3b7c7708e7b071e3a3c28b80bd009e10b476f840f0de602f4023808901de053c11a806f105a20c4410880509ee115c08f818d018206220c6c0bd008e049c67f8d010c2e3b7480e8ea3039200e403441899d9a002ca038188831702f467f8d0102eb10b40b2c047006e022407780a580d20d240034067803a0292003c067000d01a6034800680cb0194003406d80da001a078c0f1000d03ce079800682c307cc003415d83ee001a095c3c7000d00d601a8006806f00dc00340398072001a023c047000d04160958104816f433405b40f58a5e03d2066c3b906c500be066802e82b30fa40b0415382b2053200dc0970035030e0ae815280f7167c03d40a387fe028a020c0410185034e23680d2821f033c087405d8342017208ec5e302e9041e083811c80cf011c0334069808e01a2032c04700c904b60679150812b0b1c1c34081811a470c228407d807e0632029c07d0bfa01f40408053017a180409483b50852092c096401b803602540a8415d82ca05720c4c56f1919061e796932301d106162fe85a283070ffc0a086db09bd041e1e08106830302f4098816c82f30d0c1a0827504590126067804882eb14f45224171817a05c435384af010904f624f8258802b04f400a400583ea001202fc005027a017a0b9c1d3000905c60f28004815704f40554041808200120aec15d0009047608e8004820b0414002416d869e0012017c13d005e0012042c0850009021e043800482d707440024169827a05a4002416784ae001207ac13d01e901260248004821f04f40874165827a14da0b0c13d0c89057e1a8800482b704f425e415986460012061c13d0185045e09e811682af116c0024155827a06720a9c13d0671054615d8004802704f4009413f91e2001209dc13d036104e609e81a8826f04f40cd4131832a0012097d221000904b609e8ff681bb03740024129a1420012093d42500090496926800482434b24002411fa552001208dc239000904668bd8004822b46a40024111a3fa0012084cff30009041e9658004817f04f405f40ff827a057a07ec13d025d03de09e81108117022c00240efa0fe0012072c13d01c902c609e80b081db08ec0024047808e0012015c13d005503a68ba80048113022400240dfa102001206bc153000903460ad8004819f108400240cd883a001205ec4170009014e029800480eb2d8432c908900ea02f40668b56809700140258350819b11cc5af40c7827a0332060c57b000902ce059800480eb01d450040bd890611e45aa407580ea27f2031c13d2626018a00cc005027a105c00c40b383162bfc1a740af844a0012028c00500a2075484040a7851e0a6c1c34045827a0014178804522e901ee00290ed2101016e174805b0e321c4c38f8c7680b7016c38b871d1985016e639870f18e9002e002805b1db601ec37780a7000e00148638417008e002c14c82ba814f001402d8edb00f6001c969800b022a08aa03dcedb00b60ffc13b821704660c4c82990070bf24f4c263406b97b62f7438c8bce80b73b6c82280af00d6016c0088fc50bea047c80c9053043e016c7e2816b200d01ae201904b014e49147d090450a3a1264057905300f60b841db93d300d6029471440a7815e029c82940af815e186482b40af800a00a486083130436105c8038375208a1aec057904b00b63f140d982050f6902be195860f20a9029e8228fc502a2147476d80a7203217d46a08fa0814f0d3480340a587b60012051c005027a105c297849f0a1501c608f8070813f3ad43c28ea481273a5476d81231dc902467468ecd02463b3a047c29123f50206427800480fb4734002404f800a013c0a9808880f3001420084af00f101ee7d08fc3209501de0818ead1dd63bd40ec8e848017001400581de804708b421d8a508023001400880230f7a4bbc0308ed725de001c0028e7b222e01ac0a783b71a6a3a3a035c00500724b0a011c005010206ec13b81488023001403080230f7a004400392af1dba39ec7518ed7018e3a3a011c005010206ec0a4801100d601dc0034011800a108400888f10c320e1c003828f25aa183c95d4011827a00142008061084201f403d815700520b9c06181491f6a004401182ef0c1e023c13e402385ce049c011408180aa051a03ec07b000a10040ab802905ce05242f6808080f70014030844d0c32001c272860f0226051c049826f154901ae002844d00f64934030800709ca01ac089814704da2a92035c00525aa08d488b814f255e4b4c01a8149066a4b0c1db80c1078e01f40358f911f1a1e147d1406b889a02449e9806b18ae) (ReplayFast.packedGroup 6 0x3740238037017e02c400c8283003502a602380bd024e01bc02c812b0c2205b48bf82a300da05949fb40a383b609fc9fb40078a6614bc02380bd024e022403783ff009210b400381850c39023e023838901ca00e4032408197922f0c5dc8bd701a62f52025c03700c9012620280490c2e019a024c0470c1e016420280490dc602f430c806f024e05b4025917f05464f2c2d1901504d6020203cd3f700d901260478619070a012425280470c1e101405e806f020201e40b880850302049c2ad80ad0bc2177c02893f70102016c0328d5b007209f4054408f808e1864025c60f017a02240b9804b0145001ea01808f000e01b401c939e809702f433e9029027a012c21a81668203185c03780ad0d29017e05e80df011200d47da87cb00be036c098810d02a103fe39a932e800b0ffc05e8109000a037407ec3ff017a044403785fd022e168c0a84005817a0ffc30980fb0212022c002811100de00e40758065024e022406685fd019e0b5c34a80fd0b46128c4198163010e133426780db0276016c1a181a7086103f624f848081f701142fd816a81ef04fc1c34005801a0012066c059017a049c98b8088812b04fc04a4031887e03dc0188e7f019a39e207bc101075609ea07ac28904c6169a02ec60f22fd014e2e6800d28a23b9201ec4010bca0212006c00d017a011c03780350256049c308802fa2fe01a2006c403017a01743b9804700de00d40448fb500fe48dc06d814302a203ec0b5802f0bfa0032017d357007a1dcc029802e80bb017492380fb002203da02ed2ef007a02f4023806f0112049c02e805f02da45fc07a801080bb184c04590c7007a02f4023808901b601bc02e827725de100c1c286eb01fa05440a480ef02361a5407f84fb019d03fe33c810900b60edc6b78d37011a35da07ec0bd008e02240378403021a033a07dc22b00c103de20180bd008e00d404481271f6a01fc06d934281eb076c058806481df03cc075c16100c902ae2fe8084803f007c03ec20f00c300d43e5401f88760184000801f077e02bc779401f80fa018477380011a1e02f41d4843b011a3a5c02a8eef009e3f0c00f803f147a025c00cc04701e60062046c0bd0246053c023808880fb00041ff80bd0876083c030807d1dde14840468ef7015e019c0e083a5280e057c769845901f5023603e8eef07fe02f41d4843b041e1b6c2358e9706d6007c13a8141068e0d141bd80aa80fb10ec107807c80af0ffc0b5852f021e03d42e586db0306015c8ff407d87fe05ac05e804700de02bc01c81270bfa023437b818880c3000410a83fb00fa007c03083ff01d63adc297805508724e241db810881d7000410a807d00c20ffc00f83fb087602bc03383051d61018600f8eb500c23adc24c8519087602bc75c854b05c101f610a8cef19e633d46788001017a0ea421d820f00fa3ad40b2812b003a3ae4758825f00121f1c75b90ad01d501f667a8cf107fe01f40b581350a7a15145bc407d828209d467a80bd008e01f409380892676058a075c3a902424d8421c40db8522038406d813b00ca06940aa40cf810a06042fe861c8177013c04582a681530dfc16f82ae80f720ac22680bd002205ec0be8177008e0074095800104da057ca11807b146a288c1be853480f70b44164842d16c2095462d858900f63162011c22d0876008c12a8a6c81034fdc216806c804b00540128001015202ec25283ff010a01bc084812b0bfa047404040bb894a0ffc042806f0176033c084812b0bfa187439a8080819f005401280a9000102ee00a80250002033c054c533070a01bc25283ff010a08bc03985b7085a17f405d80a8819f01bc25283ff010a08bc084812b0bfa02f4023812700de033c01c8188819f3fb475490d0817702f41ff80fd094a4ff40424081802a009425283ff010a02f4023812700de0004040823f015a0ea4117808d19664fdc24485330d2102a630e80af01524b9c967806c81530abc3ea8ebf28963a7a039c01d023d00961ff80bd008e022406b8469020e019a00ac055002a052c4978025019e00040308047015202240a78073152a03ac05d8613036d03ae01b804701fe059454b80c18772055a05dc001076e007409580910126030454e856f1dd2048c74c4073819e011c4be808880e301cca1991fe804b01c400ac49f019e011c03783ff0a5e04947df812702d604b400e85fd021e03ac01b80bb01e6005401280f681d70ffc0b5852f028a0f94007830a817701bc1ff816b0bfa011c0678127006e45fc032407180e20004054c0cf008e018401b812722d602a2038c071019e000402380bb00c200dc04480ef01fe053c67c80eb1d1503be0a5892f02ba02ec077806082bb3a641ba860f0b1d03be16a8047006e03fc0678089029e33d407540bb9d2211bc7614071810601c40008061019e011c01b808901fe053c05d8d0f1d2e03ae0b283b7024502ee06780470112053c2f8814b125e100430c861700ce06dc1c280c1280e2aa4048856f012501c60008061019e16e405d8cf919ee3a2c038840d1d7e00740b240bb8a4e10fc30a40ad851e0a3411f40019d66000476e80ad1d4602bc005854b00de08d40028ed7017a33fc68082150b7a459c42383b702ca39ea057c03902ba04ac03440ad80023b740028ed7017a33fc68080ad0256059473d802d1d6502b60008edd0066))) (q (q (ReplayFast.packedGroup 6 0x1401c80bd008e022402c80eb00ca27bc0288115028d00ee0028081089a19ec310862d0cee342c9f5855f147628e42c08a368027011c093816d22fe028c0324011800a06dc0098011005f00140038eeb1a323a1405e8047011201bc02c810325023f0c3fb83b70f8a029401c80771d5a185c25a8ef6804b011c093806f002f184c8bf4013880600d4035807e801f185c02f4007800e004c385801f0c1e02f4023816d014e049c037917f0802003c0808071006e004c02d842d00d1004e003820f017a004c00f80170116014401285e70165009601c8012802f02f4003801f0c1e011c0b64013800a001c0098475017a011c044814f003e185c200801706260004033843f280e3a8409180f51d0e01547534017800a001c00f8617002611d420082111d720004033843f280e121a009c07d000d003e05e8016800f0014012870b0082003c0359109000a001c008870b0806004c01e803b017a1c2c023806f010a0224054802e807b01ac385805700c1001e002840300d602f43858535008a015c084805b0b5a00d4003400f80820094385800f007a015c002870b0a6a01240478061810a016a02bc005221100f605e805500f601bc01b803d0132271405e8047024e01bc02c822f045208fc8bf840102d20a8c03292c7013900f64e28094801f0104012800f00c2016405e870b007a19e402b403d8e16021405e8047011201bc0928059007a02a43078037015a08b4077811a8153016c27d842b015500f63858085006e00f4017805a810b00dc02c80bd0cee001c0958164805f02f4023812700de10b4017403d817a011c044870b015213ec01e800500b202f40568165084e056404240ad800a188431586e48153016405e870b0bda187409581650143454c0844061801e02f400d8047024e01840378095808e00dc031c02b03b605b2030c00500c21c2c29a800f00b202f4045860f045a00fc02380af01de022400380db21d20a9c1cf805a80c3001400780bd00361c2c02281870e0a018c1ef8401282a05e41168335007e018418f90b50196500c30280e880c30dc407680e8801f018404a800f009301240374095812a018405e870b00f601143828401068208b40dc81ab035e09c409c8064812b001403080bd0e160044031c92105b203a2030c0050e16023c19d806101020014226870b012a317c62a8aa50e26018c62d4095800a113438580950e2e1c7c6508ac500c744dc8478eaf00c502563858c9d0e2a3264757825516ad023e002844d0e1601ec29a8081011e025464e87111935025638b871d1945023e62f8c5d0e1e3152040c00504d901ee002801080e30014385805b00c3004429a4041800a009405e870b25fa0e1407b809506620b2c164804100c214d4175806b0096018a035c2270019018e002807b00d9018600280110e1602f404a80f70592012a020c005017a03dc164813f10aa4bf40208011000a028406480df216a324a020c005017a03dc16482cb134614d417b80450c6a42d420183090001009600280bd0e160094023812700c2010407b809505960b240368065006e004403d853500c601ac214804480c749ac05c8a7c8083001405e804701be016438580410cf201240088057802610a40b24049817a1c2c3028186808300945d4804102f629f2020c005004a2ea403080bd008e022402c8049002201045e784ff178e015c360867702e9015e02b817f142d015e39b8a5b17b62efc238800080930014012870b008214d45e7404197521c745ee8ba90e3e09545ed90d91635009600280bd004a04fc38583851346011c04480410bea00449a192b48083001405e80470112037c012870b01ee0b2404a80a71346010409f86f100da0194095842d085200dc067807b002205bc17d4041817a009438582cb01ed0096385802500923abc36f80570e2a01042158005008e014405e90f91d5e2f4c5d8806302b6183c0b640638cc20fd202bc005004a1c2c75786df21f2012437880bd17362e943898ba3219a163421580570c2e031c1c88b9c80af3abc5d28b9b00b202f4005848f08f6011c0378a0d173e022433e834880931c2c2d8842d00822e84389870f174a43ac5d340418e221c5c38a8bcd21b22f2a012c6f10e16009421680410e2e1c545e585ad016d01063858ba10e261c3c0958ba5265e2e9a012c06d004a1c4438b871504aa2c4c58b873716310096002806d0de21c2c0348037002200945d287130a6a4332012c0bd01ba4fba00bc045002702f406186ff0026181428380e8801f00140a94007a1523abc0324005809202a405f8007001e187404580d30522005c032800503f5005e02480a9017e011c05e8089000e003c30e80d301c2023c03780d707fe022c06784f50942128c4d180e701a20a9414885fd01f601c403390ed024e016400f800d002e00dc01c8547045a18fc01286cf00b6018c17c8669010100960a2827d05da356c2e88ec10a3e02da007c0bf01520ffc0338047017a049c0378049001a184c8bf8065006e00940138057001d0096024800d017e011c05e812700de184c8bf8065006e0ffc0b9846b00820092038c3ff01fe039430980ad286601c4659817281cb012430e86950522034a05fc0a9008e02f406e80fd017e03940b640fd817a0374054806f01f202b4072c00701a70ffc07e8108817f01bc0ed82a3017a) (ReplayFast.packedGroup 5 0x114035812f002d004e0378091015e00e401780ef00fe10048608067007a501c009801e80ff01d4057800d000e011400b838b002900be02380af00f600bc02f800c80cb01fc0324091829e006203ac23500dd016602380748033011c00c401380b202f4009405380b20292002c00500a5006e05e801a80430014010408f800a027a045c005012102260028092809f02f40274087817a0412042c0bd02d9020e05e815e80ff0014041407d800a044a03bc00505fd01d605e812680e700142264007800e3bda004c00918a901c60028ee680d700140038eea80cb001c002906880c700246264061800e3eda02dc0071f95015e003901080ab001475a4049800e3ef2022c0071d7901060039008807f00147524033800e3f4a012c0071d59008e0038fea803302f40444017800e3bd200ac0071dc100460028d04801f00dc07880188013002430c8011001e002405e8047006e01bc309800d002a006c03140118012186c05e8047001e00dc0378011001200cc011802500ca005c0584025817a0092019c2730066012c02881fa806702f4023806f026e005e0ed80168047001401180bd008e049c007803700de00442fa800900b20dcc4af80f300661864116833c806700dc023827f0a7e004a011c00f006e02f431082790046025c099804f00320312011c00f04f2002436a8623017a011c00885f506e6021c89f833e8023003c2fa8001001209d401f8059017a011c03780af01de00440118127003a004c019817322fe0254298806504b6038c05a825500e900ce30980088027011c09380bb0025008e05e80470546005e309816c802302f4023812700de00fc00b80688013003c0db85f504de0014003800f036e17d401e801100b202f468b8d131dd63ab41fc843f006605941db801d00460e5476a81210012040a01ec0071a310046002800f036e00fc0088a3d266a0bfc04b80bd009e006201dc059017a0592008c007001e06dc2fa801100023b541dc8023800a001c0114011802201ca011ceeb0002023474d401180220074094401f800a001c775800102463a6a008c119001e016405e83a702c9003e023807b0022003c00640118022186400f93eb0045007e0028081089a05fc0bd803b017a011c04489ef029a051c085803d066a007c507403d86e601040bf817b13de0cec1298a0e804705ec01d80bd008e0224037805906e60d240118005017a037407c82c300b201bc0238089069201ec09394030102113401d8373029a042c01e8041845a0cfa01ec33b003e0954588403b800a01ec05e80470112049c057844d02f605fc040803b007a500c05e8011007201bc3098012807b)) (q (ReplayFast.packedGroup 4 0x11c04880050012009c1db801d0256022c00080890006023474c4009801e002403a801900de002c7778d071d6e004c02983b70256459c77640138016003c0048eb71dde001401c80371d4e00b473f400f80160032004c04700de02440058059000a004c00480370036000401581db002a00740958017001e012c00f808b1da23b4c027804d058237ea00fc0910512200440187c30f9e503c1ea4017801600143368d0f02ae331406a8d0a802b01bc00c8005000210fc029867d02ae01dc94d40098032004c000802100e6020400a801d0106005c027809b085a002406c91250611005e002807d006100560038019008e01cc0318c7b0e8a036463e806d145a0144163847f019a31e2009c013076e00ec06080008027011c02c806f076e0044042917f00f100463098006800b002c037801900e2004402a8005076e00ec02980810072165401f4005801601d4038808f015e0012005c619000f004c005800d000e0094022806b09e60052005c05900de004c00b803500160edc02e80688017011c30b8013002e017c01380350f96083c0148023003e002c02b808700b5007e0238013002e008c30b805f004e007c019804100860122011c60f00c9007e02386170026005c02f8027006a1f2c107802913a6008c0438060802f185c2008067004a) (ReplayFast.packedGroup 1 0x5800d0012000401b807a8003011c0058009000e00041db8011000a009c001808d1d2d001e003806f003214c405080528007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27959 : (runProg 6 (evenMask 217) (s27959,get4 s27959 0) p27959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h34 h80 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u24 (R u16 (R u8 Z361 8) 16) 24)
  have u6 := (R u24 (R u16 (R u8 Z367 8) 16) 24)
  have u4 := (R u24 (R u16 (R u8 Z370 8) 16) 24)
  have u40 := (R u24 (R u16 (R u8 Z373 8) 16) 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R Z7584 u85 85),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),Z4945,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5545,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2839 120),(R Z6805 u4 4),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4100,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,Z5105,Z1356,Z1356⟩,⟨Z2235,Z5767,Z2235,Z2235⟩,⟨Z3069,(R Z6913 u6 6),Z3069,Z3069⟩⟩,⟨⟨Z621,Z4322,Z621,Z621⟩,⟨Z1513,Z5274,Z1513,Z1513⟩,⟨Z2418,(R (R Z6076 u6 6) u108 108),Z2418,Z2418⟩,⟨Z3258,(R Z7042 u7 7),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4550,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1654 u88 88),Z5431,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2649,Z6688,Z2649,Z2649⟩,⟨Z3512,(R Z7168 u7 7),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,Z7720,(R u65 Z29 65)⟩,⟨Z1138,Z4994,Z1138,Z1138⟩,⟨(R u101 Z1999 101),Z5572,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),(R Z6838 u4 4),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨(R u91 Z1390 91),Z5136,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),Z5815,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),(R Z6950 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z677,Z4378,Z677,Z677⟩,⟨Z1533,Z5329,Z1533,Z1533⟩,⟨(R u16 Z2442 16),(R Z6134 u7 7),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R Z3289 u56 56),(R (R Z7082 u7 7) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨(R Z1786 u33 33),Z5457,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u120 Z2680 120),(R (R Z6727 u4 4) u6 6),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3574,(R Z7274 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z7792,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),Z5034,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨Z2946,(R Z6871 u4 4),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4208,Z501,Z501⟩,⟨(R u91 Z1422 91),Z5162,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2351,Z5862,Z2351,Z2351⟩,⟨Z3181,(R (R Z6985 u6 6) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z716,Z4428,Z716,Z716⟩,⟨Z1549,Z5366,Z1549,Z1549⟩,⟨(R u121 Z2525 121),Z6386,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3307 120),(R (R Z7105 u7 7) u85 85),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z931,Z4666,Z931,Z931⟩,⟨(R u104 Z1850 104),Z5481,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2729 101),(R Z6748 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3632,Z7350,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z182,Z3882,Z7836,Z182⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5085,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,Z5726,Z2214,Z2214⟩,⟨(R u121 Z2978 121),(R (R Z6892 u6 6) u7 7),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4260,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨Z2379,(R Z6016 u4 4),Z2379,Z2379⟩,⟨Z3203,(R (R Z7021 u6 6) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z772 u80 80),Z4492,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1584 91),Z5394,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,Z6584,Z2589,Z2589⟩,⟨Z3420,(R Z7144 u7 7),Z3420,Z3420⟩⟩,⟨⟨(R u91 Z980 91),Z4726,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z5511,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2783 120),(R (R Z6772 u4 4) u108 108),(R u120 Z2783 120),(R u120 Z2783 120)⟩,⟨Z3718,Z7538,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R (R Z7617 u85 85) u108 108),(R u1 Z8 1)⟩,⟨Z1066,Z4951,Z1066,Z1066⟩,⟨(R u101 Z1941 101),Z5550,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,(R (R Z6813 u4 4) u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z348 u72 72),Z4120,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1377 27),Z5112,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2239,Z5780,Z2239,Z2239⟩,⟨Z3076,(R (R Z6919 u6 6) u85 85),Z3076,Z3076⟩⟩,⟨⟨Z645,Z4334,Z645,Z645⟩,⟨Z1517,Z5296,Z1517,Z1517⟩,⟨Z2427,(R Z6086 u6 6),Z2427,Z2427⟩,⟨Z3263,(R Z7048 u7 7),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z836 1),Z4564,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5443,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2656,Z6704,Z2656,Z2656⟩,⟨Z3521,(R Z7172 u7 7),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3817,Z7724,(R u65 Z33 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5006,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5578,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2934 121),(R Z6852 u4 4),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z481,Z4166,Z481,Z481⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z5820,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),(R Z6955 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4388,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1537,Z5334,Z1537,Z1537⟩,⟨(R u16 Z2451 16),(R Z6158 u7 7),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3293,(R Z7089 u7 7),Z3293,Z3293⟩⟩,⟨⟨Z913,Z4622,Z913,Z913⟩,⟨Z1800,Z5463,Z1800,Z1800⟩,⟨Z2687,(R (R Z6731 u4 4) u7 7),Z2687,Z2687⟩,⟨Z3579,Z7282,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R Z7822 u108 108),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5058,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2162,Z5691,Z2162,Z2162⟩,⟨(R u57 Z2950 57),(R Z6877 u4 4),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,Z4222,Z508,Z508⟩,⟨(R u91 Z1426 91),Z5171,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2355,(R (R Z5954 u4 4) u6 6),Z2355,Z2355⟩,⟨Z3188,(R Z6989 u6 6),Z3188,Z3188⟩⟩,⟨⟨(R Z720 u80 80),Z4444,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨Z2541,(R Z6406 u85 85),Z2541,Z2541⟩,⟨Z3313,(R Z7122 u7 7),Z3313,Z3313⟩⟩,⟨⟨Z935,Z4676,Z935,Z935⟩,⟨(R (R Z1868 u98 98) u108 108),Z5488,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),(R Z6755 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3639,Z7385,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3891,Z7842,(R Z190 u72 72)⟩,⟨Z1329,Z5089,Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z5736,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z6897 u6 6) u7 7),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4276,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,Z5196,Z1501,Z1501⟩,⟨Z2388,(R (R Z6030 u6 6) u7 7),Z2388,Z2388⟩,⟨Z3207,(R Z7025 u6 6),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z778 16),Z4508,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1591 91),Z5402,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u98 98),(R Z6636 u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3445,(R (R Z7155 u7 7) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u24 Z1002 24),Z4906,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1896 101),Z5521,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2792 120),(R Z6776 u4 4),(R u120 Z2792 120),(R u120 Z2792 120)⟩,⟨Z3724,(R Z7550 u108 108),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R Z7629 u85 85),(R u65 Z19 65)⟩,⟨(R u24 Z1096 24),Z4958,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5556,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6817 u4 4) u85 85),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨(R u91 Z1381 91),Z5116,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2244,Z5789,Z2244,Z2244⟩,⟨(R Z3101 u108 108),(R Z6926 u6 6),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z666,Z4348,Z666,Z666⟩,⟨Z1521,Z5318,Z1521,Z1521⟩,⟨Z2432,(R Z6094 u6 6),Z2432,Z2432⟩,⟨Z3268,(R Z7052 u7 7),Z3268,Z3268⟩⟩,⟨⟨(R Z878 u85 85),Z4580,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u34 Z1726 34),Z5447,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2663,(R (R Z6715 u4 4) u6 6),Z2663,Z2663⟩,⟨Z3545,(R (R Z7220 u85 85) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3822,(R Z7776 u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1146 u85 85),Z5018,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u57 Z2067 57),Z5596,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2938 121),(R (R Z6863 u4 4) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z486,Z4178,Z486,Z486⟩,⟨(R u27 Z1398 27),Z5150,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z5840,Z2325,Z2325⟩,⟨Z3155,(R (R Z6962 u6 6) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z702,Z4400,Z702,Z702⟩,⟨Z1541,Z5339,Z1541,Z1541⟩,⟨(R u104 Z2469 104),Z6178,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R u120 Z3299 120),(R Z7093 u7 7),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z921,Z4640,Z921,Z921⟩,⟨Z1813,Z5470,Z1813,Z1813⟩,⟨(R u120 Z2692 120),(R (R Z6737 u4 4) u7 7),(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3595,Z7311,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7826 u108 108),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5073,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5715,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),(R Z6881 u4 4),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨(R u91 Z1430 91),Z5177,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R Z5962 u4 4),Z2365,Z2365⟩,⟨Z3195,(R Z7005 u6 6),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z728 16),Z4460,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1560 27),Z5379,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 Z2558 34),Z6514,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3337,(R Z7126 u7 7),Z3337,Z3337⟩⟩,⟨⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1877 37),Z5494,(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨(R Z2774 u56 56),(R Z6760 u4 4),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3649,(R Z7497 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4060,Z7848,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨Z2226,Z5746,Z2226,Z2226⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6901 u6 6),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z593,Z4290,Z593,Z593⟩,⟨Z1505,Z5212,Z1505,Z1505⟩,⟨Z2403,(R (R Z6050 u6 6) u85 85),Z2403,Z2403⟩,⟨Z3211,(R Z7030 u6 6),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z784 16),Z4528,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1598 91),Z5415,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z6658,Z2616,Z2616⟩,⟨Z3456,(R Z7160 u7 7),Z3456,Z3456⟩⟩,⟨⟨Z1025,Z4935,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z5529,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z6795 u4 4),Z2806,Z2806⟩,⟨Z3729,Z7560,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z7714 u108 108),(R u65 Z23 65)⟩,⟨Z1104,Z4980,Z1104,Z1104⟩,⟨(R u101 Z1995 101),Z5566,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6834 u4 4),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),Z5129,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z5799,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R Z6930 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨Z1528,Z5325,Z1528,Z1528⟩,⟨Z2436,(R Z6100 u6 6),Z2436,Z2436⟩,⟨Z3276,(R Z7064 u7 7),Z3276,Z3276⟩⟩,⟨⟨Z898,Z4594,Z898,Z898⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5453,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u120 Z2674 120),(R (R Z6722 u4 4) u6 6),(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3566,Z7245,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7780 u108 108),(R u65 Z64 65)⟩,⟨Z1193,Z5024,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z5606,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z6867 u4 4) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z497,Z4188,Z497,Z497⟩,⟨(R u27 Z1402 27),Z5156,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,Z5850,Z2342,Z2342⟩,⟨Z3173,(R (R Z6967 u6 6) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z706,Z4412,Z706,Z706⟩,⟨Z1545,Z5361,Z1545,Z1545⟩,⟨(R u57 Z2499 57),(R Z6350 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3303,(R (R Z7101 u7 7) u85 85),Z3303,Z3303⟩⟩,⟨⟨Z926,Z4650,Z926,Z926⟩,⟨(R u34 Z1820 34),Z5475,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u37 Z2703 37),(R (R Z6744 u4 4) u7 7),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3602,(R (R Z7325 u85 85) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z175,Z3876,(R Z7830 u108 108),Z175⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5079,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2175,Z5720,Z2175,Z2175⟩,⟨(R u121 Z2974 121),(R (R Z6885 u6 6) u7 7),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4248,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1470,Z5182,Z1470,Z1470⟩,⟨Z2374,(R Z5994 u4 4),Z2374,Z2374⟩,⟨Z3199,(R (R Z7017 u6 6) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z766,Z4476,Z766,Z766⟩,⟨(R u27 Z1570 27),Z5384,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,Z6526,Z2580,Z2580⟩,⟨Z3413,(R Z7140 u7 7),Z3413,Z3413⟩⟩,⟨⟨(R u91 Z971 91),Z4704,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5506,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z2778,(R Z6765 u4 4),Z2778,Z2778⟩,⟨Z3668,Z7518,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4084,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1352,Z5099,Z1352,Z1352⟩,⟨Z2230,Z5753,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6908 u6 6),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4308,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1509,Z5219,Z1509,Z1509⟩,⟨Z2411,(R Z6060 u6 6),Z2411,Z2411⟩,⟨Z3234,(R Z7036 u6 6),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z789 16),Z4542,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5424,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2644,Z6676,Z2644,Z2644⟩,⟨Z3489,(R Z7164 u7 7),Z3489,Z3489⟩⟩,⟨⟨(R Z1036 u88 88),Z4941,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5539,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u120 Z2833 120),(R Z6801 u4 4),(R u120 Z2833 120),(R u120 Z2833 120)⟩,⟨Z3746,Z7565,Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R (R Z7598 u85 85) u108 108),(R u1 Z4 1)⟩,⟨Z1044,Z4946,Z1044,Z1044⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5546,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2840 120),(R (R Z6807 u4 4) u85 85),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z298,Z4104,Z298,Z298⟩,⟨Z1357,Z5106,Z1357,Z1357⟩,⟨Z2236,Z5771,Z2236,Z2236⟩,⟨Z3073,(R Z6914 u6 6),Z3073,Z3073⟩⟩,⟨⟨Z640,Z4324,Z640,Z640⟩,⟨Z1514,Z5278,Z1514,Z1514⟩,⟨Z2420,(R Z6078 u6 6),Z2420,Z2420⟩,⟨Z3259,(R Z7044 u7 7),Z3259,Z3259⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4552,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1655 u80 80),Z5432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2650,Z6690,Z2650,Z2650⟩,⟨Z3515,(R Z7169 u7 7),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7721,(R u65 Z30 65)⟩,⟨Z1139,Z5003,Z1139,Z1139⟩,⟨(R u101 Z2000 101),Z5574,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),(R (R Z6849 u4 4) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨(R u91 Z1391 91),Z5138,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),Z5816,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),(R (R Z6952 u6 6) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z678,Z4380,Z678,Z678⟩,⟨Z1534,Z5330,Z1534,Z1534⟩,⟨(R u16 Z2445 16),(R (R Z6142 u7 7) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R Z3290 u56 56),(R Z7084 u7 7),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z909,Z4614,Z909,Z909⟩,⟨(R Z1787 u33 33),Z5458,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u120 Z2684 120),(R (R Z6728 u4 4) u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3575,(R Z7275 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3859,(R Z7818 u108 108),(R u1 Z103 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5036,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u34 Z2132 34),Z5661,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u57 Z2947 57),(R Z6872 u4 4),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,Z4212,Z504,Z504⟩,⟨(R u91 Z1423 91),Z5163,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2352,Z5872,Z2352,Z2352⟩,⟨Z3183,(R Z6986 u6 6),Z3183,Z3183⟩⟩,⟨⟨Z717,Z4432,Z717,Z717⟩,⟨Z1550,Z5367,Z1550,Z1550⟩,⟨(R u121 Z2529 121),Z6390,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u120 Z3308 120),(R (R Z7106 u7 7) u85 85),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z932,Z4668,Z932,Z932⟩,⟨(R u104 Z1851 104),Z5482,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2732 101),(R Z6750 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3633,Z7352,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z187,Z3883,Z7837,Z187⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z5729,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z6894 u6 6) u7 7) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),Z5192,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2380,(R Z6018 u4 4),Z2380,Z2380⟩,⟨Z3204,(R Z7022 u6 6),Z3204,Z3204⟩⟩,⟨⟨(R Z773 u80 80),Z4496,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1585 91),Z5397,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u98 98),Z6594,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3437,(R (R Z7152 u7 7) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u91 Z982 91),Z4728,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1893 101),Z5512,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2784,(R Z6773 u4 4),Z2784,Z2784⟩,⟨Z3719,(R Z7546 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z7620 u85 85),(R u1 Z9 1)⟩,⟨Z1067,Z4953,Z1067,Z1067⟩,⟨(R u37 Z1969 37),Z5551,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2886 120),(R (R Z6814 u4 4) u85 85),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R Z349 u72 72),Z4126,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1378 91),Z5113,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z5781,Z2240,Z2240⟩,⟨Z3077,(R Z6921 u6 6),Z3077,Z3077⟩⟩,⟨⟨Z647,Z4342,Z647,Z647⟩,⟨Z1518,Z5300,Z1518,Z1518⟩,⟨Z2429,(R Z6088 u6 6),Z2429,Z2429⟩,⟨Z3264,(R Z7049 u7 7),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z859 65),Z4568,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5444,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2657,Z6706,Z2657,Z2657⟩,⟨Z3522,(R Z7181 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7726,(R u65 Z34 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5010,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5579,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2935 121),(R Z6853 u4 4),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z482,Z4168,Z482,Z482⟩,⟨(R u27 Z1395 27),Z5146,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z5821,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R Z6956 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4392,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1538,Z5335,Z1538,Z1538⟩,⟨(R u16 Z2454 16),(R Z6162 u7 7),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3294,(R Z7090 u7 7),Z3294,Z3294⟩⟩,⟨⟨Z914,Z4624,Z914,Z914⟩,⟨Z1801,Z5464,Z1801,Z1801⟩,⟨Z2688,(R (R Z6732 u4 4) u7 7),Z2688,Z2688⟩,⟨Z3589,Z7286,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R Z7823 u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z1206 24),Z5065,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5696,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2951 57),(R Z6878 u4 4),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,Z4224,Z509,Z509⟩,⟨(R u91 Z1427 91),Z5172,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,(R (R Z5955 u4 4) u6 6),Z2359,Z2359⟩,⟨Z3192,(R Z6991 u6 6),Z3192,Z3192⟩⟩,⟨⟨(R Z721 u80 80),Z4446,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1554 27),Z5372,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2553 34),(R Z6434 u85 85),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3318,(R Z7123 u7 7),Z3318,Z3318⟩⟩,⟨⟨Z936,Z4682,Z936,Z936⟩,⟨(R u37 Z1873 37),Z5491,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2748 u85 85),(R (R Z6757 u4 4) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3642,Z7394,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z191,Z4052,Z7844,Z191⟩,⟨Z1330,Z5090,Z1330,Z1330⟩,⟨Z2222,Z5737,Z2222,Z2222⟩,⟨Z2998,(R (R Z6898 u6 6) u7 7),Z2998,Z2998⟩⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨Z1502,Z5205,Z1502,Z1502⟩,⟨Z2389,(R Z6046 u6 6),Z2389,Z2389⟩,⟨Z3208,(R Z7026 u6 6),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4516,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R Z6638 u108 108),Z2594,Z2594⟩,⟨Z3446,(R (R Z7156 u7 7) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z1013 u4 4),Z4910,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1897 101),Z5523,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2793 120),(R Z6777 u4 4),(R u120 Z2793 120),(R u120 Z2793 120)⟩,⟨Z3725,(R Z7551 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7702,(R u65 Z20 65)⟩,⟨(R u24 Z1097 24),Z4959,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5557,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z6830 u4 4),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4136,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1382 91),Z5125,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2245,Z5793,Z2245,Z2245⟩,⟨(R Z3102 u108 108),(R Z6927 u6 6),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z668,Z4352,Z668,Z668⟩,⟨Z1524,Z5320,Z1524,Z1524⟩,⟨Z2433,(R Z6097 u6 6),Z2433,Z2433⟩,⟨Z3270,(R Z7057 u7 7),Z3270,Z3270⟩⟩,⟨⟨Z883,Z4584,Z883,Z883⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5448,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2667,(R (R Z6717 u4 4) u6 6),Z2667,Z2667⟩,⟨Z3551,(R Z7226 u85 85),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3823,(R Z7777 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1147 u88 88),Z5021,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2086 u33 33),Z5599,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2939 121),(R (R Z6864 u4 4) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z488,Z4180,Z488,Z488⟩,⟨(R u27 Z1399 27),Z5152,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨Z3158,(R (R (R Z6964 u6 6) u85 85) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z703,Z4402,Z703,Z703⟩,⟨Z1542,Z5341,Z1542,Z1542⟩,⟨(R u104 Z2475 104),(R Z6206 u108 108),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3300,(R Z7094 u7 7),Z3300,Z3300⟩⟩,⟨⟨Z922,Z4644,Z922,Z922⟩,⟨Z1814,Z5472,Z1814,Z1814⟩,⟨Z2693,(R (R (R Z6741 u4 4) u7 7) u108 108),Z2693,Z2693⟩,⟨Z3596,(R Z7313 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R Z7827 u108 108),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5074,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2168 u98 98),Z5716,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2955 57),(R Z6882 u4 4),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4232,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨Z2367,(R Z5966 u4 4),Z2367,Z2367⟩,⟨Z3196,(R Z7006 u6 6),Z3196,Z3196⟩⟩,⟨⟨Z761,Z4464,Z761,Z761⟩,⟨(R u27 Z1564 27),Z5380,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2560 34),Z6516,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3339,(R Z7127 u7 7),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z964 91),Z4690,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),Z5496,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2775 u56 56),(R Z6761 u4 4),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3661,(R Z7500 u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4068,Z7850,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1345,Z5095,Z1345,Z1345⟩,⟨Z2227,Z5750,Z2227,Z2227⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6903 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z605,Z4292,Z605,Z605⟩,⟨Z1506,Z5213,Z1506,Z1506⟩,⟨Z2404,(R (R Z6051 u6 6) u85 85),Z2404,Z2404⟩,⟨Z3219,(R Z7031 u6 6),Z3219,Z3219⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4530,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨Z2626,Z6662,Z2626,Z2626⟩,⟨Z3469,(R Z7161 u7 7),Z3469,Z3469⟩⟩,⟨⟨Z1029,Z4937,Z1029,Z1029⟩,⟨(R u101 Z1902 101),Z5532,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,(R Z6797 u4 4),Z2824,Z2824⟩,⟨Z3742,Z7561,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7715 u108 108),(R u65 Z25 65)⟩,⟨(R u24 Z1106 24),Z4983,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1996 101),Z5567,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z6835 u4 4),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z5132,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z5800,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z6931 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4364,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1529,Z5326,Z1529,Z1529⟩,⟨Z2438,(R Z6114 u7 7),Z2438,Z2438⟩,⟨Z3277,(R Z7065 u7 7),Z3277,Z3277⟩⟩,⟨⟨Z901,Z4596,Z901,Z901⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5454,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2676,(R (R (R Z6724 u4 4) u6 6) u108 108),Z2676,Z2676⟩,⟨Z3568,Z7247,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R Z7781 u108 108),(R u65 Z66 65)⟩,⟨Z1194,Z5026,Z1194,Z1194⟩,⟨Z2112,Z5625,Z2112,Z2112⟩,⟨(R u121 Z2943 121),(R (R Z6868 u4 4) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z498,Z4192,Z498,Z498⟩,⟨(R u27 Z1403 27),Z5157,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z5851,Z2345,Z2345⟩,⟨Z3174,(R (R Z6968 u6 6) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z707,Z4414,Z707,Z707⟩,⟨Z1546,Z5363,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z6358,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3304 120),(R (R Z7102 u7 7) u85 85),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z927,Z4652,Z927,Z927⟩,⟨(R u34 Z1821 34),Z5478,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u37 Z2708 37),(R (R Z6745 u4 4) u7 7),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3603,(R Z7330 u85 85),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z176,Z3879,(R Z7831 u108 108),Z176⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5081,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2193,Z5722,Z2193,Z2193⟩,⟨(R u121 Z2975 121),(R (R Z6887 u6 6) u7 7),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4250,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,Z5184,Z1483,Z1483⟩,⟨Z2376,(R (R Z6002 u4 4) u108 108),Z2376,Z2376⟩,⟨Z3200,(R (R Z7018 u6 6) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z768,Z4480,Z768,Z768⟩,⟨(R u27 Z1571 27),Z5387,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2582,Z6530,Z2582,Z2582⟩,⟨Z3415,(R Z7141 u7 7),Z3415,Z3415⟩⟩,⟨⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1889 101),Z5507,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2779 u56 56),(R (R Z6766 u4 4) u85 85),(R Z2779 u56 56),(R Z2779 u56 56)⟩,⟨Z3670,(R Z7532 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4088,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨Z2231,Z5754,Z2231,Z2231⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6910 u6 6) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4312,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1510,Z5220,Z1510,Z1510⟩,⟨Z2412,(R Z6066 u6 6),Z2412,Z2412⟩,⟨Z3237,(R Z7037 u7 7),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4544,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1636,Z5425,Z1636,Z1636⟩,⟨Z2645,Z6680,Z2645,Z2645⟩,⟨Z3491,(R Z7165 u7 7),Z3491,Z3491⟩⟩,⟨⟨(R Z1037 u88 88),Z4942,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5540,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u120 Z2834 120),(R Z6802 u4 4),(R u120 Z2834 120),(R u120 Z2834 120)⟩,⟨Z3747,Z7566,Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R (R Z7612 u85 85) u108 108),(R u1 Z5 1)⟩,⟨Z1063,Z4949,Z1063,Z1063⟩,⟨(R u101 Z1939 101),Z5548,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2841 120),(R (R (R Z6811 u4 4) u85 85) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,⟨Z1358,Z5108,Z1358,Z1358⟩,⟨Z2237,Z5774,Z2237,Z2237⟩,⟨Z3074,(R Z6916 u6 6),Z3074,Z3074⟩⟩,⟨⟨Z642,Z4328,Z642,Z642⟩,⟨Z1515,Z5279,Z1515,Z1515⟩,⟨Z2421,(R Z6080 u6 6),Z2421,Z2421⟩,⟨Z3260,(R (R Z7046 u7 7) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z800 16),Z4556,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5436,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2651,Z6698,Z2651,Z2651⟩,⟨Z3517,(R Z7170 u7 7),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,Z7722,(R u65 Z31 65)⟩,⟨Z1140,Z5004,Z1140,Z1140⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5575,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2932 121),(R Z6850 u4 4),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z475,Z4162,Z475,Z475⟩,⟨(R u91 Z1392 91),Z5139,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),Z5817,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R Z6953 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z681,Z4382,Z681,Z681⟩,⟨Z1535,Z5331,Z1535,Z1535⟩,⟨Z2447,(R Z6146 u7 7),Z2447,Z2447⟩,⟨Z3291,(R Z7086 u7 7),Z3291,Z3291⟩⟩,⟨⟨Z910,Z4616,Z910,Z910⟩,⟨(R Z1788 u33 33),Z5461,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u120 Z2685 120),(R (R Z6729 u4 4) u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3577,(R Z7277 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R Z7819 u108 108),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z5039,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u34 Z2135 34),Z5673,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2948 57),(R Z6873 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4216,Z506,Z506⟩,⟨(R u91 Z1424 91),Z5164,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2353,(R Z5878 u6 6),Z2353,Z2353⟩,⟨Z3184,(R Z6987 u6 6),Z3184,Z3184⟩⟩,⟨⟨(R Z718 u80 80),Z4436,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1551,Z5368,Z1551,Z1551⟩,⟨(R u121 Z2532 121),Z6394,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3309,(R Z7119 u7 7),Z3309,Z3309⟩⟩,⟨⟨Z933,Z4670,Z933,Z933⟩,⟨Z1854,Z5485,Z1854,Z1854⟩,⟨(R u101 Z2734 101),(R (R Z6751 u4 4) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3635,(R Z7379 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3888,Z7839,(R Z188 u72 72)⟩,⟨Z1307,Z5087,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z5733,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z6895 u6 6) u7 7),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4268,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1499 u85 85),Z5193,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2381,(R Z6022 u4 4),Z2381,Z2381⟩,⟨Z3205,(R Z7023 u6 6),Z3205,Z3205⟩⟩,⟨⟨(R Z774 u80 80),Z4504,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1586 91),Z5400,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),(R Z6629 u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3441,(R (R Z7153 u7 7) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z985,Z4730,Z985,Z985⟩,⟨(R u101 Z1894 101),Z5515,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2788,(R Z6774 u4 4),Z2788,Z2788⟩,⟨Z3721,(R Z7548 u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R Z7622 u85 85),(R u1 Z10 1)⟩,⟨Z1068,Z4955,Z1068,Z1068⟩,⟨(R u37 Z1970 37),Z5552,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2887 120),(R (R Z6815 u4 4) u85 85),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z350 u72 72),Z4128,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1379 91),Z5114,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2242,Z5782,Z2242,Z2242⟩,⟨(R Z3099 u108 108),(R Z6923 u6 6),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z648,Z4344,Z648,Z648⟩,⟨Z1519,Z5315,Z1519,Z1519⟩,⟨Z2430,(R Z6090 u6 6),Z2430,Z2430⟩,⟨Z3265,(R Z7050 u7 7),Z3265,Z3265⟩⟩,⟨⟨(R u65 Z866 65),Z4572,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5445,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2661,(R (R (R Z6713 u4 4) u6 6) u7 7),Z2661,Z2661⟩,⟨Z3524,(R Z7208 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3820,Z7727,Z35⟩,⟨(R (R Z1144 u85 85) u88 88),Z5012,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5580,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2936 121),(R Z6854 u4 4),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z483,Z4170,Z483,Z483⟩,⟨(R u27 Z1396 27),Z5147,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z5822,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),(R Z6958 u6 6),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z690,Z4396,Z690,Z690⟩,⟨Z1539,Z5337,Z1539,Z1539⟩,⟨(R Z2456 u40 40),(R Z6164 u7 7),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨(R u120 Z3295 120),(R Z7091 u7 7),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z918,Z4628,Z918,Z918⟩,⟨Z1811,Z5465,Z1811,Z1811⟩,⟨(R u120 Z2690 120),(R (R Z6734 u4 4) u7 7),(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3591,Z7289,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7824 u108 108),(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5066,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5708,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),(R Z6879 u4 4),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z510,Z4226,Z510,Z510⟩,⟨(R u91 Z1428 91),Z5175,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,(R (R Z5956 u4 4) u6 6),Z2361,Z2361⟩,⟨Z3193,(R (R Z7002 u6 6) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z723 u80 80),Z4448,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1558 27),Z5376,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,(R Z6438 u85 85),Z2554,Z2554⟩,⟨Z3322,(R Z7124 u7 7),Z3322,Z3322⟩⟩,⟨⟨(R u27 Z941 27),Z4684,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1875 37),Z5492,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2753,(R Z6758 u4 4),Z2753,Z2753⟩,⟨Z3644,Z7396,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4056,Z7845,(R Z192 u72 72)⟩,⟨Z1331,Z5091,Z1331,Z1331⟩,⟨Z2224,Z5741,Z2224,Z2224⟩,⟨Z2999,(R (R Z6899 u6 6) u7 7),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z578 16),Z4284,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1503,Z5206,Z1503,Z1503⟩,⟨Z2392,(R Z6048 u6 6),Z2392,Z2392⟩,⟨Z3209,(R Z7027 u6 6),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z780 16),Z4520,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1596 91),Z5405,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2598,(R Z6640 u108 108),Z2598,Z2598⟩,⟨Z3447,(R (R Z7157 u7 7) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z1018,Z4911,Z1018,Z1018⟩,⟨(R u101 Z1898 101),Z5526,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2794 120),(R Z6778 u4 4),(R u120 Z2794 120),(R u120 Z2794 120)⟩,⟨Z3726,Z7553,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z7704,(R u65 Z21 65)⟩,⟨(R u24 Z1099 24),Z4963,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5558,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2896 120),(R (R Z6832 u4 4) u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z5127,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2249,Z5796,Z2249,Z2249⟩,⟨(R Z3103 u108 108),(R Z6928 u6 6),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z669,Z4358,Z669,Z669⟩,⟨Z1526,Z5321,Z1526,Z1526⟩,⟨Z2434,(R Z6098 u6 6),Z2434,Z2434⟩,⟨Z3271,(R (R Z7061 u7 7) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z894,Z4588,Z894,Z894⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5449,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R Z2670 u56 56),(R (R (R Z6718 u4 4) u6 6) u85 85),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3563,(R Z7241 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R Z7778 u108 108),(R u65 Z62 65)⟩,⟨Z1148,Z5022,Z1148,Z1148⟩,⟨(R u121 Z2093 121),Z5600,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R (R Z6865 u4 4) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z489,Z4182,Z489,Z489⟩,⟨(R u27 Z1400 27),Z5154,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2335,Z5842,Z2335,Z2335⟩,⟨Z3170,(R (R Z6965 u6 6) u85 85),Z3170,Z3170⟩⟩,⟨⟨Z704,Z4404,Z704,Z704⟩,⟨Z1543,Z5352,Z1543,Z1543⟩,⟨(R (R Z2484 u80 80) u108 108),Z6210,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R u120 Z3301 120),(R (R Z7096 u7 7) u85 85),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z924,Z4646,Z924,Z924⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨Z2697,(R (R Z6742 u4 4) u7 7),Z2697,Z2697⟩,⟨Z3598,Z7316,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R Z7828 u108 108),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5076,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5718,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2956 57),(R Z6883 u4 4),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4236,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1455,Z5180,Z1455,Z1455⟩,⟨Z2368,(R Z5974 u4 4),Z2368,Z2368⟩,⟨Z3197,(R Z7008 u6 6),Z3197,Z3197⟩⟩,⟨⟨Z764,Z4468,Z764,Z764⟩,⟨(R u27 Z1565 27),Z5382,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2563,Z6522,Z2563,Z2563⟩,⟨Z3341,(R (R Z7138 u7 7) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z967 91),Z4692,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),Z5497,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2776 u56 56),(R Z6762 u4 4),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3663,Z7516,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4072,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1350,Z5096,Z1350,Z1350⟩,⟨Z2228,Z5751,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6904 u6 6) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4296,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1507,Z5214,Z1507,Z1507⟩,⟨Z2406,(R (R Z6052 u6 6) u85 85),Z2406,Z2406⟩,⟨Z3232,(R Z7033 u6 6),Z3232,Z3232⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4532,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5421,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2641,Z6664,Z2641,Z2641⟩,⟨Z3471,(R Z7162 u7 7),Z3471,Z3471⟩⟩,⟨⟨Z1030,Z4938,Z1030,Z1030⟩,⟨(R u101 Z1903 101),Z5536,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),(R (R Z6799 u4 4) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3743,Z7562,Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R Z7717 u108 108),(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),Z4984,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1997 101),Z5569,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6836 u4 4),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,⟨(R u91 Z1388 91),Z5133,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z5801,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),(R (R Z6946 u6 6) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4368,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1530,Z5327,Z1530,Z1530⟩,⟨(R u16 Z2439 16),(R (R Z6118 u7 7) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3280,(R Z7066 u7 7),Z3280,Z3280⟩⟩,⟨⟨Z904,Z4600,Z904,Z904⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u120 Z2678 120),(R (R Z6725 u4 4) u6 6),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3570,(R Z7258 u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,Z7784,(R u65 Z67 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5029,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2117,Z5641,Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R Z6869 u4 4),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z499,Z4196,Z499,Z499⟩,⟨(R u27 Z1404 27),Z5158,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z5852,Z2348,Z2348⟩,⟨Z3178,(R (R Z6970 u6 6) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨Z1547,Z5364,Z1547,Z1547⟩,⟨(R u121 Z2519 121),(R Z6374 u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3305 120),(R (R Z7103 u7 7) u85 85),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z929,Z4656,Z929,Z929⟩,⟨Z1826,Z5479,Z1826,Z1826⟩,⟨(R u37 Z2710 37),(R (R Z6746 u4 4) u7 7),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3613,(R Z7331 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z177,Z3880,(R Z7832 u108 108),Z177⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5082,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2194,Z5723,Z2194,Z2194⟩,⟨(R u121 Z2976 121),(R (R (R Z6888 u6 6) u7 7) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4252,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1494 u85 85),Z5185,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2377,(R Z6006 u4 4),Z2377,Z2377⟩,⟨Z3201,(R (R Z7019 u6 6) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z770,Z4488,Z770,Z770⟩,⟨(R u27 Z1572 27),Z5388,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,Z6532,Z2585,Z2585⟩,⟨Z3417,(R Z7142 u7 7),Z3417,Z3417⟩⟩,⟨⟨(R u91 Z977 91),Z4722,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1890 101),Z5508,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2780 120),(R Z6768 u4 4),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3697,Z7535,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4092,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,Z5101,Z1354,Z1354⟩,⟨Z2232,Z5758,Z2232,Z2232⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6911 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4316,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1511,Z5221,Z1511,Z1511⟩,⟨Z2414,(R Z6068 u6 6),Z2414,Z2414⟩,⟨Z3247,(R Z7039 u7 7),Z3247,Z3247⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4546,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1645,Z5426,Z1645,Z1645⟩,⟨Z2646,Z6684,Z2646,Z2646⟩,⟨Z3495,(R Z7166 u7 7),Z3495,Z3495⟩⟩,⟨⟨(R Z1038 u88 88),Z4943,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1913 37),Z5541,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2836 120),(R Z6803 u4 4),(R u120 Z2836 120),(R u120 Z2836 120)⟩,⟨Z3749,(R Z7582 u85 85),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R (R Z7614 u85 85) u108 108),(R u1 Z6 1)⟩,⟨Z1065,Z4950,Z1065,Z1065⟩,⟨(R u101 Z1940 101),Z5549,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2850,(R (R Z6812 u4 4) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R Z347 u72 72),Z4116,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1372 27),Z5109,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2238,Z5776,Z2238,Z2238⟩,⟨Z3075,(R Z6918 u6 6),Z3075,Z3075⟩⟩,⟨⟨Z643,Z4332,Z643,Z643⟩,⟨Z1516,Z5282,Z1516,Z1516⟩,⟨Z2424,(R Z6084 u6 6),Z2424,Z2424⟩,⟨Z3262,(R Z7047 u7 7),Z3262,Z3262⟩⟩,⟨⟨Z830,Z4560,Z830,Z830⟩,⟨(R (R Z1657 u80 80) u88 88),Z5441,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2655,Z6702,Z2655,Z2655⟩,⟨Z3519,(R Z7171 u7 7),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7723,(R u65 Z32 65)⟩,⟨Z1141,Z5005,Z1141,Z1141⟩,⟨(R u104 Z2048 104),Z5576,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2933 121),(R Z6851 u4 4),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z478,Z4164,Z478,Z478⟩,⟨(R u91 Z1393 91),Z5141,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z5818,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),(R Z6954 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4384,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1536,Z5333,Z1536,Z1536⟩,⟨(R u16 Z2448 16),(R Z6154 u7 7),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R u120 Z3292 120),(R (R Z7088 u7 7) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z911,Z4620,Z911,Z911⟩,⟨Z1799,Z5462,Z1799,Z1799⟩,⟨(R u120 Z2686 120),(R (R Z6730 u4 4) u6 6),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3578,Z7280,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R Z7820 u108 108),(R u65 Z115 65)⟩,⟨(R u24 Z1202 24),Z5057,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2150,Z5678,Z2150,Z2150⟩,⟨(R u57 Z2949 57),(R Z6875 u4 4),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,Z4220,Z507,Z507⟩,⟨(R u91 Z1425 91),Z5165,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2354,(R (R Z5953 u4 4) u6 6),Z2354,Z2354⟩,⟨Z3187,(R Z6988 u6 6),Z3187,Z3187⟩⟩,⟨⟨(R Z719 u80 80),Z4440,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1552,Z5370,Z1552,Z1552⟩,⟨Z2537,Z6398,Z2537,Z2537⟩,⟨(R u120 Z3310 120),(R (R Z7121 u7 7) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z934,Z4672,Z934,Z934⟩,⟨(R u104 Z1863 104),Z5487,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 Z2738 101),(R Z6753 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3637,(R Z7380 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3890,Z7841,(R Z189 u72 72)⟩,⟨Z1324,Z5088,Z1324,Z1324⟩,⟨(R Z2220 u108 108),Z5735,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2981 121),(R (R Z6896 u6 6) u7 7),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,Z5194,Z1500,Z1500⟩,⟨Z2382,(R Z6026 u4 4),Z2382,Z2382⟩,⟨Z3206,(R Z7024 u6 6),Z3206,Z3206⟩⟩,⟨⟨(R Z775 u80 80),Z4506,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1590 91),Z5401,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u98 98),(R Z6630 u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3443,(R (R Z7154 u7 7) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R u101 Z1895 101),Z5516,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2790 120),(R Z6775 u4 4),(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3722,(R Z7549 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z7626 u85 85),(R u1 Z15 1)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R u37 Z1972 37),Z5553,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6816 u4 4) u85 85),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z352,Z4130,Z352,Z352⟩,⟨(R u91 Z1380 91),Z5115,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2243,Z5786,Z2243,Z2243⟩,⟨Z3100,(R (R Z6925 u6 6) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z665,Z4346,Z665,Z665⟩,⟨Z1520,Z5316,Z1520,Z1520⟩,⟨Z2431,(R Z6092 u6 6),Z2431,Z2431⟩,⟨Z3267,(R Z7051 u7 7),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z872 65),Z4578,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5446,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2662,(R (R Z6714 u4 4) u6 6),Z2662,Z2662⟩,⟨Z3525,Z7211,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,Z7728,(R u1 Z43 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5015,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5587,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2937 121),(R Z6855 u4 4),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z485,Z4172,Z485,Z485⟩,⟨(R u27 Z1397 27),Z5148,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z5829,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),(R (R Z6960 u6 6) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z696 u6 6),Z4398,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1540,Z5338,Z1540,Z1540⟩,⟨(R u104 Z2463 104),(R Z6166 u7 7),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u120 Z3298 120),(R Z7092 u7 7),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z920,Z4632,Z920,Z920⟩,⟨Z1812,Z5467,Z1812,Z1812⟩,⟨(R u120 Z2691 120),(R (R (R Z6735 u4 4) u7 7) u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3593,Z7291,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R Z7825 u108 108),(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5072,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2166 u108 108),Z5712,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2953 57),(R Z6880 u4 4),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,Z4228,Z511,Z511⟩,⟨(R u91 Z1429 91),Z5176,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R (R Z5958 u4 4) u7 7),Z2362,Z2362⟩,⟨Z3194,(R Z7003 u6 6),Z3194,Z3194⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨(R u27 Z1559 27),Z5377,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 Z2557 34),(R Z6446 u85 85),(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3326,(R Z7125 u7 7),Z3326,Z3326⟩⟩,⟨⟨(R u27 Z945 27),Z4686,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1876 37),Z5493,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2771,(R Z6759 u4 4),Z2771,Z2771⟩,⟨Z3645,(R Z7495 u85 85),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4058,Z7847,(R Z193 u72 72)⟩,⟨Z1332,Z5092,Z1332,Z1332⟩,⟨Z2225,Z5742,Z2225,Z2225⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6900 u6 6) u7 7),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z589 u4 4),Z4288,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1504,Z5207,Z1504,Z1504⟩,⟨Z2401,(R (R Z6049 u6 6) u85 85),Z2401,Z2401⟩,⟨Z3210,(R Z7028 u6 6),Z3210,Z3210⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4524,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u91 Z1597 91),Z5409,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,(R Z6652 u108 108),Z2600,Z2600⟩,⟨Z3449,(R Z7159 u7 7),Z3449,Z3449⟩⟩,⟨⟨Z1019,Z4912,Z1019,Z1019⟩,⟨(R u101 Z1899 101),Z5527,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2804,(R (R Z6793 u4 4) u85 85),Z2804,Z2804⟩,⟨Z3727,Z7557,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R Z7713 u108 108),(R u65 Z22 65)⟩,⟨Z1102,Z4965,Z1102,Z1102⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5563,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6833 u4 4),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),Z5128,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z5797,Z2276,Z2276⟩,⟨Z3105,(R Z6929 u6 6),Z3105,Z3105⟩⟩,⟨⟨Z670,Z4360,Z670,Z670⟩,⟨Z1527,Z5324,Z1527,Z1527⟩,⟨Z2435,(R Z6099 u6 6),Z2435,Z2435⟩,⟨Z3274,(R Z7063 u7 7),Z3274,Z3274⟩⟩,⟨⟨Z896,Z4592,Z896,Z896⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5452,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2673 u56 56),(R (R Z6720 u4 4) u6 6),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3564,Z7243,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R Z7779 u108 108),(R u65 Z63 65)⟩,⟨(R u24 Z1152 24),Z5023,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u121 Z2102 121),Z5602,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R (R Z6866 u4 4) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z496,Z4184,Z496,Z496⟩,⟨(R u27 Z1401 27),Z5155,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z5844,Z2341,Z2341⟩,⟨Z3172,(R (R Z6966 u6 6) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨Z1544,Z5360,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6292,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3302,(R (R (R Z7100 u7 7) u85 85) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z925,Z4648,Z925,Z925⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨Z2700,(R (R Z6743 u4 4) u7 7),Z2700,Z2700⟩,⟨Z3601,Z7319,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z139,Z3875,(R Z7829 u108 108),Z139⟩,⟨(R (R u24 Z1223 24) u56 56),Z5078,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2170,Z5719,Z2170,Z2170⟩,⟨(R u121 Z2973 121),(R (R Z6884 u6 6) u7 7),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4244,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1469,Z5181,Z1469,Z1469⟩,⟨Z2371,(R (R Z5978 u4 4) u85 85),Z2371,Z2371⟩,⟨Z3198,(R (R Z7016 u6 6) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z765,Z4472,Z765,Z765⟩,⟨(R u27 Z1566 27),Z5383,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,Z6524,Z2574,Z2574⟩,⟨Z3412,(R Z7139 u7 7),Z3412,Z3412⟩⟩,⟨⟨(R u91 Z970 91),Z4700,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1885 37),Z5498,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2777 u56 56),(R Z6763 u4 4),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3666,Z7517,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4080,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1351,Z5097,Z1351,Z1351⟩,⟨Z2229,Z5752,Z2229,Z2229⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6906 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4304,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1508,Z5215,Z1508,Z1508⟩,⟨Z2407,(R Z6058 u6 6),Z2407,Z2407⟩,⟨Z3233,(R Z7035 u6 6),Z3233,Z3233⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4536,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u24 Z1621 24),Z5422,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2642,Z6672,Z2642,Z2642⟩,⟨Z3488,(R Z7163 u7 7),Z3488,Z3488⟩⟩,⟨⟨Z1031,Z4940,Z1031,Z1031⟩,⟨(R u101 Z1904 101),Z5537,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2830 u56 56),(R Z6800 u4 4),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3745,Z7563,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,Z7718,(R u65 Z27 65)⟩,⟨(R u24 Z1110 24),Z4991,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1998 101),Z5570,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R Z6837 u4 4),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,⟨(R u91 Z1389 91),Z5135,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),Z5805,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),(R Z6948 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4372,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1531,Z5328,Z1531,Z1531⟩,⟨Z2441,(R Z6126 u7 7),Z2441,Z2441⟩,⟨Z3283,(R Z7067 u7 7),Z3283,Z3283⟩⟩,⟨⟨Z906,Z4604,Z906,Z906⟩,⟨Z1773,Z5456,Z1773,Z1773⟩,⟨(R u120 Z2679 120),(R (R Z6726 u4 4) u6 6),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3572,(R Z7272 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7790,(R u65 Z69 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5033,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u34 Z2128 34),Z5653,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨(R u121 Z2945 121),(R Z6870 u4 4),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z500,Z4204,Z500,Z500⟩,⟨(R u91 Z1421 91),Z5159,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2350,Z5854,Z2350,Z2350⟩,⟨Z3180,(R Z6983 u6 6),Z3180,Z3180⟩⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨Z1548,Z5365,Z1548,Z1548⟩,⟨(R u121 Z2523 121),Z6378,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3306,(R (R Z7104 u7 7) u85 85),Z3306,Z3306⟩⟩,⟨⟨Z930,Z4664,Z930,Z930⟩,⟨(R u34 Z1832 34),Z5480,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u37 Z2716 37),(R (R Z6747 u4 4) u7 7),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3620,Z7348,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z181,Z3881,Z7834,Z181⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5083,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2195,Z5724,Z2195,Z2195⟩,⟨(R u121 Z2977 121),(R (R Z6890 u6 6) u7 7),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z5190,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2378,(R Z6014 u4 4),Z2378,Z2378⟩,⟨Z3202,(R (R Z7020 u6 6) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R Z771 u80 80),Z4490,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1580 91),Z5390,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),(R Z6576 u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3418,(R Z7143 u7 7),Z3418,Z3418⟩⟩,⟨⟨(R u91 Z979 91),Z4724,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),Z5510,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2781 120),(R Z6770 u4 4),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3716,Z7537,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4096,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨Z2233,Z5765,Z2233,Z2233⟩,⟨Z3052,(R Z6912 u6 6),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4320,Z618,Z618⟩,⟨Z1512,Z5266,Z1512,Z1512⟩,⟨Z2415,(R (R Z6074 u6 6) u108 108),Z2415,Z2415⟩,⟨Z3257,(R (R Z7040 u7 7) u85 85),Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4548,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5428,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2647,Z6686,Z2647,Z2647⟩,⟨Z3496,(R Z7167 u7 7),Z3496,Z3496⟩⟩,⟨⟨(R Z1040 u88 88),Z4944,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5544,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u120 Z2837 120),(R Z6804 u4 4),(R u120 Z2837 120),(R u120 Z2837 120)⟩,⟨Z3750,(R Z7583 u85 85),Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27959 ok27959)
