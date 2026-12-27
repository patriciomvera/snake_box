import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s39395 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 141304358904033) (lf 8117288046444081840142) (lf 90119)) (node (lf 55528894308389) (lf 1144014369970962486) (lf 8117540273311982485564) (lf 55528894308389)) (node (lf 105015911309487) (lf 1026919677798547508) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 9371981942711529554020) (lf 1843297) (lf 1843297))) (node (node (lf 1646761) (lf 3473723) (lf 7674728321559367811092) (lf 1646761)) (node (lf 15906250917) (lf 123154228576334) (lf 15906250917) (lf 15906250917)) (node (lf 5436416069) (lf 8855464076158700388406) (lf 5436416069) (lf 5436416069)) (node (lf 1080990369708572840) (lf 1022418280818081818) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 12013707411) (lf 3457393) (lf 8117414153830718210074) (lf 12013707411)) (node (lf 12148170899) (lf 1026943869403299936) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1144026463994495052) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 1130524465097834552) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 120409073868939) (lf 1135002771930857477) (lf 6936804525309719674918) (lf 120409073868939)) (node (lf 3825639465) (lf 981880382318821422) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 1135039055815114830) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986667575) (lf 7010483400919983849484) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335431) (lf 3326217) (lf 8117414147233648443406) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1008908580038639674) (lf 1153042464039993412) (lf 88858040197222780681601030)) (node (lf 4094107697) (lf 9298167918430513791028) (lf 4094107697) (lf 4094107697)) (node (lf 123709890896033) (lf 1022431474018287628) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 9887797105876965343236) (lf 3227975) (lf 6936696430122569564182) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 117656804573268) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107553867) (lf 963872580610670650) (lf 6107553867) (lf 6107553867)) (node (lf 1941707) (lf 1022421579755667488) (lf 1941707) (lf 1941707))) (node (node (lf 12147957909) (lf 3441021) (lf 7674638256163890004000) (lf 12147957909)) (node (lf 93091568025198314593222676) (lf 1135032459349426276) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1008921229187940496) (lf 8265123241897275113548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303419117745) (lf 140752723623998) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832377997) (lf 98965106884660) (lf 7010609521500759752752) (lf 14832377997)) (node (lf 94905178124558541550600218) (lf 8412697177994545545262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 1135030259721961556) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105589) (lf 1153018271025725452) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1351813) (lf 3277079) (lf 1153040261392826382) (lf 1351813)) (node (lf 3825541159) (lf 112159246368844) (lf 3825541159) (lf 3825541159)) (node (lf 14161633475) (lf 918834384776822838) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 140754333843470) (lf 1892579) (lf 1892579))) (node (node (lf 783705509597364358) (lf 3277145) (lf 1153022669743390742) (lf 783705509597364358)) (node (lf 131403384938639) (lf 139646903238740) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 8265105217603160948794) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 1022435873675477028) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 126452897726469) (lf 1153024869437767712) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 1144046255808168048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369429) (lf 9372026965513663807564) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 140752723771472) (lf 2007251) (lf 2007251))) (node (node (lf 2214780943) (lf 1135006071204577332) (lf 1153035865627951152) (lf 2214780943)) (node (lf 68723570860085) (lf 8264961099116549947444) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 8486511197877514797142) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072827) (lf 5903624714399380570126) (lf 2072827) (lf 2072827)))) (node (node (node (lf 598057) (lf 3244337) (lf 7969786154746709934100) (lf 598057)) (node (lf 3959775267) (lf 1080976068271767557) (lf 3959775267) (lf 3959775267)) (node (lf 1026930679425286276) (lf 1144014369366638646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563297027211302) (lf 1022401787874983958) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456911) (lf 3424613) (lf 1153042460952985622) (lf 11879456911)) (node (lf 11879702673) (lf 1008926172224684122) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 8855464078357723643962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 1022424879364341808) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 95666437783598) (lf 8117504229121800667168) (lf 14563877013)) (node (lf 135802102669463) (lf 9371765740242601426990) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 1035947767908483150) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1152999579327774732) (lf 8389566517) (lf 8389566517))) (node (node (lf 1318945) (lf 981884780365135877) (lf 7969930289725995352120) (lf 1318945)) (node (lf 8523341883) (lf 8043699249423435006004) (lf 8523341883) (lf 8523341883)) (node (lf 6510272591) (lf 8855473103149164445786) (lf 6510272591) (lf 6510272591)) (node (lf 9445872513899808129212) (lf 5903651735997144842254) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155659) (lf 1157564759124345056) (lf 7010510423617259749390) (lf 155659)) (node (lf 125905424130211) (lf 102259816349701) (lf 8117450202418946539582) (lf 125905424130211)) (node (lf 105015844192430) (lf 8265105214304626065460) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510288977) (lf 9372026979807314968678) (lf 6510288977) (lf 6510288977))) (node (node (lf 1812045835) (lf 3350935) (lf 1153040261795479572) (lf 1812045835)) (node (lf 15906152589) (lf 126452897726542) (lf 15906152589) (lf 15906152589)) (node (lf 14027399367) (lf 9372026953419035902006) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1022424877887946778) (lf 893003) (lf 893003))) (node (node (lf 14161207443) (lf 3359091) (lf 1153025968546758682) (lf 14161207443)) (node (lf 12550824099) (lf 1080987064931844192) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1026932871938080844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792527724592) (lf 1022421581634715708) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12684894363) (lf 1144009971924451374) (lf 1153024869840420902) (lf 12684894363)) (node (lf 101717107974297) (lf 1135002771931119662) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 1008923970718318676) (lf 15101272279) (lf 15101272279)) (node (lf 2023607) (lf 8117288045344570212364) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1597579) (lf 3260685) (lf 7674701296663068655630) (lf 1597579)) (node (lf 100617059360931) (lf 1035930177802911802) (lf 1153042464174211142) (lf 100617059360931)) (node (lf 11806195463340117327904) (lf 9298194940028278063156) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 141302345441441) (lf 140754333827084) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1155211) (lf 3457357) (lf 7969714098252183502870) (lf 1155211)) (node (lf 91277957943850287122137102) (lf 123154228576340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698504387) (lf 1080966172667134010) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1022431475360464928) (lf 1958091) (lf 1958091))) (node (node (lf 5838921751) (lf 3359103) (lf 6936804522011184791584) (lf 5838921751)) (node (lf 103915996995733) (lf 1080990361923141637) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609772716176) (lf 9298140910026889052236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 1022435875822960708) (lf 958547) (lf 958547))) (node (node (lf 14832607381) (lf 981883683739484212) (lf 7231979457584931782704) (lf 14832607381)) (node (lf 105016045559979) (lf 8412724199592309817390) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224362949183415074970) (lf 1144039658134208596) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2007225) (lf 8117396131735627300876) (lf 2007225) (lf 2007225)))) (node (node (node (lf 319495) (lf 3227941) (lf 6493947549655459119124) (lf 319495)) (node (lf 11342766245) (lf 963882476215304197) (lf 11342766245) (lf 11342766245)) (node (lf 55530505150531) (lf 9371864823832450269238) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930162274341) (lf 1022408384810631188) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1140973581) (lf 3391835) (lf 7305766419586253045782) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 981902375571374166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 9371909862027747311674) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980517101) (lf 1022418281623388198) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 810743599364210734) (lf 7969849211738563002400) (lf 2214797333)) (node (lf 31339772698647) (lf 1144052852877934716) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133264076821) (lf 123151745450062) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023635) (lf 140752723837016) (lf 2023635) (lf 2023635))) (node (node (lf 270351) (lf 1144013270459334708) (lf 7010609525898806263864) (lf 270351)) (node (lf 12685107381) (lf 9371765743541136310324) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 9371972927815693402198) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 5903633721598635327502) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1253511) (lf 3506485) (lf 7674674278363839266836) (lf 1253511)) (node (lf 1532075) (lf 1144026463994478597) (lf 1532075) (lf 1532075)) (node (lf 98530627489893313900199942) (lf 8486466144289054965814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1022420479572934678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3359079) (lf 7010483408616565243930) (lf 14026940557)) (node (lf 16174686377) (lf 1026940570868416602) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898083468) (lf 9298194943326812946490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 1022438073504071728) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 981880382318559237) (lf 1153042461624074272) (lf 7969822190145161576596)) (node (lf 135802505322663) (lf 8264979110216524578862) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 1026943867054456910) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072821) (lf 7674512144379207122956) (lf 2072821) (lf 2072821))) (node (node (lf 15100813465) (lf 1026920779524898870) (lf 1153042463234687032) (lf 15100813465)) (node (lf 516143) (lf 9371864822732938641460) (lf 516143) (lf 516143)) (node (lf 794703) (lf 9372026973210245202010) (lf 794703) (lf 794703)) (node (lf 141304358953151) (lf 7969687072256372719630) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7305703364793423233038) (lf 548883)) (node (lf 12148088997) (lf 102263507550266) (lf 8117540274411494113342) (lf 12148088997)) (node (lf 139650796011694) (lf 8265123228703135580212) (lf 139650796011694) (lf 139650796011694)) (node (lf 53332555800609) (lf 1022399588180606988) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10403045515) (lf 3473729) (lf 6789095455934860443670) (lf 10403045515)) (node (lf 1062946280492531852) (lf 138546787237893) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14564270277) (lf 8043699252721969889338) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1130524463084568602) (lf 909355) (lf 909355))) (node (node (lf 1220629) (lf 3539315) (lf 6789149504627947126816) (lf 1220629)) (node (lf 29140480991253) (lf 1144037459580928096) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 1144026463994544204) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363505) (lf 1022438074309378108) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832328853) (lf 837768495663366196) (lf 1153025969352065062) (lf 14832328853)) (node (lf 12416622761) (lf 1080959575597416494) (lf 12416622761) (lf 12416622761)) (node (lf 15101272265) (lf 1026940568519524436) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 7674584201973245181964) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7305793436785970806798) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1135009369000722437) (lf 1153042465382170712) (lf 6715398561535624495238)) (node (lf 1441184869865881632) (lf 9372080995515052818484) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1153045214430691488) (lf 720654013959503886) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 13758505101) (lf 3244369) (lf 7010510428015306260502) (lf 13758505101)) (node (lf 105015240155303) (lf 126450682986501) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921925) (lf 981886979388637242) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056395) (lf 140754333990944) (lf 2056395) (lf 2056395))) (node (node (lf 118209782161559) (lf 3473791) (lf 7969822190140798730272) (lf 118209782161559)) (node (lf 101716973625493) (lf 1135033558995271782) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 9298167931624653324364) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1022431477910601798) (lf 974899) (lf 974899))) (node (node (lf 990895282853200020) (lf 1026919680147488820) (lf 7674728336952530599984) (lf 990895282853200020)) (node (lf 9224227824150620029098) (lf 9298185929530488422446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555817037) (lf 1135039055815114836) (lf 53332555817037) (lf 53332555817037)) (node (lf 17248755897) (lf 8117414146134136815628) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1368199) (lf 3227943) (lf 7674566191972782178324) (lf 1368199)) (node (lf 11879653541) (lf 981896874993221637) (lf 11879653541) (lf 11879653541)) (node (lf 97926090784102505085681668) (lf 1008906378532208694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 1022421578950361108) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731789) (lf 3539291) (lf 7674728322658879438870) (lf 2214731789)) (node (lf 1450033) (lf 1035945571099918422) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 8855419042361449857082) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 1022425978204897318) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972959257) (lf 837765192095219717) (lf 7674728328156437577760) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 8264952088618760306734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 981902372551442510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056371) (lf 5534662810227242549260) (lf 2056371) (lf 2056371))) (node (node (lf 221207) (lf 918834384642424837) (lf 7231979461982978293816) (lf 221207)) (node (lf 1548469) (lf 7896044232040197341236) (lf 1548469) (lf 1548469)) (node (lf 15101305037) (lf 9372026971011221946454) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 6936651389728249266190) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1253509) (lf 3424567) (lf 7231970434992514236436) (lf 1253509)) (node (lf 11745452171) (lf 8926167118) (lf 11745452171) (lf 11745452171)) (node (lf 1035937878814244998) (lf 8486484158687564480566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974503) (lf 1022431474689376278) (lf 1974503) (lf 1974503))) (node (node (lf 7674638256168252850316) (lf 3539303) (lf 7010555466210603302938) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 1135026961791287386) (lf 3691421747) (lf 3691421747)) (node (lf 5302181903) (lf 9372080998813587701818) (lf 5302181903) (lf 5302181903)) (node (lf 16175194343) (lf 1022421581366280248) (lf 16175194343) (lf 16175194343))) (node (node (lf 6107389979) (lf 1008901983103090734) (lf 1153018272636338212) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 918829986730311726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 1144037459110920270) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549813) (lf 7231799293808627335180) (lf 16980549813) (lf 16980549813))) (node (node (lf 2617548835) (lf 1080963975053443126) (lf 7969876248729490063420) (lf 2617548835)) (node (lf 4228341815) (lf 1008905279020580916) (lf 4228341815) (lf 4228341815)) (node (lf 745559) (lf 9298185957018279116896) (lf 745559) (lf 745559)) (node (lf 1153061709118619838) (lf 6493974567954688507918) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 7010591488410552565774) (lf 1335429)) (node (lf 8412526037914533249156) (lf 963872583899070522) (lf 1153030369411907652) (lf 8412526037914533249156)) (node (lf 4228358177) (lf 9371927873127721943092) (lf 4228358177) (lf 4228358177)) (node (lf 123709890961617) (lf 1022408384273760268) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13624369291) (lf 3227973) (lf 1153006177068728342) (lf 13624369291)) (node (lf 1433647) (lf 139646433083399) (lf 1433647) (lf 1433647)) (node (lf 1777865) (lf 8855355991966666555450) (lf 1777865) (lf 1777865)) (node (lf 109412288176133264657432618) (lf 1022408385615937568) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 6789194540624220913696) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 1035953267547095140) (lf 33538661720085) (lf 33538661720085)) (node (lf 132505178579089) (lf 8486466156383682871372) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 1022425979815510078) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805747853) (lf 98964972617780) (lf 7010591507102250238000) (lf 10805747853)) (node (lf 34638710399003) (lf 8855401021365870575662) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241869851) (lf 1144034160575987796) (lf 6241869851) (lf 6241869851)) (node (lf 17249001657) (lf 7231916387398939181068) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 303109) (lf 3293461) (lf 8117459183229922230286) (lf 303109)) (node (lf 8486322024707295297670) (lf 1144016568860000314) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624713411) (lf 8043618185729653817398) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 936826794463068174) (lf 1859683) (lf 1859683))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 1153018271696814102) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 131950321729620) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 1080966172667183162) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1022420480512458788) (lf 1941613) (lf 1941613))) (node (node (lf 7896026202252887867526) (lf 112159246352389) (lf 7231970441589584003104) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 1135039055815114757) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9298185946023162839116) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 140754334302278) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813719) (lf 1080962875541815348) (lf 7674737344151785357360) (lf 2214813719)) (node (lf 9224227823600260169882) (lf 7527091336166825705524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 8412697199984778100822) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024123) (lf 1153029266142167052) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204817) (lf 3408175) (lf 6936714443421567451156) (lf 204817)) (node (lf 1450153) (lf 1026932874152804428) (lf 1450153) (lf 1450153)) (node (lf 125907571876035) (lf 1135007169977630774) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074083391570215076) (lf 1022435872601735188) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5436088337) (lf 3490145) (lf 8117504223624242528278) (lf 5436088337)) (node (lf 7583703081) (lf 1135024762902249558) (lf 7583703081) (lf 7583703081)) (node (lf 121510062301325) (lf 8486511182484352008250) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 140754334040102) (lf 1941709) (lf 1941709))) (node (node (lf 12416393367) (lf 95662746484741) (lf 7674737335355692335136) (lf 12416393367)) (node (lf 105015777091751) (lf 6863008546213539004462) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 1135024762163740750) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056518695862450) (lf 6789041407241773760524) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228046863) (lf 100061195714565) (lf 7674728341350577111096) (lf 4228046863)) (node (lf 1564735) (lf 9371783757939645825076) (lf 1564735) (lf 1564735)) (node (lf 6510305367) (lf 9298167939321234718810) (lf 6510305367) (lf 6510305367)) (node (lf 141304224522429) (lf 7674521152677973508110) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1384593) (lf 3326265) (lf 7231979442191768993812) (lf 1384593)) (node (lf 11476967565) (lf 117656804573262) (lf 11476967565) (lf 11476967565)) (node (lf 1646665) (lf 8412724203990356328502) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 140754333909014) (lf 1876169) (lf 1876169))) (node (node (lf 5570207763) (lf 3285391) (lf 1153018271965249562) (lf 5570207763)) (node (lf 3959840787) (lf 1144034160575987719) (lf 3959840787) (lf 3959840787)) (node (lf 62127843434573) (lf 1008918473160114252) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 1022435875017654328) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 1035923580733145134) (lf 7674728330355460833316) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 8265060175009817395246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 1144039658134208590) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 6125039685380314759180) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 1135007170716205110) (lf 1153030368875036732) (lf 11476983971)) (node (lf 8523341883) (lf 1144013269854961716) (lf 8523341883) (lf 8523341883)) (node (lf 8523538511) (lf 9371981940512506298464) (lf 8523538511) (lf 8523538511)) (node (lf 141304359002353) (lf 7231844330904412749838) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 155655) (lf 17249050865) (lf 1153009475066789902) (lf 155655)) (node (lf 10773132748219717271556) (lf 918836583665713157) (lf 1153040264479834172) (lf 10773132748219717271556)) (node (lf 140200551866551) (lf 1080962874132299828) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321753) (lf 9372026978707803340900) (lf 6510321753) (lf 6510321753))) (node (node (lf 7379454317793767374980) (lf 3506491) (lf 8117450179329202356244) (lf 7379454317793767374980)) (node (lf 12685025421) (lf 123154362794062) (lf 12685025421) (lf 12685025421)) (node (lf 5973286981) (lf 9371972910223507357750) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1022420479841370138) (lf 909421) (lf 909421))) (node (node (lf 14161191059) (lf 3482023) (lf 1153024869035114522) (lf 14161191059)) (node (lf 12550856883) (lf 1035951066443415557) (lf 12550856883) (lf 12550856883)) (node (lf 62127843418129) (lf 963882476215369804) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662171696) (lf 140752723574840) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 981886983751221386) (lf 1135002772535476270) (lf 7010591501604692099110) (lf 981886983751221386)) (node (lf 3825639449) (lf 1008901980485697582) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210438467608) (lf 1144046255204073550) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 7231844329804901122060) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597575) (lf 3178765) (lf 1153024868229808142) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1008908580172857402) (lf 8117504250012521594950) (lf 88859811084653856798556166)) (node (lf 4094107681) (lf 9371954894725486215220) (lf 4094107681) (lf 4094107681)) (node (lf 141302345474209) (lf 1022435872064864268) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1207006482449645572) (lf 3375437) (lf 7010483406417541988374) (lf 1207006482449645572)) (node (lf 34637770711055) (lf 119852807913477) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980291) (lf 981886979388588090) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 1130507970812559392) (lf 1941675) (lf 1941675))) (node (node (lf 810731505810817156) (lf 3473789) (lf 7969786161343779700768) (lf 810731505810817156)) (node (lf 103916265447603) (lf 1135032459483644004) (lf 103916265447603) (lf 103916265447603)) (node (lf 1080978823225868432) (lf 8412697194487219961932) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445818464107209818288) (lf 140754334236734) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14832607393) (lf 963869282075574277) (lf 7674692308155511570480) (lf 14832607393)) (node (lf 94905178115550791936065562) (lf 8855419035764380090414) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020867820241098) (lf 1144037459110920276) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248985305) (lf 7010591487311040937996) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1613957) (lf 3162395) (lf 1153042460416114702) (lf 1613957)) (node (lf 3288670245) (lf 112155823800325) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 7896125297933001785398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 1022401787740766228) (lf 1859779) (lf 1859779))) (node (node (lf 95667176464518) (lf 3293529) (lf 7010609507207108591638) (lf 95667176464518)) (node (lf 131404458745999) (lf 139646433132551) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 8486466146488078221370) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 140752723410980) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797335) (lf 131950455947269) (lf 7231979448788838760480) (lf 2214797335)) (node (lf 1499191) (lf 1144052852273938437) (lf 1499191) (lf 1499191)) (node (lf 51132995624981) (lf 9372081008709192351820) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007219) (lf 140754334384208) (lf 2007219) (lf 2007219))) (node (node (lf 4228128791) (lf 1144013269854748677) (lf 8117540266714912718896) (lf 4228128791)) (node (lf 8389107765) (lf 8412535051706494795828) (lf 8389107765) (lf 8389107765)) (node (lf 12839366271999406669900) (lf 8855446079352376918102) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2089211) (lf 7674512145478718750734) (lf 2089211) (lf 2089211)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 8117360107336654782484) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 1080976069681348684) (lf 3959775243) (lf 3959775243)) (node (lf 1026932878448541828) (lf 8043744286519220420662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 1022405086409916438) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940559) (lf 3457381) (lf 6493974574551758274586) (lf 14026940559)) (node (lf 16174686383) (lf 1008926172358901850) (lf 16174686383) (lf 16174686383)) (node (lf 8707800064226900869260) (lf 9298185936127558189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 1022425978875985968) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 95666572001326) (lf 1153035864554209312) (lf 12416458905)) (node (lf 105015642841239) (lf 837765193437495342) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839052823) (lf 1080983764853276750) (lf 5839052823) (lf 5839052823)) (node (lf 7852564565) (lf 5903624713299868942348) (lf 7852564565) (lf 7852564565))) (node (node (lf 270361) (lf 981884783251111990) (lf 8117504242315940200504) (lf 270361)) (node (lf 4228309039) (lf 8265060178308352278580) (lf 4228309039) (lf 4228309039)) (node (lf 8523620439) (lf 9298194960918998990938) (lf 8523620439) (lf 8523620439)) (node (lf 9335178535360133824700) (lf 6493947546356924235790) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 8117315068041846112270) (lf 286731)) (node (lf 12148056227) (lf 102263507501114) (lf 1153029269497610302) (lf 12148056227)) (node (lf 1144019321196298414) (lf 8855401024664405458996) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288929) (lf 9372081023002843512934) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812062219) (lf 3375425) (lf 1153042460818767892) (lf 1812062219)) (node (lf 15906349197) (lf 131948912164869) (lf 15906349197) (lf 15906349197)) (node (lf 14564270279) (lf 9372080996614564446262) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1022431474957811738) (lf 892971) (lf 892971))) (node (node (lf 12013756563) (lf 3391859) (lf 1153035864151556122) (lf 12013756563)) (node (lf 12550824083) (lf 1135030260326170720) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1035940071327039564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248952559) (lf 1022424880169648188) (lf 17248952559) (lf 17248952559))) (node (node (lf 14832378011) (lf 819754097153851444) (lf 7305766428382346068006) (lf 14832378011)) (node (lf 12416639157) (lf 1144009971320078382) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 1080981565829988436) (lf 123709622509721) (lf 123709622509721)) (node (lf 17114783975) (lf 1153009474932572172) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335443) (lf 3293453) (lf 7969849201842958352398) (lf 1335443)) (node (lf 127005338427555) (lf 1080966172666970117) (lf 8117540284307098763344) (lf 127005338427555)) (node (lf 1441185969646010416) (lf 9371981916323250487348) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 141302345375905) (lf 1022399588314824718) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758472331) (lf 3490125) (lf 8117288050842128351254) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 123154362794068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504331) (lf 1135009369000886330) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1022435873407041568) (lf 1958059) (lf 1958059))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 7010591498306157215776) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 1080990363466727526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 9371927886321861476428) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 1022438074846249028) (lf 958515) (lf 958515))) (node (node (lf 14832607373) (lf 1008905281503756340) (lf 7969849220534656024624) (lf 14832607373)) (node (lf 105016045559963) (lf 8855446057362144362542) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 1080990361923141716) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16443449529) (lf 1153022669072302092) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 581639) (lf 3260709) (lf 6493974571253223391252) (lf 581639)) (node (lf 11879653543) (lf 963882479369502796) (lf 11879653543) (lf 11879653543)) (node (lf 55531042021443) (lf 100061195911222) (lf 55531042021443) (lf 55531042021443)) (node (lf 64328208785445) (lf 1022413882368851988) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2214731791) (lf 3440987) (lf 7674701301061115166742) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 1008923973335646294) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 8265123232001670463546) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177933) (lf 1022420480646676518) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410069) (lf 810743599498428462) (lf 8117423164328507850784) (lf 3825410069)) (node (lf 34638307581975) (lf 810743595673223214) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 131948912214094) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 140754334449752) (lf 2023603) (lf 2023603))) (node (node (lf 516129) (lf 837769590141796357) (lf 7674692312553558081592) (lf 516129)) (node (lf 1548475) (lf 7527109350565335220276) (lf 1548475) (lf 1548475)) (node (lf 14832853197) (lf 8855473100950141190230) (lf 14832853197) (lf 14832853197)) (node (lf 68726792364093) (lf 6124994650483552600078) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1384583) (lf 3522869) (lf 7969822183543728963604) (lf 1384583)) (node (lf 1400971) (lf 1144026464464650316) (lf 1400971) (lf 1400971)) (node (lf 98531217821735768226848774) (lf 8855401025763917086774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175128805) (lf 1022421579084578838) (lf 16175128805) (lf 16175128805))) (node (node (lf 11879587985) (lf 3408231) (lf 7969714100451206758426) (lf 11879587985)) (node (lf 16174686353) (lf 1035947767908483077) (lf 16174686353) (lf 16174686353)) (node (lf 5436465223) (lf 9371981919621785370682) (lf 5436465223) (lf 5436465223)) (node (lf 8523735119) (lf 140752723509296) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 981880385204600878) (lf 6789149506826970382372) (lf 1269787)) (node (lf 135802505322647) (lf 8486340039101441851438) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 1035951066443415630) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 8117234002149041668108) (lf 2007269) (lf 2007269))) (node (node (lf 15100813457) (lf 1035927976698888197) (lf 7674701321951836094524) (lf 15100813457)) (node (lf 8523341871) (lf 98961684283444) (lf 8523341871) (lf 8523341871)) (node (lf 1040481) (lf 9372081016405773746266) (lf 1040481) (lf 1040481)) (node (lf 141304358887615) (lf 8117261024846317568014) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 7674638246268285353998) (lf 77978150488493595035746308)) (node (lf 15369314469) (lf 102263641767994) (lf 1153040264614051902) (lf 15369314469)) (node (lf 1144019321196298414) (lf 8486484157588052852788) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555735073) (lf 1022401787203895308) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 11476787339) (lf 3522881) (lf 6936669408524805292054) (lf 11476787339)) (node (lf 1062952877965000844) (lf 138547391594574) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1646789) (lf 8265060181606887161914) (lf 1646789) (lf 1646789)) (node (lf 811083) (lf 140752723329050) (lf 811083) (lf 811083))) (node (node (lf 46732801122323) (lf 3252619) (lf 7231871362397781671968) (lf 46732801122323)) (node (lf 33538930286629) (lf 1144037459110920199) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 8043744298613848326220) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 140752723607612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684845197) (lf 918833285130780677) (lf 1153030367398641702) (lf 12684845197)) (node (lf 12416622745) (lf 1135002771931168814) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 1035947767908483156) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3195157) (lf 7674728318260832927758) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1135009369605242938) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1597507) (lf 7527109351664846848054) (lf 1597507) (lf 1597507)) (node (lf 1153045214430625952) (lf 1022413881966198798) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 13758505101) (lf 3342673) (lf 7305658333195195957270) (lf 13758505101)) (node (lf 97318524477583) (lf 126452763508820) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132458688581) (lf 1008908577555513402) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 1022408385884373028) (lf 2056363) (lf 2056363))) (node (node (lf 118209782145171) (lf 3539327) (lf 8117396142730743578656) (lf 118209782145171)) (node (lf 134702591025301) (lf 1144040757645852677) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151171) (lf 9371954907919625748556) (lf 5839151171) (lf 5839151171)) (node (lf 811091) (lf 1022435875957178438) (lf 811091) (lf 811091))) (node (node (lf 990895282853200012) (lf 1035926877187244037) (lf 7969876242132420296752) (lf 990895282853200012)) (node (lf 9224227824150620029082) (lf 9298194936729743179822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 1144046255204073556) (lf 68725987057755) (lf 68725987057755)) (node (lf 1777849) (lf 1153024868095590412) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1630343) (lf 3309863) (lf 7969714097152671875092) (lf 1630343)) (node (lf 12416524453) (lf 981896877879017548) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 1026920777310126134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1022424877485293588) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473613) (lf 3195229) (lf 8117450180428713984022) (lf 3288473613)) (node (lf 3288719401) (lf 1080981565829988357) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323589) (lf 9298140900131284402234) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941733) (lf 1022431475763118118) (lf 1941733) (lf 1941733))) (node (node (lf 5973155865) (lf 837765197128482862) (lf 7969876233336327274528) (lf 5973155865)) (node (lf 105015777091763) (lf 8855247898978539700270) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1008923970718318670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 5682236762817187397644) (lf 1859795) (lf 1859795))) (node (node (lf 4228079631) (lf 918834388467810358) (lf 7674701319752812838968) (lf 4228079631)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9372081014206750490710) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 7010438366023221690382) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1384581) (lf 3473719) (lf 7969840197942238478356) (lf 1384581)) (node (lf 12550758563) (lf 9060384846) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 8855419040162426601526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 1022435872735952918) (lf 1892553) (lf 1892553))) (node (node (lf 1204243) (lf 3359083) (lf 7231916395095520575514) (lf 1204243)) (node (lf 3959857203) (lf 1135026961925505114) (lf 3959857203) (lf 3959857203)) (node (lf 100949364581849158054887438) (lf 112155823816780) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 1022424879901212728) (lf 17114734831) (lf 17114734831))) (node (node (lf 10404369013426299748362) (lf 1026916379263352837) (lf 8117414159328276348964) (lf 10404369013426299748362)) (node (lf 9076653869361651925142) (lf 918829987132964910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 1035953265466703950) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443547829) (lf 7674521151578461880332) (lf 16443547829) (lf 16443547829))) (node (node (lf 11208532131) (lf 1080963975187660854) (lf 8117450201319434911804) (lf 11208532131)) (node (lf 69823216705591) (lf 1026919677798498356) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523571279) (lf 9371972933313251541088) (lf 8523571279) (lf 8523571279)) (node (lf 1153061709118554302) (lf 6789122473134578204686) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 7674674275065304383502) (lf 1597573)) (node (lf 1368103) (lf 981886979388424197) (lf 8117504248913009967172) (lf 1368103)) (node (lf 4228325425) (lf 8412724202890844700724) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474265) (lf 1022413881831981068) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 6125039690877872898070) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 139647037456462) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1022413883174158368) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 6936768493214165762080) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 1035953267681312868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952529) (lf 936853182742134846) (lf 17248952529) (lf 17248952529))) (node (node (lf 12684894357) (lf 98961684070405) (lf 7674674293757002055728) (lf 12684894357)) (node (lf 34638576050203) (lf 9298122879135705120814) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584816600607743361050) (lf 1026943867054456916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023641) (lf 7674638245168773726220) (lf 2023641) (lf 2023641)))) (node (node (node (lf 565253) (lf 3326229) (lf 1153030365788028942) (lf 565253)) (node (lf 1384489) (lf 1144016568994218042) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 8264979114614571089974) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022431474152505358) (lf 827491) (lf 827491))) (node (node (lf 96216999387275) (lf 3539285) (lf 6936804516513626652694) (lf 96216999387275)) (node (lf 131403519221903) (lf 138547391594580) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132727140365) (lf 1135009369000935482) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194661) (lf 1022421580024102948) (lf 7584194661) (lf 7584194661))) (node (node (lf 963870386017198214) (lf 9060384773) (lf 7674692299359418548256) (lf 963870386017198214)) (node (lf 9002857885867424759956) (lf 1135039056419192944) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 9371972922318135263308) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 1022435876628267088) (lf 2023669) (lf 2023669))) (node (node (lf 2214813711) (lf 1080962875676033076) (lf 1153030368069730352) (lf 2214813711)) (node (lf 1548349) (lf 819754093462863924) (lf 1548349) (lf 1548349)) (node (lf 53332555767885) (lf 8855419057754612645974) (lf 53332555767885) (lf 53332555767885)) (node (lf 1040507) (lf 1153035863212032012) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335889) (lf 3440943) (lf 7010555462912068419604) (lf 335889)) (node (lf 1515689) (lf 1035940071326973957) (lf 1515689) (lf 1515689)) (node (lf 125907840311491) (lf 1144014369366589494) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1022438071625023508) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3514795) (lf 1153035863883120662) (lf 5436219409)) (node (lf 7583703057) (lf 1144031961552699397) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323533) (lf 8855446063959214129210) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1022418282294476848) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 95666437734446) (lf 8117459193125526880288) (lf 14563877015)) (node (lf 105015777091735) (lf 8043600166933097791534) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1144031961552699470) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 6936615359831718608908) (lf 2007157) (lf 2007157))) (node (node (lf 188431) (lf 100064484294710) (lf 7969876246530466807864) (lf 188431)) (node (lf 4228341815) (lf 918833285265195060) (lf 4228341815) (lf 4228341815)) (node (lf 6510305359) (lf 9371954915616207143002) (lf 6510305359) (lf 6510305359)) (node (lf 9445872513900345131228) (lf 7969669057857863204878) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1646737) (lf 3359035) (lf 7969849205141493235732) (lf 1646737)) (node (lf 12684976269) (lf 119852807864325) (lf 12684976269) (lf 12684976269)) (node (lf 4899528773) (lf 8855446061760190873654) (lf 4899528773) (lf 4899528773)) (node (lf 1876137) (lf 1022405086678351898) (lf 1876137) (lf 1876137))) (node (node (lf 1812127763) (lf 3375473) (lf 7674674281662374150170) (lf 1812127763)) (node (lf 12282405043) (lf 1144034161180262490) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434569) (lf 1026932871938031692) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718383) (lf 990893079735795768) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698111115) (lf 1035923580867362862) (lf 1153030367264423972) (lf 14698111115)) (node (lf 1515577) (lf 9298077843139431333934) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1080990361923141710) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 6493974566855176880140) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 1144014369366392837) (lf 7969930291925018607676) (lf 12013854883)) (node (lf 4228309039) (lf 963869282075836468) (lf 4228309039) (lf 4228309039)) (node (lf 712783) (lf 9298240000213807661152) (lf 712783) (lf 712783)) (node (lf 141304359002337) (lf 7305631307199385174030) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 286727) (lf 17249050849) (lf 7674584203072756809742) (lf 286727)) (node (lf 10773348921001831055364) (lf 918836587491065914) (lf 1153042463503122492) (lf 10773348921001831055364)) (node (lf 140200551866543) (lf 1135006070466052148) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321745) (lf 9372081021903331885156) (lf 6510321745) (lf 6510321745))) (node (node (lf 1138699) (lf 3522875) (lf 1153029266679037972) (lf 1138699)) (node (lf 15906349233) (lf 125353386082382) (lf 15906349233) (lf 15906349233)) (node (lf 5973352521) (lf 9371981917422762115126) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 1022421579353014298) (lf 893027) (lf 893027))) (node (node (lf 10403111059) (lf 3506545) (lf 7969849208440028119066) (lf 10403111059)) (node (lf 12282388643) (lf 1035951068658057312) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192777) (lf 981896874993287244) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 140754334187576) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 1135002772669693998) (lf 1153022670817132582) (lf 10805797013)) (node (lf 11511025036863824265240) (lf 1035923578652573742) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210304249880) (lf 1144052852273938510) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2023655) (lf 7674566187574735667212) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1204363) (lf 3195149) (lf 7231979438893234110478) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1026922978548154426) (lf 1153035867104346182) (lf 88859811120682653817520134)) (node (lf 4094042145) (lf 9298185932829023305780) (lf 4094042145) (lf 4094042145)) (node (lf 141302345441489) (lf 1022438071088152588) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1207006482650996740) (lf 3391821) (lf 7231844335302459260950) (lf 1207006482650996740)) (node (lf 91277957943850287122169894) (lf 119855693643860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 1008908577555464250) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115))) (node (node (lf 1237015) (lf 3506557) (lf 8117360113933724549152) (lf 1237015)) (node (lf 101716973740197) (lf 1144039658604183652) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069898653840) (lf 8486484170782192386124) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974965) (lf 1022425980218163268) (lf 974965) (lf 974965))) (node (node (lf 12684796045) (lf 963869285229969460) (lf 8117414165925346115632) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 9298140893534214635566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820241050) (lf 1035953265466703956) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248985273) (lf 7231952416195958210572) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 122887) (lf 3178789) (lf 5903633724897170210836) (lf 122887)) (node (lf 3825541157) (lf 112159112200268) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 8043699250522946633782) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 1022405086275698708) (lf 1859747) (lf 1859747))) (node (node (lf 95667109314694) (lf 3342681) (lf 8117414151631694954518) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 139647037456468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 8855401027962940342330) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 140754334023716) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410071) (lf 138547391594503) (lf 7305766425083811184672) (lf 3825410071)) (node (lf 34638441930791) (lf 1144052852743716988) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 117653516222542) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 990910671921840216) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1144013270325116980) (lf 1153040263674527792) (lf 270359)) (node (lf 1423205656064114740) (lf 8855256909476329340980) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123709890977997) (lf 9298167937122211463254) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056411) (lf 1153002877996924942) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1106053) (lf 3391797) (lf 1153018271562596372) (lf 1106053)) (node (lf 1433771) (lf 1135019265209892940) (lf 1433771) (lf 1433771)) (node (lf 1026932878649892996) (lf 8265105215404137693238) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 1022408384944848918) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715085) (lf 3506533) (lf 6789122479731647971354) (lf 10805715085)) (node (lf 132503030849705) (lf 1026940568519524357) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707854109071898132620) (lf 9371972912422530613306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 1022431476434206768) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 963865983540641797) (lf 8117540257918819696672) (lf 14563942553)) (node (lf 100617327796375) (lf 7896044228741662457902) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 1135026961187029070) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 6493920523659648335884) (lf 7852564533) (lf 7852564533))) (node (node (lf 270353) (lf 981884783385329718) (lf 1153035866164822072) (lf 270353)) (node (lf 516151) (lf 8486421107193269551156) (lf 516151) (lf 516151)) (node (lf 794711) (lf 9371981937213971415130) (lf 794711) (lf 794711)) (node (lf 2089087) (lf 7010456380421731205134) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 1153012773601722382) (lf 548875)) (node (lf 15369281699) (lf 102263641718842) (lf 8117504245614475083838) (lf 15369281699)) (node (lf 139650796044470) (lf 9298122882434240004148) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510223393) (lf 9372081028500401651824) (lf 6510223393) (lf 6510223393))) (node (node (lf 9597722763) (lf 3408193) (lf 5903651740395191353366) (lf 9597722763)) (node (lf 846773498378748044) (lf 131950321729614) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1646791) (lf 918836583800078394) (lf 1646791) (lf 1646791)) (node (lf 909411) (lf 1022435873004388378) (lf 909411) (lf 909411))) (node (node (lf 14161240211) (lf 3424627) (lf 1153042461221421082) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 1135030260460388448) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298454544) (lf 1080976068271833164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194321) (lf 1022431477239513148) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403094669) (lf 819754097288069172) (lf 7674701309857208188966) (lf 10403094669)) (node (lf 12416639145) (lf 981880382318870574) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 1144031961552699476) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 6493992581253686394892) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597587) (lf 3326221) (lf 8117423154432903200782) (lf 1597587)) (node (lf 127005875298467) (lf 1080966174076698682) (lf 1153040265822011472) (lf 127005875298467)) (node (lf 1441185969646010400) (lf 9298239976024551850036) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1153045214430691536) (lf 1022401787338113038) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 13758472331) (lf 3457359) (lf 1153009475603660822) (lf 13758472331)) (node (lf 105015240155307) (lf 125351037140997) (lf 105015240155307) (lf 105015240155307)) (node (lf 981896882577490058) (lf 1144016568389845050) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859787) (lf 1022438072430329888) (lf 1859787) (lf 1859787))) (node (node (lf 100615582834835) (lf 3408255) (lf 7231952427191074488352) (lf 100615582834835)) (node (lf 103916265447589) (lf 1135033558256893957) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8412724216084984234060) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 140752723673156) (lf 974947) (lf 974947))) (node (node (lf 846764701211852940) (lf 1008905281637974068) (lf 8117423173124600873008) (lf 846764701211852940)) (node (lf 103916399648923) (lf 9298167915131978907694) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 1135033558256894036) (lf 1810525) (lf 1810525)) (node (lf 2105561) (lf 7231970430594467725324) (lf 2105561) (lf 2105561)))) (node (node (node (lf 1171591) (lf 3309861) (lf 6789122476433113088020) (lf 1171591)) (node (lf 12416524455) (lf 963882476215304199) (lf 12416524455) (lf 12416524455)) (node (lf 55531042054213) (lf 963870381587415094) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426180) (lf 1022418280415428628) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 3288473615) (lf 3473755) (lf 8117423158830949711894) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 1026938371845161046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 8412697184591615311930) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974509) (lf 1022421580158320678) (lf 1974509) (lf 1974509))) (node (node (lf 5972893717) (lf 819750798618968110) (lf 1153025968949411872) (lf 5972893717)) (node (lf 93694038668630720082395158) (lf 7896017207143898185774) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995510293) (lf 138546787287118) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056419) (lf 140752723869788) (lf 2056419) (lf 2056419))) (node (node (lf 1812127759) (lf 837769595174993974) (lf 8117414170323392626744) (lf 1812127759)) (node (lf 16980091067) (lf 837768491972378676) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 9371981935014948159574) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 6493929531958414721038) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646727) (lf 3359031) (lf 8117396136133673811988) (lf 1646727)) (node (lf 11745452195) (lf 1144026464598868044) (lf 11745452195) (lf 11745452195)) (node (lf 127008023044291) (lf 9371909859828724056118) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892581) (lf 1022424877619511318) (lf 1892581) (lf 1892581))) (node (node (lf 14027071633) (lf 3424615) (lf 8117288053041151606810) (lf 14027071633)) (node (lf 1080961229026295952) (lf 1035947770123173978) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 44535523106831) (lf 9298239979323086733370) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 140754334122032) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959644179) (lf 981880385338818606) (lf 1153012775078117412) (lf 3959644179)) (node (lf 135801968320663) (lf 9297996778346138517550) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1080987063388209230) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 5903633720499123699724) (lf 2007221) (lf 2007221))) (node (node (lf 123156108083344) (lf 1035927978779656246) (lf 8117423179721670639676) (lf 123156108083344)) (node (lf 1040447) (lf 963869282075787316) (lf 1040447) (lf 1040447)) (node (lf 6107619407) (lf 8486529217773582450784) (lf 6107619407) (lf 6107619407)) (node (lf 1153061709118619886) (lf 1153006176531857422) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 8117360104038119899150) (lf 1138821)) (node (lf 125906229469349) (lf 963872580610506757) (lf 1153042463637340222) (lf 125906229469349)) (node (lf 4228358201) (lf 8855419039062914973748) (lf 4228358201) (lf 4228358201)) (node (lf 53332287299617) (lf 1022405085738827788) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3547567) (lf 7010456384819777716246) (lf 13624270987)) (node (lf 1062952877562298508) (lf 138547525812302) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14564335817) (lf 8412634134196832010298) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 140754333941786) (lf 811051) (lf 811051))) (node (node (lf 46732801155093) (lf 3449251) (lf 7969741125347505913888) (lf 46732801155093)) (node (lf 33538930286613) (lf 1144037459715145824) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952557) (lf 140754334220348) (lf 17248952557) (lf 17248952557))) (node (node (lf 14832328845) (lf 918833288956182580) (lf 1153035864956862502) (lf 14832328845)) (node (lf 833265998702641304) (lf 1144009971320127534) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1008925627905540248) (lf 1080983764853276756) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577650871) (lf 6789194529629104635916) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 106501) (lf 3227925) (lf 8117450176030667472910) (lf 106501)) (node (lf 8486322021408760414342) (lf 1135009369739460666) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294659) (lf 837769591484006454) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214162190496) (lf 1022424877082640398) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1679501) (lf 3424597) (lf 7010555464011580047382) (lf 1679501)) (node (lf 131403519221927) (lf 126452897726548) (lf 131403519221927) (lf 131403519221927)) (node (lf 42336231399437) (lf 1026922976333430842) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147))) (node (node (lf 819738705199775878) (lf 98965106622469) (lf 1153022670414479392) (lf 819738705199775878)) (node (lf 103915996881045) (lf 1144040758115811430) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 8486529206778466173004) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1022438074980466758) (lf 811059) (lf 811059))) (node (node (lf 990895282450497676) (lf 1035926879402246196) (lf 8117450194722365145136) (lf 990895282450497676)) (node (lf 9224227824150619963546) (lf 9372026949020989390894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 1144052852273938516) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153056760913395896) (lf 8117423153333391573004) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 204807) (lf 3326247) (lf 8117288049742616723476) (lf 204807)) (node (lf 1384613) (lf 1008918475777507404) (lf 1384613) (lf 1384613)) (node (lf 97926681115941660810297348) (lf 1035927976699084854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 1022425976996937748) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957261) (lf 3318163) (lf 8117459187627968741398) (lf 5435957261)) (node (lf 3288719377) (lf 1135024762163740677) (lf 3288719377) (lf 3288719377)) (node (lf 114912724033677) (lf 9371927876426256826426) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1022435873809694758) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 837765197262700590) (lf 8117450185926272122912) (lf 10268893333)) (node (lf 101717107957927) (lf 9297969756748374245422) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 1026938369496236110) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 5903597691702104670220) (lf 1859763) (lf 1859763))) (node (node (lf 221199) (lf 100064484245558) (lf 8117423177522647384120) (lf 221199)) (node (lf 16980091061) (lf 8264979113515059462196) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8412724223781565628506) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 7231799294908138962958) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1646725) (lf 3522871) (lf 8117414150532183326740) (lf 1646725)) (node (lf 12550758539) (lf 117653516173317) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575462789254) (lf 9298140897932261146678) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892521) (lf 1022438071759241238) (lf 1892521) (lf 1892521))) (node (node (lf 1543675923) (lf 3457387) (lf 7969786158045244817434) (lf 1543675923)) (node (lf 3959873587) (lf 1144034160575987717) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 963882476215320652) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 1022425979412856888) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627475) (lf 1026916381478387758) (lf 1153024869706203172) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 7896125293534955274286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 1080989262411497550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 8117243009348296425484) (lf 2023543) (lf 2023543))) (node (node (lf 11476967587) (lf 1135007169977434117) (lf 1153029269363392572) (lf 11476967587)) (node (lf 4228341807) (lf 1080962874132250676) (lf 4228341807) (lf 4228341807)) (node (lf 745551) (lf 8855473106447699329120) (lf 745551) (lf 745551)) (node (lf 1148555360443678910) (lf 6936696425724523053070) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 1153022669206519822) (lf 1138823)) (node (lf 56628003282983) (lf 981886982274367546) (lf 1153035866970128452) (lf 56628003282983)) (node (lf 4228325409) (lf 8486511179185817124916) (lf 4228325409) (lf 4228325409)) (node (lf 123709890961569) (lf 1022418279878557708) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155085) (lf 3342661) (lf 6493974572352735019030) (lf 1155085)) (node (lf 34637904994343) (lf 117653516222469) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 1022418281220735008) (lf 1941731) (lf 1941731))) (node (node (lf 10182981059645284720644) (lf 3391869) (lf 7010555469509138186272) (lf 10182981059645284720644)) (node (lf 93091568025198314593337364) (lf 1080989262411497477) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353681) (lf 9298122895628379537484) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952497) (lf 1022431477373730878) (lf 17248952497) (lf 17248952497))) (node (node (lf 14832378005) (lf 98964972666932) (lf 8117396151526836600880) (lf 14832378005)) (node (lf 94905178124558541550665770) (lf 9371909855430677545006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 1035951066443415636) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023609) (lf 7969786150348663422988) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1155205) (lf 3162391) (lf 8117504219226196017166) (lf 1155205)) (node (lf 2751782949) (lf 112155421147141) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 8855274924974350483510) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1130524462279262222) (lf 843875) (lf 843875))) (node (node (lf 783705509597364358) (lf 3211609) (lf 7010591492808599076886) (lf 783705509597364358)) (node (lf 105015105904783) (lf 138547525812308) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132458639373) (lf 1144016568389894202) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389533805) (lf 1022424878559035428) (lf 8389533805) (lf 8389533805))) (node (node (lf 963870385950048390) (lf 8926167047) (lf 7969840204539308245024) (lf 963870385950048390)) (node (lf 9002839869819446395028) (lf 1135039056553410672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 9371981929517390020684) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1022438075651555408) (lf 2056437) (lf 2056437))) (node (node (lf 4228128795) (lf 1135006070465789957) (lf 7969930285327948841008) (lf 4228128795)) (node (lf 4094124085) (lf 819754093865517108) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057749) (lf 9298140915524447191126) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007707) (lf 1153042460281896972) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598033) (lf 3457327) (lf 7231916391796985692180) (lf 598033)) (node (lf 1400875) (lf 1035940073407561804) (lf 1400875) (lf 1400875)) (node (lf 918844288368394372) (lf 981884780365381686) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13208400242012121219142) (lf 140752723279892) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 9731956877) (lf 3375461) (lf 8117540252421261557782) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 1144031962022789206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121509793800333) (lf 9298167921729048674362) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 1022420481317765168) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 95666571952174) (lf 1153030366995988512) (lf 10805780629)) (node (lf 135802505339063) (lf 8264961095818015064110) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401671) (lf 1008926169741606990) (lf 5973401671) (lf 5973401671)) (node (lf 8389566565) (lf 7305550241306580729868) (lf 8389566565) (lf 8389566565))) (node (node (lf 516119) (lf 963870384741597238) (lf 8117450199120411656248) (lf 516119)) (node (lf 4228341807) (lf 918833285667848244) (lf 4228341807) (lf 4228341807)) (node (lf 8523620443) (lf 9298185953719744233562) (lf 8523620443) (lf 8523620443)) (node (lf 9445872513900345131196) (lf 8117243010447808053262) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1384601) (lf 3391803) (lf 8117423157731438084116) (lf 1384601)) (node (lf 12685025445) (lf 119855693643854) (lf 12685025445) (lf 12685025445)) (node (lf 5436416071) (lf 9298167919530025418806) (lf 5436416071) (lf 5436416071)) (node (lf 1974473) (lf 1130491477735243802) (lf 1974473) (lf 1974473))) (node (node (lf 10134659219) (lf 3408241) (lf 1153022670011826202) (lf 10134659219)) (node (lf 12550840499) (lf 1026943867054456837) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192783) (lf 1080976068271784012) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341934) (lf 1022438074040942648) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14698373275) (lf 1080959577006932014) (lf 8117360117232259432486) (lf 14698373275)) (node (lf 3825655861) (lf 9371864819434403758126) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 1135033558256894030) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 6789122472035066576908) (lf 7986798679) (lf 7986798679))) (node (node (lf 8338730055520019054755) (lf 1144014369836744758) (lf 8117504244514963456060) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 981883680853753908) (lf 69823216672815) (lf 69823216672815)) (node (lf 1040471) (lf 9372026976508780085344) (lf 1040471) (lf 1040471)) (node (lf 17249067249) (lf 7674566188674247294990) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 548871) (lf 17248952545) (lf 1153011674090078222) (lf 548871)) (node (lf 88255274414891845003001860) (lf 918836587625283642) (lf 7969876249829001691198) (lf 88255274414891845003001860)) (node (lf 140200551833775) (lf 1144013269855010868) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321697) (lf 9298240003512342544486) (lf 6510321697) (lf 6510321697))) (node (node (lf 1006739467) (lf 3309885) (lf 8117504222524730900500) (lf 1006739467)) (node (lf 12684927117) (lf 126450682937349) (lf 12684927117) (lf 12684927117)) (node (lf 13490512069) (lf 9298239977124063477814) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 1130507970409906202) (lf 1007725) (lf 1007725))) (node (node (lf 12013723795) (lf 3539313) (lf 8117423161029972967450) (lf 12013723795)) (node (lf 12282388627) (lf 1080987064797626464) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 1008918473160163404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792661942320) (lf 855787289937690684) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 7010609516003201613862) (lf 10805797005)) (node (lf 101717107974313) (lf 1080959575597367342) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509769) (lf 981902372551442516) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023639) (lf 7969714092754625363980) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1335435) (lf 3244301) (lf 7305766415188206534670) (lf 1335435)) (node (lf 100616656707747) (lf 1026922978682372154) (lf 8117540278809540624454) (lf 100616656707747)) (node (lf 3825606689) (lf 9371972909123995729972) (lf 3825606689) (lf 3825606689)) (node (lf 123709622460577) (lf 140752723214348) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731940491) (lf 3440973) (lf 7674566193072293806102) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 119855827861588) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1035930175722340410) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1022425977802244128) (lf 2056431) (lf 2056431))) (node (node (lf 3691175955) (lf 3539325) (lf 1153018272367902752) (lf 3691175955)) (node (lf 101716973740181) (lf 1144039658738401380) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898621072) (lf 8855419052257054507084) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958563) (lf 1022431477776384068) (lf 958563) (lf 958563))) (node (node (lf 14832279693) (lf 981883680853491717) (lf 1153024870511509552) (lf 14832279693)) (node (lf 105016045559987) (lf 9371927869829187059758) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126020867820175514) (lf 1080989262411497556) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2007257) (lf 7674674273965792755724) (lf 2007257) (lf 2007257)))) (node (node (node (lf 188423) (lf 3195173) (lf 6789077440436839301140) (lf 188423)) (node (lf 3825606697) (lf 112159246417996) (lf 3825606697) (lf 3825606697)) (node (lf 46734412128323) (lf 8265060179407863906358) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 1022407285298987028) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 3359067) (lf 1153024868766679062) (lf 1187857)) (node (lf 8781505959783715651750) (lf 981902372551442437) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 9298122885732774887482) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177957) (lf 1022413883576811558) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 139646903238663) (lf 7674701306558673305632) (lf 5972893719)) (node (lf 34638441930775) (lf 1144052852273938439) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133264076869) (lf 119852807913550) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023651) (lf 1022438076188426328) (lf 2023651) (lf 2023651))) (node (node (lf 4228128783) (lf 1144013269854748679) (lf 1153042462697816112) (lf 4228128783)) (node (lf 12685107381) (lf 9297978767246163886132) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218715) (lf 9371954913417183887446) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056379) (lf 5682272792713718054926) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1187975) (lf 3424565) (lf 7231952420594004721684) (lf 1187975)) (node (lf 1400995) (lf 1135019265344110668) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 8412679167994082541622) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1022413882503069718) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 3539301) (lf 6936696432321592819738) (lf 11879456909)) (node (lf 132503030849681) (lf 1026940570734198874) (lf 132503030849681) (lf 132503030849681)) (node (lf 8707854107422429315212) (lf 8855473085556978401338) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 1022435874480783408) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 1153040262600785952) (lf 14564139161)) (node (lf 105015642742935) (lf 8043618181331607306286) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1144034160575987790) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852433461) (lf 7231790286609372577804) (lf 7852433461) (lf 7852433461))) (node (node (lf 794657) (lf 1008906381015384118) (lf 8117540271112959230008) (lf 794657)) (node (lf 8523341879) (lf 8855355988668131672116) (lf 8523341879) (lf 8523341879)) (node (lf 8523620431) (lf 9298239996915272777818) (lf 8523620431) (lf 8523620431)) (node (lf 14093884496544902529086) (lf 7674539167076483022862) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 7010555459613533536270) (lf 286739)) (node (lf 125906229436579) (lf 102260219002885) (lf 1153035866567475262) (lf 125906229436579)) (node (lf 139650796044462) (lf 9371909858729212428340) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555800657) (lf 1022395190134030348) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10403029131) (lf 3440961) (lf 6493947550754970746902) (lf 10403029131)) (node (lf 1062952877965000868) (lf 131950455947342) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14027399365) (lf 7896125300132025040954) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1022438072027676698) (lf 909387) (lf 909387))) (node (node (lf 7748434236364146507923) (lf 3473779) (lf 1153011675298037792) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1144037459110920197) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1135019264605585484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419363537) (lf 1022435875286089788) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684845205) (lf 837768490630152197) (lf 8117423167627042734118) (lf 12684845205)) (node (lf 12416639129) (lf 1008901980485746734) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 1008926169741606996) (lf 14564384921) (lf 14564384921)) (node (lf 17114783927) (lf 6936714439023520940044) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597603) (lf 3162383) (lf 1153025967741452302) (lf 1597603)) (node (lf 127005875364007) (lf 1080966174210916410) (lf 1153042464845299792) (lf 127005875364007)) (node (lf 1441185969645944864) (lf 9372026952319524274228) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1013430876934635680) (lf 1022405085873045518) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187981) (lf 3211601) (lf 6936723451720333836310) (lf 1187981)) (node (lf 97318524510351) (lf 125353251864660) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679437) (lf 963872580610719802) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 140752723378208) (lf 1859755) (lf 1859755))) (node (node (lf 118207768879251) (lf 3441023) (lf 7674674284960909033504) (lf 118207768879251)) (node (lf 103916265447573) (lf 1135033558861054054) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 8855446073854818779212) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 140754334285892) (lf 974931) (lf 974931))) (node (node (lf 990879889287708812) (lf 1026919680013271092) (lf 1153025970023153712) (lf 990879889287708812)) (node (lf 105015911276699) (lf 9371954891426951331886) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817045) (lf 1144040757645852756) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105529) (lf 7969840193544191967244) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1237127) (lf 3162407) (lf 7231844334202947633172) (lf 1237127)) (node (lf 1384615) (lf 963882479503720524) (lf 1384615) (lf 1384615)) (node (lf 55531042086981) (lf 981884780365332534) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604257418382426148) (lf 1022420479438716948) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 5435957263) (lf 3490139) (lf 1153025968278323222) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 1035945568885194757) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 8486484160886587736122) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 1022424878693253158) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 819750798753185838) (lf 7305793446681575456800) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 8043591159733843034158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 139646433132622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056403) (lf 140754334482524) (lf 2056403) (lf 2056403))) (node (node (lf 4228079639) (lf 837769595309211702) (lf 1153024871048380472) (lf 4228079639)) (node (lf 16980091067) (lf 837768492375031860) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 9298239994716249522262) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 6789077437138304417806) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187973) (lf 3408183) (lf 1153022669609173012) (lf 1187973)) (node (lf 12550791339) (lf 5637783557) (lf 12550791339) (lf 12550791339)) (node (lf 963880284776317062) (lf 8265123229802647207990) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15504023721) (lf 1022425977131155478) (lf 15504023721) (lf 15504023721))) (node (node (lf 14027202705) (lf 3457383) (lf 1153009475872096282) (lf 14027202705)) (node (lf 1466419) (lf 1080983766262743130) (lf 1466419) (lf 1466419)) (node (lf 5436465167) (lf 9372026955618059157562) (lf 5436465167) (lf 5436465167)) (node (lf 7449731119) (lf 1022420481854636088) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959644171) (lf 1008901982968873006) (lf 8117360116132747804708) (lf 3959644171)) (node (lf 7010591510958326464662) (lf 9371783754641110941742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 1135030259721961550) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549861) (lf 6789077436038792790028) (lf 16980549861) (lf 16980549861))) (node (node (lf 1335331) (lf 1035927978913873974) (lf 1153025970828460092) (lf 1335331)) (node (lf 34638576148527) (lf 981883680853704756) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523571287) (lf 8855464099248444571744) (lf 8523571287) (lf 8523571287)) (node (lf 9445881521099734106302) (lf 6125039686479826386958) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1153018271159943182) (lf 1204357)) (node (lf 15369412773) (lf 963872583764852794) (lf 7674737355146901635140) (lf 15369412773)) (node (lf 4228358193) (lf 9298140896832749518900) (lf 4228358193) (lf 4228358193)) (node (lf 12986944727638820388896) (lf 1022407284762116108) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11476885643) (lf 3195205) (lf 8117261029244364079126) (lf 11476885643)) (node (lf 1062952877964951692) (lf 139646903238734) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712329) (lf 8486421110491804434490) (lf 1712329) (lf 1712329)) (node (lf 614443) (lf 1022407286104293408) (lf 614443) (lf 614443))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 1153012774809681952) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1035953265466703877) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 8412679180088710447180) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175177937) (lf 1022424880303865918) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832607387) (lf 918833289090400308) (lf 6936804530807277813808) (lf 14832607387)) (node (lf 1531963) (lf 8043744282121173909550) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1135026961187029076) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 7010555458514021908492) (lf 2105591) (lf 2105591)))) (node (node (node (lf 172037) (lf 3277077) (lf 1153029266276384782) (lf 172037)) (node (lf 8486322024707362447494) (lf 1144016568389681157) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 837769591886659638) (lf 13356277955) (lf 13356277955)) (node (lf 9445746396616225063072) (lf 1022425976594284558) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 5301985295) (lf 3473749) (lf 8117360108436166410262) (lf 5301985295)) (node (lf 105015240155279) (lf 131948912214021) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 1035930175722389562) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023323630321834) (lf 1022418281489170468) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963853893275631750) (lf 102263641554949) (lf 7010609512704666730528) (lf 963853893275631750)) (node (lf 6936804533563976614036) (lf 1144040758250029158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134467) (lf 8855464088253328293964) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 140752723689542) (lf 679987) (lf 679987))) (node (node (lf 990895282853150860) (lf 1080962874132037637) (lf 1153029268558086192) (lf 990895282853150860)) (node (lf 9224218816401005428890) (lf 9372080992216517935150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605909) (lf 8265123247394833252438) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 8117450174931155845132) (lf 2056315) (lf 2056315)))) (node (node (node (lf 598023) (lf 3359023) (lf 1153009475469443092) (lf 598023)) (node (lf 12416589993) (lf 1026932871938015237) (lf 12416589993) (lf 12416589993)) (node (lf 112713432342723) (lf 1080963973643878454) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369543845) (lf 1022431474555158548) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288604689) (lf 3473761) (lf 1153030366324899862) (lf 3288604689)) (node (lf 7583703087) (lf 1135024762768031830) (lf 7583703087) (lf 7583703087)) (node (lf 130306960662733) (lf 8412724206189379584058) (lf 130306960662733) (lf 130306960662733)) (node (lf 2072813) (lf 140752723427366) (lf 2072813) (lf 2072813))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 1153029267484344352) (lf 10805780631)) (node (lf 101717107957911) (lf 9371756733043346669614) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 1080981565829988430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1728691) (lf 6493893502061884063756) (lf 1728691) (lf 1728691))) (node (node (lf 516123) (lf 100064618463286) (lf 1153025970560024632) (lf 516123)) (node (lf 2072765) (lf 8412553066105004310580) (lf 2072765) (lf 2072765)) (node (lf 1135030266232520908) (lf 8855446081551400173658) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 14020088509751603462204) (lf 7305586271203111387150) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1253521) (lf 3309881) (lf 1153024868632461332) (lf 1253521)) (node (lf 11879669925) (lf 117656670355534) (lf 11879669925) (lf 11879669925)) (node (lf 1035945575395639430) (lf 9371927874227233570870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974501) (lf 140752723296278) (lf 1974501) (lf 1974501))) (node (node (lf 1812111379) (lf 3539307) (lf 8117360110635189665818) (lf 1812111379)) (node (lf 3959840803) (lf 1144034161046044762) (lf 3959840803) (lf 3959840803)) (node (lf 53331750412365) (lf 981896874993238092) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 1022431476971077688) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111123) (lf 1035923578652311557) (lf 1153025969217847332) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 8043699246124900122670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 1135032458745249870) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800679) (lf 1153003977374351372) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 1135007170581987382) (lf 8117459208518689669180) (lf 12013838499)) (node (lf 69823216705583) (lf 1135006070466002996) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040475) (lf 9298194964217533874272) (lf 1040475) (lf 1040475)) (node (lf 17249067261) (lf 7010483402019495477262) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 7010609502809062080526) (lf 1204359)) (node (lf 56628540203047) (lf 981886982408585274) (lf 1153040265016705092) (lf 56628540203047)) (node (lf 4228259873) (lf 8855446060660679245876) (lf 4228259873) (lf 4228259873)) (node (lf 141302345474257) (lf 1022424876948422668) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1206973497100812292) (lf 3162439) (lf 6789122477532624715798) (lf 1206973497100812292)) (node (lf 26941189316623) (lf 117656670355540) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107537483) (lf 102260219166778) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1022420480244023328) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 3416479) (lf 7231916398394055458848) (lf 12147925139)) (node (lf 93091568025196665124454420) (lf 1080989263820882020) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1080987069898653896) (lf 9371909871923351961676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16174948529) (lf 1022435875420307518) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684894349) (lf 98961684070407) (lf 1153022671488221232) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 8265123225404600696878) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439131) (lf 1080987063388209236) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577667257) (lf 8117360102938608271372) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1220741) (lf 3211543) (lf 1153035863346249742) (lf 1220741)) (node (lf 3288670247) (lf 112159112151116) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 9371783759039157452854) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 140752723230734) (lf 1876195) (lf 1876195))) (node (node (lf 79174434898054) (lf 3227993) (lf 8117396137233185439766) (lf 79174434898054)) (node (lf 105015105872015) (lf 139646433132549) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947140) (lf 8043744288718243676218) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1022431475628900388) (lf 7584194637) (lf 7584194637))) (node (node (lf 1253401) (lf 119855827861509) (lf 8117414157129253093408) (lf 1253401)) (node (lf 9002857884217955877012) (lf 1144046255673950320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 981902380672499858) (lf 9298239989218691383372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 1130524466708447312) (lf 2007267) (lf 2007267))) (node (node (lf 270363) (lf 1135006071070359604) (lf 8117504237917893689392) (lf 270363)) (node (lf 8389107771) (lf 7896026217641687826484) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057741) (lf 9371927891819419615318) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 5534689832924518449166) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598041) (lf 3522863) (lf 7674638249566820237332) (lf 598041)) (node (lf 3959808043) (lf 1035940073541779532) (lf 3959808043) (lf 3959808043)) (node (lf 8412634141899923931268) (lf 1008906378532257846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 140754333892628) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10805715087) (lf 3391845) (lf 1153040261929697302) (lf 10805715087)) (node (lf 11879702697) (lf 1144031962157006934) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132676) (lf 9371954898024021098554) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 1022421580829409328) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 95663149137925) (lf 7969930276531855818784) (lf 12416393365)) (node (lf 101717107859607) (lf 8412535048407959912494) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401623) (lf 1026940568519524430) (lf 5973401623) (lf 5973401623)) (node (lf 8389566549) (lf 7674485122781442850828) (lf 8389566549) (lf 8389566549))) (node (node (lf 516111) (lf 963870384875814966) (lf 1153029269094957112) (lf 516111)) (node (lf 516155) (lf 7896125296833490157620) (lf 516155) (lf 516155)) (node (lf 794715) (lf 9371972930014716657754) (lf 794715) (lf 794715)) (node (lf 9445872513900345000124) (lf 1153003977508569102) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1646745) (lf 3440955) (lf 1153025968144105492) (lf 1646745)) (node (lf 11879620749) (lf 119855827861582) (lf 11879620749) (lf 11879620749)) (node (lf 5973286983) (lf 9371954895824997842998) (lf 5973286983) (lf 5973286983)) (node (lf 1974441) (lf 1022413882771505178) (lf 1974441) (lf 1974441))) (node (node (lf 10403094675) (lf 3441009) (lf 7010609509406131847194) (lf 10403094675)) (node (lf 12148170915) (lf 1026943869269082208) (lf 12148170915) (lf 12148170915)) (node (lf 62127843418185) (lf 1135019264605536332) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 990893081346408504) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 1080959577141149742) (lf 1153018272770555942) (lf 120409073868947)) (node (lf 3825655833) (lf 963865983540903982) (lf 3825655833) (lf 3825655833)) (node (lf 103971162662587912732344344) (lf 1144040757645852750) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 6936696424625011425292) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 1144014369366392839) (lf 1153035866433257532) (lf 1351717)) (node (lf 8523341879) (lf 1008905279020630068) (lf 8523341879) (lf 8523341879)) (node (lf 1040463) (lf 9372081019704308629600) (lf 1040463) (lf 1040463)) (node (lf 17249067233) (lf 7969714093854136991758) (lf 17249067233) (lf 17249067233)))))))
set_option maxRecDepth 524288 in
private def p39395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a6aac5ef0be635526d2c063040a348e4238818886319c433e86770862348c776871f26ee0b8c175827d1d8a08f476c92a9071e4a22691c23f04863b64762832d258532563e287c30a3a35a46f985f31ba910c63d98f4b0ce219f433b93730d4e10c43918c951d62348c0d187c51e9e36942d9891c9b4b1f146c84d239b4a3d3c2a4819b1cbd325635387231e961f1464a8da51e9e18442db85c11baa14546914da58352397c2a58f2f008613442324c959dda0eec3e187b70f8e32542d68cb51b52369420f926d2635207640e811911f220da964c0632592230264ac6a70e463d2c3e28f4f0c2224766c88d9b0b72145468444318f663d2c33b871f086206ac0cf81a51e9e3ac431b8e5f0c2215246cd44318cee1c7c9bb87b31e963d0c24282d10ce219f41bd937307761edc35886ff1c5200d406a8c9508ca12bc27285ad26f61d7c23087d1086e247479c891f0096223421881510c2a018c287937910354dee257937b03463ac29bdc48502a218542c2850f117e4de648988b09a6b0bac0414c959c523d0c3e186b10f8e138c79784b91a6a325469d83e124824c6a9bbcf430d62010c01e84e31e5e38a425c8a589093244c4245375964a2c9c04153738f8a1f0c70285f71bb94dc60718082a6df06ac1485241a48210aa9b6c5f31ab14dae17193698dea0b2a9b3c535087e11ba9b2c37906e204140ac8136a6c74d042d486b70a7a14ec135936184ce00c29afc0ed03da01fc2935249879649229aec189032e452a9adc30b06124c3a98cc7c30df64c629acc885112a23429abc0eb03d94d560778082a6a72254442535190e623be48188eea5bb1a6496e8880a5b31efc1f992d8a69f24a443d934d8f761f9c398839ca69749c448d53498e060b4416353478f7e0f6c96c52838f7e0f7c0b89347073e1a5c941534787be490a9a2c4671e6d198631e8660a687038405f53418d5a1d4c2d4533f88ce197299ec493010548e63e39239076e48f4184830b2625210e48b8842a6774b2403152398f8e1ad41398275247121de46a8876a67323d434c53378de61fb299ac78d0fd94c463e3875706120c2c98885aaa6631f1c99885a4a6671f1c2e4817d0b4e169435a93318eae0ee2407c80f12394cbe27c8704a65b1d7440ac81512361f3a995c26f0d6d4ca698786b6a64f1f1c13784050df60ec43a587f4a4df1b64937532584d20f2c937c0b50525231e49588c683031f1c0c084ab24de1f1c13a8181076d4c8e37987f291b3247448f888c9023204446c4577820a04f22b8c5770e9215c2990c6ed0f761dec1fe87e6a63f1eec3e6931d90be4c6e3dd87770dca1f9a3ebc6c50ebe1f5a98cc4050fdd4c5e20387eea62b1904322823291e720544798698919f204446752f98f8e4be2464c91f11914c4e2559311895200c2987c4a7094600c2986c75926170264220810d00614c2636c83cb25b54c1e974892ea60b190c3228030a607248c454c90311514c0638192ff923a247c47e52fda47e23ea97dc6d925554be61e787e2a5ef1b7c97ac7bb0fcd4bce31f86d325554bc605a829090bf4b4449448139026217a977c421069d4bb632f92eb90b64ba648a88eca5cf097c15252e587960ec2330c4670cc14b8e27a8704a5c3039c17652df8d32233496ec90311e94b6e05a8294a5b30bd41ce52d782b604d296ac5350af14b4e46392d19256246a967c90310b94b3606280c3004a01dc09b52cb81fa048a964c8f910394b1e183875902120dca962c43708e1198e0288663056a08ca961c041049207cc10c52c186b60e521a0c03b029a152c08e4337866e1d0c1a041038a6a1692080c10302021d6295fc2fd07614af609a8795026d4aee17d8372a46b1e4c91a52b98912148a95bc74b0eae15ba95ac03f02be020a950c665091a4a82959c76d06754ab602992aca5634aac35b87c503054abe1258249051d453e8a7847d08f645428a7d1590902453a956c43d08dd4aae3e382690d6d4a76132929ca543014495052a980a2093404152a788121bec20652a584ca1b64951c4a50d6d4a8611a802f08e54a7e38d8528a53b1be4164529b80a6123404152998c821f0c3c58758a52f0e5494ac76d067d4a4e0c28189067d4a461968394a51f06640cf833e908f2464423528b84924a2a946c16303d94a2e02881f304694a26028824b046d227e48b889ea50f18c431681e903d64a162888082a5071cdc2cd528184d20a540ca83b6a4ff1f04367876f0fb949f624b8082a4f749dc3ea92799236205443d8909073a1a5439c52778d0a1a2c39c839d121a245443f527580ee1652939c7870b1a15ba938c92b10f514963dd82f50ef60e9492887e68a3f147c03d8524a4df1d5c2d55237a46e16aa936c929125a2054407891b10fa1f443959256a4d70df4216526985fa0cfa933c7c10dae0f5c3b487dca4cb1e543ac52638f8a12942d452598ed21f042e69258a4c3204c449525f82e20e9292ec76924b71f0492cc6d70fc5495e3e9868b073949561088082a4a71f1c13483b6a4970e7c395924aa4a324b4927c91f10f94936179839ca4970e8434587cea49309a41da524786061042922c437090e1dac23052438f7a05c41d05241911648fe4958928a47b16a43ab83b6a47716ec2a752398b5248de29d853d006148d632086f9045e19a2919c78f0fe935ce36e86e11ae5) (ReplayFast.packedGroup 6 0x1943ac83750aca04da976c4851e093ce601f80411e7122fe45f87229e730bec79c42a98dd21dfc10f92ed055149b629585569e970fac52e87831689215e49588569e8700fc01e804105220a5c12e8269077628cc3df9347073a27dc17782f3137e3ce61c5833c9e5f010c037801500ca030481b4f05a70e018a762c063270e029273cc9e5130510a618b83190851397e28a8a649c530f2c5194431807a0104134843094bb0f641f58b4514a71bcc3f749e5816e2a4a471c3bb07960c7451988630f7e097c495887b073922fe355829090674cdc2878b44904b1e0c99b481b87b20dec2018407071628cc4c189bf0f7e097c17983bd08520e743dbd2711115143e58585e7152510c61e5829486831acc1a08041007a10c440d803d00861ac4271850f14c910c61a0803d008619c421887c50f861edc35887c70d821d7441284e31066143c52e8a0514a629141f085b7263d20ce3ae86c10c762bdc51c8a6b158216e41df844f0faa35543264825868200f402086b310371c7c14846a79206238a287cf431e5e12e4714450d9226206c031434186821cf43a2867d0cfe1a9c93687230862279457486710dfe3d0c758850d0f66143c041858f02b6058472f88bf1e7211f401b8e79008e3c140a78f4301b21a9c39182e3106607bc4128ec5048a0c5c691c0631a46080a412cf0504fa2092791c75d0d8218ec19e833b03fe0eec32787cf1aab238448a8920917f11cc01782e310673c143e187510e8a1f1c119837508161074791450f81c20b9c2878e40904b108c78a450f8f861f1c0e3840f1e4514367a1873d0e8a2ba475880d90f6a3d2c24281510c2a143445888af1226246445f88250b0a160c2ad850f08e610dc797803b089e152c2a38e5f1e9e4ad40d380e11c52390404380a08a1f157479c43418e7a1d1433e867f0d4e49b439189e515d219c437f8f431d6203646aa87b51e96054430a93911e863d2c242874f0e8a156c2c188bf117a244c48c88b11066143c1a093850aea03849c9c15901050d069628f2f097212dc7148f4f035609fc0d38f151d8a397c18c83409aab3d0c9c9858f010603846aa53939e864e4623a84eb1e714dfe158823295d32bf457487b4907b245c41e4ed98b26020a574c16315d12796026805313ca1ecc76c938526fd242e48f890b0e714e167a18f3909da39029bfc74f009e014c3a2857514f23d2c2b08f389db3013c73c49e580a2013c3e287c30ea21d141ba89e51cf23b641a48f049db3014476c49e5940227942f989d6a4db10c433e93850e8a1cf49bf87b50e3e19c433f86471dda3d2c9c88083256a04fc1c9816302b20e3c72f8eb11cf200dc07a80d7008e4e4c9368235258600bc762846104863cbc241854b103b207403153938f861f1c205841f1e454e467a58eed0e9e1d1435986a7009e013402880531cf2390476c82c91e7215d414f856112cd4e3e9c48119271b22f49c5c91910654e1633e843126fe03a4076851d0a324e129c4c4830b094e163238f4b1d624e14714538797ae20629c2c7c508ca175c7978f4f0a8e12f43088d06a6ff1c7c3d9937f01da3c149c28eeca70316cc9c0537f8f661c7c33f8f051dda4dfc0418165270b109c75853839b1e170469053818b7216dc683537f8d4e013435980510592013c3a2875106ea3c147768e791c823b641a4829f129d17669bf85d90bb617746ad537fa6fe35c42f68dc6a6ff17bc2f98d529b6f35742fc8db6a6fb36fc2f08d66a6f7178c2f38d50a6f34de49bd8d310b6a36829bdc5af0b62343a9bccdd91a5216ec6cb53778a3a020a542caf3150a2d229b9c7770efe322a5e3c2f305ea2f1a9b6c351125e21c648a8870a513175c0db490d922a243439c4865923e2192417c917105d49b63e186b30d4e1f1c671c40d058d2c6e58d8ce31bd536e6477888099c7374c2f68d84992b16d46a14c25915e2f5e48c882496372c6c2f7936c963736f42fc8d6495fb0594574c0eb01052a162f98a94886319dc218450b877a085c4e044318cfa19fc28584310d661a9c542872315d22c84591808301d20a4a574c7c71e2a3bb41df8425144e28947588ae781da020a542c50b08621f1c5428f15077e289c5128d34950b142c5908b231a69247605782928a1710c43a287c70e7a3c5428587b51e0a05942118eb08a1719dc1c9850b19c60ef4612450b872619dc1e183bf17ad10c63a2873d08621ed4285891d02ca3ac248ec50b0cfa19fc33b93731d622a1448e81a31e9d2a1635387231e864ddc07580832536013479c8e4109da2a12285c73d0e8a10c4338867d0cfe1ed433b93730f8a1a9c37f8f0515d236e457387231e864ddc06c8c951636162457e8b0124da020c7a780e10a1635562778e4096374ddc6aa808325362c6c5668f3908ce2a126aacf430f8a038472084ef1aaa357a64ac60d1e852b9e38f84271dd924763e2891d0f8a16dc2de8c9515cd36e6574873d0e8a10c4338867d0f6a19dc034858f02b636e473c491d923a16cc6c84db98f8a11d479c8d550ac636e2936c6131baa16dc6cd450b9e861f1435885d7032e12bc0d58e951c52138c0448461014210dc4128f39123211f4457850a95d31d1439e84310f6a19dc3e287c31bbe2ba42c9858f1be617646e44ae9886219dc3e187c71e0a19f433f9375084e10747768f2305ce103a573cae915ce)) (q (ReplayFast.packedGroup 6 0x1172231c04308c51186021846088cb010c23243b18f8e0ec21d9c7c707650ed63e383b4876f1f1c1db46598c7e19623f1c7c10fc51f863e087e08fbb1f043ee47db8f821f6a996c04d265949363dc924c9cf3010473c481b8d9a206a9a0c7c526814c560289314a48b010c92253a183ce449a405c80b00254e7e47182aaa73b02f4049939b812a1ada9ccc4730c8610fc3ac53978eb2043c9c353958d5e09d41398759272314dc29c8030a70f1abc9c3538f9e3e3c5c72884b5829a00ec25a53878d5a026c9825385a282473c21391a6a6a300b401284aca69f1b9432f532d81c64b9298ec43d08e14b9604a80bea5bb013402882c8a5a317fc2fe8d58a49b1ef43dd8dea9e973d2c8c1c0530ae13cbe1c78f2ea2db45b42f385e31ab145b66b785f91b8945ae1c7813106e93d2e3c385710ae610fc2384ed98b223b627a1c15b02b21ed279cc58f0ae93cbe1c680829cf301ac01082189cbf013c02883789c6343b485581cd200138a631e86e90efe38a26dcc6c10eba097c1fb8db89c53087c32f4db98dda22fe3dc88be965f28142e08a1096331d042b287b494534bac15249298eba1b043e7c7b90f9d23b61f383e1139920963c193188033206c00c47e7807a010c28a84e8896321c44904065807e01047278eb9062e3bba019c03d00820a5200cc0330cee0d04258882508621f94032801900e6224c476885d0462102c33891910fce25d44a989790d821d7442dc3bf0c951f9e3f383bf1452087c4e647e78dda1ee442d877b043e1f9c58c89290d824cb2476c8930f7226bc4a489910d821d7437683bf11d929761e38945807e010447ac76d24d1216e4f4875d12892096412885b0ce219dc47a89fd130e2c9459a8a390c761ba43bf821f077e097c9a38db90cbd20964128a5c93cb00fc02089e51315297601f8041138a27963b6883290b71e2442e9337138912c60198677096219c442d89e50fca01c41878073072a102c3b083c311262514529c37d23ad2796038830f00e60e543b083c313ca25d44a689790d820f9c32549e587861d841f5894506fa0f2c8e7494593d227b4360864a90b701940398019096208c43388071061e0e541a0843111ea27f42058987166a0f8c42d48f58f061024529488584be4d1a3e8c7b90fa121ee12f924c89631e2401987b90cee0d04258897507864cdc59283eb10f610c4512487b8cee097c179839d110a2254499931b096719c458c44b180660d04259878914a61b043b087b9078612c443d8671166a25e451483eb0dda23b612f88bf8f9e4b449a748ad920622b2258c3c30f12294c360876110f612c4325889387d60f844a944b1930e28e41ee84b090f70c0c13492e4902b0fb432544b380661b043b087b907b219c42598979078610c440a8a2889670f6401986c10f121d841a083c30c9610c499b84b18d8218ec3b087b9007a010c51c84b1130e097c179839d093621ec49588dd123619343ea85ad0966139c535481584be0bcc1ce881510f521f649392610855192e3dc931d0f9d12d62a5938e896328e44c3825f05e60e7437492dc8067206c01987470ce22cbc33b8b210c760d044c18a5d0c9626fc4c186e90d5a1abc01e804100860a4414a871f0776138c5328e290d861d9431d87bf04be0bcc1ce887b110224ac48188dd11ea193434c84b509623882019c81b00650c36186875890bb1db479c485b843e0df48c140338cee2c8431d8671165e0d044c18f4b0066192e4c186e90eda3ce44fb877f043e197c47588ed123e245443e885b0c9503069a886488067010c33b8b21137e1d941a089831e9600cc31d803d008210c451987bf04be0bcc1de839d10f624ac46e885d05220a5c35a81a309ce299436180c10c9921761a089831e9628cc3df825f137e0ef4179839d1102240c42e8671165e1ba416889e5054d00ce40d803290670bf41e4833e903700f402082e304ca0a42019c03300e6019433880190466260c5978041103626fc3b68f3913ee087c8b6481b806601cc0328671003208cc4c18b2f00e20104187881b13ee0e5410f837d22d5206e4c189e515761e2433b8b21106629942278f2e8c973d0c4c1803d00820b44152825d04be0a541e38a328c930bc41be834e806739e401944298d561c8a019d3870682260c7a58671165e1ba433b8b210c764e4401989f70efe087c154865f05a223ac48f887d1e8500ce01e8041006622fc019867716424e1c9c88f39137e192c1a089831e9619c459786e900e6019400c82330c760b444a28e5f0c9245343c489830dd23ce44df89450eb214ac037803f002a019440d80bd168a3f04718877708520c444498739112a244272fc789270a1ed24a2c2ef060628cc3df825f077a0e7415388e3a59e2202324c7b303ce2c2c31b85d114ca03062278aba806719dc590938727223ce44df82010c9619241a089831e9619c459786e90c7601bc01f803d002a0194020871f1e860a4414b888104ba09a44818a3310ba23d43df82a70d320b5472f803301823fcc18b8fc080673ce44df8a3305e61e244c18f4b128a00f4019837b0f66238c9ca8f81229212d40a684831d894e5699b840e9cbf01bc01e801500ca02f40f38f61161612d472f53918cee2c8439d8abb089e2994419c043007a20cc27184a5152617d457848338682145441953879cf23cba9c2c071002e) (q (ReplayFast.packedGroup 6 0x494aa42c3030eb151de3b69476a9070f0443d548185f64acaa3fc75f0fa151f63b887dc92131e3c37d8908a8f71da43da54798d160e8aa3bc38b0f6951d63b9821728e70bec1c58338a8e30994149546f84ca0b2aa36c7730eb151ae0b883a2a8a3100c181878f28a21fbaa34c6fb080a1fd2a33c44f0ca1519610b833ea8c70f2417e94112885518610b923ca8bf0f2495f4be797ce13dc5fa54438792510a935c3c324d551761e582690db24aac3aa83b6a8b709441765459832e0ee2a2bc3ad0eb11a6605b849d0556204c34c53c78ee64f1aa2ad395076d514e3628d2ea8a31aac1dc81970761513e3c187f0a89b023401842a9816e0aa2a25c7850cd151263bf87811b95511e0aa8134a88b18f43bf890ca8870bf41d954418ec21f42a1fc0b70dde0a9aa1ec13d0aee041c1d9543b843e4642a1cc121010550de35a8292a86b0bd41cf543382b604eaa18c24d046d4c363f587e9261a4aaaa17c21711d14d9603b8528a59b0bf419d52538796494a635d365259a1ffc635542d82ae04d2a15c21728531b4c32c54278da21182a12c17d2471508e2529400a84305f4a0b541f8dae0f5c3f1541d8a5a153aa0dc3ab0819506613483b0a82f12942e585a8a82b0bf43ac541387be4fd2a08c3b704de1042a07c92d101e1f32a06c6c10eba1f32a05c0930189502613492bea80f082c1474c73894a31caa02c43b08b9500e3c586f70fd9500636c80b509c94ffe44a88b0a7fb217c3e753fb917224929fcc2f307824fd29fbc43708dd4fd63e793f3a6960e7a9f8c44f0a9e12fc9dcc8a9116d173e2e793b8a7df174c3ed53eda2c645742769002a7d7093c11853e9820a4af29f3c76d07294f96228888900c54f8e485892ca7c3024405e53df820a4f760ac8134a7b71b5c3ed53d984b61a029ebc76927ab1b5c3ee53d387920eda9e8c25707294f3e40c885304414f3613783b0a797024406253c98d8649da9e3c21706714f1696987d4a787174431b523b889e15f4296876324754f061e78408a77f04ac41e880ca5031e1c03e858f25021ed29dec2650d6d4eee2e987dea7731b543ed53b781224d0a9dac091017d4ece37d93b18f061fb29b2d36518f54ebe37d9334a75b1bec3f953ab85e60e929d4c63f04ca1b4c35b53a78c9a153c45c88e4a74b17343ed539d8b7e4dfe36287cca6cb17a462b536381c6030a9a7c5d50fb531ce2e285a298d731ac966878d0fda1aa462b85f50bd231cc63d933f8a6a17242d15339a006070c7ef531784b21a0296dc02d02694b3664485ff18ad4b060828134a52315c42b7853902694a1e29a85a2a5031dac3405277889e1932635d27718d549ee07080c2a4ef17ec62b525f90162032762c0351d893c8e3dc8f22a4af1f149b1524b8ba24a1a91ec7c7250148de3dc927aa2d71ee492b4f39809a4e7258cce5f26c924ae3e292368d0f1a1c93b491f8f72492a154c63d055124663be933e8a170efc28549178f8e48f248ac7bf24bd14961f98524922718f49a749118f0e45aa487c749163124263e1931690f71efc43d490380a24dfa480c7871e7123e60ac92c091ef013c96648e98db24b6a46fc25325210e863df83a08c9b18ec3264117806e045a32ec63d0cb9081601c8204840f00e410342038072080a229c03b08a5114601d845088ab00ec22a40a3806a028a04fc035013d028601a80a0814b00d4052412b808e04aa08dc037023502e602280b884470124111422580920892110c0490441047601b811c823300dc08c4469809611a2235c04b08d5197e31e865e914b247c45248db923e237a40fc92b103d228649588e890db24ac436401391f2004a44dc8f91135212e47c884a905323e4414489992262262428c91310a120d64898834912b244c4504875912a21d2435c89510d522e646d88b89157236c45548e192064ce246ac9031201219e48a8866916b245445a489d922a2382444c8891139231644488c491672224459488791aa221a429c8d510a5213646a884c91a7246446948979232225a405c9171015213e48b884e8e73244439c4821921e1ce240fc9090e711a6647b869880c720840314819903e018a40bc81900c5203640b80628027203400953a3889e1b0c3b184c5013a0a540ff8650873b1efc1ce43a58f7e0e921cfc7bf073d0e8e3df83a28f9b1ee43e647d58f721f523e9c7b90fa5166e3de859a8c9f18ec32746518c76194298ec05326394b9602692e4a5af013c96b5343809a4d0a992c6d926491f9e36587e686831f041a0536780a64d9a924c7c724914dae132936aa6471f0c99153378f864cda99ac7c326694af602792bc8cc7092c33152cb807e4b2a962c053258915de027857682071f1408152bf8f8e4afa950c24f254108c6028823084670144119423580a208d211cc051047111ce029847288ef014c23b447180a611c2237c05308dd11d602984748fe31f0c3f847ef8f861fba3f9c7c30fe51fb63e187ec8feb1f0c3fa52338f8648ca11bc051046d169e3e285a68b4b1f142d243b98f8e0ee22d5c7c50b55168e3e285a28b531f142d447df8f821f7a0fec64503f9110e3218442818b013406246698c8219a209bc04f026d04e60278138827b013c09e413b809e04ea061c04d018502f602680bc817f013405f4123807e048a09ac04f02690866020821888bf010c22f445d8086) (ReplayFast.packedGroup 6 0x9d449555ab880648caac3c44f2b0d56a63bd92f4ab4f12942d155a580560862ad1c78906e5246631e8918ab43055c09b559fa5a6166aacec1590275566e49188d50e014c462d584ab2621566629a856eab2f203c3e754858f125212acac6d3052552163e39484ab274d4c49992f4ab230f9c97a558f86060ec2ac6c6f3266920864708820ab17501422e84370add562635388ccab0f193425f958591562392ac1c49308c956062b98871024a0d42abfc129213155f60b890eeaaf71edc21555798f861e3cabbc2fb0eb155d61688702aae707cc1185571825242b2ab7c2170da60a3aab6c8db11f955ae0b2956981da07b2ab3d23f25e95596180811f0675558e14b8293041609ac018542f84d250baab0c78907164aeaaafc76107821f3aaaec1610b29556e29a9416aab34bf438055578b7a1d7c3e65555aaa2056c09b92d70aca0d8caa755538cfe00640415551820e0424aa7c7a70f361d62aa6c3170405552e08481070eb1542e0ad950aaa93152c07a811aaa8f1a6c35484e2a897512c34044e989d21a842705545861209cc1db554388f610d408c936f08a1550606880350292047441b882926760004050553f909e088414c80bcaa7b034401a804701ea2072a9dc6a30d6a1392386c7170e1a1adaa9cc331024554de3b98658aa6b152c21a8450aa631bdc3fa515d87d60f741f18c3e91131144416c889105902ce9d985e922ba0b5c0599530aa6703bc294552989b214a29d0c0e90a4d4a06176808100fa16521bbc3770a5145768ae80b30dfe4a049d081e7200607540ed90ef215a15dc0828909026e52c603e94b0a743038437f91170df60adc3f95281a7424576059940325021e0c9d987ed0d361aac8ae807b01d6039406f84752a6613f4302953105ae54a2a99d03f2382489416b84f12a6317945bf515d8c024574a92c16503d945763c194030c0254c43da876b22ba1bfc30095250d0154c6300928ca847172ca11552f891a11d2a95c69b0d5213929dec6d92779549603f81eca6df222441d52818c02087637f935e81671bfc30080b326be02cc10e82d705a24cd435486ab0d364ebc94085e926de0a4c05a81a116e248bc3f085bf17114dbe1eb81a3171248bca0085bf16e14a06059821d05ae0b4499a86a90d561a6c9d784fd0a022dc405a9527280120be938888b085902e60cf82908167087416893350d561a6c9d780b901664a04212882f04a6183430391ff26de48ba940c2d705a2458c27e850104aa4bc45b840b38172087416b93af28061bfc05981e722c613f4304895b12ba459c24c87b32502020a059c0b9043a0b5c99a86a90d561a6c9d7940303ce02ca417c4270c1a4792059c07b05a21bfc8b184fd0a021a045b880b309c6195c14840b9843a0b6c16b86ff0c02147c25781e7092e149c07180e920063e2c04380a1104620bc2f480b88a0f020403c8526843b4ebc37f8601043a548ca9291c5092a149c07693a0843b4ebc37f860103ce54ac10e80c70a0e0bb48ae9162843b4ebc0f3952b0bd21bfc300821d0a0254b48b1421da75e1bfca9581e7266a1aac34d878d0fe20874a9791630c0a45a2a97d3af0c0254b607582ed22bb01f40f6421d8dfe087407581a303420bb4282c2510529087637f91630c1214148b3821d222f0964176446b8352069c14a421d8ab6039c0708f8b200600d40528045104e208c44a882f017207540ed90ef215a0644082856720ae4b5c8ae835b06ce11ac89a9117043a052c286552b83ce4cd4355869b2382449c30291c7034254a68e3952783460a4a980c6bd26015496300860b26be449aa91c0ef0a4e548604082ec91b349ac46c951f8d7a1d84a8ec3c30f9d546e17d94eeaa331a8435a828e89b71b5c265c7710fc50dde26584db0d6d0dbe1bb874b06dd545e36c84e6aa2b119422e8595004619ec76c551382161d62a88c0f50231218641a8860909b07dc10c46558caa086202fc05f00ba0184101884d107220aca87c1172a1b002404f550b8ace04daa84c3650eb1541e426882aaa0b195c230550381ee0462a80cb830bfe2ebaa7fd38b023153f642688388173021c05c54fb97ae0282a7cc08d01ba02fa9a6d23f24e24d32a7bc7550e8e0dd2a7ad2f524a349441ce54f384a20862980d3010f9953c6178837d063553be3c48370a9db1d7c2de87d0a9d703ac946533d80864cf2a74c65708c9539e2e89400a3f714d42b9513da3f6183489e54e58d064bd2a71cd550c995386376825f117d537e2a48118a9bb0d6c09d45318a6214b46cc54db821e00c2a6cc25f054d535e04680bca9ab07c410154d3808600f427154d185fa494aa67c269076952be18194aea99b055c09d54cb81be030a41fc117271620faa64c1cd1fed531e433831ca9570f94a5554c589ee346aa61c8d924d553061bd842ca97f524c63554bd84de517aa5dc7f727ad52e63619466a96f027ca5ac829106d52ce17983bd073d52c603b82eca95f100413783b8a95b127c26254a9a67652a2a55c1290f02525aa54c8c10b01529e3fb94a5879e4f5aa51c7690fb951de3c49476a9430c0c2009458a93f1b143e9549d820a04daa4dc30308065242a4cc16b24a5525e1be82f106a151661379459279952561c59480a9270c0ca48c26907960ec2a47c12906a1523665484f71931522e35583b8a91310243f754878eae)))) (q (q (ReplayFast.packedGroup 6 0x4e1c5e2c04f00a253da5e1c0e105da0adc15994ee97730944320928b178610345dc938e97872f0c35286af081a302498281e717894e3e77884231e1130260268067059e0bb25e2c6ad0d5e007404d80e1010616346db4bc38e8e1d4c31f8641262e123424b81350aea57e46db4bb983ce31fc1ed8cde936318fc32184632c321abc01987530eaa1cfc0ca80af0152069c13f9253067e5874b0f89b1260a03cc0878bb904ae1ec447c81e717aa308c1f0938e936318fc321846300da26844d889bb135a265cb0595e29773302439f8755067e18e431f8641262e1eb424b8bb917862f5460d8c23183a2ffc60887bf07e60bd498d877b0ec614bc9f14bc3ac12108c5decef70c2a3be25dcc63f0c86118c5e18bbd178a2ee4af18bc09813013c982873f0eaa0cfc31f86412b9e4c5c3d684972bf2302461185f917e1587e39f8755067e18fc32184630d5e00cc3a986410c8a0144957823512064c14079810f025a020c3d684972bf22f541ef938eac3b09fc3d78e479c8e3adc77783191c9958663578293051e069cb1095e4910f032c71d43c58dae1cfc1eb87e30d5e0f140d08293078a03ac36b83d70e7e1f8c3ee8805110e1d540ce9618910f1abc0d08839852a3ae4149482b9c8a053475543c587ae3a7c36b873f0fba200c40286af0fc618fc32086450c861f242ea84631d4a5874413882b110e20e40c881a71cf60a541498e1504a23ae41878331078a3a741cc8ea112063a6402482410f5a3a7401d863f0c823aac2418153262e143424b80d51d5120e6b0e8827106a18fc32184630d5e1d5439f8e451072065414a82931d720c3c19d87b11d56577c0a6811cac3b18fc32184631d4a587c41c81952c3920e67228e7b035a03dcb118e9710721ebc74e48399d3e0c6435786410c8a052c1228117106e20e442588772c2a0e1474c8343255e08d2b11ce9f04fe3a6cb1095bf08423a72b10c7550e7e1ebc19d561f834e587670a961b0a3e3aa2b0dc4b901aa0292b0cd28d0675585e18a814b022d585618c94d4ac2705440a48e58ac2320dc08c560f81ba535ab06c089013d3ae631f864529e5391e75c8e4f0626391a75cc315062e3ae2b05c61f2a51582678686151e1d015e21a8056ac0f00ec01c8ebcac0b07c46915601ac02205ab01c0d101b23882a87c50d102e209c9c5950eac034e2c08e55ff806e00ec72955fd81c20adc17655f38e8e1d4c2b78e451d523a9c75595df2be557a619895be82cf014c35786410c86187c24484732a520a54149804104a603bc0b395e9010557eeafc8eab0c123aa2afcc60d0c163cea72bce590c2a395aafbc71f27b157d607b84b4abe713ac2ae8d44abe339442a58f1680af157402b55bf8c7e1914adf55efa4e2218aaf6cef71de612e470e55eb8096011c73755e982b2184e3a387530c82190c23885748c1f184c756860f1d55184eaf486150c263d1aaf4cf3d0c223ceaaf3c6970b35573e3a387552b9d579631f864504aa08629d3c6c3089e4e9aaf1c501089e3c9aaf0cf2d0a963d22aefcea50a963aaaaeec2eb0e45576e31f864308c1576631f864127b24c5c9ff55d781d21c8a060c77f07c638a410f80c0abab3d247a086151d5d183e3078ea8aba7123c23055d18c7e1904036806b0d0157367568efd084e3ba2a94c0e92a51059e0b3808304ae5732ae7c13306e957361298290ab9703a429055c984660dd2ae3c5ff1aa556fe12982189b6f1f942ec8db6a8f33a7474b83171c894ffe7578f03084e3baa964c25b07294aa631f86411c8301fc03e8680933f248c48d88d524e251e4380493d892e1c7c44dc0ef0a4d1dbe1eb86678ede1f8a1b2c17b02ee00c202ac04700aa3f7a126d2c90afd015e242860909d611a49ff850880ab09343b6824d00aa1e9c8204055a5963f14024900d00aa0d7c80e824d06ca152c02b903686cb0124806899f062e401c08dc76b2585015e126804b248a40ea02ac24d009640ec02a9245206d0156adf8fc51c82012c81d83650ace41042ad824d009240342a5893d00aa267c02b86670c8e4b0c80383170f52407202bc04f0c161824801903f02ae03b404192a90492407418b900680ab152c2ad80070006015402b830f023620dc41d889b118a11442bf84af0c02182c3049003207e570e0768520ab7f09349ccc76d25954a8621b84609c83012c246903a8ccf001c02a80570afe115444d88c086cb0124806804b254240ea126c049201a012c81d8e411c7e09340ad856709160d9409c802d2a96199c2394365809e0db41b2866527310936126900302ae0124806804b2076390471f95bf2b86199cae2d54b0269570e024900d009640ec7208e3f285a00b40158107046a15b40408472ab7f0934801815700924034025903b1c8238fc1b3836d06ca0d7c963856d026d0ad615a82ec849b012c81d8e411c7e0934adf856d8ad615b43ac424d80924034126804b20760d940fd866504690936125824d202e109c80e55c1a716045aadfc049201a012c81d92a106da0d7c3da55bd849a08d2a84d2bd2a1204d2965c155259509ce1848273076156ee9f5866896e3140427e8b70ab731b4422d8658ab6f1b6414a55b581ce03bc27155b38f321e963d28758a47305f42e59238ab63037c9f047198e321c4c35b55af8bfe17ac5c155ad894a17142d353118eae4c4213ac6b504e6) (q (ReplayFast.packedGroup 6 0xc0498985aaaddb1724b7356eb8eda0cec090867301055ba621681b906995ade37196b6adcf5b8c1b285a50b4e14f4b72c4ab00615b8e29d84a90b455b8625280b52a2d4bee25292faadbf09a417e88e9041609a499288e90db20944176804100ce5aacb3956dd805e10fcb5956db84de0bf411596d9841607f255ac641156a4c12942c51725095b5eb6b87570b455b5e2d385a30e8214ec19c820b06c95b3eb6787ceadab1b34b69c269051d28a610f8a291c515b461df825f12525b3e9a59346ad9b1ffc3f956cb877e1f3c48d927107c21dec9a3869127f95a6648d86912d314abe13486cd255d5b26134958ead8f099436686b6ad8b123423756c38b925092b60c53518e55afe18183b6a9e71b64adb94f305255af6a5882ed024607ac0db48db8d76236c71453fda7fa4bd29bbc51b26ed5aeeaaf934b29051a663778698ad730c0c92941678d3a059a1bbc0e906ed554e33e9552aa2b1244a8a54558f8e5152b58c6b12d61503e35e940ead531af4b54489581aa2252a7fc14d29fd028e11e80a28667057c19953958f8e4e5296cc77b25b155ee1de957aab730f44adc445188fe1142a0ec75f28395ade35e966aaa7b050ca9e56b38dee5acaad4c6df2b512b9e0278ae6ac43052cb1044698c7e11a2b0ac23d2c29578e1bd95e2ad6b052408c553588fe54d2aa4c1472a915536122954ca85f0f24a1756a78da25a9aa6fc25529bd134e24b84d2aceb0f54b3a465584aa1952b15c2532c55570e0aa9638a9ab189cae1476f847a5352367c6cf0edd20e634e8838aa73057ca9c551b8716546a48cc6e7123153760ac94dc92271ddc48949038496240a2e7c8050b9d55ce124957280ab011402a52a1890e4a82ac9c4912bb554c63c59530a8571dcca15469f89124c721a0c69f06814b1624392c4a5b30fccac992d8ad671e2cadd56b1821a02640c156af877a0b5cabd56ad87860b5c43e951ea81f503cad4567d860259f2b55d30f26b605d41db56a9a7fa56a2b50c6b92d42367c35d86bf0d7a366c68396a71b41133e9de84cf05215a9e2ea876e8ff31fe493f56a59a924e362f98d8ea6c305349c65257816a18fc252925709ce1adc0bb817b08b64d82abdc3dd2af64e0ab51c2e328e15a86b4796771b455a7eb478da2ad3b0f5c3f0569ba6a6249c3e856778f0659dab4cd271073956e63b9821711d256e4135826700620c0408f833ead2f12942e585a6a8fb0f4ca3e54a590065292b4ac6830d1653d2b49c7930cd15a460c2818d01e15a3e2ff8d48905b242c437834e88a7018402d80a5105a114a160c27105824e6ab46c0e327695a2e2c48570a9d3124ca7454df8cae086244cc0f7029a537a228c55d0c12160a003c03b113214340038450ad1303849f056878dfe148a329c69b0d560a3a269c4d30ca61192b42c7870af15a0e07180bca4fb096493e56818132025c35b567f81da14a2b3ec2ff006159ee071852092571b2c35b417f925605fc01856798d8a127c2dc84be95cf055c57356778ffa4cdaa0ac7c7282959d62ea84caace7494c955967182f205d4982541d8b825072b37c49d097d59b697f8704acd70b5c38145cf8ed2173ab34c7410e921ed2b33c5710f0e243c2b75665891211c2166c2cd1ab617d46df42cd8bf617c46b342c5859a1aac16242a78dc60a9ab31c63d0dba23cab30ce0b0cda3812b2fc7690fbd199e3678666acbb055c09b853d0b45596e10681fca84f509c27244e189c2139436892a0acb3248c3538650acaf0c0c9e6565581be4ed2b16c6bd2abd149612f8524aa230504a884895ac5a13ac44a551382b20d6c09a410d821a544ab29c4bb2c9f021cb27565180fa01e40f6564f81920282b26c1f104411e7e3cf87ab0201592e99d88c10b05592625780a0ac8f1bfc28f5645895e1172782c08901aa3c14458429789325912146c28d0d460a5a13cc2790d6d59160b29622a9ff1604a7f88bca8db124c230411b8eda046a234c2fb28d910ce0168433026e156c2345633886e121c22e562789221652458c0d52c4d22be04480a0912b22c4457889517ae58cc23e8468ac87096c041564182ca037c0f6563faa9604dab1ec36306d61d62991c7fd264558ee25b8450ac7303f409b435d86ba0d4c3ac563784aa4a6ab1ac78f0fe158ce00680a0ac63005c00f8082ac5f005400e8082ac5b11f42758508ab871254ae1529f892e187c94f562b864a0862199c123064e0ccc3ac56298292540aa82c4932a09207601b881cac4f12e405055dd8d9a5772b12c15b2939588e01e80e501054e0e1de83dd10f549063bd83e706fa490497a44db87a6136a9c0c43b08c54de69c09378992b32546f55379a6f24e0c2de85bf1a094e069c09378855f0abc15d86b6aa0f03dc2a695428147028ca8394d4ac4303dc18b8116ac3f00bc015846100fe048ab0ec07b00f21184b0cc02f04314e3608c938d0afd582e08292d6a4eb01ec93a4207847a07c410355f98a4e148436584e6a7ef121c9fb527d81de49f2af1d38f083a3c2246dc64f11b623aaae7d2af12060dcc11a4edda7c63b742138eeea7c7108c2128edaa71f108c20c8ef0981302449824bb99d1a185474548398d5e20e24d8c38b2b7d0f161e286d70e7e0f5c3ee87f71006201435780330fc61d542ea85cd2c3226c414a8eb904a258840c883310242047c9298bb91786) (ReplayFast.packedGroup 6 0x2740d644c1900a1302410c7632f7913063ff8d4316922d14b9d97392f6e5e046f58821105a38141ef84c0905b09941e8943889830f443b68b49168a28a413283d116922d1426082df05c23b6482d8dd3105a322c3c4949507160becb809199023e0484b758281026e573c1ba482d8f7e0bd4416505b8f8a1db43c3853502064a1c2b9817b2dc615bc356967d0ad920b63b1863b0a5a1e04485886f291d1306227876307a220b426048218ffe5ce4bdb973b1a865e046f583d10eda2d245a28bb707ba2084514c37b2aca5b5c439c4ab095259f4018820b067120865db86e307a2208410b866d2332382c645937310e520865db83d11a863814227905b296220841c5919904220bb403d840f08ca4742410c6e304be322c5148e0b0f0a20846e985890a6a040c2b981770269208612f86e305ea1d8c31d86bf0f7e14b43c08821093a361282dc7c5081e3b7c82d51998eda51ca82dd05b2352466408f93810f320ccabc0c3d116922d14bc097b904ca5efc7029439842e55bc3d786790cf60b84a1c8336af7f1d8c0b89731119a5ef635393c8af03127c35f87bf04be1b8cbc097bb9c0a19b43818e0b2cc623eabc0c7bf0c765e02b9dd7390ffe5edc16882d72f725cec2e485d31bd6350c1e882652ade5e1e70281712f0d5cee40287ff05ae5ee416897392f6e350c35f83d104ca55bc7028763089e5cec6f584c10d425eec1ef882caf770f445a48b4506f65b5a260c2650d7e0a4c147809d03fe361432884f9093a239445584c0905b0f44132956f1c0a1d8c5a48b450d361a849438dd30a5a20b41c596d6905b0f44132956f1c0a18ec3df8c8b05ea1e04416821b19c55cee1e881712e625cec466828d11520274a5653b9a772155abdcc805176d5ede4028cf0af6b02d4a00953b09d25ece14884a32a095ec620e9124af5f0f7412f83a0af5b23bc48c57ab8a964592bd4c3d1016a54ec93757a787b650d2bd2c1b906a15616ac294acaf4714d43ac57a1918e49c494154ad8b6a52b22c5c58b02d15e7e1e8942b042e51949e3825b09260a3405792b4af3b0c1c018579b837610ba226c44d0896497abcbc6e12f2d5e6623084e8aceb1e4c11783749f4f1b54b3a4fa59f4e12dc7d2579789f21c02bcac2d105ae49bc1328b6e8d2721fc2cd869312195e4e1ee91a0af231df448652eb854a4bac32f40998ba202d48ed8098adb30bfcb6c578f81fe048a08ac11506395e363df88cb11a224349a9869507495e2e248845cae6316d4b985789ab7210e2bc3c44f0d761d8c29785b5093e166c46686a70c995e161e886d90ba202d44748033036606d410b820b0c56047ca7384e909464c3c0368460a3b70f440f481212e99419e8ed90672e315e0e250859aaf0305c496fc5b5093e4b7a04cc6d90d5654acadb80332f01025e36c801d012e0264adb978184224a12b6cc2672db15dfe35086b505295df621d9772899f099421c86d904ca18fca158217099d10e631f86d3285610e4bb944e189d2121c270577b808200f41465779830603fc0db57778df6101c9195771aee254da234d42b08d210ecbb857758a221182bb9d42b2ee3124c22e4d398d7e1aec69c576f805a060abb6c3df07d22db2a32c77328c94a8e36592a29df74734311912890c704440d4831d1df6218abb5c425226556262da9588a48f49249239252aed310948ce576787c610babb2c49d09894b7e96f9730aec7063414a5761a1c6074484e575f84160a52b9cc7ff2e715d760c6833105193fe67fc81db21495d6e85481db1ffd5d667fa81db21415d5e0829512a3b75c642a4854d23b55d5680081db21555d4e2119751838a07247e8506bae9e5d42833d0670a8e41aaba8d09f03b63fcaba7c1c503923f3aba6c5d1016a06daba5d01503b642da88fc54b223d3f0682281db1f815d267aa81db1ed95d1e1e39408ae8b04d403b93e0a65f1b849975743838a42daba0d00f038242d213ac27526220edab9fc5a50b4e1d5c35a83b6ae7b0724807507b8a9a41eab9dc5b503fe085cb9d5739900a0f2cb9c573bab123812b9ccb49168a5b0cb9bcdeb2e6b17d46c255898ec6113cac497318a5e5cc2b99c7870ae54e8e35388a927455cc624f859aae5f47248cc842522555af697096bcae5b55b43815589ab121942b95c4f91b095ca6a89813502420cea21cc4390d6d5c9e2488460ae4b1b8c3815657841e00c2a08c4012cad46ae21c845c916750441d9406380c622cc284505ba35a416c8cc85490f6246aab91c5c902055c862e987e2ae3f0584091571d8d5216aab8dc4f509d1228645088fa9dff056c09b4efb9dfe3bec40f40998132023c2725719a3ce41b42a591dcae2f14bc2cd4441888214fa998d3310d6a169ab8ac2c726860b3ab89d2b725ae15e2b88c22905915c3e11482c4ae1b563c3559232ae1713a42728043261d225625d8894ae131ef4297890aab530f9cad4570791e623eab82c6cd0e4521ce12f82f5043e0d3c15292cf10e55c0e10d82a4a80f099ca03570185f6082cb7956ff82b204dab7ed6fd07c20f6c63056fd997a0f9c61b53498df24d22b7dc26f257d5be637482d714515bde9e580c501260edab7ac77b247e49c497a8691268d5bce136822903f94ab691a848d26ce4ab42d456f19252246c938923f0eba1b049fa83a10e621a4497a56ef8d821d7432753138eae))) (q (ReplayFast.packedGroup 6 0x248443389230d4e1ffc1e5973f18ee50244168c1907860df4a78842b03fe0b44329951925e65e52416caf715f620b4bcad3c91bbd502663b8269174e502416b842b06fa3064af8c41128bd126e3ff849b26b717d4656449b89365f3c260875f0d7a04e43e6891b118e1ffc9ad545dabe23c7a9adc30324a652440b584012f022e2a971c4832c95126ebe784c10ebe1af409c87cd124e49843ff97d12f2a126c64e8a39147630fc5b792e308560df45ec809787a2025a971ca3b14720eec1e1809717b1126ebca97d109821d7c35e81390f9a249c93092e3093610aa810c1c92041126e26087ff09360df42fa8c5aa5c713043ff83c3093714bc3af86bd0f9a246c463892311aa5f549ad816b0b36126c34792e2a6b74924a68925308220ae44e28be913924d6ca2e449b8a5e126abcad7d12f9e13043af86bd02721f3449088670ffe0b44be997d5193a30fc5b7979504ca1b6405a83d105222f64bedc1ff29e15f562fa97d4afb31b6405a96ef03fe0a42bebc52f02d6126e2cd97810936539c68057d385a25f44260875f0d7a04e43e6891b118e1ffc1dd83c32f2a5f4c0b597812fab4c946805795af2a3272be9c8b305fa4c945f457d1af9e130409c87ff2fae1d7c35e87cd1236231cb98816b124214bc49188d50d4e1ee49e497d32faa1c0437097d907965f42be9cc3f2fa6339417894450cda33aabeac4f91236231cb98816b12461a9c3af97d52fb35f641be8c5aafb3249c930891b118e5cb421657d587965f52bebc4c102725f3c3ff83c307761d7c35e87cd1236231cb98816b1246235445486a72faa59e422797d30e021b84be857d589f24f24be897d3947228ec5b78bd9105a3392be8c8b305fa2fe2be6c6bd2f995f3e26086bd0ebe04e4be6d7c90f9959862089746827313043ff875f0b5a17042db81392f825f2cb3096f708024ccabe5ccd5174e5f1e181840129215f0609c97c70dc60b5c14c87890d7a5f043e78923124e23549308705085610bc27a837b03c218bc2c497cb18e656b43ab817d2c4a103c1b957cbae7e3272be3c2990d7a335469597c70f9e5f2649188d52d6d5f1e57d83bb07865b7c60c413982725f1cb9f96f6acc32dbcb308b7caf8f1af466a8c77174e34acbe187cf124e4984be2caf715f60f2c992809705a230641be842aaf872bdc57d83bb0786025c60c4139853204e420893332ded5f061dd948f2def327451c8a3b056904e637182d705321af466a8c7728121f3c491892711aa4984382842b085e13d41bd837d03c218bc60c87a30b26162417e83c92aca04e4b7b9752a8130eec1e18c1908225022470c49d11c121464288224af7f0efcbdec75f0b6e5edebdb87d0904314b441057bb8f0248dabdcc37d06395ede941891a98ab1b8462a525f888e497a941d271118e0efc94157b180a2014c334579b8d6a0a42bc8c2d70dc65ebcbcd94d8af0f5e8448d57838f9e246c93888c7250716dc94157818a5e5e0ab9fc3cb2b015cee0be94d0984b5ec48d64509984a1422b9cc3cb2d855cb60df9730ae5707cc1ba571983e608cab86cc3309f230d2b80c3c92d855bae3c69598adbf0264b6f566182fa56b2ae7c5c902fa040aad5c50301a21c1434784c2ab031724a47c17d2e7d51ce20d8427229551ae07b8116a6e700dc01d8556a3530c0c201948b2b55218e201970c8983201c3ff880516922d1443184c1235237ac15ac4a50f8a174436c80b52dc2500428b851118e65b9cb7184610eae099c1069257052207f412c82b4a3531ffc4029734a1cb05c41ef94b29df72464450870294531b8438144578a225b8c2304097816a476c3b685d104ca5e1493788e9012e0b7c170820b250a020ca0084e908ae1ac4356930b261e59f43ac87992ac9232631e979090c7201470644c1900a1304b9c87ff2f6e30c41de82f30ece350c43185c91bd63bec51496610dba1afc381817111fa2324b984a29a79228a446e86911e0349c4a354efb8ffe17246f586230b5a5ce4bdb83bd0f5e05c4780841f08363bec0cb90e490c71ffc6188d4326e637ac43187892e721ffcbdb86bf23523814b30866d0dba361427c87ad0cf21c0447f92e91232374c29a9287263a15ba8d4c7672792237444e927111fe0f7c8d45439860a5bca8d4c3bd05e61afc1ce86912e561c02431c7ff1862322c1be97392f6e0f6c9b98deb1a860bcc35f9439235238146c286e109f2218c295872f0a5a1c046e988ff0b121e1cac051a98ffe350c3239583235150e63ff8c8b06fa5ce4bdb8d43077a0bcc3b386bf0f7e50e47028d850dc213e433687011c1623fc43394450a860c72a1cc7ff19160df4b9c97b707b6350c1de82f30ece1efc31d93c911ba239c938886b29660c740b585430206207c3c08dd2a6e71ffcb9c97b71a8630c496fc3df02e23c06b9893592965218e61883bd05e61d9c645837d1e0211143d687af0cda5c648e68e0b26e6218a780cc3119160df43b5863f0f2e1ebc33c8f0123ba1174a02830d805a00bc1864869917221a28e8c4f92cdd46a63ff844f2e725edc64583db081a4822410c781121913063ff973b098216b431185c90ba637ac3ff8d4316922d14b9c97b710425ee441697871a8528a63b186bf2e5a4f22410c3d10d7e127c3df825f0dc65eec35f849f0a5e18ec3b1844f10424b7c47988b702d6228c2ab94ad0222) (q (ReplayFast.packedGroup 6 0x5be27d84c10ebe1af409c83bf0f9e249c930891b24e2248c96789210ffe5e44347816f074205ac17c85c90206369417982f7255a56b43af87b91a3e34f4234c52d11910bde4c382f685f30efc35e87cf123649c4493926112464b3cbc886a705f60be2223c6950e6a0e721d0c6bd077e1f3c48d927112461a9c9fa94b305de369417cc85d05f20e2c3c483d105ee52548cc93c7024258e40ff837500a2025cb778d3a85f317242c496c114da416a17bc989056a2df20b7c68f027213041df875f0d7a1f3c48d9271124e498449184fb1242219c46a88ad11521a9c3ff85c105f205bc0b683a1088e0bcc17b8bf9093a11a2223c39d0d221a5c13084690986111c01b8039063d130e34b86910096011454c84f909e511a64e184c2874313ec2e4813909820efc34782f902d6040c2e083d1292a0484b1c81d121890be626085c10ebe1af409c83bf0f9e246c9388921116a248c46a88a90d4e1ffc9fa83a129661cdc17782f705f21a5c131937308d2130e4e38bf909f24cbc16d84c288d317243b6885d095e1e243e283d108d24664788910103fe082c3ac94670a762c9c1b2468f827213041df875f0d7a1f3c48d9271124e498449192cf2f2213ec2e483970ffe10343478823179205ac08188211b4a3c1c58c837d0f5e4752783c13909820efc3af86bd0f9e246c938892724c2248c96797910d1e1ffc5e4816b0b92040c41082651b4a0bcc1ce869116321d7c35e87cf124e4984490887110ce248c46a87b906fa49ac18e81b90a865ba41a8944504361e049a48dcc9b4b27144e482b517d12086260875f0d7a04e41df87cf12421ffc3dc826507a25e147838c491a3e0bd44104bc9877e5e9c58cc9fd14020ad462448238ffe04e41cb840d09f61724260875f0d7a0efc3e7892724c2246c938892110e2219c49188d511521a9c2e091ed07a2208c0b5816f02da040c58c82f3073a1a4434b8261179227ec4ff844697930df4a7896e9007201242234b198ebe2f2460782f50a19208ebd394b317911a3e2e484c10ebe1af409c83bf0f9e246c93887ff16c2261c4c482f52f4e05ac15a810316fa2e742e0850d8a5a5eea27dc13907be13043ff875f0d7a04e41df87cf124e498448d92711242219c49188d511521a9c34784fb2f022bd457c8c1905e652cc1ce816b02de05b412e86910d2e0984aba8823088e34ac2e8850d2359208e3af87cf1242219c2e08b191a5513ee34784c10ebe1af409c83bf0f9e249c930891b24e22484433892311aa22a435387ff2f022bd457c8c1905e652cc1ce816b02de05b412e86910d2e0984bc184471a56174405a93d30a1a10ac217870507020e0c0f081e5037213ec0d78ec525963dd2286c5d105a25c0a223c50d085610bc38295ab07020e0c27f84468a1b0b6416d84c309fe4f244118383088f143440688271016027c22384c4904710b418d81e31b49130e25f882309855e0e2608139077e1d7c35e87cf123649c43ff868f072e103cbc08c1905e60e74348825d296605ac57c892724c22484433892311aa16b42e08d2b016a4f4c58c82d1056e10ac217870507020e0c0f081e5037206ec27d81af1d8a4b2c7a84b19816a1b642d68b18af0313043af86bd02725c5e1df9782ae0702d436c8b19852207fc18f8111035e18acbda4823888e027c40588228d1f1a3c260875f0d7a04e41df87cf12464b3c48d83970ffe5c5c2078b192a36097c16b86e32e055c5e26087ff0d1e1d7c35e8139077e1f3c49186a712364a0c57d82fb10ba0f4404b97951a551e960ff94668d1f13043ff8139077e1d7c35e87cf124e498448d868f07b649c49a3825d072e1034bd387a507b60efc0b881bf2f9e10b2b7bc6d9016a53c421581ff2d930b4414847a582d61e941e891ed0c4606fc89b53d3a506359a58cd283174d1e962e085b72f0a34aa347d28318ed07d62c4878723f504e63d287ff0d1e04e41f28c3f07d22dbc9e98a3b14720f642e496ed0b4e009c18296f3045207d435497148f4b1a3c3ff813907b24f4c1f28c3f07d22dbc51d8a3902ee05ec98296ed0f121f141828229163253bc29a87a4a7a71a3c3ff8cd50ffe4d6c347c68f02714cce612919c8d1f0f6499987ff0d1d49b62db97168d1f0f6426086bd0ebe0f2cba392492d9205ac93685b70a5e1f34491891b11aa231cb98859b2f021a3c5fc83c32fae13d430f862b0e0a107c89f526d87ca31da416c1b921691e6617e93d28937452c1d5913e82731ffc24d882d19aa5bdc3cc87ff093620b466a8a3b147213043af86bd02721f3449188d50d4e1724b73830524da5bcc0ff820d28ce3392936cb6f05ae4cbc65647998ffe126c4168cd52dee1ffc24d882d19aa1f1451d8a3909821d7c35e81390f9a248445a85c92dc65b9c015879924d95026227966ea4db30fc20691ed07a22f641be88d923aa07149ee90cc8f3319140158027095e28ec51c875f07760f0c5ec876d2cfa5dcc1058ce506720cfc2278799022249b4199482dae7e502426087ff105a126c3af8d2b0ba25f04be55409ae7e20b424d84c10ebe1af409c87cd124e49843ff8d2b18ee5024be197c4af9f31dc1be8c18905b126c260875f0d7a04e43e6892311aa1ffc41686bd07965cfca088ba705ae1b8c38284f91acd5e561c59199278e07fca338dde905b126c09c84c10ebe1af43e6892724c2) (ReplayFast.packedGroup 6 0x433ac2bc07f30ad6196297852d1b7d618e99a86a9267d61860b59722b0bf4cd435485cd250d59be227966ea10b151c842585d80ee1482b37c4f72cdd616e35087e2b0b316ec6a1585780ee148ac2ac6bd27e9614e37084fd0e01614636e8700ab8b02d414652b78f861e343ac8579256e056cae2584f90025632c26c4bf309713d431a43a587e20e92c24c25f07394cbe35f932eb08f18d43c698458ae21224bc053f3877e4fcc3e847e18ba61f82c21c3bd0635610621b845eb07f1f1432086f9254921564628854aaeb55d4ab748e18d8a2382c1ec4450ca160ee0948fd28fbf1aa427347718ee21f7a67dc4fd0a0233eac1cc50117b560de36b947cb06b099437a82e3058d60ce37a82c8af970bd41f997cab0630994164428184ee0a0435b582f866206dac16c0ff2e3d14963768524ab2b02ac25384e49eff09a4aca47738ee63dfac13d69527f91a36297868cb047097ca72578db0461f6a349c01f304d0e9617a87bd02e25e3434983a4a9cb0e749a5d34b0fa91a362db94e50d0a1a34ab387ccb0571704c0d56a98dbe5aa25e4c13d0aee2f22a69c6cb29a55c962e59724b0531af43e6582780d2048a34cc3fb0c7a1a62c12c043007a139aa63d4c71241608e3a085a2b043087c43f8871069d607eaa5813cb03b125c290581b8dbe503a467c25f119d1a6610f8698abcf0994ab743a5abce0e92a72c7b912162434496892129c95e361f882f502e25e32c0cc2f3063d605eaf7831ea9eb0fdc376825f29e9132e1ea84cab02b5f5c3549286b02744dc479c1c9203d233e377849d11e5220e0b885b72486220c9a988cf124e1f54344926cb0231aac14955a78b96569ac07c6cd052160361148370b0171d5cbce84a90b55154e49088b50aa55396a7287ccb013116c22156e5adc65b942d1417b82f612ac2d5580784525c52c02c6cd0525600e2529286adc3172cb70569b87825a6ac00c3f52d755ffe06f80beaffb34c46b784f91bf55fb6bf68be2aff705f492957f98b8248dabfbc5c126fd5e76182979cafeb53e416457f3a50e1aa499a57f18d6a12a4255803300615fbe2e684daafdb307c27c8bf0afd71e343ac57e9adbe4a9c99a57e78bfe33e27bfd05b1efd5f962d181970b555f8e29a85aaafc31ad42d457df808200fc19f57dd89f2354abebc78d0fe95d06ba0911cafab1d2c3fa57d3a5be308abcad79517aa0f0c66e57d1a11648c42a59220af9f0bf40be88b2af975a54b6557c58dda4bd2be1d31b1b815f060be94aeaf7705f4b4b55c78bfa571aab3d56712355ede3e286f525495ed62db87ccaf3f5e7c2ff85f71ab95e7e6ed85f51ae15a6eb4d887aaf2b0efc1de8c20af0b408c0e49140a6571bd499555db8926576ab63c6f52d8d5e0e2468570af0315cc2b8853708e15dd68b491e9084e471ab92c0b503655c0e0ea9022ade71f0c37d932aa88705f4a2156e9894a172c94356df8f1a1fc2a90c07b2a415b263e186fb25495af61e49238ad03408c0ed90c6acaf02dc81156398a5a1a1aafcc3d128cd534e03a8043007a01bcafc94d2ab570bf41e49308a97f40b486681c1229551be39084e2a8cf0b8c9e9c26524dd4f361e882fd04d259cc474820b2d5521b6436888aa693079c2175313821a5a040c15309880a4f321c4c2fb02420e2419d52ad85ae5c9293cc49108c9215e1ee88fd11f6241c927885724c25e42880c2d7220144e60b89730a2031b8c382505b8086010432c4f7facae5dc2783c78d0add36962ef8cd09a7b079c1f2842c86a307441a84097900e025a69dc06700612f2629e9416964f14544104b199efe44ec25c913895330834b7949c784ca51bcb8a94f9115b07cc148482382fa09bc3cc4821894a539a099c1330a72043a279c86b124d130e37a841089831044a4842b58e3a5e7a09cc5c10b6e34aa04bc1390ffe13046a082b5012d130609c87ff098633bc26085c107be04e43ff84c1012e130c67784f3185e1d7c1df87d11242246c938882119124e0c5da82f3296605ac2e481031ba24ab417b8e0890430efc1ed97a70a1a05ac2e481031ba113ce26081390ffe130c04b82b509e51e96272977509cd0ad659f8b4105691a1e1df87b907b60bd43c0868724f21f3a279ccef077e1d7c6a085c10fa2248c48d92710b821e9464486a70d8a1d7c27947a58eda0efc3e28b3f16825e9c1ed816b0a1a37443c385350b561a561d0868f8d5a1d62286c2f50ebe1432261c0970ffe04e459f8b412e71025e09c84c10ffe1d7c6f485b7012e30bc1e187d11236130c9418cee89f71b6405a96c8898713043af87ff027237a42db8097185e0f0c3e889210986350427d83030686174413494bf07964c9492988e9080209440ba96bc89f7219c64494f103fe09a4984409782721ffc2608de90b6e1d7c04b8cef077e5eda04bc0970ffe04e42618d4116820f24a0883c92dbd025e09c87ff098635042608de90b6e1d7c644809719de0efc3e8891b24e25e9c9a3816b04ba5e1204bc7ff0272130c6a08b3f16825d1c04b8410898713043ff8139098637a2279c2fb07160f449e391990f4a380a261c75f0b6e1b143e6891b118e5cc40b5892724c22cfc5a092832e5a075c2f88cef1ba211a4617926b2d723222234c7870eda0bf49ca879887430bfc98942f987a24f1a0b7d67d0eb104e609c83df02dd0bde3af87b908d1))))) (q (q (q (ReplayFast.packedGroup 6 0x20c24b8493319a3504c548db2976b0b44170957b17696496c9189b116822cfc35687530d5e1d5434e86450c860a440d58193015206942d480311bd204cc2f88dd0b2470e2cc915921877e6482c91c6af0d3a56fc1475921878a3832c8fd56501524c12c8ec7b509324c5a604c1051811646e0b581711bd217249a059198e8e18fc320873f049e1ed4c8bc4990d013b7e7788edf084e3a82c8ac6410c8602dc23384771c6d644e04b8808b2231254293590f8f2a100c3f85371892a4dc2c86c3eb05ae46bac85d1690c1a48ba116c02f045a11c2c84c2d7238d640e1df87d2b2030cbc1ca5265af3a4992ac6c7830ffe1fb2511c67d0cfe020a50fd9011446563450f8a0ca453119c9144a1f8bf617d450c96c1143d5636ac699031475641e82190e1038245a2ac6d58d145e281cc808a2300ce01b4506852309f21ffc029804d320b40fc912c4f124495636c808a23320628ec400958cb20717fc506558d941a56342fd8a18ad0b014c0279684b203014c0279901143e640cb42c5352d09640e30098feb1fb1e3429a98fcb203176c50658ff80da01a42ca58f7944616f450958f18dee1e2cbd8515b8382456c276916089e713cc18f5637808258da977c77b07ce1922973d8f125ce63dcae792eeb1fb013c0298578b1f72a3c5468030a5df4bbcc7cc5eb0bfe35b2c7bd2e731e24bbcc7ac5fd0bfe355ac79c217262d5c4e3a59712a5df05f459f8b4125dd63c69738cef0bfe32a2a23c795060a1d62973d44725ce63be66d85e919514b9ea2387e5195217ec66292e730c5511ea2385e902fa63bc3c697e30d521fb43ff8b0716124bbac77d4470bf617a46e187ff0f061fb4354817d2fc6169c2e48dc2a88f2a3c546817d25df0f2c13a52e7812e32e2478c425083e47ba112c349044923ae07e94468cc31bbc17a83db0f02087c33088eb11e2493c4098875110a4bbc97358258d6a1a8cc1258ed82fa4922c10c5bb304163aebf186a92fad63a68f990750a964802c73c1e731b1637637498dcaf1b1bb445f53078b724dfa489d31b260e244a921c48908e548de179876129c919863be866082df1db43e286ad095605ba347c7c50d1e16aa34ac76d0f8a14d43c686952fc51dce29d853d0d421dca3b8c3d50ee11cd63bf978c8e67097ca1f88e324851cb605584e68e4f1ccc393872d0e6a48da94fc0e9253d6396057828cb17362e448d58e3a7923554a5c52518eba5b2a45fc8bf31c61cac92858e3a5ea1c9445f58e18d7a1f3aa3ec6c928f9637e334843d2d8963761f78885043e238c15258dba03e44dc0e090c28cc31b9c33058d987ca49aab56c3e32d59635e0478030af471f14bd158d58e6e1cbc39483bf2d330f84b4a98272d321f3a9bec76d008200fc19e51f18bb24df23b9c4ab094a1dca839d0730a9a47c2c69d01d2182070489a4005800a080ac68c0492c0957161e895c4a5e31b6497855bb8de256eac67c48d08e15a8e36696a2919f1efc46758cdb19a137ab3ad675081d63360d584e2b17b62f469c58cb92424f22c64c5f51bd5631e2f48d66b18b025c3f658c38b6e5032c60c3bf07c24ff2c5fc5e7194562f66aa93c8b1770ff4c0d58b9a47e4c82c5bc5f70bfa361a16ac2d526755f862e4817d2fc21e62c5ac6c12aad4cde4009336a78714549e158b18a5a62c2c59c52f089e16d42ab483f81ea050441f58b18afa153aac2c44f2b0a52e2b78c3e12de1474635d85c1089e47449e4526382d6498ac52d8a526fd62bea9098ad81de148a8e8d30323a162ae0b88ceab153170469c8d550fa962863bd97cab0f30efca7058718dea4a8a674c6d919d15ba60b58ceaa5a71af4aab4cebae624b4c9e44ce981324f32673c8572d6d33662e880b5199f1b64c384cc38e821cecc3c87ec994f1b2c9954c978fca025a5b5c5d3100a61d2410c5d330e917162e28ce9104262846754821904233642e38ce6904317a465345c58b8a330cc548cd916d6325cb748ccf0bb6329a2e2d8a90bca336222bc5c510425b84adc8456b15362a466185fb194d62a65b58c972d82339ac50c5ff194d339ec508cce996f122c2394b6b996e4f2449188d5194e17fc2f48cd916d617ec6614b6b99d632dc04b984f275e339c5b598a785ae4cbaa88c4f528452476366891ca96b52d4a8858a5a5fe4402c51c51509d1590e24b9642b14317d465353a58d92200c3b493a492170bc43b3890ab13f0b5c217589d8ef65642c23c7ff0b12611ac4dc7830fe9581611e9604b133012499d5897827604d43c3954ab12b455c8b3854b20ad624e18583b8b123107c8eb588f9a72113cac2584d8af6152cc26588d824606b2c45c9210f9d62263709300b10f18d40ce862cb10b5bbc6aa940cb0db120c2429678b0b7235444057f78d9661b2a69c26505c60f44ab7532b8f8e4caa952c7c525494a8e3e292a28fcf1f9ca6954b98ec652e29e4c75f2fed34e63b193c88ff71af469c45c78ff6171ab15c1f72c55245e2e683cf02fa0edc3a1985b122d4c363e3930cb107052440e58218d8659babc6c2f5304222122e3c5c731021f6cbc6873b0d521fb2c40c69b0d4261fe3f687490b4561f62db85c11a4d61ee17189c6b0f3172435485a2b0ef125429058758dae5a72c39c52f0b6e0e92c38c51530df139427484a328d961b628a8722b0d71a14aaf58698fda4a9c3f858678252) (ReplayFast.packedGroup 6 0x272459b8989147615d49c18a9b15be5eb44404edd85d63b2276dc4b91a2134ee1c787af2aa52f163d787228e5b1914321806f1a75140e1e586af014e1a744d88294825b39fc74084271cf5029e05385030e5a2d040bb8bc51db600f43228643103e02bc0548031025a288a76dc0a70e5a3b26357869d05213aee0d282909cc3398471681c11cf53ad61278232903f1d4c35787550d3a19143218291034a02a40c994da8e5b140c0bb872d103e1c74757481f9d76108c38e8f028e5b0f2c0bb80a70e59140e0bb86410c8a3ad440f85029d771c747894503814e2f140bb87470d4a1ab435787550d3a0dc42818ebb081e00ccb394ebb82ee0b8c75a4503833e0624b5c85029d6b3ad434e80a70d5e0a3a75ac0a71c3b1abc34e80b89c0705943da4b479d763bc418b8e50814f579405383d10e7e0e22053c1770e8e1cfc5a387b50e3a19f4af28041178a1d541e8833b023e029a5a3cb4702ee01045e287470d4a1a7439f867d0cfe1eb4aee872301063d0c1b94b4782ee34d45a38d738c4e55aa69ac7470e7e1c6c3da4b4782ee1c7c38d93fe928f0f4419d49198082094469a481f8496207a473c6410c86159c239487d8d5a1a742d684df04024de243cc5bd0b7e344240fc2e304651cb63a3875505c60ba414193150a060dc2053d3050d3a190cab180a724a9197643e89288c7359c41db43738e8e1d54320864506e6240ca7b4541ac123a7a281c6af0d3a0a44171840e88d71ab434e872c870b0954b1b8499289508063228643246d05de31f8641070a19749ec87b30f5e0e2c4d88497092605dc7a48f2d1e821ab41008c0729ce0f0c6888f13096e12e47a681ab1c4d0806357869d0a8e152c7a6846b1cb905de0bb83850cba190431f87b30f5e0e2c9ec8479092e124c48c8075136257441bd86ad10f236d41008f2929ce113c6a142018d4a1ab43aa869d1b6a30c43b1967329ce33c46a183bd05e6113c69c88e710d63c9c18e81110ec619047058b472c0e180435286ad0eaa18e434e967329ce33c46a187bf05e6113c69c85031d7a394c46e8201029a150440f877d2c9524661c2863f0c824f64249838b0f5e1ecc32e863f184e36a443c8e0507863d247968f130a8e152c7a681a91cb921e634e873f27dd0c6e17983c10635197670183850c7e190495493d90f66372424b865d03da575232ec3850c8218fc4d893d90926581c246847907161ecc0bb86af0d3a37cc5898df918461aec36e8f491d863cdc10083c51bfe0f0ca8f8f131246235438182d105b60a4432e819f1d5d19760a8841f2c963c842b0835b1ced0e163a3873f255237241c287b5093219740f695d88cbb1d1c39f87b50b12126432e861d2bb1197635687530b460b321c2cdc91ae6190431f92a902ee1eb432e8e030c02187c31183851dce3b6c74d8ee502a6025c06c84850b0a230443c8681047609541278eb51d8e00e4c4c4879900a123448c43858c46187c3008bc506863b241c280d7012e0b642138edd1df23bdc4a384852bca095419a8287267a393470e95ed2a810e163008ea91d3a3aac242824702a60e1443c88c5012e1612764c6230c3e180418795e5012e0b6c16c8947084e51e40d484211d3d251e75b8ef91d3a3bdc01c8151090a1614460933b009601244a38ef51d92093c94d4e03878a202232ec3c50cb9372631f864100f701ec03c86808cbb202443b834302ee35cc6e4865d0dba202431f8d7302ee025c6d480970d7a1ab4357869d0eba380c44e96ef0c9a07fc222828f05220eecc70892311aa1c0427a84df1a2212dc0cf95cc9c071abc3aa869d0e7e248449483bb08424f8c14782931d3a57940cc833a9b93202432080971b5d1976404865d10ef025c6da465d8dba3b6c320863f0f5a3b9c357869d0d7a1c0c47f88fd113a4ba44078dc9092e1a0412a828f07766384392865d08fe21da6e4c6dd0d7a1c0c47e880f11fe227476d87ad1dce3b94242887782a6180431f80972a3e16144618877070a0914b778da89aff190432198ce9ae7190431f81770e8e1ab434e873f05a2096498b8e03092e123424984990f6a0f14404891909be025c6888d4f09f23cc42788e3a92331d4c31f86410b5a49cc48c8e011c0a35e46b98dc90d7a3bea48cc9191c1635fc3ae988892331aec36e870311fe23f4974880f281a361448c8dd2a46f0d949a04e0983160eda701c0e105da2ed63a38755056e0acc1b84b419dba3a7c74e84211d350e6e3a387530c5215ba0bbcb3f02ee33bc5a086a50d5a1d5434e967282ef18fc70186411c121d1c35687550e7e1efc0bb839b0eca0bcc5da92a932321ed41b8837509320f6434095d900f207b4c8d85890c3a52cc6d98dd12cba6194464887e976b0f1491b439b985e0e6c0bb87550e7e2ed419e988b09321eb40cd95d8b11730bc1cd83d50e8e05dc39f87b5246f2024791c0971b652ed631f8e030eaa1cfc19a83c51e4638321cdc177324218fc70187550e7e0ce40ff83c51c1a1b043ae96ef113a622a0bbc177071630ba0bbd921324a0f14706830f176a20e4adf825716822cfc3a986af0eaa191432188e90152350401881770b5a06547419237034e043c1cd88f91e1148de31f8e030d8264841ef923682ef3c442dc8de902ee4d025dad92507160e3c617863f1c061d9412b837b32422d0459f86ad0d3a0f1470686c1176a)) (q (ReplayFast.packedGroup 6 0x28ec4e282d4966b1d5477786410e7e2cd2615c0a7081928ee02780511cd12726169863f185628ec00f80691cf227240918e46947730ac1e28a3b168a30c41de82d519e128ee1e18a3a9ccb1b743814e018eaa4df439f991e9857029c320873f05a61d5419c928b10fa1a94357863f185601b4026898905920b8c98b4c2b85a61d5439f833b26fa21f4357869d18560edc70087c9077e3bec5b796a3052655949c38cbd056e644c7904e0190fa30ac1e282d30eaa4df439f9565260a029c320833925160cec43e86af0d3a2edc054938705260adc4758ef11d9a0d247354c2b814e190439f82d30eaa0ce4945833b26fa1a94357869d01fe4c140488e0118560e5c0c887e3081a0b3c5db4c2b85a61d549be873f067603fc98280a70c820ce49458c2a9c030b4c3aa937d0e7e0cec07f9305014e190419c928b077e30ae04880a70d4a1abcb388b6f081a0b3a59ac33906764a2c4758e6890fb029c3208645053208e443e840b1d9a087c7638b351e120efc1e28e0a966b190432280a7053208e443e840b1d9a087c1698ef106fa30ac59a83d51c152cd632080a70c8a0a6411c887d08163b3431f821f1c025b44763487d8eaa494c3208645014e0a6411c8e650532029c320887d043e2cd4b384e699cd20d247654ec78b8a087c5b74e6588223b326e6c6c10eba5964a064daf8c821914ade4d7f8c82190c2384b13a6824de2574c39504ae0a3a51dc9c5077e28ea43eca01166e087c4c4438fabbe3912169c0a70c7e190412d87b30f5e0e3c16992a927b2125c1ca887d15d20cc458787550e7e069c9478636961f1abc34e829495d31cfc3d7869d10fa1f7412d80a705a64aa41ca863f0c824f6424b95d11b924cf43d98755252e07fc76e8da91b6a3d047968edb310a09fc2d684b72f52344243ec25b014e0b4c95483950c7e19049ec84972ba2372499e87af0f660cbc43e82831db5237e3b18ee490fb0b4cae88dc904b64aa499e80a7072a0cbc196830f0f5e18fc32093d9092e11e43d98645046a3b0c7a08eeb2bfe036c7a48ed71cba0534c6846399cba57d47494585abea39fa16ac6af0eaa18e2169c7af0f660b4c3a387530c82013c0298b370aea2a6c9a28ade85a71ebc32080a70c8a096c11a8ed705aa0b4c17185850f5e1ecc31f864328da49522c2c2d324e619f43d7825b0d4a577495a42d58f5e096c05386af0eaa0a6416a80770b0a640420883b1246d16163d987af0c82029c31f864328da3b742c242d58c82029c33e825b256a0b542c2cdaf043e318216ac7af0f6618fc321946d1db90b4e33e838f0c021ebc3d98641014e191412d82350d4a18fc34e86430e465fdc28e845f1afe21f446f92b505a60b542c2821f1b99161631f86430cfa1ebc1c786a52fee117c12d869d0e46147432080a70c8a08d43d98d7f10fa237c95a8edd1b5d0b5631f86430cfa1ebc1c786a52fee117c12d869d0e46147432080a70c8a08d43d98d7f10fa237c95a925485a757fc76a8ec71d9e3b447248483009605342a58b950b0a0b4c16a88c091bf029c320804f14022cdc4c48613043e2b7c76a8e650ac23b4243ec7af071e1a9412d869d0e461abc96e887d10364dda43ec7af0e8e1cfc03883931e86579435786a525ba1a74587438f8f5e1904053864504b608d43a386af0d3a1cfc1c78ae916222c5443e88df14460e4c7a195e505c62c3e40f828e91bf1a94357869d05ce0b24071872290fb096c05392a9072a0c3c57486411bf237f436e863f27b2125c23c8b151b924cf46f98b1316222c3c3d787b30c8a08d41e28dff1e923b5c7a0887d01b64a347578151084a581478988df1d8521f63ae887d260149ce31f8641092e57da574c38f0d5e1a9432080a70c8a096c11a8ae924e61c7c16480e3251a1ebc3d98f490c163aba939cae90f5e1eccaea94eb17892ba63d787b30c8218fc9ec8dc9092e4a34aea438f871e029c208438f871e2ba43d780a70d5e517c91bd15d1e412ba61c787af014e1abc5b0945f16de0f6c79045038f5e096c3a3863f0c821cfc9ec8ae917890e3e321863f28da1ebc3d98641014e191412d82350e8e1cfc1ca807f1e86057c1c786131dae48dc28192559dba2e5291bc7b30f5e190c31f946d014e373676e8c608a07190410f8daf1b9a0f8c2be8f1e871f308c6fc8baf018231fa053c3c5014d05de70f84bb1e4d029e1c78b490a06029c0bb86a50d3a1ebc69d80e72bad3cc61de8cf09def0f0c1df8bd8871f029c0bb8503071e19f41c5838d02be048c0d2963101ce3bda77dc03d0152047c982438fabb60e3a5e2c6a50d3a2f1251dc6a50d5a1d5434e8bd9139259ca1c7c503014e05dc35286af0eaa1a7451d8f312822563c1db835b0cfa1ecc3d7838f1df61c8a1c7c7b302ee19f41c7825b007a1d1c3a9864101ce5a24797929b166e26242ba8a9b322a2b7a798c0a70a0605dc352869d0cfa1ecc3d78efb05061c8a77dc0a70a0600f40748f2f1dba2b1251dca3b014e096c281809d007a05dc35687530c7e0e3c33e81ab032602d405785a91e5e4dd457d8ac514da1b04c474a3b8a0605dc77b80e714753bdec9180a69deb1abc34e828e9db71ab434e84e31e82389c7968edd1db53b9636098a89dbb578472e450382ee029c28189b11dba1abc34e829114770b8c053838b02ee1d1c3a9869d0c821ecc69d804f00a6) (q (ReplayFast.packedGroup 6 0x165219dc0fd26090ace1e286ad0d3a003c15984e71e561d4c2d193788567003c79582b31d12166435687530b46000c72986af0eaa1a7439f8199034a3a9478583b70fc6181c66583bf1bb10ace0018e530566063470f42b38006394c3568753001e168c795869d0e7e0274273818f0fc64de207fc04d01fd080e32086432485003e0018e53001e000c729819100bf06fc744400f833a3a92001c0031db63bcc0888247048a3b847328ebc8007017c7938edb1de6052c0018e6d01ea080c70f82b3022e20dc007884b01b63bbc7708ecf06e63b1a159cedb1de60c5c18a8ebd050e3c2a101c0031cda03d402f8f271db63bcc0a580d5001e045c1879296801f03d40238f271db63bcc0a580370c82190c4188837107a4cec23c847d1e4a11cc2ad812b06860d2451d8ece8007017c7938edb1de6052c01b88e7128e20dc15980031c6a011440b884706763af418b8117001e080a604c6450c8600f4c6b433b80be3c9c159803711ce3b6c779814b000638d4022881717ae251c41b804f02221d5432286430e7e0104af2830f0676045c07980f700623a240478e1f1e42593a001c947106e013c76d8ef30296000c75e804118123a2407b8117061e5792001c947106e017c79382b311ce3b6c779814b006e0c5c08b8003001e348a159cedb1de6031c06d80cf01aa03647708e351c3e3a94719808d1d9e0acc05e494780be3c9c425894701b6033c7778ee11c6a3b3c642c24b05664c524a3c05f1e4e239c76d8ef3029600dc99d804b1e4a123401b805f1e4e239c76d8ef302964cec0258d7f1e49239e23c848508fa239c794405f9db604443aa873f128e3b6c77992731d4a32149398ea500be3a2407b8edb1de6052c9a28117106e212c0888e651d7a1904322841d1e2e240c3b78ecea4e73b6c77980ed24e638cc7678ec706e6055c79681eca4e7017c74480f71db63bcc0a59345022e20dc4148ee126fa49cc70f537d9dc23b6c779819f08423c2a9a2cedb1de64a5e18b95e51d79017e76d81110eaa1cfc9a2805f067a4a5c41c405f80be3a949a28edb02221abc34e8e65269f0624149529780be4a5a9a2c05f030e3a9202fc05f01964d1202fcedb1de6052c01b86410c8a108c20e84271e163c5c770827d0326240c75e8e1f1d9e0c5c0f8805f31a14d16b468e349e5b18ac796529783123a92947c2b727c149ce069960ca4ab021c04f52378632045a790c177032e3caa777cf2701b6035406c8ee11c3e3a940cf827f1e16585475e4ee5856e49ea76dc7af1e5938ce0758e3305320964796871d05d938ce7968e33027e053c0a98ea51e5218a49ab4e339c663b6c772824100923bbc13f8e1f006a205c4068bd7109e0884005809e9ddf012475e960703e24f3a76dcedb06860d244758e6c9dcb18fc320847919123cb276dc37b1cca394c75e8317029657fc0248e331e5a581431f864108f23222473c8e71e4939963aa873f04fa0cec75c4e33848238cc75e81f11cca3b8476d8ee51d4a213c63082211cda0df477780fd020a394c7449621106e212c3b74eef86860d24a168e6c9dcb3b6c75288451c663af40f8876f2a9a0c4c729819b1e153b6e21180d11e160a0c70f4ecd856e535a719ce331dc2399606b80d308423a9470f819f1e1538ce1bd87550e7e09f413f8eb91e16387c19d842301aa3a947968f2702ba18ac9ab4c8984b21c743404c85884e3b82630c24106920882615c3e716b12cd634e873f2e41280606580d71c6527fe9c795e31ddd0b4e61581b9037638aa053c04d00a20b3a032c06507ca029a163c7470e7e1ed40b08a22814f029c1e282c705a61c74404887d812e3182169c0a7058e0b4c76d8b60858f01941ec80a70d4a1abc51d82c716c20b4e1f4806585a61a7439f8b3510fa27fc9ff8f1300ca068c3ed4065814e18fc0328c83191621f44ff8b351252248c35396ef03fe0b4c7898e1d27fd21f659a80a700ca27f4500869d0e7e0eec3ee887d191527fe59a8f1300ca029c4ff8c8b014e019459a873f0c7e320c16987470f6a564c7968c851892113c6304c85966a1cfc34e934e93ff2cd4766871f014e18fc0328c830eba1b0413e8ec705a227ec4ff82d31e423c0c7618ed712523d0412281f11246249c35392610c9a10bc240814f01b22064429822105320f2c2054b35814e19040328c850c7e320c59a83bb078a322c36089291246235477282d10e3a39946444ee58d5e1a74053863f00ca320c1e28c8b166a0eec49489230d4e5bbc0ff829105a61ab43a9819f035602d40c995cd0b5204e46304b35814e01947728b35014e1904642863f19061d74c4281ff1dea0b4438e8c891df71b749804ee5814e01944fe8a010d3a1cfc2d687e319160b5461f83bf081a3c2259ac3c5191521f61df82d5187d019643e8b3500ca3b6e1718ecd85a63b2e3a3863f0c821cfcc8e4ec78c821914125823496af05949ab40659d8e025c59a82d1078a01941dd863f1d96301c6da8b571b513b2e1e880649d8f2cd41e2871d10112d5e1be865c966b029c43e8b57166a1032734d37d138930ae73181cd1c5d03fe01f86450c86024407f803096af1a943578a3b058d21f643e8b358796019243ec87d014e0194169840b1de20df41e88b569477190432289c9849e08d2032c9c91e120b4c7778a3b18562cd403282d4966b029c1698b351dde) (ReplayFast.packedGroup 6 0x277450b8aa50ffe177c5544a1793ba285c03886fb2b1a2aa400b9777026a179490b8a9e942f01c403789dd0df6563455481e703da005c484933513b604d4ab88a9e93bb1bec038806f007e010c03a8ae12b1a07b44ee8a17104a4cd451085951de5285e37d958d0f061ff43fb8a4b1442285c5194a4b880a63b250bc071002e16f4bbb9469026a28b40f392d3124a20442f28a170a6a3c2cad3857b140a140430b49dd8df62b849d987fd0fee2c1c786958d15ae16f43fe807100de07b401e804300ea626c1ec92370b2a0efca76892724c2079c2f28f29085a27742e5837d0a52292c4d283d1163148de0388017026a485a56bc071002e04d43fb8ad7242f1eb47854b078df656345838b0b0d7a1d7c1df87cf1236249c93892612eee0efc1ef807100de07b401f803d13ce50d40b581ad07a226ac0df926aa0ab1d7cb1c4ad78bca2b5a570cae127653cb63af868695c31ffc7968ae10bea2a02796c5e90bbe29f2795c40524913ca601f80431e4f4554bd59054964b3a2c5924f258ed23c5e2e6941e964b2b0459289c5168a01c40378041008601cc03a8f1726ea3c863b594289e2f3c5c78689fc9e3b1b641484f178786099401e804106fa0f9432e82d105221b64c5e8a6a9e1b01c4037807300ea15e2592cac1164a025c786881b10113c361ea8e7a964b2c94c1b8b44964b2b047688b2504ca297451c83bf0082010c1e888e923ea113c5354e69938a0bec7344f0b8f1a47ea779c1e731293b861e68e7a9da31dac7704ecf8ec64e9a74fc9990be626a2717c8032d392b76368876b20b515e6717857901065ddc74f8ecf14ee5b047688a3f0bfe29aa53bca770bfe17ec56e4a77952e17f453b4ed19d9e3b442ff8eefa67e573c2e486a10d5a282c0818ee307f205ac4cc8edb15262014b4e4edb85e61d9c2e086c51db53b46767977700ca3b8c4e28767267e573c2e486a11472040c179816b1dde2d142e086c51da13bbe04b969c9dc71e543b682fb2f453b86369905a9d9f5ddc7674edb87824d2c1cf4ed187821f5448d927107be0e7a767cecf0bfe17ac5404ecf952e17a45884e9f8af2020cbbb8ac10bfe29c274dc6bd263d217e1f0885e9d170f5c73d4e7f8eda0becbef4e7b84ca1b5c019485f8b6e0efc97a885f28fd38be2bc80832eee38bc2fb85ff14f938be57b85f5152d15e6bbb857915365ddc2bc8e2e9ce3014402686b50d520b3a2bcc5791ccf17f42ff8a788af3014c02787950af214d471dc5f70bfe29fa717c053009e17d42fd8afb15be1e5496a4e2dac9e13b42844e2b81c64ae2709c24f091a19943404e11890e6102707d54d29fa588264dc3ed07be2dba2d4d40308e90e663619586840713c4277921680b3221c3a98755040601647318199030e043c41e8e2b00b2033c0668e711a46399a02cc203110e031c00184450d5a1d4c35787550d3a1cfc02c8199031a069c0d28e7b1d5a1f8c2d48e9f076e383c7088ea909be033c25b8e2f107a047c7098c9b07323b347504e139d3e0f0c5eecbe10b6e2f72708cd231c1f080c02c88870332069474d80cd1c5e20f408f86af0d3a0376af2828e80b3080c4438e0f030e016474d80cd29f238ba02cc88700b20372707c7530eaa043c1018e11019e03347078d23039a39fa708c83d03a238b2707c1cd1d1528061698e7a81bb38bc0678d231d510166101827f110e016402d80c70ea61d5441e810f030e4f8415b80dc907b00f432286431079080e44386af0d3a383c0698a011c26184c1018e111dc63a6c7338ee70ac2549c00184450d5a1a742738ecf1dd138466918e128c271d1c3a986130ae9280671d8e0f01aa221c75481651c22280271dc0c71c22549424a8e111c1e034c44380c71d36149c3908eae9c23383c06988871c2238ec3138ed09c7703544438ea90c523d02708c7470ea615cc70780d3110e38447098edb1c76348c7734edb80061114356869d09ce188430f8eae9c77034c4438e3b1da3348c74d4e3b800618ac31080ff1d9e3d32709ce0f019203547388e131c753b3e25e85471a05384e06381d1276a3a2a708c6410c8611da309c4890c25383e70880c703a2076c70993b51c1d280606381ec910f221c5008d232c05221e06c8ecf1402221c1418f0d018e3b3420c8f1c9d9f348c5004ec78c82190cb324e1b856e02f2691c4971a45280650094f91c353af638d85268007576c0014ea581c24a3a74cce7306be57aa744c63f0c823a2274bc5191b913a2669a86808677013c19d4e1b81ae034470d4e73809601247684e6f87da0aca59acb351e6939b60a78ef8910f03644434c898c7e190464440dd9d423a5c6428e9903e203cc04680dd1c8a1d4c3aa8e63021e0d2c0c9953f1d3e20c491b4e5384b64ad271ac3352bc938ce2f3979e9c3f20a404f4db782ae07b26d7c7470c7e190439f862b0a2a189c9ec87b49a4718fc320871f262d0d7e1af8dae966b3d1c2b08e74928f14b42ab42b38d821d743254177a6f636da07fc0ff0aba157c73740ff9e66158c739405f82ae5272007c04f020a3022001c00f1d4a017c0078ea50006394c07f81c91c69003e0078f2b0566000c72986ad0ea61abc3aa869d033206140cd85ab09ce3a247858b35076e251c0bb8d230b320efc6484d239a5205c464d49479e5a0aca473c7470ea6013c0298574907b0134a264473892a)))) (q (q (ReplayFast.packedGroup 6 0xccb16891b24e20bcc1e084310db21bfc037803d008201cc1fe839d04ba12ca1fec01711250fce41984311036005c02183fd12c2254c4a682f50ef60fcc34696e112d50ff641980330d7a0ff42a289cc87fb10c440d83fd006520ce21880330dfe1baa1fec2d707f9206e3ad875f0eba242c55743fd886200cc35e86df007a010c99083fd1262606c46a85ad2e361c12375c01700de00f402080730db209a4259c2ed052110c63f383eb09662974419881b00661bfc3758761128a170421889da928b206c41986eb0ec225d44a284b30bd600ccc0d973f13cd25d601985b90be6606c4ea494580661b7c4f18aa50b82503a419c81b00661bfc52289d30ebe10c621896a89037206c2ff8a3e90371f9453b85f70bfe29c453e85eb1dde2a023f3c0170bfe256a259c0170966255c019801712c23b444ba91d112b512ce01984b30fce284459789cd0ebe62ea3f3c0330d7a1512375c033131626743af982a896700cc35e84b30a8b0efc1fb44b3896600cc50893c91246235416b932f14150fde1fb89e4896700cc35e8a0507ee2794b5d83bb1cfe2652218c3bb002e01bc03982ed2ef500ce375803f008210c43b688330862010ca1586cd0a8a1b1425980170fce00cc4a98a250dda0fac3ae93fd0ef621744e640338a8a1b1400b889307a2010ca15801700662b8412e978d12e91f9e1df8a108863151436284b308621f9c4a298790d9a206c1dd803304d20f0c4c8481b896625143f385450d8a1f3c48d881b135d25163b0899c8fcf12cc00b896088630f84366801707d610c44a94545896625143758a450a8a005c1f589608a8b15143608677155d15164ce803d00821d844f68545125a203c3e687cf0b5a0eecbbf87e693db005c3bb896114e22accb5d85f30c821bc450892fb154927a63668018928b005c02080430dd61b34a9b89e912ae29641f5875d0d8225141dd83c729c228124a2c94515c20efc50249e98082010c36687c9007a0f44bbd977f28de00624f2c25f2f191bae2598ab88a8b005cbe292f50dd6256a259c54509661d7c4f88017129a0fac37686770ce227a44f686c10eee0accc6083c313ca27324f8c81b10ba25e448d87c9002e26bc3668019100e256c2f3896e935f005c44987c90dda26bc12f83bf269926be50586cd0bce00644038a2092f319dc3e486cd0032201c4bc83c3125253b457f4979935e62d44d5481b8d9a10c22a2c4b3002e25f44f88545123649c442e89b910364b9c2fb8aee90370fdca414545a792151453198c313ee2bba259c01709661d7c037807305da1eec54f8a2c896712cc3af80170ce225e433b89750d820f9c3dd864b12a60eec13486cd006512ce40d875f264224b440793c9096619dc56e8ad713292b7602187c9007a129436584e30fce00642d6872128fe0eecbbd4ad78eda00fc0208a590f7624a450283bb24d127de02196e089674c8449788710dda0ff43bd89f70d8212cc10f92ee93ef1d7c476c3c327f9206e476881a896719dc259481b9036005c1f389f70bee25ac4d486ed078649041688a9f87965dea4fbc77b0ebe264450e82f10d1923b63bd875f0eda206c1f38a5d143a1a3417783d12fbd206e3af87ba8a8b2c7c56e8a62802f2c6400b803d0082010c2a2885d04ca206ca158e8b11da27dc59d8b212b5224c435383d12b6e3c82476c54514ba206c42e876d1632005c3af8a9f11da28b4b6589f091db151400b885d14ba23b4021942b04ca2c6456b891b247e56a44e689e9077e0f44570c03f00825dec19b82d10cbb0dec32e4ad78ebe00f402098e127920eec1df95b714092aa6401947c9217010402186d10cb11eee3bd83bf2f9515167868ad715522b847798931125e24b435388d510ce3a7c77080170ef61aec58c87630c761eec178837d1216416c2a2864ca0b71aec18e83bb1e520b44bbd4ef3802e56a474fce8b13ed2b5e56b85ad16322aa43b180170d82503448d923f10363c3474f95a913160f0c779881513d93bce00b8ef313a660fc4f185f313a93bce58c91d113a93a7e58c8017137227c41e1877b07ce0bc4b7a868d25ce2bba56bcef315521b0458c8763002e01c4037807300ea62f474f83c30f9e248c48d88d5247e206c56b86d914c656a42bc89d295af206c1328017007a0104021829105a23ca453184e7094a2bbc2f98ad69e531b7c3814e9f802e00f402189950db2139c2528e9e9de73b84779881b155201c4037807300ea3a2c59d8f290af227da794cb190ec618ec00b877b07ce0bc497b8931125a1a9cb848af1307e3c8669c8a649de7206c554864700e601d43404ee19d1626fa717c6c91c5d2aa65548ed1135d2aa67688aa91dc23a2c5904ee1802e01c4037807300ea547c48d923f2b5215e44f44e7ba36e12e47d04b2585ea539258ccf0d163201040218f21155d2c664ed8b191cf62c945084e7b9dc2297455d899d078624a2592c017007a0104132881b15721b7c35d9251157639ec36b83d307760a444ce82d124812c6648d923f002e276c3bd9591002e1bac538455787ce606a188c3110aad2c1e02393be95c3206c7458b3a95af206c5464aa990362c7a54fc6b90d821af482d8b1e94971af43e94a3383a23f2250bc3e511b1277687494c92145005e59289dd142e2a945198825142205c400b8015030601c4484813513b64ebcabf8a9e9467) (q (ReplayFast.packedGroup 6 0x14c0f6915a92b717fc54149578ed2507a4a9cf71097643424a4ce3b12912536034806703d9252658a894595f6176c54d492b8b5e2b12485cc732b5a5b049fb93670912122c27481870c5d224e338928a91230d8c3ac485d820a5d12419c1f11c1d0cf63b6833c8fcf005496393288f9b120c2a380068e534cb406180bf0a4e148404986f512551b2600a964288ab10d423d84548d1b094c19895a52a711976240803b01b2053c40b4559886a1534b1d455181a222ba150c3c729290a7e150829f231d0a7680a900b053a40b21f9c3f3229a106c89a43f3884e6242056c6d904d602b4148433f82b24f9cc4b430186b623e43b69896817b1db4180833e80eb140427c8ca480e71564394855080e30054942940080df005412c80828087005493e4041802a013c9c9403fa41a3ed425c9208807b1d7c2db93c524d900ce01484a72b2a574c2734019807612e424093e4802f1a6c3558294802b00543648018802b005c037807305da00f400a401980660054038806f008601cc03a942b26ea0064168803d87a25dea00cc033002e261c01e8a3907ba00641df8015061e00fc32e8e68807f006401e80331472005c4c396d113f900f652e801480330fcc0198b45002a010ca1580190d922cea00cc3f3002e260c16b86ff002e01bc03982ed07e600cc5a286ff00e601d434086f707e600cc5a287830dfe01bc01f804300ea2a4c55d98c50a4e2c2c27e91b120be47042a587ad2379005600c8015008200f45314041817a005434683f30406299401ec01700de01cc00c82ed007a010402180750db20a4435a982509c617442934203af92547a05ec01700de01cc00c82ed002a1a341f9803d0082260c4be895b12ae1af4a8f892311aa1b641489853304a17444b7401b8ec20f04c1140158036005c00a895b00322a3437183f315261b1434680332a3e0b5c49188d50e0a1404540809714e1006e00c801700de00f40218073003602f41768e7a817b005400c8a8d002e0b5c4ad401b802a0064546801712b60b5c0378019002e01cc176801900de01d425785232381005600b8019040625f427c806f00ea12bc291868d007e01040218015003645e484083170f5e476200dc0170032080c4be84f90dc20fcc4c186c500de01d425785230d1a566c36287610f9e1f3425e885c802b005c00c820312fa13e40378075095e148c3f3801b280611c49128017002a01bc05e903e853713c48dc4203853620cc1ec80b700de01d400c84af0a461f9c00a8017017a00f400d80432a6211c410184b909d63d72419c89100320fcc59d86c50d1a5aec516806f002e006403982ed153d0a6e00c83f311222cec362868d0ec21ee4377806f00ea12bc29187e7002a005c05e8071007e01cc44980b71f8638e4419831726fe406c491891b11c2233c1768395145a404c201829b2051224e00c806f00ea12bc2918015002e02f40208892912301bc03a8019095e148c00a8017017a010427c8891112702dc80248918032224400b806f007e01cc17682d720bd22463468019002e01bc039831711220bb416b919a9123006400b806f00e60bb416b87af2381217601f803d00823da418c8f90906700f40219033097a3d7a40dc76130511f9e0198019167e005c346806f00e60bb40198017130e0fcc5a2951f123649c49c18a9f14711c3e35e98008dd7071c0ec909c8d1b00644dc801712920b5c037807305da005403a80bd133202dc2fa85fb0bd226a44d289ab2d82265429184f92025006601980190d92271200cc3f3006600643468b448033010c1f98033002e00f43648065130e2b043758a6b0d96006454b880712f22c4448d85db24e22bdc9c184a514724aac38784e28dd70f0c019807300e201bc03a867726ea1b043b083f30b821f543668923003222a44038b1130422a5a364c3f30d1b1ff44f4443184be63721f9c01700de01cc1eb977b07fa0bb2101c203206613ac8184033802e01bc039843105da0fcc019450f8ed220149dd40338a1e10c400b806f007a0104039803305da45c43468f8c806700cc2188b3b05ae1f9a287c03308622cec3f382d70a1e00cc2188b3b0fce005c037803f00e60bb41f590650d9226fc18c831708563b444488b2111aa1aec79446c9802e01bc039843105da1f9c0198b3b321a1f9442e8a5d0815143e287868d806610c459d87e70fca005c037807305da202416b868d1576010c01f905d0f5a41842a390630c3e417c25c85d114c91a36019843116761f9c16b87e51012005c037807305da00cc0218abb0f5a1a342a58549236a17242fb8af08d1b010c8d9854d2386174430f8a65097246f22a2c4bb2361143e019843116761f9c3f2801700de00fc01e804300e60bb440482d71eca3e6455d854b0a9a3e7430d8f9e89670bcca7a443188620ff4bbd86cd0e3a00621fec6c90ed20ff2218c03307ae1b3400c88070a1d0ff640187dc87e70f5cbbd403380661bfc21886eb07fa10c401986bd07e612cc2a284a5143a17cc5054545806610c440d86df0a8a0eecc70892311aa1af41fe86d9007a010c27184f52201151636c86bd007a0104021828d2efe0b4427384e30b5a13d4b36982887e710c436c83f307fa217401986bd007a0104021899107ee0eecbbf96e109ce26a42e885dd135512ce1e083f687fb005c1f983fd10ba25221fec01712a6) (ReplayFast.packedGroup 6 0x5662262c0350076127c2dc84c48d9f00ec01b85c1128d199e2db84468b9f00e401b83c130310ad633385cf15d60ad492c8b2c8ccf0ad41eb8b2c8b9f0ad45968667156216bc2da8b030b9e296a333cab1116e26cc3338b170eca0ad459686cf14b6175436a87370b8a0bcc01c80370a5e4dcc45d886b063e0eec3f14667856a2cb43678a5b0baa1cdc2e288b713660bcc01c80370cce0eec558852f0ece4dcc434831e8ff300d401d80371f6e069484146cf916e26cc01a803b093e1b3c26288a7116a1fe44a08767156125069b98ab08ff314bc55846cf856a2cb435f86c316522c5c36783d70ba61fe458185dd166522de15a8b2d07aa22dc58b86670ba62c0c2ed8a86916f0ad45968fa714b600d401c89768e6f0ad459683cf0dae2ac445b8fa709b6250452d87370d862c5a45bc2b5165a09a41e78035007600dc4d988b714b602d42ea96a71ed63edcb0f94f2916f0ad45968ab10a5e1d9c9b988b7115200d401d849f098a1afca528b2892830ad459683cf13d600d401d8fa714b6127c26288a3118e2504b98816b0fee11a459985ef159d27ae15a8b2d1f4e296c01a803924fe2c5c4bbc9fd15611cde17e9460888f14bc9b942b5928200e401d8037056a2c0c2238a5b15621d7c2de8dcd162e2cfc4d983c329da2484279c8b510ce4dcc39b831e888f0ad45818a870d8a16fc7ba88a91246555c55842b59282111c2e282b507760f0c4d994d11cf633a40b58aeb14b633ac55842b5856a296c22385c5128200d473d83cb016a17445758f211f610ad64a084f3088e17146aa8b17056a26cc3b08a870d8a1f3c49188a91eea16e47c842b584d200d401c83c705fa085cab78f8f22ea096415a92e0888f3c341df8d55162e13cc4bb89eb13660f7412f8a870dde25047c684471eba248c4708f2e9ebb355458b89411eb93e361df8d55162e27ac4d9894126a6249c7aec7cf0d8a3cbe59f8a5a93d70efc01c80370ec24e0c179981689e700e401b89eb0b8a0efc7ae89b30ec20bcc2798f2e9ebb27ac2e283bf1aaa2c5c01a8039006e085c1e88f5d1f1e069c82c4d558d8224a46aa8f649ebb250401c8b3f042e296c7ae917293d725044f589b3078e0bf49848b331f1a3e4673d8aea9f1b17cc54349eb80721d841e18f2f1242219ca7897c713d53cbe1e187610076000c3e887cf31c21b145948a5b2f6e3cba7bac03500765d927b8c75f0b6e14bc9b988b7115200d401d86c529593d9601c803b0eba19427aec5c115613cbe5758f218b6e2ac2786c75f15613bce129830182b20c02163d6150632212c41b8006802b0054163433b802a0cea777c01526e13b8600a967085ab005416a481f802a207a281c0150a05080600a8200944700545114695802a1a520b7c01502dd3b6600a92649da30054a124457802a115a74fc0152e0133a600a8ce884eb005413a4e8b802a5e72744c0152dc939fe00a980a9cf70054b9c4469802a11a2734c0152dd938e600a96bc9c6700549e64873802a21ca70dc0152509383e00a97889c030054b7343a1802a0e8255ac015156936be00a96c298e700549bb4c25802a5b5a573c01515cd2d1600a96aa967f0054adc4b3b802a59f20bfc01502fd2cbe00a92569643005491c4365802a0d9258fc01526212c6600a951496230054a2a4b0b802a4e4257fc01526192bf600a939495ef00549cb4af1802a4e1a577c01526152b8600a8f2e95bb005476c4ad7802a4c3a560c01526092aee00a929a957300549254031802a00c2041c01501052abe0c28aae8a8b2ae42a291bf097246d22a2c4bd0a892ae67cf8f9b096e3e62559c4b91ee92abeb3b8189292a10440c396a2954b2bcc2fa8a9489871bcc2614a9f802a0b544f14a978f865faa11bc24f046d2a4e2c48a8d900e18b2540c7530e921d3c3a0981e84671bec37b823294fb005424a935494ef4ce40ec81c7215929c636298a4939b1b344e6401b85e6006a536c55b322929ae1e88e008e670fd43994a658eae5c4a531c03931a12976361940894b318048f84a458fca631251fc75f30e526e635d89b89473125c7444a2d8d82494218dc761063528963f28e329443125c6d74a1d8d52637a508c645288d282e3b198b2940b1b0cc4749fd8d86561239ac3ef0e6927de361958893e31db494940078282001a4f6c0f72c2d27a60708e1a93cf08f4b264133860e04ca1c4c76d071127963b692cc93c71db4a0a49db8eda55924eac76d2af10ce63b683388cab1db432a473d8e7a1cfc3a0873b0665274e1fa9790939b1bd4c3d49c7804e271a4e2c76d2e51220e3af8882937f0f24be749b98dba59aa4d7c2f3308523863dc88e093571d84b4d49a98d425fc24d2c3d12eb92676a398c2481330f4404c499987c65be2050c3e72de9006635696b0801b005424c825915f9001e07a8116800312e40038827014200040068018932b10eca364551897215424c8c991229a077c801499183960724817498b901e493c179955f0d160e724c3d8b926fd260e3bc969886e30de41b881092dfd25f63b492f892f343840e6904292c306ec7ee4949929216cc2d78abc92932a9c2de8af28fc71da43f144f792b625245368a9b162a13dc4b085bb158925d62dd844f24352526a11894892df071c0ec90a692c30134027896092d73e248b084b922a9256e2f5895a92c3436481e806900ce))) (q (ReplayFast.packedGroup 6 0xf741de87b694073f8c87181c1211d27f60fd8234824b049471881b903823faa4fdd151097a3e123edc69d0fb527d63bd87770ef231a24f5cbc1177617845df49e181c2020a4ecc9d91ed203647b149d981aa0344828436f809e01441b749d380a2093c04149d18aca0dd24e5c6e30dc21b745c249c38ec61d9c61349bd975613e45c149b780ea523466d407580ea324c27e8c8c9367077484c49a78c1a182c91640a78d461a6c05349a398562dba1a7c77b069d266e2f485e51ab5264e2f595c68bb338ec16641778bb205dc52c8dda80e7113c47288b900e50af615e932d0d6d0f3e1e7850e931f0df469e482f905e52ca4c5d78732050fee10f86e907f6097c17a939f122925de2019634873b0bcc1de839c82df12a40b7497380ee0e52050c3e70ef60efc17a80a12d2a246cc8142cf8df209bc200822f295e5c5404882ce92d301fc9b24965a1b612e47bb495f84aa096c19e49598dca15524a8c2672cb5251e21d8460928703d4b0b49418192583249fc03501a64cea49dc0d5115d24e61e0898a911322c425c8888926f01440f98e00920b18fc3b5875891df0bec19c48bb806e052406b880c91570584b1348a784a20ce2451ce11270249e42b7487b893e4c1c2dc959e8e571cacc70465f877e197a435c2492e311ede21787b710f51b9e24b85288ccf0f1ca68826905fa519436982172ec5197e35e87d30b9f248c48d8927259e49c493089d289e70f949a444c5816a5dfca0044478946110a01cc6e7007213ca15ac6c5098900e615a8039088e173c4518cd90bea28f22e7c2b50072111c58e86c10eba3d9447288b90cce2ada223c8a3088e0f0c33b894314c22cfc4db44479146197c2e888a70cee00d455b875f0b6e111c45d8b3f016a21ac4db8fb10b9e0f2c51548a78cee250a32fc67714c100e601c82b486431e0c3da403991561af436e88a3007200dc45387610786547c491892111de23544338321063e173ca78837b05de1cc450789d9255a197c4af821b080253ba453c8ab13360f444cd8a431276229c1df8b3f1aaa2ab2455c75f0b6e111c9fd9828914f24ec521899b19d2283a451c7b90d8a16e424f8f71098a229c45188a91156227449189051eca24dc36e96632a3e1f4c12e83bb155a55d44cd49378d8a1314453889d1eca3dc455b8677155924d624785228ff3615c31746cf84a60e522aac3bf07c24bd4496924f101e1f44395916a89e71b9c15a855509e62a8c49d85c90d9e2afc3bb86e50ff2201c55b86bd12161d844cd8e9f141e640c1f0956692170fb474d47f98b9224ec01a80371f7a422c0d28daf240a0efc50746cf856a1ffcbf98a6f2dc62a7423b922889e70ad437385550ebe13cc3fc83bb077e242c49a86cf012e5cec49b8a372b1a260450493b3013228ac4a88a03123f13e453846cf926a1d7c01d8003131e1b14367931f07b20f9ca2189cb1dc62852485c75f127e286c4d382fd19d2524452883d90d8a242c98f8af4921700ec00180370f0629ec4f18f750a564ee23fcc75f007600dc485947f1242246c45a927100e64dcc4a3857b0a56247cc6a80970ff22b1c4d38af528ee4ebc4f0888512d11fe62e495a70ff24b1436a8a4912ee29d2485c75f007600dc49c8947116a242a49cc75f28fe248445a93730a5624e449f8ac7134e1e1c1e48a9e9273573cbf089a289e71d7c1e1890b007200dc279491f943628542e485890daa5b04b1987f892172484a3f455593660ad401d8003006a1554551893f0b8229446aa890b15ca286c36887c712721f943728941079609a4992891f11d20b44403820d24822d144f086b728221bf249cc035012e247e1e580b51f65242e3af893f1aaa2b9459f89a707be25922aac5ad056a24e44f585551216355448f89730ebe1d8449d8abf12b239a43ff9881005e083cbb8491f9aaa25cc48f89590b9e219c490955f2c5a1b144de49658b9e57bc4b24973955a170452b49658b9e0bcc433839d12421a2caaf4959933617044c9491f806a00e401b83d1042e5dcc7c790590cf619e401180af0242020a485c7770dca0f846aa931b125a493c407898b123e05ac081890b31826284c1386c513a20bbc4c98a5707160be2485c75f153a17e453745558aaa0f8498d892d249e203c48f873782d65a5a2aac5ad0aaa5b042d680390eba1d7c3b0893b13362a7455f8aad1cd21ffc1078a6f1216119c8bd45558aaa2c9cb608ad30bf62a2a2aad6c1007600dcc708d551246248448d8927259e22d4433927124c2173c4e98737157e2b6c4e180970a5a1a1c2aa89fb0af651da39bd6c10ffe4ecc485896512b225cc233873693d7283c2e08a032d8228542fd8a08927305f473d893b0b8224e4a439420937b29a44c08a6093670eec1df83c313661704551893b1b5e283a4d9c98f14a224fc4d38ce91435263e4d98935926a36bc4c749b3ae76280c49b845693031e0c99b49778d8a3dd498187d492832b944d3942f14351fe601d87f923e51b9e5b586e7152216244a046e7856a2a4437389418bf62b52373c6e713ea17fc5a187ff309e4ebc59c82a913011b9e4a086e7309e2ce24a0c5ff16851b9e37387ff121251dc4c089bd05ae02dca27840314624e0c44092cf2eda536245bc7ff27650aa61f282d7055121a6080971e8e6f00e401d92190cae45ea367c75f0d9e22d4c6546d58f0e) (q (ReplayFast.packedGroup 6 0x1aac34d940308ea2c647218a7514de0a4452082550e1142660e29098a163196403d4f998b26164485848e391c653627c2cf852ec122ae45592751f31434625d84b71f053eae59d92949f1b2414b934f8b819603447b04f67a4ea64422d8c5bf0b622e925bccbad173e16e45bc4b39a70a2ce47aa453fadba14fa730d379320d356e6ad91628f5710ec29f43338f561e7c19988690a7e0e440118adc957739847b382d9084e3eac8ef8abb21f93d9e7b3917e9cc3455c7c5912721de3e3455d4af78e7e1d543a98af685a70b4c73040cd81ae0332865c6d9052542ee36c826705211f7e34d87dea16b108c8f450b180de01ac1764e43a07e442c0e690da92f325e48864b439686390a853c0e700dd41be0b0978b08ca501401689050652048a718d1c720ca15348db4dcd9b9a38c47f681c121310a9e16b82a69407280c6e6842731a53d9e0248f671f4246dc8cf90f904822aea823d22f321226f2718c1bb03723f7a599d0b721ee073480a496181c201ba33acb3323810a8e82b842720dd0496823812512c238c214fc67501050a7614f829d054646b284dc5cb2625420e3ab8374a10342ac0ec9000894f44740e790e2805313a401484a7284d418e253809aa0c3274c15f80f0a0274b942d541fb8cd25acc0fd929885370a6c80944df8d3a1ab426f505f8836446a82ec69d0d5a139a151c2a322f92b063aa875315812f3e1df8bce97972f2c2808bd4a0b7449489f84212265416615882ec9e133c249c78ea096531bfc1ef89b6808f011c594504daeee5722823c125212d411637d87c30db25b249895033adc63e42818d06322de43dc8ce883322f940a6999899d083e4752119c1f304653e160e28f84a01749d4a924f9fb222138a7ccd91109d13dee0ad900a875b0eb43aa86a50d1e3dae1d5989a875b1f0c3ac8f7b075a5c74c4d429f853e0a7258ecf6b163935a67cf8f989a5b525442692c306e933ee67d8d6919f613e469650198d3a1abc149500b8f8604dca19878f2a95296e52d8b1ca00b0d9c11a4eef8d4250da634c69b3021122e6348eee88eb122c23a4ffd8db2139204ac09501893f66b18962f03053f5e37d82c89f9f31f427e8c58869742ec8e4834b230109e614482789f971a84bcd4fc385ae26f27dfc2d70f6d3ef616b83bd2f253e7e7cf91d30832472a7ddc1af050606c27dccffd09e245627dbc6bd2b363ed63b098e09f1f009c7c74f67806e00ec01a8f669f3f107421191ea9f3b070c0e090289653012c5944eef9dde41140a2904c905b3e740de882c9f3b43c40e1908e9f371bfcbf684fd30713e668a3912f082a44ea7c8c0292edd2a7e1d7875893bb2a7c4ee4f8f8056060a7c6c247047e4442560c10f15810c36321830c9ed3011c7b44f7583923f1a7b5cf75239610948cd4b1da2422c74897496f9fb225bc8654a9d808e3daa4eec9dd153a3f840ec908c9f0b06fc8474c69829231a2797c1c91e5d3dee3e187e9074e1d627bbc0af01053dd6211842723453dc60bc80309ed7012c02490b29ed301240228fca9ecb5d4cba74f63a032070c7e74f5f81be36da7aecf5d21e207648474f5d83a6073485a4f57a93a43e27aad127202e070485c4f2f838a3f3253bca77205e45340e090ce9c23124c708944a9e433fbc0ed909a9e1b0354064903e9e0b00dcb004eef829605240a0909e9d7b3eec92a903e813f586c04f8087206d29ee8018f8b010e29ea4f0c04d13c139ee37d9312953f2a7454f81c703863f1a5b0c3f116c1390e89391a70846467a701c9d530d12d265a48ff101923dea06cc0d91c86380a6d7cdaf1ff9390e06a80cf1ea9380e7c280c91ff9036606880d901963d7a6e6d0ef200607348564daf92de451a6add03f0382436a6aacfc1039207147df4c69829e050c8234a039466280a613cff103b642725a4c0d101963d5a384c1e903d6020a292c98513f214945a4470791aa1c243418706977f43e40e890b894f73e2c82b8a7b21592e16494875d29c52d0e1688b4296e31be4bd84b6ba216458c0dc90da96874e1459cc425084244d2599d1e5084e458a596c27127360b224dec6ff16e226f45bc448780a6121c0414b29808a3f5a066c0cd01a63d52095c0f502552c76210913a962f06fc7214b0381d214a232ed38b0cb92bae21b803095cb06541494adb82ca589a56ac19905252b4e2f587c50f862b3e2ef98c6958f33541ed8c76957f12dca834abb89023c1255bc3c50bad2246448813495634b2c3b6889086571db41958758955b461411f919e954715b45404455a6de115254fd09521d207047f24a9d953a074c0de81cf1f912a764ee81bb03723f4a448c565112128ce0df88899112075451948899fc2076c8464011896a152c004801111112a4625d84b920692a2e0f58aba950f4a3470181ec94f752d404f4a7594ea29ec7de84b71f7129ee25c84bb244129d690e8fbb097a48ba537c4ef09d640ea530c7f70ed229849ed4a69848a091c8b8400189020002530c7f70ed2068c9ea4a5b884a109c8e54a598f7e097c37197072201295e10f8129216129463b686410f2655da521c6310c5a28f60b180ed0d9128de35a86ab30fd28c61e194ec9457013477749fd806e543a118c05103f627f411882e10ce6020a50dc4971d792856aa595a0941f158407a94fe941305942ca498385e60ef43b089828f6f) (ReplayFast.packedGroup 6 0x72c81646ebae821bac7e681c31fe1380e0e281c91fb9134e3d98e0309a61eb40cd818f0651380e7ad84d389a6064c3d684d3033e040c7b58f7b1c053e3e0df81c91fd53dee3d684d305165a727b5c0b509a7134c29a96850b461ab43e28e011f9607dcaa74c6f9a6617046d144d389a61eb46378f6b26f23e3c9bc8f4f0f4e1e1c2c786ff1ef606bc2b281ed2c823724aa595552a120b148234f8f83125dd27bdc1af2c8225e27b5c7ad30e93d9e20789909eab5e7c2f58ace98df134c274953b1ffa1b64bd94b398bea35ba55dcc510bea31ba359c7870f4620240868f6b0305134e2c686ff27421bfc28f86ff1ece1bfc283858f2ad206bc269876d0ed60f2c7c78f9104325c9c55d44d38dfe309c2c79569035e3dec3c386b30032134a359cf55035e1e1c59c83ab0aca29da269c58f2ad206bc7aa95171f221e1ca8284d3015a0a440c186b302193dee2c686ff27423dea76fc3ed1dbd3e362c78f8c9ef71bfc7bd959320ba147a7bdc6ff0a3e0f2c2c795690f0e0f5cc0181af0dfe1e8c40487c3021a060c04886ff101206bc82286d90f864c4c3f58f991ef64ccc1f48aa49f330b5c552899d23aa107c8994c9b87d2326a7c6c04f312e159476c4f7bae7a4472552caa5171e2e4c2d98b8c9ecf600c28f47db8e7e1f6a7adc3d12595154e3e9875f0aa53d56ac9905c9e5f09540fe494992922aac58685b715c53ca607685269c074de4bba4c2781c6644259cc7c728ad2aee36c8fcb09cd2a9655285af0b7a2e92552cb9f0b6e2eb24b5d2f725fa3ca249ac93512d527ee7d284bb097a476249ad0d113f50b7eb5f841081a30b8416f80828197032c0688f5a8f3f55cc11c82ff067116a61d7840c86670ccc0df81c5212d0cce87681d121550ca619490ef03a242b2194c1bf213100e63d686ff0072058419485a9066513c6278922289ab135449a45a9a7662ce4a90859486671eb419480392b861bfc19993b10d4a1f0c0d486ab0d360a542d4879f2a7116a69d8825104664ecca9086a50f061f0c0d481910d56500c2d498f310d10cce37f87ad00720ca419993b10d521a6c9d981612a422aec2ca84e50a2e3e62199c16101d62a949ab432980720ca40d387c300721e0c3d693b10d4a0ca40d281990d521bfc0c68c271c06169c7b3833316850ca63d693b10d561a6c01c832903520a4a194c03906521eb49d886ab0d36063c1494e03807205843d68633115712642ca43299c0600e4ae187ad27621a94354869b0f0605843e186ff0b4e06cc79784e51156125428b83330f4e274c434832907920dd4c344f2f9c061eb49d886a500721f0c3c181b30d36500c37f816109321e9c837859510d218cc19a90b10a45380e01c81850f5a4ec401c95c30d4a1aa4355878302c21f0c2d3900b0b2207ac19987a713a621a43cc8e03210661a2790c18f16850c1e65583bd17ed00e601c815b0f5a1f0c9d881370d4a554201cc7ad060e1bfc01c8b390f5a4ecc37f8039060e039c9404e43839207147ef4b3981ce2a92183c7ad007253e41838dcd03261ecc59c4307807202d43d9830694df29bcc824aa5a7663e622d4c74306ea0edcc34430780720394a92862702ca06840c387ad0f06513c9d993b114c216442d494cb0d52169c72184091632274c1ba8757060e0c145524e43807203940b281a1030e1eb49d886a90b4e1aac9d994cb2a4a16442d48a610c4e067c1db95450eae0c2c58c8aa58886390c5378aa5015200c2552ca41154a29cc2e089788cb3083432c4e61819e036c80b4c27a4ea03a43194b498ec211d256dd0ad03b6400a54ed01703be46ba4fec49531591fce77293ad24f514161328fd684271fc43f9874b2915011ea2793b3081100e601c86ff0f5a4ec41098491008e4ecca5885950d52539c0778f9888eb1af4b3698e0808f1eb49d886ab0d360a4c37f87ad276200e410993b3008e11d49b1952a88eb11d42e8927488eb4ecc06142138d521a6c3ef84e30c323d9a023c6ff0f5a4ec401c80470d521aac34d944f276611d428284d11ece164c0d783ab052240cc3d2821300e227f416b8a7b9e5e309a4fec95d0bf6259a282c7ad08ea1bfc9d88039008e54ac0cb8dcc819b03345a444758f061f0c0ad8137005a04240838f8c808f1aa434d804724ea2b6c7cf40478c3a189ca9540398f5a513c01c8a7b1d4a1bfc7308a9d27664ec434d86ab0a0a5894a018475032e0a5412894e904661ecc245906b2ea60364023914f2eb25d247e0831513fa09047904e618f5a00e453d93b10d561a6c9d986ff1576141607582ed0312141255dd521296262b43198594953b186428f4a7b94f61ecc54e87ad007258949d9819727962ce253dc78300721eb49d886a50f861e9c0868a9d289e58943d984990d521aac34d940327661bfcb4e81b707560a44a7482550d0208349e59869209a1d5cbf28183003a398456e80c720d63d54213915722d2415c2a68a7a953b1eb401c93b10ceb1aac34d934e80731e9c01c44f189e240f201cc7ad27621a94a2790db00723dec7728dcc80731ecc86d81af21fa18643d693b10d4a1aac34d8f7b157619d43d6940300724ec423a86ab0d360a4412a823315392aeea748290953b2a742458abaa1fb436c3d69275276612642ca815b0186373286dc6ff0f5a4ecc80581eb1f3218749d886a51ef61644a6594d502ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac61e5809316ae1ac4027804d003a007c0c180ba8d6316342c780930e4e1ac2359c77712b11ac6173802907ae375c6cf8cdb07765ef46fd42e98fee2092173c3cb05ce59dc1eb82e70f86024c2c7858d05d214d4c7e889b02f61aa425480d12fae4cd420487a31db10ba6173802907761acc4c742e78d62024c2c7858d05ce5a1439342e796ae0ba417182eb0e4e27842078fd9009e2772172c2e505ce020a393c2e905d6020a358c5eb00521ac2049c3cb012659dc3938093005225843fb8d6d0bea617c6eb49618e4e00a46cf8cdb077637ecbde89611bad1c9e1e58726944b177c2f48d628e4f0f5c39340c1970e315c5fa80c11af51c9e049802912c21c9cb3b898f8bbe36524b0c09311361aa43d693348e4f024cb3b809300520eec359c3d107f70feca76891b1b4a1acc393977718d51c9ea76892724c2246c941898f18291ace938928319a230549c18ba28127024cb4f80930bd617a46a74093944a1acc9d283cb18aa35ac35983bb01261c9c3af85ff19f21b1440a89608e4f17fc6b74093944a31546b587c50d660eec6ff8d711a66337c3af80930d8a0f7c39387d51246246c45488cf175e5b1c6998b390cee13d452e8df29ad717ac51286b3077615ec0f38d6b0b7a51fc49288110c2e13d444d8b398d421aa459c4d6b8bd2361262ac889144b0f2c62a8a251abb17acb524a2598aa1acc1eb8a118bd60eec5128a1098ab31546d185df1b3131561eb83bb18aa35746ff8cdf2f7a376a6aec5df1acd31562f4979e984f1d845ff4b398f5a1c8a508cd6f1aba32942db947f07c2246c91f931b12c319c46b5489199ee113c6af40b18d9619dc51185190162128a434c3dd30911fce1c880828d6700a435947e79b6633bc6f48d4125be30ba359d8f90d6337f42f48d8289a7134c6f484e58bd6375a269c5f70bbe37f21fdc5df1bcd0abe05b83fa812717042de8d328053024c014863f0c821bfc2c6931680530f5c01440e181c24b9415744a3942213921d6c04d12c10aee15d927a8053024c37f80290a6a128c3d18809152e1e34c7e83ad0b1a163c0bd889b0d5212a4c4d8e8b01a21022251c0290a6a024c0bd889b26861aa499a809316ae2b6c4c8815b009e0f2c049858d09a500a63d68028855b0adc3e040298fce024c5ab80290bae4de415687c30fe65b7caaa87c0855b1bfc40484a280531f9ca118028850b103453b4029855a1ac414286ff10121bec01487c30b1e1e8c0498b572eee626cc4b82b7017500a637f858d10121f0c3f3819300521aca358c2ad050a024c3f38b57275e128e448979e850b1f9c04986ff29624d5c142940105060f441e587870d621aa425184e92e4e1dac98988691f75294636e8c54855b1eb41564a3396723762156ca51275e294404982ad009a28ca156c1a31322024c0d181970352294456d815b009e3a5415c82ad05623a8c3a1827d07964ef40fe840d02662b5a528c093034649ec1e58f672dbe024c93d8f670f86555456d4a338b1e16340684a1189465e62501c4ef09d63fea44dc5352fc92246c8586050c0e458a444c535094a5f92419c2ad05721ada3f3c6ff0126125444d47c19c065d52368c6bd2cda292a269c0d1081d0e160ea8ff68127134c049869d0ea61ab4ac983850fb21b44bf2872c8da3134c0cb84d30dfe024c3a9875503521f0408786d08f831bfc61380930dfe134c1c2858d2a521a943ec88090e8e1fd402781a90c821abc3228af10a0e04cc11a82c907961022396d8cd0bad1b4624a86af0a4e4114396438589a6065c37f84d301264aa424c8dc913a618fc35283850f6606a47818ed71d863a4c4198e5c8127134c0d1809287e707740ef8fde81e33d747b5409389a6065c3c387ad0f4e411c269856501261ecc2c780f10bae1f0444883f281e3013c3c387c52f463a1cc4b409389a6024c3d387ad0b1e065c3688a2b1d46024c36884d3032e1ecc2c78a2b0f5a280a05dca33111207147ba409381261e9c3d6858f0932134c37f81ab032e1b4434080bb009e020c0788e950ace15942c78787312e1d645289235109a02b406246fd87a24b0a368c4d300f202ec3d687a704aa065c2c78ea3015a02fa05dc4d3032e411a049c67b0f4e1eb42c784d3032e024c5158ea30b1e1eb433d809314562b6a049c4d3032e06ac368866d0cf61e9c3d987ad0b1e1e1c24c86ff208e013c2b2856701061f9c078903d1d2a15942c787871122625c7c68a110176024c37e836ea08f1eb4194503da07a1fc2751c5691d2a411a743c17b1cfd39f67438e7d03ae3a8a819cd6f0bfe37fa218c2d708611f6e3ed8e43a0663d3256dce4315b50fce1f98eb0a08f22444c85045984e4e84831851ea07b1e343e1815b1123552c448503384024de2000c0d5000100ce055803286e31d5c1b84e2d88fa38b2674c3d119d1273601389cca0175d44bac479fa8621e7a7d2c24b20b1034e06980a4946705ac5194b858d822e124cdc5eb13353e7e35e98528ab311ec2ac4a458f1a29127ccc3bf2de104ae0a0812a8fcf128cc0446d58b121b5234ac15726ad0926c7e869484670924119436f86de1f9a7bdc54930992bfe1d78afe984b0f446124b2f8da62cba716c0d51c5921ce3b688729c671b647194b458d6a2d12758d1af03ae43e274aceb1037e3a527b5d00f1f9a073c7f14e87837e072c7434f5b8392) (ReplayFast.packedGroup 6 0x6ac8e551f1890200428e5c0031e92120c0018f491e8239740088e26a37f1d1c3a688f92bfa2bda1c7c003088a0e3a8dcc5f51a993c1600184451e923b747a08eeb1cba053406d8eb31e0946d60018f1f1ca257d47424e77891a11e400184451e923b7479b8e5d141e39da8d1c255322d461e12a8338a27b3ab47478e75837239d285dc4d9253d3a760a981511d3942ae6e482ec9d67090c11f8eb28a5301b40338528a13b55249b79534955b483c30a921286d3103c2068369306120b68558aac843331a41468eef25e6086204ac0950d6d129e41684a7213942be26c95caa07311ec2418f329d6b00a401c46658f0e1624a3d45758f0e1da4a5180930f690d2e1168664868b0d141a590c30692461a214c7872cd215d21a3c6a308510d161a58347068a42ba456c1f9115919963328eb48e7715cc39d875716210f9e8d1913c85170f9c6b4427b84f60a2c35b473b8e761d042b94fb9a456421c2a5921a987b000c72d8e8f2bea3d1a278c4f109d613bc81c4a0394063ee2575c609224502b67e586d9015a42ec57584e287cf5bf404b83e107ce5c3461e501189de13ac80851b384fe3e940fe51b18b1e1634041467387ce1dec9b6989c853f19cc14f51ab812e301a8c7c3c5231d30ae1f08c2aa347182c304913a97cf2f9cbf6519b8ae212347a5518f84d21b5c6348eef0d6d2f9e3008f9b17cd46162478f2892e701e44b95181a3ce18248f1517d891259fa8bdc2d72ecd321e7e78c86a2f345e467a85011aad45e627e94c4a25333548948c76a2eb45d42f985ef1aad45d66b185f91b7545ce04b8d98a2df05ac43d516b812e2e528b2c2e30dea5fda8b0c0971a21457e04b8d4ea2b7616c880422b84da08aa8a8c76d22a14566a588042a2ab0bec19e42a784be0f7415351518fe61ed2615c3eb1855453e1f38c38a28f237c6bc48e191c22202267c2d1099d44a64428ba6996b1d7c3ae8cb4a23723fc95650d58abe157486a511186fa5ab2885c4311b3944163a587b4a1fb12ac2548e71006143ae5c78d07314e3522613c75f184d439e3c082f51219436e37a82e32e0943461e694cea1630f3492d50ad8f52006a850d0e703a24282846d03d21d207748465081acee4ecc88b4ee5a102147a301c6031dc942ae120824722fd42667c580c9200542262a5963322a12d661f483df07ca2d624b4c9692ad10cae80c832b05194206b649522a08f01fc03b8526934f421c8f1831523f9210e42189a7208d210e4d3916682e7210c0b94fe99fd242048a45083891e46aa840cfe921d6074c7ff408b8112022c7b0506fa0de2af483785bb14cd41ee3388eb4a0e71e246b550718f121ed43a18374a0df16f42df8a46a0c720cc207505f8e4252c282cc7e310111ea635e94528dcf03bc38f86e68f3b1ea43ce8758a08f18248b15045829a045a81ec1d103ae428a819c10706c604f2584cb09226e417c89448f191e2469c20c91aea0571c844044fe99fd244140dd902a9fd306f40e38fe887430e849594f8d9f1a63a2814c9b72fda0f04bfe49939326371c2fd8d709113222484094be9ff71d842ab46598da619627ecc49716053e3683985470a9241c27bac46508c60204b0c4f6ba0f6481a7b3c54d21113d767f980c91ef93b968e1860b22493b5e24784e69d471e843cb87589c431e1450e4e038f1224126dcc7611af71d7c6034d6b8eda55da6aecf2f28952d86182837493472d844d1487990f261646da4c018ebe1d743b08c00845708ac1644c6f8d460b2262bc97126f118467a68f490c223aba302c60518ad0a1692e828496730f7c61f4a2b80f61b9a50fc1e7226d0a160bb8ed1050927363af98e0850b287c4e6817710120a149028b3914565e52142cd5d10120a1463789931b8d31be9018c6f016a06dcae1855f218d31be2fe8c6e850b5e546b59725284651dcb468577050935766e285fd1bfd28aea3b840c943f27344048a2b143d27360bb8ed11336273466085fd19bd27364cd8177139a266c1df9032939b38040138d5d139a03146bd8cdf1b4b17fc6524d7b87be604a6aec267081e103437a82e31aba5a8a6b5c3bf196617046494d5da9f25c423f9c3930fe5315e62b860b0c1a48aa62bd1650c12458262ac5190a26020a5bdc07f30b92d5e1338030967345a420c921496132c2420b841522312c26b9784212239181630186070c0a457a580d4b127a129769a18ada9457180c3039166943f45a430592309423260c5fe40b18cfa02c24f0c6a10d521c8a4eecee526c61c8a4d5d2c30cd64a2a3c8c7912b7526764ce90292265263e00184bd096e38824b8c003088a02d482e472981c61ca24b0c6f32e09256666d83e11bf916c62d88b770b662dea444c889038607048164889a19a071c7ee47a387be24e444698d88d630fd44d542e795562c042278a5481270b9c1e2809285cf024c356889b05cd0fee1d68a2b0e450b9e1e582e72cee0fea269c04d05a50fee049806505ce28446ae42e78796024c17386ad11350b9e01483bb05ce367c6fd8cdb2f7a375a173c3d100520eec4c783fb09a5024e1eb86b12cee0f2c2c6858f01260b9c35883bb05c61c9c4b88677161a287c58a8db916011ac635880290f460e5c97347a385ce00a45848d9f0d62024c2c7858d19b60f7c0688bab07a237ec3d188890b8234ba3d1ccdb1bf6307c44494530035)) (q (ReplayFast.packedGroup 6 0x20e40b389b107263a9c9608a0f1cc5088675780cd8f5e0332079c08f032e0b52066c00f1a46023c0cb80f31dd5023e04780cd0f5e1842066c00f019a06b426c8d23001e03a43d7800f0016125c775825b2cf6010450080f3884a3c4a066c00f1a461ebc007800b0ea6125c12d80cd282e3a5c02086130d4a1d32066c00f092e388c7758e5d035620640058d7f2cf63a6414580cd049e000c01d804f06be2bc4759822101e6205c18795c0849f125c005967b05a5023e007800b011e30f40d7824f0e7e507a127c0e92682000c2229379129211ac56081590d91023e40f81ad011e1f642c2408f903e06b4007800b0e8e1a94127808f01de095c81587210fea0bb41e8840713ce46fa127c81f035a003c00586a50ea6125c12d824f282e3a5c02086130e9b4ec40bb424f8e8e096c691849700061a94357874d0c7e0b9cb3d8af706be093c164822107165224671481f878a003c26c800b0eaa1d1c3a9873f0aa31a3c2eb400f8016000c2228e17001e137c30785510ab2484c4c78d070c73151c2a68e588ab3000c31f82e704021a740c98c090fc603cc9bc882b1e8d154600793410006111426f800b187a06c4269c3d726f1003eafd800e85ab1abc34e8ae4801f003c0058003088a1ab431f869d0c8a190c0ca84e305ce0d9455b400fabf6003a127c6af0eaa0f2447c83b8801f1ebc007800b0d5e1d5434e9207076e528c2ac9795252a043e13f81ac811f0f44110400f8f5e2f1431f86410e8e4f64aea800b0d4a1abc3aa869d1cee003c1db8559035a528cbca8ef50716207c3f797e929b9003eaea920680171d54005810f011e28e403e8255001e5e3c0c78338801f023c0058a3904aa348c08786af0d3a093c0078290849f043c047800b147201ac39f87470f6a1ffc30f8ee10d5a1d4c2d18065049e184ca7b82d4811f043c047818f2bd20de60c68b0e85ab10341f6891284431abc34e95bf0521023e3d786af0016348c34e808f044206dc7118290811f002c12d84970c7e19049ec851d0082184c691869d0a2a043cb468003088a1a94357808f03260a3caf283930fe658c496e812d1dba2ad45398a6d12c50886087800b032a065c6919018825b000c31f8a4f1542113c566410f80161abc34e810f025a28e469182551d763bd2096c00b021e057c31f8641092e096c9ec851d18e60104269410f80163b1c005873f0e8e043c3da8d230ea61ab42d5812d0ffe01942b798b7037e0e3a087c00b0c021a94357863f0c8208841c9838b0722043c0d787990c3e4ec424b88971a464f6496e8c7284432064001800b0c0200ec31f869d0c821914adf810f035e174c30f84971a46096c9ec851d1d8e010474c805901fe0b4c0268d3b2b7a08849718f48821f002c07487530eaa125c12d8041021e20f4169428ba072000a005c28b00160644317400b85161cfc3a383790f6a1ffc403800b0eaa4accaf28b0f0eaa4accaf280652ba2003c16a8ef506e60fb42068f0885171cfc3a383790f6a1ffc40395d10016000c22286ad0d5e1d5434e83b70aa20ce412a8a6b09c60a4c85589db15e257f45da89ff05163a822a8c3790c721abc0058755076e1cfc3a387b50ffe4b2c2a88b408c73002c3aa873f0e8e0de43da86010006111495985592bca3bd4644848d2be6108c7268ef92bea3a021bcc00b0c7257a41bc8b0e871b57a45874379801618e40d3818d0c6e201c1bc838b023e20f447582d286f357a40af86af0d3a4b2c57486af0d3a0e341bc82d3190a0a3a1bcc6af0d3a0de4147491380061114a2e98b68c73180431c87af239520ae25a8e5a903f1a9435786410c8a26c413f95bd13b118e63d78637032a18043d78585800618e47a4455980063c3c72795f51d0508860018eb31dce1614725400b8016063c005882b241a1ffc3aa822107a2494c965855186e6019420683ed1d423a140dc8e6a8443002c71a869d04421abc14843798e8e1d541bc95fd05a508860d2800a80233a747368eaa801748343ff8065100e385c3008003088a1ab4357869d319a206441592a9103e08847118011032e484c4c783ed05223224246800b2582506c7358f1f1ca23c645a3909c8017372412c82ed0532263c3aa833d1c2e190432283431786002c0228e19122615644818be507023bc2008c601103e00444158e231c2e0884906880710321ffc0328b17147638640248e8d1c2e1542008ce1700063aac75480111c892c5e7118e17044257446e48819000611143aa86410c8a0d0c7248c8904b20bb45e1848d05322bc4af980f3001638644818b17096a3fa2022c04b008a38da005c00b1d1b090411e8eb69c933b24711c3d12bc9207e9068807105657446e487ff0c020a0c0c9881f14760f2c6714e17800612042418f3a99c71a9435789d999c6225e4ec8064903f019431f86410c8a0f2c44b824f0dfa207c8028ede912f1a94357875529de103c164808d017d1566001803b102e4cec44b88c11c2a3cec79985591cb138562a3938893cf01a41ca49d9881630ac8da482b8f5e483240cd61310550886001888713b23aac754801180223852005c049000600ec40b881917ae214c11089e700163afc4588e168aa317f42a84e198006386476a8ed3002239222a8c0030076205c9718bd71e763a342a88e22a427000c7a38f3d1cb60044712520d8c6e06a431b8601240f) (q (ReplayFast.packedGroup 6 0x4ec42ec400f808a000c3aa8005011e06840ce861d017253ac0024003801600144a680110016239c029804f000a000c22286230c56137c007401180b2001400588e700a6013c0088a21001d0046002860100ae002c029804d002a0664008401580ae000c22284df0016013c02988e7025a2cd400a8a47096e3d0202bc05700b3002c4a6800480af002c4738053009e1744007c0ff0259002e00780051ae6002a007c005001e002e0028057001a02ac02c800b0d3a1f8c03282010006111426f82448157002c34e800500ae059435785910c5207ac03780cd051d01963d9805680b3002c002805702ca18749ab808e80af002c00287470e7e02ac3da80dd191201fc9ab80ab0e7e1d1c3da800b022e080406e8c89091a1c7400282d10006111426f869d0fc61d5431f86410ffe0e6c032828310724accae1805906e627d402b898f07da059c3fd896a80af000c7a38f3d1e6a389425c8056850709fc0cc8a6b1c8e093e2ff8bed0bde2fba122d3790489037634e80050d5e1d5412792b301b9093e357869d15a909167888efd08423ba208bc0ab001600143aa819d034202e6959883881571ebc00184450156137c005869d0fc6390c31680ab800a058c05c862326ae02aa05cc00502c602ac9ab80050c0206740d091ca8157002c047c69d000a1abc0d082928017001400581650126023c3138472811f002c00287ad001a033470e400b800a002c007c0ed0e8e1cfc24b8a3d0f6a34d43158526801700140cd800b0e7e1d1c04787b519120014141807f008a0eec0079356811f00140cd800b000a1ebc14194eb0c02472a007c003088a137c70b863f0c82180440287ff242601944c780151a12342c7378d0e801700140cd800f00161d54711833c808b068c002400fabca1abc34e800f0521005631c8002801f067c002400b9c2e001432086450a061ebc2468e9900160c3c1979477065a56f4782400b800a1abc34e95bf0171001600287ad001e002a008c003088a3d0479b8e2714ea38b471f400f809a0112005c00f0016348c00284991d96023c12280150022000c22284df0d3a1cfc3ee8e42802b1d54959833902c22462008c00f0e7e002c6918ecb011e1a743ee80050006111435680112b6a138c00a955302b602ac0ca8ac08023003c75c82450e7e002c691808f0d3a1f7400286410c8a190c08b858f02c2175c65b83650021045e00782450e7e002c12c800509323b2c047869d0fba1a941fd90a7022e064496582d2848b003c005800509323b2c2c987268443125430c9532819b1a9431f869d0c82033208bc6450c86175c1b281ac811f000c222808f022e091400287ad049e023c34e969d022e08847a6424f822e00140c78161001e16441d686af05061ab404d833b05a5045e007808f0006111408b828320b9045e00287ad011e0014049811731fe1f6a08bc117000a003c141808f0b2616443208643012632dc69180030c821c9c0968f4d131e291c5208a5f0a9a119c72a4117800a003c4fe8116848b069482e4221831e2c4a0b3cd0d30fa34fa08bc633011f06a404740938b12024a047c08f1a46003a079c1e71b3d023e00580050f5a03cc0cb808e81e71a9431f869d0c823994066c2550e46645a047c00b000a1eb400786410c86023c0498cb7002300440018eaf1e823b0c72e8e931e06091432e9620811f003c00287ad0932164c1d680459d5e072471f400f801600143d693fe80171ecc002c003088a18fc34e86450c86002c0078005008a033408b8a3901e61f8c26f860f05ce0d9404741178eaa01f412a83392f1d03ce022819100090336022818f000901160078045019a03cc3078d23168103ce00780cd0eaa4accaf28005032a2c3a066c045000a003c0058197019a183a022c00f0016000c35787550c7e011495995e51c8e306c5ff844f11d22f8a022c005001e002c0cb873f0e8e1ed402280cd947234d428340458006111431f8e1709be1564173921304024de44c78d210fee17dc03240058016003c00280450c8218fc69a8971145501160029341001e002c00184450d3a137c02287e3011f4de47568efd08463c42022c045001600149a083c51f76315c1e892cb227901160078b410d5e1a747118291001600143078003088a137c9a081a509a630f2002c00f0e7e1d1c3da86af0d3a03340028d2321760a4a008c045190a39ca002c73f0e8e002c0028755034e0f143a98003088a1ab434e84e30aa100162d6800f0e7e1d1c3da80cd000a42ec0d64005801e2d0439f8747001e1ed438e82d10eaa4accaf28e470d5e0edc008800b078a03cc2a08005071e2f3c60240059c2e000c01d88871cae2ee404780f7022e20dc9c5884b000a09145de4005800a205a079c63f0c82306c60e8bff183e30843b18efa819b003c39f87470f6a1abc34e80cd1472348c85d82550521033639f8747001e1ed43ec800b0006111435687530eaa1a74347872c801f003caf480cd031e0de2066c0f302ce06cc00781670006111419780f30d5a1a742739341001603320b3c0f3001e002c34e81a50fc64d0462b8ead1d1e02a419d8e7481e7003c0d481a707190336965913d078a4de2047cec10c2a3afa007c7af011e003c07980cd0c22023c00581b712e21562079cd2303263922066c0f3019a08840018eab09060e3c722808f001e06543908197161e) (ReplayFast.packedGroup 6 0x83c3ff820f00f617441c285c92766084c3af87830b5a20f43c09868907b5f345bb47818ebe20f448f8b5b172e0f940948781279247444908ba10cce21c4a4b8b4e907b1d7c41e42139b0e17ec6a3407b841e084c4b887e5012e24642e885d300f6258a4b8c5d32371246648c87e50ba225c404b838492e3174c4b1c5f10bea356248cc5d10ffe0e141514213841e1ffc109491390c6065c8d448f987922792109c213041d239e2f88cc48fd317d46a542138ba2084ca2887e900f718d4a0196df308e0d6c19096670ed601ec95c47e985461fa467581710be217d46504213870a1e0cc3482a304261fa62fa85f119e9084ea0187830f8633ac0b582130fd20ca2392d2910912599496d9780870b1e0ca018635308e615c09a9291005a5992151c5f10bea3512141c3d12ae9083e2e985c9041e0a0c6f585ff1ac90a0e10785c905061f6c141820f0b9217442d682a307da1e742ff83850cda33dcc5e8d5e871f197c5cb43858dbe0e3c2ff8e9b1ac10a8e2d6837907da1c94496880f305250341c2875f05451c96a5085ad25ee17fc392883db052248c46a96b7170120ce0ba8f7086f320cc496880f30521d7c1bc4833ab5217fc62747db8bfe358a3cec5ff1a8d0e3e392875f0aaa32c21bccc5d071e155c3ae82a38cce3642141c20f0b9245cc2e4820f050637a42e48cd507be36642e88d2b2792246c938892311aa1b14151947718320e74348863509ea1c02151c5c919aa0efc1ef8d990ba234ac9e4891b24e2103463b914d037e50d2141c20f0b9245cc2e4820f1b32174469593c9124623546f4828329425adc5d342838b92083c6cc85d11a564f2449088710c6a0a0cc2b879d10790a0e2e48c771b7e52ac60c94630aee1f6a107c5f70546174c43b820f054617442d680971231083e15185d310ee0a8c04b85d122c23c8c2d6820f29422e5414187610eba301c3338da88507247c8af420f8ba245842d6887d0be20a0c3c383790792518c397819102f21d7447a8839041e36a21bcc3e523560de40e288d88e5f0f2441942a38bee1cbc2e885d30b5a244c1518db51a8633c496f947718610a8e1518d41193a1af41b942a392321b1424f88f928ee1b1424f88e70d8a127c5ec83c32a3e33ac491892702d606fc0eb88a924c20ca48b3842f229a0d6c9658f7b0545246668886c510f500f60b8875f05e60f043ea803d12361a5c78049138e5e17442e985ad1226350c6888c49193a1d7c17a83f102e24fca489c5d32e6a1cbc2d686c5081a225c43d48f999de239e0b883bf0079225ec558c3f07ca33ac443c1bf229921ee1b98cbc8e5f17dc2e885d30b5a1cbc43d94a1110e350c6a08b7d0ebe1af4c14892311aa612c880488790f61cbc2e9973506065264675487b8ba221ec2fa8d0090f7174c43d9734907b0f2c41e487b8e5e1b1424f8ceb279205ac0df89230652459c45488eb1ef6415a41ec7870f8e1cec45987431e86185241cc787161615b2397c5f51a9d0de61f28c0706f21d8446c8921037e21c443d872f292d20ce3b682fd0ada2c44295916e905707fc4fb450d877e143240fc0ef2101206e5d282d71bcd20666c082d717111fa6540813b2066241472047dda7c22b6a173c5ff05cd1f6eb468ada85874d8c16182bc8fb3224cc1843238f0e1db43da83230c711e76b4692c115b51c361ba816913a5000e001870c812b000c04a427b800609ea3acc0030f391d56001963c8ea7000c831474d80063b923a3c00320e51cfe00198708e5b000c7514729800635aa38cc0032b651be600188328d93000cb1f46b78006426a13cc00304f11abe0018ab08d5b000c55146a5800639ea34ec00316590af600182bc8d1f000c50a430180060c02332c0031de50cfe001833e86df000c1b7465d8006329a140c0030501191600187288c87000c54b464180063b8a31fc0031db118e600197a28c2b000cc4b461380064ada308c0032655183e00197b68c07000cb7945d980064a922d8c0032d91161600192a28aeb000cb6342c180060b022b6c00313c50436001810c86bb000c1ae455980061c622a8c0030ad91506001954a86ef000c1bb450780064ef2281c00313a9137e001948489b3000caa844d380065552263c0032a9d12360018afe88e7000c79c410180060402235c003258d0fee00192b0878b000c35b43ad80061d621cdc25f27550e3e6ca8bfd1ff631721c6d7a119790e16c14881b0ebe2ff21bcd829103635ea1b9c3bf13150dc600187c30fd22a7a1afc2170f5e0cda1aace870d1d0cee0e390bc865f000c62c8ee317ed0b9e2fe8d5085ab324432f8b7685a7328c32f8b8081c349ec00180e085635d6c0e481c51fb50a2e1b39831081d0a0e04b8d8c849742840df81c5212503fe07f908d038a4252122d2ff2f2d082610481fc8463072c846422b8456075c0e581df1fc108ae115838521d108ae0df81c91fc908063a1910482cf15ec301412d8eae3a1a02bc35500ad00563e28014817302e42ba41178e3e456207fc1bf2079027604e909881bb1634bc140cd8e920dc205cc8050cc902ae37c822a811f131c841407185624182032c7891a5901663c7904c80af092c11840458ba201c200ac5cb165d00462d88b78801f0b4452d400b88fe283a002c1572ad1000e0028003001618a402c400b80b2003c00580030d4a1ab43a985890b46)))) (q (q (ReplayFast.packedGroup 6 0x134cb3d8d731b991cae68e8c8f16ea0efc33b8ce71a351c3e927880f0e5621a2326cc8f077e2dd412f8c43268e220446a864d1a2e19dcb5b8d1a8c9b310c5ba96d1191d1136226870f17be4c8c68d8971130e323c32686fb19ea2dd405b8fbd24f6407a326c70f17be25c4991844d2d9a19324c3c70f17be25c49918d1b089a218c62194a71a3a23648f781e70ffe34524b8c3c3077a3474a538c8e8e1f1c3cba38c8f077e3474442c7f7306d1c3e226870f0ffe47ba387d323089a193668a81e7226e25a48bc91ea889b0f7c1f483e5191e2dd4a088c42812b502c04a420f96ea0fd421c8d15041e1ff433b8d1703ce11349d28d1c889b1b04b5d8bdf28ee0f4424c8a092281083e68a83971a3611343fb8d1d12e2083a226cd1516ea33d428f9179016e40fca6593cb11ee2daa21cc7ff12122dd421c89810b8e346c4bb8d1d0072323c387947717bd10e667a837f8bea344a16dc91b24e222145ba86fb05b6563468a42db85b6344c2d9978685b7246c938888516ea5e9c9a3826304c21a2c0b6892724c234f41be8bdf06fe0dec279824704ca1bec49186a70f8629345278a491a061d7c1e8843913b6345c43985751a360b6c226864c92e316f46814965a9da340a44bc7690bba225a443c769110e225e78b8d12910f176c67a487b836606c4b0788eb02491f76105883885ab0bfc16a42afa2ba0aba324c71107890de617987610782531cb1642e785ce3e5c2138f8085cf3e547d1841f1ef90b4e39386cd04d20f2cb6a829304aa3dda157cc2b134509ae1358b5684671f741944071855e192403d85930b12186c2e48071046625dc1e582a105a60f0c60785f118310b4e8a081bf038a440ca4e90c6854317dc173423386060a840c8925280e30abc324807b06f2186c30c85890b22164c2e885c900e208cc01c887a8467103c11982d31dee326c8f7819719361f9e443910885a716b42fe85f705a632fa1bcc64900f6186c2c482af0b920de2298d0c7038a45021bcc909059908ce8ba87e680e301c41bc81a92b864664ab082330f86103a1bcc3d1292908ce1c582fb0eda1e243ec86c9081e0dd411993b080e301c4a4a819703563a541bc407187160bec3c481a72b8601c4ab0437987160bec3b687890fb21b2403842af8b92192403d8589112e00e415786190c3615ec2d6943312e217441bc85311b1a36fc68f96e9065114c629881290be216b46958d990ebe60a41948921032a25921bcc5f706f125c64b88c6d0be231da4b8c5f7130d259645a89650a9d225e324807b0b92162443dc7811b7617d46ab46618cc236ec2fb8dd08cc317f433047818be21e02330c5f11bd114361ed850c855f1724324807b0b12186c43d940300724ecc6358661112e2e4465c8d4b055e36aa44bd449147e17d4654466199a236ec6b18de10cc22e8a43dc64900f61624a1985c90ba2186c2d6898b12e21af443d840d131e0f9444b487b90f6366244bc9b1112e17c468f49b199aa14346df498f8d7a30fc1b98c7692e310341f68970931710348ba8db31bd2225c6a049878bfa318a4b8d14d038a433a48cc6c50d8234da489c75f0eba369a42dc19701751f663c4876d0d925582038c07106e91c5ea0289048c931924118c5890b921c5a07fc23101fd1c5eb3b82cd859a1a7c173470d90d60dd234fc5f705991926b3b8807061218d428e851b15c21924511465f84d20f2c92981953009192640386350e3e080428d851d0f1217243248b4303521c3409882cc8c93201c31a871f0402146c28e87890b9217dc5a181a90e1a04c417344b187862f3a1c2c8eb2b3a4aca184c07b2cee028211bc4b10c9102862e980a1046e1724b9b4237814217242e982370bee365a11bc0a10b92174c11b85f718e908de2fb807b100e02842e485d30612305c33882370792518c0c889e507220e4c6398634846f0fb44038341081a155411b43098ba6172403d80a10ba234a42d687671aca127440386350cee13d41cc8ddc846f378c2058ba5046e50ea109c3c317c104be1f0914e814301ec40383410b9217442d68309025e10342aa8c9b070a084c3af865f0ebe19c40508c4518e21b1442d465f992230e44c38b66870b34ac6cc8c7719aa0e145d34555871e436a097c30900f6201c1a0812f0c6a10341c7c575265a4daa097c30900f617242fb8807082618d428d867126c60b343c38f4b0aaa1c94097826b030608aa184c07b100e18d41c786710dea0d0418486cd07960b8c15e87d92da90c2613786f50682516418489c90e3e1c5c34e97148aab0d043c397810e4a0564b33869f00050e3e40384110cee1b3413483cb0982533c100962b032a0a521c2c6c50ebe0efc12f8b2485ab082c19c42d385a61de41c742d38dbe1552109cc5d014232c2107cb750cbe323a03dc5c90ba2174c107807b0426379c6cb8d29192e0b4ca28890919a635945d280b710360a9c4098907265d0b4e2e985c90ba20e146de85fb1ac9084e03d820f0fca172410982d31b2a025c2e885c91a4e1b142d69451121233445d183f5003651dc60a42d38fca17242d682d32eee244c04b897085a72424a2885c90ba216b416982d512e251dc48c49719962258e32f8b8c92331d7c37084f91232247c1df8fb7169d246648f8b66842701ec10787e50b92084c6ca80970b9217441c2883d9b761e062fd8d628427) (q (ReplayFast.packedGroup 6 0x7a43ef81b308b620ca4b8cb4529620bb409180eb2b6a06b422d8f708faf17043eb469f8a3a5772188d6770622028434f437f8be20dfa188d6770ebe1ee405089611b7e04e4c328d2b18321b141e187d51246248435388b50ce2379446486771bbe113c18894b892070f7c66a438d871a36622c5cbfd024e3172214c41109860b22116cd430bfe33fa0d4cae1026210a2050c67f12da19f43848671309e162440389710c6a14742c487090142020c57081310402162c21490712b4606a41168903168525c640385890cfa19fc3388a930c622b9c7a5496d8b120f724b2c95d131217cc4b64961816a19dc2e88cce922f0fa4c4f48e38a9215fa000c54b000122b639482fb13a1225e374821f25d5221e8ff860d2281221680683491fbd21a624796e10a3d21862a092d6904b162401c4803861218c22e7c4972a650af617182650f8615d43fe93230de61c8c15e8fd7046a00bc01388ad016a12b2267cf430d9112361df85cf31c11136184862e87bb013c8c142dda8ee468c8cc424387ba238c43440b9ad1e368c05c8cb3294e090a167c3cd0dae09a43b682fd28be5344c1b84db091a082c91e4243ad1e368c1678923048659dc6cf424391aa368412196b7171d0b3e6d0968f1b46090c05c8cb315560b3c1e386671b3650342d68ed126f202d49928e332a561bcca9142cfad422ffc613951c8487090c6d080b9196608dc6d1826f122e5a92141d05930e9090e11b8da3048602e465996a1184e0a0c62f9411059e0eec40a8d9c850708dc6d18243024e2ffa11bc0b9196608dc1748da0846f02e46598405050605e411b95311b390a0e05c8f2b196508de1218bff0786309c1418c5f07ca1bec05c8cb3080a09bcb50877f2e2a086c11b87ce850702e465984052925090e05c8cb305fa0f1c9848da32e765a9205cc0b918be11346d1877b05ea0b746cf824317fe56a449888d505062e3ca7a83bf1b423e9c87542838506133c6d042838172317c2268da305ba367cad482651262235436f824317fe5a8451682831b35133e6a4824317fe11346d197ef271911362268d890bf63522226c8610172317c1f887c305ea0b746cf8825073e4d4c49388030fee368421c8d9b089a1bec6a482dd1b3e4d4c49384391b36220446a824317fe5a842678a2890c3090c5ff83bf110a3682412c24317fe05ac0b882491b1d200e3c180b9072e61a205cd69f05ba367c1218bff100636843c787f7071651dc3f680390d3602e2401d777171e0b746cf82d70dc65a84341c3bf10ae1c0a16ed68f1b461ff4b478da30de64cd4341824317fe0b7462f8685a92a51dc33e955c85bb362416e83bf0d06090c5ff834302520b6c863468384860f445ff42dd84862ffc5548da084875a7c1218d9f077a0b7417986731b42547c48d927110d24ecc5c74243848619361eb83fc848736841878c270dfe0ef417996a12abe248448d892710ce49c493088690c9a317c1ed837d24d650d4a78831d048610aa326c2f3077a49c44348b8f05ba2424b4f42ddad1e368c3fe864c8487090c06b82dd10c258a2326d6a10d0a3684c008b8f2d1e368c34185b11a0e367c6a484f90c991a1679286839b1e05c4b5083df0bee52cc6d19353124e557c3fb8da08ce71fdc933464d9a921b841de82f3061e5a84613951f08ea249c16b9261171e0f7c9fa81bf2eee49ac62f45438f0e18e2226cb8f18be19b488544398eba63821ffc3bf13990f5635f979687a7245c2e686a312f9083e1bf8d1d041e20141bf8d1d1042083a1bfc20f040a347c1bf87c9116e19321bfc2051a3e083c1bf89811a350dfe1028d1f041e0dfc5ef87ff08722094621911116e90dfe67a820f149e3a7c1bf42058bfe33d2093c3ff0ef61ee43b082f107860df41e983d512521f3c3e886830d0a4bd4339892f1266049c4338871121a4984a78831d25de49ac12181f1040a150ca7e96b487ab0ffc3bd8921124e21c49309497038a49aa1e9c37d07861d84920842b0d06565c446438580f618ba16dc13d020e0e12107cd15041e17ac68f420f87a61db41078d1d07aa1fdc9ea420f841e323c1e987c90c9a1bec1df87c3149e0f44132844d1c1e101c68b8c4305b624a2107c3d32b56083c5ba43d39a2a0f4c68e88031a3e221c5ef83c32936310c1be8d3d111a203c4b2488797be3474647864d03ce1e8cbbb8c42900717ac68a472b8b5a255a1e9c8871a29083eb3b8d15041e34741e9872b17bd0f4e68d82d70786547c493926107d24d22107ca6105321fdc1e9820f191e0fa40f3840322991cae14c87c90c9a1cac14c87c90c9a345452783c91da2177c689472bae76175a1e9cd1b00722dd462183e3149e1fdc53083d3061234540f3914d294e10221e9c7830fee5a74b2f869b27821fba107c3970c9a2dd43958d1b07fa19c410783bb1a32347c3bb83d309662f7a395c76905ae1cac68f87f7007251dc1908bdf06f655ea395c769112e3454402872b0d724fba395c7690e560eec9ea472b8dc60f7412f934d11f64ab2107c3fd077638bc401843914c234540cb820f03ce55f4689464d991e2dd41ee8d1d077e19343958d170d82258449483f7124e347c9308439085e079c68a496196ea1b041ee82d105ae346c4b096bb17bd25861c5876d0f121b041df892907ee246c68f92710f8610e43fe93232f5e1ed44b0816b0932) (ReplayFast.packedGroup 6 0x471c1b3882d013e134c8e240c780c23d7c6db901701ca3e8406388271281031e03290651dda024403096510602467c0a58db7106a07bcb10950328d6469c8b8830f034638c432b961c812301847af8a9c80cb01948cf8eed01fa055c04895a111d64af40cc86af033a0d9c7d091c5238e45fc41681530092031a04fc0c9006a027a063c03502ae01846db9569018e037c8e09017013f4bb4b294091a35e01948cf819b082a469a032c18521f203f4a8981d7235d018604f90b900c202448e2814d20ca03f40a9919f00ca544c758409180ca3ac4030809f21721624ae194dd20ca052c8cf406580c204fc04f90b900ca449c0c290652582052c8cf835b2caa2a72032c06500c3024403091c50c4e470404f90b90196159c8dd84eb08fa012c10a91c70c02047487c81852c16419401b96551cc22a74bab8367105a046c031411d813e42e403091c50196159c8dd855b0c4e470410a91c70c02075480b889529f23e82065c09f2172017c87c95a1004a0754bff901680c3027c85c806120ca570c10a806120ca02442bd814f0ab6180408e857f0906032a08ec215030a053c8e390f90b32180445e88d30b8606647d084bd0195018603082150af6027c85c804f1485018610a91c70a92467c030889921f2024408e83150312469a08dc4bb02a10186048919f044a3e8441b884b013e42e40ab80e500c2125c119406180c2027c85c8157233e08947d08215238e180441d88c5106e00dc77691c1090a238c2ad95a1027653e402a933b105a29a41b3811b06da11aa030d19f044a3e8441b884b00c24704a7c8e6080c3039404f90b902ae125c57389d304aa45fc0309170844b20dc4258225013e42e40439127092e055c076823395ce274c12a917f22e20c5c3b742259076231441b88290af608548e3809f217218048e08637090a12ec0ab88e31276156c7ab4215813e42e42e88087224e188430e818b034206740d191c1238a43e47d09065234e02240a68eb103de20dc41d8829118a22c48db963308a246ea0f7ceed28d627b418c919f0cca45c204fc091013e057eb2a81db202d05460c38fa0829f471c8e28547019746dc7768087224e05740c280cb217203f447592bd25961ca40cd8537310e3ac42478ae72a260366230821511dd032e0439127030a027e0e890f88123449c043c087038a42e2043c1e1010e06fc0e590f9235e0414a898f21020a544c8e2860b03c241945a18197238e18c42a480b8810f072c8d7808702b607240df901721f20414a4e950b0aca53e48dd855b0392405c0df90f9012207847d08b4303ce0eac0c181972fca471c99688952381021e0e591af2eae06fc87c40659dda05440a78143029247148cf90b920ca23ac07e95c306c20d5c39e8565075901860f880612a9a4192030c1a5234e0c4c3b7405d9e1a3af4786809e80b7116c1e595450df21c44590803b04e64c9402d8f5510c6101409a857729621ff499a405b8796116c13488e9041a09ccaa286d9004e4c949a1803b00b6032c05a80650316175402e80610e3a0f2c992845b04e6551436c8027268600ec05a826911d2083402d80cb00ca17540c5805d00c2519c03b823280c352c4202880915b501761e5845b04d223a410695450db2009c99293430e221be41fd803b00b6032c05a80650316036402e84cd0baa12bc0308727010e122c56d974920d6402c7e080a5062a209c41a8943023a42942a587ad0561021e01d83cb08b609cc99293d10806202404340618796116c13488e9041a09ccaa286d9004e4c949a1803b00b6032c05a8065031607dc03093d10802548438e808680c302d41e586d9264a01940c585d515b60184202871d2a41032e49e932480cb06dc251807f26ad01861e5826911d24c94128806080bb0f2c590845b007609cc032805c810f4c9422d802714b9019699283cb00ca079cbcf406590c61014b3b8b0080c32024a338065098101761e5845b004e4c949a18f6480b70f2caa2932504d223a410680b50322587c49e84e88077116c01382690796551437c86d90e220fec992934311d207cc10681ef04a202d425786010ba2121cba692cb0246057cb0f971f00fe04fc27485150d02388432d855b00763d9402d9133225a3fcc7ae91311c2a021ca7d88bc80b7016c02e8fff21524454b27834904822144413405d8b06018402e8483014a444c85288270692214202dc8c3117a214c5eb80a52c9e016c7f782251f9100ee09f860129620a6401d8f891f063db47c38f791efa385442a8c6080773da4389842301963eb47d88faf1f2600ec2a38483048252a2389cf5903823dba243c3cb04d223a422d8273264a08341288b2103d607a470d8487080a3364176448792c207ac0f483cb04d223a49928251016a174427484870df20bb4a0881352d160b32388c3cb04d223a422d820d005e02d436c86a90e2217443d247118d520f2c22d9545264a09cc13488e9041a00bc1288b21016a1c4ca00954703165874b93871105721bcc176471185720bb438888432f3d1c4e99282b9079609a4474825101de1c4c176445b88b61be6185817524a5116e05a83cb04d253cc5a292f311d24c9412886d90f8e116c92492530df20c0c261897088b702d41e5826929e61f7c5a293250db205e4018845b127a138a3efc3cb168a4bcc13488e9264a094405a80450ba2))) (q (ReplayFast.packedGroup 6 0xc8e3c28b70863320144ad431595060c5454198ff2d0a177453f431580a6013c2b885e314f10c4e04b8ac4860f014c02886f12d25054637f806700d60a6416b8150813b0d6cace93dd013a1032180c5350f8a1e1c4824287836660b40db42519ff207240e28fd4848317fcc6441fb8f1607ea0b3c1672386181c891423f8c1a2baa11ed77d285508ce3b68b3b075908963bf82d71c52225c974868b2235085671488a11371081e30d830883df14048ad938281971724065412b8b4e169435487490fd9032e3ff94032dc65fcc23b958d0d521bec2d393cb0de604ac6768cab16da00e416b8a6f0c62032c0769116825705243ff958d0d52169c0b585a30e921fc41ec812b24e2222c43f87bf0df64f2c29594032dc65fcc23b81ef05e6081c01c8db11c0e1d9c4648dce840f18c4b3481e1298107bea018c2d17ee30a45aa8c0d14de119c16b881f237504ae1cf94b32f5e04aa0a9c857220105260a78153077a052460685fb060d05260a983bd034a5e540a781490fca1724bf98097180906960a785e9060d057e426872c82a7053c6558153029e05243f2815f012e32ea0afccab0b925fcc2fd8cc6829305240a7c14f077e0f0c3f28bcd02be17a4bca85c92fe6025c258415f87860efc5e885fb1799054e2f49794829f05241e183bf179a05242ff8ef6829305245fb81490bfe05020a4c3bd19e217fc1834145881e1f1425286d90ea64f4a0a1cef71e61050677b8c30827f23ac0da412b978e24245aa411d8a5e127c9f841199b5e3e744b74105a23a403c0dd90f0812b025434e80be81f70d5c2b940d781260c8a069d4f9035902963c08dc2814750b4a66809d8f1a1502045c8610ad250ca02ed42b09261eb4ac54041820a50b2004c0092046013c7ef80350312069201ac04f15b5002602e83bf00ba00d40049003008206647e2818700a240340278fdf058e401c10b94d1016a289c50398e3142501760049003008206647e2804f1fbe00d40d0877100a24034011806d058e401c10b80b51646117c5339037089e2af201ac009200601040c381991f8a06841dd8035203a0144806804f1fbe01a416390071cf261d402e808b0a1628d2045d4cf24a60d4c367405d8012400c02081a1208661d405a83c31382265c2e089a0808301043498f610012400c020819d2086017481b84bd030a3fb40458035203a0144806830f0662028c803405d8012400c02081851fda022c7b08035203a0144806802300da01741878331200e117425780a280bb1a4c020c051201a013c7ef80211f8a0b1c803804129be008c03684611f8a013c7ef8051201a0b1c8038035203a0c941dd9464808300248018041061e0172020c04f1fbe014480682c7200e010473c405d80a640ec81b847b009e3f7c0a08f61000e20dc41d8829118a017404e90410ac2152c2c0409d80a640ec0278fdf028203d404e9543095e535204ec035027e4072020d037009e3f7c0a080f5006a4074029903b0c8e04fc22a811880130eec029903b00a240340f08041013a401c73c8647014a3d843498fc5036e195c81b843501a608fc2298061095e12e481f80090dce186482040d380a640ec81b847b009e3f7c01a901d027e54f2052c09d200e09fc2128060813b02747e280410d250276028900d009e0b1c7ef404180a240340278fdf00823f1404e8f8b01ae018413f82c7200d0276187804f1fbe01047e28007106e20a49c58037028607840118055013a401c05288172a0a0144806823f00c200d480e8053207609fc7b0805d00120472052c0532076008c23d8152813b0c3c0278fdf00823f140038837109601443b7900c80830c3c0278fdf028600d480e805320760144806802300da0cc4803809d00823d843b78a63109211ec41390372c8a0292020c04f03c2010204ec1e1009e3e2c020c18d1b9900d6028804f1fbe22140a4812b006a01047e2403582be3d8401a814900a640ec011806d03de400c04e80fb08f640dc22e950528da12bc80386470cee034a07dc14900a2013c8068fdf028a053c07d84231fda063c81141ef809e3f7c0c281a583a23fb20afc199034a07bc801412b82be401c095828704fe408c0f8c42100c104ae187802102be401c0a48051009e221480682411fbe0514029903b00aa3d840f88fc502560c54420902304fa018449f847b29be40da0f8c30f0d2507be211902282bf013c18b83131f8a408c0cd818f1b99054ea8290368293014c81d804f0ac63f7a069c051201a07c40278fdf00ce01ac44281491f8a1a4c1878207108a2124427882718c2034c14c815185da01820a4c317008320fc0954009892e08ec23f8009047e08f480e8061200e03bc0208fdf0ac205242a58549206e410c26894e88293125c07780411fbe03d49b086011279002623f90030292027401a805504824cec40b883717ae211c0a8854b206e054c8038317040e411432380092c92560a0a9d4e9095e3b120a8c055013a400c0a48035102e2f5ca86881c829f09041a48b06827f152c08ec7b32081046e0499274810f4e640d64061810e449c0308bbf0197021c893806102be42e2063c0e52a49027e0b095c311d603f496592bd0aca1ca2048d757168501963c387b5248a599a030c06520ca055c0308eed1ebe015480b80911b6e5944ab480e5060247047d0919f0296031c87c818b2582) (q (ReplayFast.packedGroup 6 0x14e02682c500120074029804f0ae2189c05d4069809a013c31580ba80cf013402780ba8013002403385d5058a1934294406792ae002616280692ad2002400e87e5058a01340278dcd0e362022010c6ed054a10841a7401d82a20074035802102fa2522010c02100d60074c7b8a34804301ac0b58009058a019c03683e1028a054410294b326a624cc98d81830a4e1f940298021039a0c1c33585250f223e644c18acc840b00242f589ac839b099417186f525b9060e00485eb16090546395801c828b05141e8806b058a01a4026804f077e55a48054145872e01ac00e85ad09b62c341e880090fca0b14026804f129a41bc4a486d9028a29dc38d905880d70b14026804f00d60f7431380a78c4a2b6a035ce6700110146004896d040900d6004855b1ccd008e56483fb15b10076026804f00461f0400e804f0012014c02885710bfa00d2028c04f009a1f0400482c50c3217dc2f58ae2806b00242fb8ac8804700241628053009e35cc2b88e66803b0b14033806d0b92172c290400980120c4c011801d162a0b14034804d009e24ac57d968515be63fc562857d2ad20ac2011c2c5003a008c58a806700da2a6c29089452d0a172c191402380ce01b459b86710a4d0076004801d0691007e0c69804803b1ffc004c315006a59dc004806700d6007417682c500da4c94291401d880a029a004d677104263c416284f500d2007c00e804f00d600241dd83d100460e540288b3101962cf44fc8a3513822bcc218837d130a4ebc0c18ad902e204a48484051904259dc00483bb07a20b1427a802331e2014459589f3145e26ec1be8735116e25fa028c8212cee00241dd83d1058a13d4011815100d601a41ca97e9039a01444a5894f12aa10241ed8a5280a301440268504839b00e41dd98f1009e0b441a981cd15a226d41be81292181073636e84750eb60c82011c90931e20d5c01189cb02a23edc4a540239212007c00e8021004601344bf845331f50026004882112da2a542fd8ad880130b144109677086a63c427a8053009e11549d7836d007200241df89cf143204a486b855d21bd0026026800900a6013c8fc90c7240615845688a1913be2a8436e81cd05ea267c1ff436d945e0efc1b64455b1e2014422a8b2b13e625fc517821f077e462222ac151129e25541ed83bf081247ba21ac90906da10d41df847a886b2cf40a8898486db0134027968086af032c59e8af3146a261454a82d70e650d4e4f989ef131a1b745a4412b8b9204aa01ac353009a00d21a9c315058a189c1ee8adf00a6013c1a9855d0abe435a1a9c04d00120c54162804f0c4e076c86f411d8d860472191cac5162a014c56f98ff08ce15f49134315858a019c03683150a4e1bcc9d84319851e06ac7e54315962a2514162806700da149c2908a9b009a002405b860f13110b16034806706320d4c19182c508aa2a6a162c323058a116c53f85dd15050b161a9832306ae0b1419185eb14a90b161918319062a10d40a8845b0d7e1b7c034806700d601b4541895d0a020b14168870511f648fcad4857913ad0b1636f8051009a4a741628a8907b2556498d432386320d4c1b6831908be0134029832314de2902191c319062a0d4c22f843509160c8c71d802300da117453a8e670c66061c081432382a217241b6832312c90db6029804d090d0c8e2e4836d064612c21b6c5c90b5a0db4553875f12150db62f985ad00d2019c035806d0af20db2258caed0be62a22245c48b0ba61724542448bb0ea014c0268a6f1529117e18c8353009a014c22f848794de2a6a22fd42300a60c6402685f714de29fa22ac1ed08a910d621a8a8e86a70c5418c835300d2019c026804f03da2b6a22dc31908690d4ea278353003e00740108023086a63ec22d890902a2257222dd2a72b1910d6029804d14dd0d4e24398f100a2013c21a848b08b6029cb6f84b106a62a2452b8a7886a701340278353016e60ec22f44b180a6013c4bd896712ba119c09490c888b7122cc78840509622cac4bf821f003e0074010802308b663ea258c40502a2014c0268a6f12b9122e21a89f3091610140a8894e8917121c21a80a7129e63c44f78053009a275c05b8353204e119cb6f845e886b1e3c2018434890f0f64a2740a79ce2029c301447b92aa0544517445f93be087c568435380a601440268352862b0c64029804d14de59dc54d83152cee2a6c0508e6688b70134004805300a2464c276919488ab013402993ed0012013c6ad81c109da435a229c0b7001111462e080b8886b0c0c72f436d93ae29cc3af855686a740248c584ed23190c4e3ff831286330c643ff83190693013402783491506253405d8353141a05f42ef8a7e86a7013c02680bb1506007c00e8397030663f42f28a7886930c642fa85e915c663f42fd8aca86330d4c18c836d069210d42ed8b14886b0db418c85f306910fee2db8aa086db0c641a4836d07f6179c57d43fbad0a179c2f08ade86db0c641a48353162a2b8cb4285f915950d5e2e584f686a70c641a485ff06250d2600f801d0042008c54d8a9506922a0c1a98a7f06ae201cc7d435794e60d5c53c87790ebe1b7c35e98c12e7e28321abc5c9009a013c1ee96c10c52290453985c10f810d4e0298a9b009e17bcb458a7886932a6c2f185dd14f25a1453f4319900a0c641a487f715350d263fb85e91629) (ReplayFast.packedGroup 6 0x147c0f385df0bd232846548ca3186a236429a8bcd193e1db40b782492792184c94389251022062c0c88617211241422f0c53502f600222eac5e5116e17ec65245cd8b9a2dbc2ff8b628b9b2d8c2e685f516cd17362e68b650bf62d8a2e6cb630bd22da42e1c7ff30c5089e1138f2e8b0b1a5c1ce44cb881e326c8a6428385061b5c26585d30ce65fbc7aa457184ce5d7a287c5df04290f5e2ef8d3287a713f4620435986b223ba141c3d729760a0c1e983cf1ea90d4617887670a5e1ef431e877f288a1ce4465887506a25cc2229d77903650a0e1eb94bb07ae143c22985850ae21bfc14185cd0b47631c6ed458b820204340d644538b0a0f5c2c585df29760f5c36b84530a1e34ca2c5c5850b16177c1eb86d7297632f466f80970fc1162e2c283d727ae2014a5d85df2fa602e22c2cf2507ae4f5c40287e51ea915c61eb850f0ae219341eb876929763c5c6fe85f71bad16065bd956886c30bec3b695c30d920d8495945718c9a15c22bfc387042223ba2bcc7950e5115c61eb94bb0c020a0c2e685df0bd637a2141c3d70dae0a0a2b4c101024511ce35587eb257d10fe21f856908e6340a2b4c5690172119c37f87ff0b124ebc5b982d700c262bc84080eb070915a62f48cf28abb17d410a44b18cfa0b4a239c5fb19e510fe21f8d1088cf343421f96771a2110fe2ff8cf285bf17dc10a42bd83ce0f7c21689391119085610a879d1b320af46ca82df1b2e04a40278cb108ce31741ed843f171a1ffc9d78d8707a22ff4a55893910dd119e15e8d9505be365c239879d1b321bec20396cc857b04a42338d99100225846828d4707a219dc6c8863b05be365c0278cb117fa0af44848b8d04be4e0c37788e0857b4c8c36684090cfe19c415e446785be365c094804f196202846c383d114210b7e1eb812985be04a492e8d968253119c0278cb1096231740948d99145a19dc6c84129809e32c42588c5d07b6119c10a83bf0f862004c2791ef0812361c2ba916502524d4409e90c68963119c366856908ce08540278cb1077e1bcc400878f0fde24244ee8b8d2cae351a233c5691b2a119c239cb8d087f1b8c21f4467842a013c65883bf05be1becb6687ff080e4ebc62e8d870252431c2bb88eb299a06c221fc6bd009e32c416b868286730efc38742df8ad20b7c10ac21501710b7e16f87ff0b5a013c65896772766258c6ca42e984ca0d2216fc5d31b2d013e02782df294e366216fc04f0796143c1e642cf85d20bf416f84c1059e013a16fc04f07961db417482cf05be42c40c89494809f0f2c027855d18b9013e1a1804f1a0a11cc17e82e9098253440bc86670df209a41e587830ada4e0421f853f2dba142c258833913e226940c8818d052a1b3488b80ef14ea24d43ff81e7017110fe23982fd05d20d0c26087830ada1be41e59747138a53440bc8b8d1b261e7c10f96d90a4200c46c3843f025242cc2338d4688e72ff42b88c5d00b61be46cb83cb05d22e343e383c32222162c6ca8d990d9a1bcc2bc984f10021a7c6c3813d08e604a47e880b71a8d15e62eb93790ffa48122b8c3cb0abb218c2b444598ffe0182174c3cb08b2143c174855c88b3365c22c83c317fa56ac2b4c79d1b3111662b48d990796504462e83e50bd602e41e78d9708b236443ae96a9316e02846ca45698796504462e83e5080a1becad58bfd06fa47244b996cd251a287c05c42158bd2351a027cc5d0ad2016cba38667009e10146c88d95171a08546c986f706ad15a601d855d8aba3662229c5d50fc500ee229803a8abf1d8436288ec88b30fb42c5855f19620efc22c455f8cce162a22cc3d128560c1cbb984591a0a1b141fb8b8d29a6579c6ca82d101a225ac1c4877b18b9157605c85e71a8d0f362f580b885bf09a41e682df21a1155e30f86230c360e12119c06b0a0d00260048232840f002410341a9801206a201dc00900751136004844c859f0024167405b8012016a1c2c009070914a600488028a4b0024397426b801209aa290c00910710b4e00482d280f7002403d430980120c22285c0090fb901c6004807086ab00241aa43a180120e82282c00922a113de0048a3c853f002414f44ed801246c226dc0090e7502b600480ac822f002408b44d780121fca142c009050913360048c5485cb002417240b1801202c2068c00901a104b6004812c89730024b8544b180123eaa245c0090e1101160048044890f002453e400d80120032037c00900dd11ee0048e5288d30024511416f801205ba22fc0090ee5116e004863e88af002422b445580123a7a229c00919d109d60048274886b00247454431801226a21fdc0091d110f760048e7e872b0024234436d801239a21b2c0091c710d5e0048e3286a70024439434f8012386a1a4c0091c1d02660048098864700247004315801231ca189c00918490c1e0048b3e82ff00240bf401580120052162c0092c450a5e0048296854b00241b240438012010a11fc009163d0816004933c839b0024588418380122c2a0a8c00915f905160048aee81070024570406d80122b72035c00915ad01a60048ab88063002401840678012020a029c60d23790146365858508820f12027c0090de638ca026c23f224100d626b83c4804707147fb401d8d766142004c03500120074162804d009e05440298aa115b201a4033862112f2008c2e0969700a1))))) (q (q (q (ReplayFast.packedGroup 6 0x56c44b4965102fa062c10c802f26f23dd43d6919b08ee13c40058437018233ec2ac8be717e22fac4ba8bda8ab3269c1e18765137a321c46d8d7c814b2894052453998d209a41468f7f044e432c431853102961fb43ff8269076e4c9c43183af291e06dc47593792f1e01dc9f087c0875f05f42eb414b875e0c2c17e884d00fa052cb28988c82971fb40a58123824606d2298d7d52831146e8709169320e070c75292148a131b2c27144ef8b12187403885c9104a2c6a275c07b0c6d136610785fb1a0111c623897d089775f44249ca75087d12162fe820e801748ac7dc90d92446002c84344338866058c23fc1eb08d111f66a791471a0110de83a9201218a47dc7c6800a8867201c31a851d0a36020c29443b58866164421b84330b5a201c1da44718a924212219c8070b5a18c4219851b086f19fc24544338b5a2a321dac3b50c650f8ebc5845d091e18b21dac51d0b2611a21d9c2831b790e1e2e0821486bb19ec33c848a86af06142d54319a292428c2b0914484b309649e1848b016a124cc5142c5ad8a19a215ec76d06ba5202000c00123e501ce03994b881ab02d406a4267877a0af212dc7bf21cd09363e285e0823b16d408e40cb8b8e032a112c6a1063107ee37b81fa829b0f8c1124001829a000211dc7951159053e3e4814e81471f0c05142278f8e463a06cc74f01b1081e13382268297188c10341298d7a2462084c35700b5041e98c86a481cf039c8d940d98e821ab2044ce05011237aa06ac6d900d63b5ca0040c78082031a067c00d064103260068200818f0ecc185942c8123433c0e8910880c707740ef8fd080bf04d409d8539020e190a02ac5dd317d012e2ac8fa4804b012c01290c72d020744b2a9102809714c4012c02522825e140e581bf23de440c7528090804b012c901802500aa47fc304805f030a018c27584ef23f2408c2b580df29964b942d588eb1212621cbcf406380be0614881804b240601548ff84850c1206740cc92051f6612ec06a8509115d017e025920320ee053402a91ff090a1824012855b0b0622f45eb805f2206061cb2a818b1f66408cb29920480bf480c83b814d0ab647fc24286090b0622f45eb816b00be06841da8fb280bf41dc881920300be481202ac005004a156c025920302ae18849028063220606149f49077030e00dc0a685491f66015421f84bd23ea123cac540558c42481430084af069e144411d965500aa408cb2780c9104e1f3412691f508fe10dc23091f90cde11c2031c621004a05ac08192050b32012c901805f20ee018c10a8621240a012c9018f150a8e47d424794050c75018e0259203004a1884902805f20ee05ac081859902ae3c541a78511259604a42a3863b11d647d421d838701b1017e0b581030a92181a025c0c70c3a4814025805f22061664a1995a12b8600b4083810920ee169478a81290a9a47d470197268097031c31391ff0c3a18040ab855b0b0e159c8fc804b00c6096c162404b818e180430e862723fe156c2b391f900c6012c8f7818703ae440a025d1cf0ace47e406385870ab61874902862723fe18040ab8f15013e41dc0a58063030e0b14025910280c7481444a8fb2809708ec03c8f15013e41dc01b84eb157e22548fa8fb30096036c06791a71d9a408a025c47d00962034031889f095e10ccbc540c7818e4b5c78a84d8818f031c31f910303aa5904811463f8c7e062c902463f8c7e16b40da80250aca3c54b2a902303be47bc3d387548c7f3c5404f402582ae04dc02f9103004a5ffcb81463bab8623ac2bc92ca890701ec318443788fe120c8fc843723e91896245967e8c3318ac794460d8c1a08542e08de28c1b16d42dc8dac811b02344f44431850210c422046078b320852301d0c303b6407a2fcc5f903aa07447e945f99fca076c84a45ef8eaa10222f1c78302190f3e1e78da88a9f15b4394840c893714f4018414385c60994c07414182860502044c49b01124d6a250c5df19bd126e32383cf1386112c360971688970a0cb9a43cf8732022465e8c0707821b04179876502e2504a044c05b01110ed606a960c81f303e407b859a8027004cb084399850636d214ac44b101502260448d11052a1aec2f787650732246c14197b51a850e6604485ef052a0e642508d00873334441cc8c9d076a350c1e783d6876b231c936816b04d20f2c92983b506060f6462481bf11b10e6668886bb0506350c01ec5b70079022604482950bde0a0c6da86bb0eca16e4c14892311aa5e5c6a742958bde1d941cc843f0d860a0c6da85b907861f5449186a72dde07fc21f85b907861f5448d82951b650e361e596d4852b1b3421f85b90b2e0e3413483cb2daa0a54171927b172a491c1f48195030e408424d4399873202246a085970a9e0c446a1454f8c9a35021ccc3d7011314bc24f8a050bde1d942da83991a7223744728ecf090a182445c88c72e6202242fc88c10a9e178a2fcc0d51c3d17be3238be9180e127c2da89c3140a34e41cc80d511ba239446388b92e62282c2a78089296e51aa2f1c5f10b05153e29785b5089e282c0a6854e89cb17dc27245d5acee33b211bc5e3046e17542f48caa8bcf177c2f48ca28bc71fdc9d945d5846e22dc9d987f719b908de45b85d52cee336c6528237048b1b1412293c88bab4ecc3fe88b70baa5ddc37d989b07b21e0c2df84af136e) (q (ReplayFast.packedGroup 6 0x12b479391530a92413a04ec789013a133c487875488b312ec23584590b92174c33f867d091601c458d44bb814211aa258c5f50bee457a120c2411aca17dc6c2429ba0220a6a235c55700c10dbe3ff93350d561e3430e81e90346062c1db84db0e86017a0e7cf85279629ea0e1c1cf03b2070c87b90152caa4492113c22708d60dbc1388030886f0f4401243fb8c82107a0e6c437039904fe3a495a682171d5c182810b07f5005e37d945b002d036606c813e895b3c9c2a3854d20a511ee8a181c92049107e0fa80a1083d11de06f9655202510de0fa86ff083f1724b6081030082582c3fc92c087fb1ffc79143cf8f2a18e21d7c5b906e50e1611b85cc86ff1e34b71824c83f711b40fd436187a215fc19dd1db0db202d41a783158ae212e2160c37b0776108c58442a38bf62fea14bcb092e5e106420f9196838f071c0de8fe283833d8c0e0833a8513025c21f427f83a207547ee4279ac1e5a2403d42778aca15e2129c6ff2a4108fe320836082a333542ed8cac8103020411f8c788103020464081512cee320a040c23f18f2020464187ff104a4ecc2948b5f03d60b5c8408060847f17a462941fd82fa08fc92941cd807214a20a8c0a10bfa319a040c5ff18a501e6040807912be043e033847b230d0006000810f2e0a00040878347257e0544a3b84c282a319f43d989e502420b4a087c10f024212c2087c2fd252a043c17e929502a209dc95f416184fe06da0a8c2fd25665d5c7528ada82974cb40718611018503a63e3857905fa0edc95f835903fa05e40c1401f830a27c412992b280030004001c39302422792000c67f05fa1db43e380010f0e05440e68543075a14dc26687c702f212b40014001808659dc18a84cd07fa007c17e8001071655a40a588b28003007c23480e90001007e17e801f0f664aca00fc16100860bf49298269003d095e12b88a6849f0c8c013826d300e08a43549287019a5f92123c2710d3a0b041654227860a60320c0c5f903ba077c0eb8fc682cb3fac0ed909682c71b6425140fb8e2e1192072c75701f502a634d8c6e814b412487a854b21e5002e1348297076e5344181800b02c64b22005c00b2da61b4c3299519071a0a5caa28269076e0c2c03d80a9006206849928283060650b4a68874b03321d5c13a822707b203940b281f10ae6560c22180a503d21ffc14f8b1b0cc2060411686df13ea157c127422da2e6644c1e740a59c26560c07281f104ea4de48be880920624c9c05282471f863ee20f8c6292a4905963a587430fda080454381651ae6162458c81f1163606048ef91e9096e4792005c269052e0edc18194d100f60dfc005822c82bf16dc2dc843e801709e414b94d104d20edc181807b05120c2c0d09325050650b40cc827502be01f40b281e9109a4de433b86571fb2416421b800b264e2f9cb078b33078613c440c415f84d20a5c1db807b0e961d5c07281ed06ba057a13cc29729a209a41db830306fe01ec1449545061602a401881a1044e03943e3843d04f2130c15187eb20b207a4b1b437f82c61b3a151c269052e0edc03d822d845a080214bc18700f5091e1518214844f089c03d422d84aa0a5a113c187299d01ee03d812382fa09d203dc07b0182048a10cc61d00e1048e7aa8589059902ae2ab880880f703041348f7f051a0004b1583b702fa3d540008f7f051a58ac0558269076e062c03d87af0c5902ae1348f7f051a0004b1583b700f660148658227070a05f43469288800309a4c02807b015600041c280c1044e20245a140ab851a09ccba382550431000600094d1030a2792000c37f04d20a347bf90cb300a091c2ab8001018246ac1ec807b05261ae4113973f1eea07ac0f4829f015630040918bdd0a8a27ec30684210c95048e98f85f7182502ae2fb8c16800309a47bf90cb300a0dfc123855700f60304113973f0df207a40918c69051a4b0c7ba8557030a5954c1880ab00020f0c11640ab8aae02ac116c877045a15142fb881a81570f0c7c680ab087d00068e68fb1000246921bfc24700f609a41008e090c59091e03d80c104d2601486582271efe0a344048201076e05f40c2818b11f23dd49bc84ba82ff1704055c5b9042901ee13498052196147c7bf828d04aa125c13498050d021e1477790cb0182091c03d863102be1d5c1db80ab041605fc0bc8521059902ae3e38f7f051a095424b8269300a1a043c290cb0182091c03d86310f42057c3ab83b10f5e31a496182191aba38ac055841106ea1544ae181b682bf09543e3856d02bd091e24b82550c4907c60f88024830312141bf8d2a82ff06040bf859f2dc5052e1d7828481831e0c06040d9808223ac0db40c198d21fb43d78c690fda1ffc134828d1efe089c865980510c614c40a583b7264e55cc3e380c10cd21eb412a8e110e5a036423b85392b6225a40be818526f25d2c1238fb108423ea2123c00120da47748f391e3230247c2000c247084241d4900800123f914e67bf8c69044e09a4865828d264e218cab985310fda052c1db87ff01821f1c396866901b211dc0be937920b60714ba18427217d11de2cf85d6818331a43f687ff04d20a347bf82272196218c298814b076e03044f288eb075e1fb43ff89e5264e05f40c2937927961f02060cc690fda1ffc134828d1efe089c865980510c614c40a583b7264e07fc29c8041030a) (ReplayFast.packedGroup 6 0x7fc14a831d07062034405844925e234aa14ac2d907863edc06d951f124e498418b842d1f6e2e1424088bb052a620a27dc5c719aa0bcc314868b0ec20f0c188890327ea37a4a8f892110e213ec63b837d11b21dfcbd244fb8b8e335431483c30622240c6f4951f124e498434884fb06f610b40f08fb709ea1cd427582671bb513ee3c485c7062237a4a8f89230d4e13ec3998735a2e61ab2399c5c70f6a1dacb778dde89f71e242e386290d160f0c1888de92a3e248c46a869104ba07fc10a87170f6a1dac6ef88df0e0613ec6954311842a171c18783111ea918a666a85c70c5237a4a8f891b24e21cba314c6290e5f0f7c1ce46298b8e0f0c3b09353124e1f441da8ddb146208522d1c5a30429187617897b88b47025c2d1456387a21b34a6993a31bbd131e2e38cd5077e57e4894432b8656435486e432ba1aa158c913415d840e1ab203cc0250b8e16b403c83bf0786064466a8c1911ea199c0ff98851bbd01e61df83c319aa534460c406fa1b22acc8694017802e07ac93a401783325494036815d0336005c3a0874f0eae1d2403c8568802f54940cd859102ba005c3a187510e9601bc1958568802f54940c2819b0c52131c1da861d002e4ec230ec61d0b4a0b32263d5250c3a18a47a784c68e571bc469984510cad1c9e6b685fb1b851c962f88d568cbb17ec2fa8dba8047076c01144d584de502a047c08f0aea135224dc4f70f690cb6206865d08210a0e196982e80131f1424d800884830a0c12044ef850613ba055c28301551c6e1418c94845b0a0c11640898506022238cc28314651c5e14199128bab0a0c2ea4141850605020a4c2830291069614181a48e270a0c40d471185062062387c28325a11c361418b1a865f0a0c1974709850621da378c28310f11b9e14197fc8daf0a0cbca46cf85062a92008c28300211b2e1418fce8d870a0c3fd46b985064de2357c28324991ab614188088d4b0a0c6f846a18506381234fc28318e91a761418ba48d370a0c5d9469385062e6a346c28319551a161418d588d070a0c5fb4681850637ea339c2831bb119be1418cc68cd70a0c669466985062e4a332c28318f919861418c208cb70a0c6fb4657850637fa329c28318b119361418c8a8c930a0c66e46478506371231fc2831a6118ee1418d6e8c6f0a0c5d64625850635f2310c283171118361418bb68c170a0c6e94609850633c2303c2831c1517e61418dce8bc30a0c6c045dd850636122edc2831c19175e1418d648b8f0a0c6f545c38506379a2a3c283186114de1418c0c8a470a0c60b44718506175a1eec28319fd0da61418d2886c70a0c6ee430d85062ec2182c2831a99070e8d681c3216d089e18297e502f60c8c2d083dc836706cc11392090a9241e2113c54b0a8e41f20d9cf6b24210556354983081fb0a0c81440d38f8a14ec186408786c60da40d9836f010e0a0c40380aa810f0a0c1b481b306c60dbc05580ff035a021c0698e7d0506055407e92bd2b8618ec96585370a6a546c8cc838b0ce2175c43587150e16089a1b7c7e70396075c8774369a9f208aa069c22b01a603fa1b1c22b01fe0d8c069c8eb01a50d8e1159233057753e415d8c68866b17a42f58c5a85a705740cc935730090b0e3a282c306d10a163c982fb2902570cb3a92ba84135374ae19480840f0e2c10383d12901081e103833504160e2c3c482fb0412069cb51907b2b860dd2104c207066a0e24455838b040e0cd44ed83890d0a1ff436682fb050a19f438e82d32b420664ad19471081d081e1c583d111dd0686182972a821f0c14103409b813616243ff94030f1a25dc0f4836f0b8d026e3ff93af08121624a659403266a613c3c685c3034218b4c22836706c6026c08795210412061c6344209aa4211c40cc8c68821f1ffc9d784090f1a500c2c4862d308a0d8c0769335309e148c0878187002d043e0f48209021e4b2a104c0b50369026e3c687ff280618b4c2280ed266a1aa4355869b275e613c0cd8189033e026c2388ae70a46139c962856f030608244a3447185061ffc316848f0a2254842388061087e08542e985b90bea20620d0c7ff266a613c0d181a1002f31a407580168ba744340ea90428b8f1c94316449388e2124a2dac2f30f7224bc496890d101e61aa2ccc78d0ffe61a2243c631090e18ca2c3c3d127a512b63ff817d02550e7e1148b6083eb17fc05082830f8a14d420f96c107f6573c2e48103021605240b584ad0eb6161cb7187950b1224140fa8463025218ec3e7891b24e216641cf8f9917e5166664f87a108e1161e141879519562fdc67f8d4d073e220435380a1120a36046bb87fb24ed1076141841d1bfe17946e9441d850645b2160c17924a5045675a832080a70e0c08a404d809a182c029429796120a5c160841d084e46822b9c38519250a4e32482928ac312f421f455f9336264a2acc59d02dd15161ef8b5907ca08dc61944358d6a1aa425584a9300e10d487e853d075914e61f283ed167114c638c92b289b731acbbb8b52824b067c092412f825e2b1a267c5bf0b7a119a19ec7890eda190417d838b28ee19fc33e867124ea019c090833d1e861c32261c7890f8a1db432084cf2ac10fe63bb896a873f0bcc1fc839e803b34e4ab6801c8383070484f8ff303b244aa25dc3bd02e20f7c417447188e25f447b3921e895b040c08583ce88d7))) (q (ReplayFast.packedGroup 6 0x1ceb3b811700e60efcc774259a5ce33420a6c19d074102762de85b3042901ce1df814d00f208dc3ff8295022e1f0c0a7876d077610243c782fb071651dca4a9199013a0be40d0857b2cee04440ff8cb919c20db4c3e8072829b1ffc08b814f077e0eec36c80b5013215c499a836d029a32a466285ed19a1053636c80b50ae20db412c4117822e13d40a783bf029a01e41c1841b017213f464f441b81321ffc2e8933508350e0e0a783bf029a01e408b84f5070602643ff85d1148a106e01c862c87070efc0a68079022e13d41c194230bcd0e0ea11816d999617d4652414d829a045c1df838509f21b8c16b8c9f0b824c020a6c14f077e1d7c65a8307029a0e1403c4117829e0efc0b68079060e32d41df816d00f2053c35e83bb0706106c2e682d7220223fc47e889d101e555cc1485ad022e02d436c830700c2571477787ff03fe139cc1e8cd6822f1b6405a83070dfe548408b84a288371b6405a85710f861db49e986fb0466047c20d98290b5a178c0da441b85a21c1c4914383877e05b403c86bd07760e0c49188d5220217349e982d1193e1b843824383829e0efc0b6807907761b6405a857107050ece3ff8046870760a42d68323042a17d464f416d829e1af437f83bf077612bc1c2910111fa229440793c9070608540a69829273a16b405c829506da1ffc51b988105fe05b4a03414d996a19b411e85c50a06053461b4383acf24c1c222942b1969053e1df83c3179a17d40a7436b87d2173212cc7ff0de61b342e880b50a2a5fdcaca8453001a09621adc17d08e109fe0db86b7035908ee13f823b06b63fac0eb902c86b7077c0ea910684ff3a440ea8e3c847705941b5836706b60beca5783830d1e190411d8551246a3d5413f862d09e212c42eb8d6122be1acc651427f87063d5431585d282cb09fc0b243839f1e43b40ea900081371ffc04d43218b6e51fa18dc79721b5026e14a85890136120a18bd13f2c1e4082188c16b049106ee89b901f31b606ec96090fe82571ffc09542c38bea1782149ccd105e630520e9c1870ce9071e9ef989327b906f688f904a820b04140e390e3020a071c0e98ff0820346b487b81d3037a40547af9124817b526c080829300721e0c3ff9319007602f4c57911703d613aa05ec2c30ffe04043c184ad26320a4c1e58025078600ec37c82690072018416b83110eda15b405e87990cce0c843d593d9134a125c27581870316124a188cb4b169e17b45a642938ffe0a4a080c7ff02020a4ec8782932dbd0406256810110790b166c585fb1a950406256865d0e4902f637b87830ffe4c6425687c30eda0f242b696dd0a7e0b14080957301790b0ea4d829505860a4e2c4829285870b0c25682ed8bf617c42eb42c3895a0ecc2fa8684852b1e0c3ff87f084c7098c2fc42938ffe026c29442638bf61782114c4d527960ee20a7c14f17a505b6073857082270eec089855b02da326c20784c3187e0b6cc33416d8eba01e411b816d100e337c9ce8921116a48ec65e416d846e17c466a87c50dea1b342ba826505c6436c2aa84a909564cb416482c3081a08a400441138dfe17542fe860880f3323403c85ff193903de3af843e80f303dc03c8c9281ef1e0c3ff8113266e326203cc0790bca083a03cc079192217d46464079acee326403c933f01ee324a089c6ff0166324c41293b30906173416b806101d703ac88b4079894a01e40898ca5017215cc3248c930ebe170448f411380f2129407bc6ff136e17a43468c8d193e0e142df875f14e101e6354958c8027004c60c821507a2004c60c85c701ee01e44038ddb0b7a014c66a83bf29da248c48d9271022631dc1c586a72332276c0ff801318320e242e3875f00f2085c2bf820b1bbe1b04c7186511a56111405a84cd00d61422089c5c700f2014c66a83bf002630641a19347098e44a412e86970ac634aa07bc0131832171c0298cd5077e10da03cc5c700a633541df80131832085438b843680a7004c60c83c900a65f1c5d380f71bd20b5c333857f042a1c5c03c80612a420bb497080ef02c634ac2328a7481ef004c60c805301b71b3417e82c10df209a4a68974707921f1c3b6949509be4664557818d0a160004220829280a7004c60c966100a61bd406d81091a55036e0098c1900a6171ca698ddf317a0852029c013183252f46f4866701b6014c69540db82120ae499240539bbe08542e391d11acd004e00985c707860f2c2d180248027171c1888de92a3e2484433892311aa1a9c66a862904c2098c348868b04ba0bcc1e1876115ea2be4357816d052a014c18d838301b61cd4012809304fa36fc030841b27ea03dcb778ddf0cda379446482f70a66004a06dc5c70e065bbc16884271bbe1b4c148828f0f5a067c8874053852a05b42bd85c7062237a4a8f892110ce22d449188d519aa18a413082630d221a2c12e82f307861d8457a8af903fe3edc38180db05a20b649788d2b0a0213fc6ed85891b7e0854a0e80530226497a14ac16d0b8e0c446f4951f1242219c49188d519aa18a4348868b04ba0bcc1e18761063e07fc2bd85c71f6e1c0c16892f11a5614046ed8589042a619409c855282db171c1888de92a3e2484433892311aa1a9c66a862904c2098c348868b04ba0bcc1e1876115ea2be448193f509f637943368ddf02da3edc3818b850c9e036c16882d90902) (q (ReplayFast.packedGroup 6 0x19dc35640af8c56126a03dc00100f65102042d8eb0316605203dc92724c2639a02ad7e302d64fd43af80b8808709a43e3857901d2082c0c1403f88e20a1a003c0030f8e1e241c59495233251dc04f8499034216541ca81790a41000601f8001000e3d52006c2eb1239001eb3b83bb001a00040038043007e56ac3c1856d00a709a4a688667032a064423890cb13ca042436c952109ae1aa44a395b48087001c0068001007e007e02d8470800f001c006949b000200fc1e183bb00b6007c6088be30086014c47581b102d633ac05c405387760f0c0068001000e016c00f803f1822010c5f185b9009f4c9c3e082790665010e993800baa5a002a00fc007001a016c000803f001a0f0c1dd86b9003e1d7c2ef8213182a14045389327169d007e01f800d0bbe013a003c00d29a200043b6800d29360eec001805f2b5600fc003847302121ae400f93572d121f0200fc00b0182583c3e040078eda526c001805f27620aec56d935703a5000600680012cee02f2000c3bb001a014c00182fd008618041e194d10582000403d81eb00aa062c0c2818713e2007c03680672822422c06c850b246211e48708147000e03d441d84b5118a48842c193f7065501ee000800d00a60bf41dd8003008601c48b48085084a121c0304001801a014c17e82c104d20eec01f80012be201ec8cc40018086014c00683bb0002155c05880c90f5e416c21280ae81931f1c3b6800328221854156974681630bf4160974729a21be43e38055001606144f882b90a62082c2858430810b0eec1c88257010902be89284230f5e4672000c80700020154b7d826f155e1e62042d05b08465da2029c03f001a0f0c04280530bea2fe2042c03f078617dc2ff8bee80e7201c3184043801a010c02d8043007e0f0c0af838717b9010e1da800d0776010ca08803b00e60eec00688f5007e518c0bc807b8a160b32039c00d07765044a3196fb07b2000c3e5803f031a01ec0af82d105c2014c167829f0b8261f41fc8d2480ab0bf42609495030a5342021c00d05fa00fc1dd82c1007613040af82cf2332014c2e0850b090900fe00683bb0245003601f800d00e60efc02a8043199617cc6524055807e003403983bf0942004a021c05502a100fe01f800d029e0efc1c88393008616b405883070db202d41a7986e80870eec0a7803f07220e4c1c5804300e6021406487870f5e02bc0388a8b25210326039800d059902be2069214810b0e2c1c887b1043216440369215091602bc205828305c20a3201fc043007e0214038814f0776276c039819d03165204206942d0121021601f800d029e0efc1dd80c9010a00cc0588113a16a45a2019c3070db202d401984528193010c0068073077e0eec030842123ae47a420793d3016102161df8073007e053c1dd8043001a1db404280b1242a103c20682b72902061411d40858776276c19d80c904ad00fe0a783bb13b600340398117084204bc08983bb029e01cc08b8421025e108c4ed8043001a0efc03c80b1100e0214206914b0c5650b486681d1220e3e440c3977308c600fa097c61b0c3e188c2ab8459089a0b8ca40840f0322021a08bc14f0776276c021800d00e60efc08b812f016205cc30d861f0c461134a408191034e5a8c207808682e70eec8ea840f081a0b8cb519481233a0664bb5412f8d9a02d428a85d10629045e0a783bb13b6010c0068073077e155c042840d23aa02c4089c3070db202d4019857108a618ac25c40b180f2057c1c340858aae053c1dd89db001a01cc1df82fb23320d8417c81ff00f2021404b98e30bee3332042c2df1979010e0068073029e0efc1dd83d90832105c20a8c9b0a720beca4a838b2ac2546c17c811f2b8608bc65a85c50162028402182dd0dba155c980808507da32f2058c38b292a099405882d30d5a0b72058d119226a0b8c35640858b6e1704097836100f1010e1f68cee801b01cc0a783bb0086106420b841507b21f1400683fb0a720e243ec400d801a0f6435684c30a7100363e2800d010a1ebc4ed83530aea326a042c06105c60cf4157400d8b92201c1da806123d245a40068432808701cc0a783bf0086021408b867719ca02c466f8b2707f6025c0898cc881630efc0a780730086021408b867719ca1b043af83bb0b7a555c4918921115222d405880792cde32b2058c6770f8a02d42e594232dc2144c22292a1128e62c43a38cc901b202c208bc0850ebe010c0a783bf0776045c03c86c50b824c7c33885c4822f1b3405a85cb0ae20c8a058c90101610216039814f077e32f41e683fb0bfa32ba02bc7c5071208fa021c073029e0eec02181170f8a0a141c8838b067d010e039814f06260a141c5840d029e01cc18982850f8a433c0218057064e1d6202bc7c500ae0c943ac4057a0fe0e2c1c983bb252a45dc17f82c7232256f402b98e5053d010e0a78073077e0a141e183bb0a7614f413580850f66010a042c53b0e921d5c2cb929520fe082c00380f5054a00244189109010a05ca021c14f07160e4c1df807307760cc44748079047a4e0465a920b06ae45344788043241e2ab427584b719be336cc0d8c3a86af13dc0ce819914e90a163b683bb13b60d4c14291d7084610848a680610192150c9598357002e59a2142c40d05f619048cc9477050a0be48d1431380e6053c1dd811781561ebc4ed83530625) (ReplayFast.packedGroup 6 0x526c3ff82990f8e1db400186150432073c0f680df1f9a07548478185042d073e3e3876d000618540e742198f8e1db4001861503b607440e7800303da55a406f8fe32d22085e3d788f881d703ac88b80ef0c69082e05e9403289e100c00d80b3045e18ec33282a90cb5082600d8be700020df436540dbae76036a003c3c9000d07ee3b085b483bb17441b041d38ffe21f20e6c7ff2355069e3ff916a8273000423a412b80022052094c0010c9502be31380ae804707740114043878e010a08ec20905b504363ff81cc81cb1d2c072410b900e18d2083c1390e3503ce3b1811c81d31ad411240e18ffe1c2206bc0010565000e1e480028193042c09640ad800210e204cc7ff1985025e3a78430812b0a2c206402187d60082028c74f00a1012e0708094805f1f0c083401b80361fa400d804b012e00bc04c8d8b0036074c05680c90172115405e8c03024e36ca064c1d30002006c01283c9019102b600d81d3015a02e4b9d80c9980652ac43698e6815b006c0e9845507fa049c601404b805e03241a1804b0532102414a80ac8097032404c801b1b162e4437d958d0095032604c80c8815b006c05c8099003617946c540998036085401781d300360d0c20f80b9013202b460180e900f502b63c6801b07ca0d0c20f80f303a6000429a87c50eda09240b7856d0c26190c086816b250e32e417797a70b5a4d4c93893f3124e222c489949f085e119c168942b042e137426880ac8133074c00d8343083e00046d986ad024e009406b8c02805f006c017809718d602646d985ff1a95026600d864118065ddc5c88099293632e204cc7e50036074c04c83fd0d6202e4074c5ad3006133a04cc1d32fe616b4358409780360852025c5e5017100be162801b8036289400d81d30b7a000404c80e9004a012c2f4875f0fa2246c938802f25ce1ebc191809707be0b540b597a729665ebc26d40e98036289400d804b0bd200bc97385cb01d2006c2f48d5681d3074c00d85bd0ebe00043e8891b24e203a4635807b2f4e05ac1248bf481d30f7c0e980012eee1904074816b29665ebc5a940e98c8204b409440998096006c2f481d30b7a1d7c00087d1123649c40178099032e04ac973969701d231acbbb812d07a204a40d38b988253074c1808bf5170e04a4c0040e983a6006c2de807b07a22fd204cc01b0096074c2de875f00021f4448d927103ce00bc074809902d604ac97383df2f4e52ccbd7914b18d60f442038b528257289400d4099803617a404c40e9803617a401781890133289404bc1031aad012e00d85e90bd6360a017c5e5003707ec00d8219017a096404c801b0ffe00bc9d985fb170d00be00d87ff03a6048c00d802f02d604ac10c80bd0f06358c37780b704be0a6404c829507b21f0c04b81d3077604fc1e88409182a0a4c9c1888110fe4d4c96782f7124e0aac6f087d704361bdcb498a1d1a4e4fdc13d9516805f02643c082990132006c14a83d90ffe074c1b68cc30b9200bc0139403018a012c1f180e91db6196411380b717ea5b641e8820b06b21e7a113c1d30b8240d422785fb1ae903a62fd8cfc8097006c3ff85c906da28dcc4082950f86569c3ab84a5005e1724a1180b50a2e1e94106895100964bc204cc01b017a086414a83d90ffe025c0e98dbb198a0db409585c9276600bc0b5940331022e646e58d570dd2097c05b82270b82083c25295a701d21d5c04c8881259e0aac10d80b512a21e9204cc39b0132302a113c09700361ffc10c8dbb27662e642e48d57016e0db401380c5208508660e997bf0036025c05e88e683f7032404bc01b03a607ec0008219012e0fecb608c2f1a821f5c48d92712b9e33bc1ef98612965025e0fd82191bd2006c0fd821903a60004190891b250633bc04b82268433006c2fb81f50fb500f60b8803d07820bcc345868907464d6493641fb8136006e12b823b047e08f410c826319b62eac63d83ef04be1e0c0e987b91ada17ec6e185352b4e34bc3d4801b0d32307c6fa876d03f60932131c23b19b608fc5d5825704320fd439381d30c8214d460f95a72159095e6eb823b19b608fc5d5825f03a60fd40008882847f074c11e80010476336c10c947f123649c411f977718f61434bd38dc302d606fc12487a3183d08fe0e980010476336c10c97a11bad08f611d8cdb0432074c6fe8959000251fc48d923f263637d43368def1f32237c0b58d2f2d2e139211dc23d293631ec3c181d3047634bc9e4892724c2246c463875f03fa375c2f8972d1b8663642928c1e847b0e5c11e92e71bad08f62fb8dfc84775eec6eb85f51ad908be00082278796009210cc5ad03a616dc6eb85c11a5e600c39342138db23ff48c284e683a7074c16185c283a7098c0e9841f0425074e0e985db25ce0e5c13186410196084e34085e90bc1074e13185eb03ea1a02005c3cb001506a60d4913703be3fd20d4c1cb11e5069e1e883cb18164e0c66241998c8e17ec31d41958bf6182a0c6c50109fa0f720afc757044d01be0af806e819363d406441838bfa13620b9c70f0bb9057e4a984bd096e3dca0a8c0010c49053e1188308828f14b4bfc413f834601c2097c807076a47a4030842722d207a423f41238002009208bc911069606a207ad4a929fe0e0418e40e98ffe04fc3f6400984da09c400440d980026382064cdd10bf6360a058c76b0f6a)))) (q (q (ReplayFast.packedGroup 6 0x4dc3478175140609ac02642e18ed61e0c3e185352eee19041808355029203240af93cb031606a42f7900a83df06c405b81f104861b0c12397770bd20f7419781ef0c4109be182857d0d09091e2f485e50d09090e2d885e90486079c3108fbf0d06140c4ca96e084875ddc2f481e70c423efc183868283e3194c2f48664839319242f4868c816f06c40e480b703af1a7c2fa8652816f209404d87ff000651dc0eb80b70bae17c434241d78cde19ac2f6868c816f242437085f50d3a09bc29180b705e60ef412141c98e3217a42ef85d6838b09bc34e87b70a4506061ef836a8203009c02c40ff809e60c2078d749038a07247a8409181220602076c5bf08a1024607f80df012207c409d810101da03c40eb874f0186091cbff41d788ee5ccc0bb40918122075c170419583d207b20b9c1730e1e0652170c9b322110b1e996822880470b1c0118fd30392428a131c143039e077e0a292c282330464084817d1ea9072e0ef81cb1fe5052e06080c30296098a16ec637016e18ea10cd2e50432006a16dc17d081d09de0a4900a81171db413b808a85a70dfc0a442cf82920092031c0630c050b36207840d06ce006a033c49700ce5a1c12a8f1c858f008c0e581df1f910b1632b82c38bbe171a160cd450bfa353a15dc2851979036640780b90ebe036215cc2630382160215bc00129865102155c3850b9a16c403c427f816a09fa138c7c504e206ec155816e844f09943e281bb018e089c06094f9138e10d432a8286856707741e889da855f1ffc0d88003008d006ec19801a80171bfc00540038dfe000a075c6ff01d50ab637f952c84271bfc109412f825e006a0a7c14f003501ce039801a85570c6c00d42a9865a006a006c00d0035036e06d801a81371bfc04d4207840e006a07ec6ff01f90a7e37f8482853b0ed400d40ab8dfe02aa14dc42900350a4e37f84ea8217042c00d414b8296006a118c231003508b637f822c851b1bfc30c428b871a006a143d80f00350a1637f87168287050c00d405180a2006a141c6ff0b9d09ee37f88688143028400d42798aaa006a139c65f003509c61c7801a84df1bfc389426b8dfe1c42131d0db0035088637f822084b30d1c00d40e78dfe039a12bd805003508fe37f9178847b1bfc4b4423b8dfe1d3211cc73f003508a64f0801a844f4da400d42258dfe1b9a10dc2e5003508664d5801a842f1bfc581420b8dfe3902104c893003507b6234801a83b31bfc95c41cfb06a006a0e1c61100350706307801a837b4abc00d41bb8aea006a0d8d6770035069eaee801a830f1bfca9141758dfe52c20b3c3410035058e9b5801a828b19dc00d413b8dfe1ab209ac671003504663fe801a8213201c00d41058e3e006a080c71d003503c638a801a81db1c2c00d40c78dea006a060c6cd003502f6363801a814b19fc00d408d8cfa006a029c6ff0a4d013e171801a80831c8400d40358a32006a018c51d003500b6289801a803f1c8c00d400b8016007cad785f70bfe573c5c0401f8006002c00f8ba72b9e2ebc2f48b8a803f000c2ef8baf034e000c117860c8017000c0058b9d0bf62e2a005c5fd0bfe2dfa001c00b006252c40fe8003005a100c05e952d07961be409a927b003e00460088636803f000480540118bbe1a72005c1fd006202f401a84710796000c05e80350022007c060800b062d007e1e5801f000602f401a801129360104005804f10f65d5c82d4041800602f401a8011084a0f2c05e80c10016583c89281c9202900d601a86fb021100d6bdd80bd0f060f2c02d80b5264a15b418395212a46014c0b14031880a00b61e5801f80061e0cba3886331da1fd437d802d003e177c5a7402d8df60a545cf85f51705007e37d801b03ce177c5ad8a170d39000e00182992a42082c3ff802d2e8e016ca99949b1602007cb4494b10df204d4a9683cb0382046410483e9037500b614c8003003e082c3ff952d2962526c37c8135079605f43f5810906b61ae4027401f80060a64a58949b0df204d410587ff2a5a0f2c3c187c729a2494c92480bb0e8602342b481ac8007006c16b829904161ffc00580310532000c7c28a7b0756583c0604003a9360a6447580032c1e21741e581ac8007526c475820b00621fac00187ff0f061f1c00d801f074e3ad41d583a9005a00d402680c70172154492280a5037e06f4891403591d601042448377035e147c26480348083411c948402d8ffe006c09d813d00fe01dc016846f0a4e031a00fd49b11d6082c00187ff008209d400f81b08083526c10580030ffe006c2bb960b258201042b59047018f013414d8bf10c7644446284041a93600c4bab960b0aee05f4475820b00061ffc1b88f07248a007c0b380b91f1a11ac21190668063526c01880410dd604149ef83cb052d01060188299293601049e584a6808308a4061874300ee017a018c2992996526c018817d2662021407881a3287900c6a4d820b0ffe00c4078942d018e0c2c0cf81a307724d7c080953b0d7100c6001949b04161ffc0bc8175031201040c5818704e600c40768145087a138435c9015216e07648d6414584e60a64b598239053a016c35c40ed84161ffca4d81890316061c0ba817904e600c40a2804101da123c30c40ed81da149c0e18489088e1ae20a2c27305321d5c0a296dd08760ec411c86a3053a139c35c40038416) (q (ReplayFast.packedGroup 6 0x6c40018075012a023c29a837f1f3616943b3816b00de140427e83dd0d7a4fe2047c1b1000601d404782250ebe0264296868700990266bee820e812b06c40018b28811f06c400180750072140427e823f087e0f742be852d25a616f43af8f451242096c026406f9f360bcc05c822501fa1d9cc2a4063895e02e42e0872b00af17fc31d404782760092020c1eb032900ae063804f012a058a013c2bd0819006e00d85c9004e06c404d84ad0ffe00e4023878f0132126c316402780360db401580270b925b8c0f481eb0f8a01bcac08041285a568402b92bd01f614d4b6080a108b6040c18085890daa06140a4875b02d6228c36181d91f1a18b40fa82bb180e038402cc3df27f101061b6806f2b02018c0a485c90082016416a404180de560400d806302920db401397ff0c56189ca3b840d0081018e037958100360db401397ff00c610342078789073e01fe3d7802480df006c1b680272ffe00ac2e48189033e56b4b9185a52b421d043a480af06ba4e0403f806f03b607447a98a911fcd01061f9902f03b6433a00dc01b083e01042e480c90a6a1f143964041803617242c486308037006c020836d004e023cb418023017605f42e480a70c621ffc20740a780820db4013808f2d06006c053408f8b9218cc3ff804106da009c00d80c501760b6c011404186da009c2e48041017e038c31987ad0c5d01fe0c1820e8083006c1b680bb004605f4020943901510106047801b06da07dc2e48937017605f43e0802300825b8c0a480a92016063c0c98d551532043c13e80f102aa0114231807f04a1023e00d80bb02fa008c047838b0153103408681b0811f006c56d801b017605f4011836d0ffe1034a1c8789034101fe2a6856080830db40138077017e01042c985c90c621ebc0b44041817605f40c7812104ed006e05985c906da00ac77f86310ffe006cb9f840e80370db4013802b026e01dc05f85c91dfe01fc31780b3027a0d9c1369439003609f405481550b4d006e1b6826d005604f40598401004e04dc03b80bf0b923bfc31895c30c5e0d9c81987c5023a06dc0a4808f1f1a006c0738040803718c43ff862f09ea0b2400d86db02e60b047db82a281535b8c0c9827d02aa006c05496872a0a139a059c2952b8617241b68027005604dc09e8eff00ee05643178631017e02cca1c824f02c25c3a059c02700ee02fc115807f2dc663b464d905f01660334ad3845d08f606cc21f8297133a064c25e82e6816708acc76893703f245540a481a903260a1c9789686815b0fb41f2864c80b31ebc3d9862c809b06c4001804d00b202b407580ad01660164026800103621af400180cb1f6a249c93080d307d25aecc4f81e702d9034e00180d32eee1732069c0cb00023ed448d927121ca034cbbb85e91701034ebbb8b9e8197000c08083e905ae04b419c825f091a2164a1f875f17d502b60598059009a06c400180ad0196034c096cbd50bd22f32069c0d300021af40a98101aeee03665a885e91695034e27a94231f35032e0d8804d00b202b410180011f6a246c938892311aa000c35e82ab07be0e74348870109ea508cbbb89bc815b06c40598059009a000406980cb015a02043368a5101b204047db40d9977617a45e040ad815a0364080c4f528460f4c62340d98006246c93880d91246235435e870081b31a443708c350e5e2eea065c00300021af425780d90a8a040404080ad124623548808385025a032a080c0d90cda29447db89ea81a706c400180b300b201343c185352b4e151405b96eb02020364065875f0b8229c41c2812d01021dac33680d3319d04b69e4891b24e2248c45486bd23a204b42c28bba8197032c05c412d889e170425f4101988e17a462040d989f2140462840b780061eb4bf440b3809a06c4059803901261eb409140b380b2013400081b10006040406c812d016e30ec0598ce70b622d7205bc12d02020164026800103621e0c05b875702de569cbf2964707cd02de0d8812d009a016408080d90eda1e0c3e183ad0c722a0429d80b72c8e09ec18384612dc104b60d8804d00b2040406c800301d71af455d80eb0b7a17a461a8373189d0366001814d2eee04fc09681e701b223f20a6c0010f0605341e88056829b0bec1c5837507a24664a4a824b032224da080c76d00b201340d887830f860784080838b0a060bec09f86410a761a3cab08375033607cc49b82a5034605320cdd15503360d6209fc00100065ddc09688fd120e203c9308a4b122e1b3a096c6bd2d6e1734367837317023e7c5cf410180b206c410e804d014602dc55d85e90bbe313a075c55d189502de7859423016602dc065c5e9189502de2f28c4d048a083a059cc5101720914623406787a2048a02cc1b1009a000c3ff80470ffe048c09f87ff104a242407593b1053e18b435581e903d6067c033404d8362000c3c180b7009a1ffc065882528ee61a2026c1b10006072405b81b103e2013402c86a50d765ddc31d86e10c6e0b7416b82a71026241c38140598c76000c17085fb0c8d01360d880b703e21e0c3e1824303de1dac02686fb080e10d49d4404d8f061dac00182e1007219b4a97867b2c8e079c3e180b30f5e0134080826b00b203ee064818b0259016605987af0f061dac33c867b0cda1f0c07d865900b104069e580c5025a0402135ca0304de0ac2026c8f70a82) (ReplayFast.packedGroup 6 0xd0c03c8053010a166434685fb0cdd02160e48053809a014c0338085025a006c5e685f517a5021600083e50ec2547c888837d1242249c2e6886724c20994b7b4053800201341a184af046e0e1420486e305ae444414a8bd5179616fc368401580f2021400a80531959021604280150112301cbdf803c81130f7c04286bd00f205043b082f327ea05c4009801b0029021600a85dd00a717d401ec01b0025005603c8141008e00540148657073200f4b4b82c4807b079c09d8197031e062482b91690a9a15242d7915722ce004c248811b00a6508a00ac079028204ec023803d0a72103400a872b242a065c0d1836e802b021403c803d0a721af425794232dc2172c2478db9011200546118cdf128e498c9fc408580f2004c56780b92f7e337a02cc16b031202146118cdf0ec20162042c1e70b7e45a201ec079028202140338db931c2246c93880890172308c66f803d07be52cc39b8012811336e40338acf28465b842478015128e569a00ac0b50db2508c2e5801509ea1aac36d813905a20a441068322810b01e40a080ed010a004c35e87d3124a204402387890112079c28085e90c2e17942bd815f012a01e40a084af08f9025603c80b106020dec6648267181d022605c82451ae1021635e87d312365e842504079800601e400080c900f2000435e80030f8e016c1e582692e7e019c09180130b72127c3e9891b118e02141818789076e05ac2cd852b120a08b2042c07900065cfc009805b00ce000435e85b90fa6248c45482b51236231c49088670796048c05582850be2127c0e681d3158636343b082f107ca23642c4861d03c6079490080f930da03d203cc0030732000c03c83032ff6112c009407980b6000c0fe85470c9a0df40568067002602241a8866d0c0d01d605a86d90eda0f442b8858b046501be3af8214808b000435e96a9025231c201fc3d1071215fc0224029802201bc014803f00ce140430080750276079c916823d22cd01d6305857d073100fe033806f0a0218040088609027600fc1ef81e72c8e458c907840d0c82050401281a30e5648ba01fc011058601ba014c02900de00440f0857b00ce140430085dd0e56185c46b88d507a900a60378601002201d40148079007e190409d8141004900fe1cc86010b1a163c3c380290af6019c28085c701e61a84a3a83990af6019c2e380f30d421dac238872b0a8e00fc10b922f1e7e1ec42b489a680f301e403780110c0204ea03cc01100ea01bc300872b0b1a163c03385010f6600a401281131686088406884131ad101d6008806f0c021072037c0110cae006c120401d80361c32008c01d00de00440cc406f8022091a00ec0110036007445b86930be21a7200ec0750532102414a4011813601d4b23809500de007403386bf00f2021420481d707ca072478d8a590021021624e849f0bad01e6bf487af0a6a05ec20480c523a602140e5406f803a1e3404a964700de01341a18079275e1ebc05c80b723f65bac8f088eb2c6641a42a591d880f31c64037d647012a007403393af0bbe17a42eb87af0a6a079c897830508ee16ec80d91e303aa062c87d401d809a0dec3c687c300ce0d0c1be806f0cc219243b680b900f219cc02a853504920dfc1268613032e062c23696470cb635a400e8409254e0ba4352407981720f6c17a86bf02e244e446688d111aa4d4ca1a891508421a44381406f86fa1e340f3806f0a6a01e4057889b02de0332057c0670a0202bc066c5e90d0502be124837f0316591c89d40798a6a0d0cbf480670a020dec3c687c307760694169824902de062c0c883372c8e35a458e87eb050101be1be834306f601e403740a78bbe19aa03cc3bb0bbe148c4ed8079278e50acb198a6480f311c435c821503ce019c280878d06c601e4451897480f308f4141905a80df079c03385010bbe148c1e886b908e244fc11e91fc80cf019c037863f0bd20f72037c0a700cf019c03781fd00f1019e03380af051201bc117807881930f2c023406780ce02bc6958067015e0f5a054c3d1015101be03380af019234ac00d8d330bd23402033c1b1000601e4026834300ce16641079055087d019e0018079009a0bd41ef86bd0002019c0b580d280cf033402a80670dc2000c03c804d06860004070843f0ebe0ffc09c892105a2219c037820f2fc609240818be32fb603a2037c52d00dd03862f48066819b019c2fa85e91a41019e066806681a703dc9fa40cd8006032e026834307650326bdf843e80cf000c03c804d05ea0f7c35e80012c8e33e40f385df11b233dc5ed805500ce0f4407b87af05aa44ec9fa8323033a05ac1d040b3809e0f2c3e381bb2a325044134800d04f2052c104829a815f02bc00d85f70bfe33da057c5eb2fcd02a613280c1009e0a3c1089407026a08d420681ce814f006c1b485f507b902663e186fb0a0d02560c6822480f7022cb124055aa22015203ac343009901be31f8f2d188d015602681b100aa140427e83dd012a16b421f875f000601d417a83f10bca01ec9f9823f06223e6a02ac1b1044a1af40018075017201bc3af85ad00aa3e6c07e87d51242246c493886724e249841ef804d296614341be94f102d6026421581ff2fc60b440744055817201bc2d687830362089435e800300ea156400083df009a0bd42868055013102560d8806f011f02e4280843e80df))) (q (ReplayFast.packedGroup 6 0x3437c92d72a4a1eb41348003079600340a580b30822008a005c00324a6130408c80b2800f09a400183cb001a1be406d83032822526c02d92530186046400386b906b6002ca92800f014a13b2007ceff0f81002e001800d02ee07b40468116800f0c0c0208007021601cc0828272800f09a41e5800d011a020c05083030f121be40368eff037a0dd2001c0030fca001c000800f0796048c02380ab00765cfc03385f7002200543c483032822494c150800b0b120b5c10a817f234a05d4129978f2b163e3200ac003000e003c3f280010796011c2fb973f07da17fc10a875f2d52313a008c003000e003c3f280010796011c2fb973f04d20fb4a68821502f21d7c15080430a4257c4b6d8044801f005400780070002000c3f280110bfe17ac00d813b008e006400b8c508033005400d80030bd6369200bc0010bd6006c1f68c2731c2249c93086bd0dbe4ff439880b90f1217f42ff93f502d606fc216837b1aa6024c8fd810300ca4b2c0d1989480230054003800100061f940084015801e001c00086bd00060fb436f87e5002e0f4400a8123008e4ff405587750bee17fc15082150032019c02e817f114622448f940198032313a00bc0070006005c2fb86bd002a04ac2ff8d6100020fb435e86df0bfe01bc5f78ca331c224e417988bf27ea248c446825d037e1a9c336842f1abe0b44bec40178006001c00086bd00ce17dc00b812b0bfe358410a866d11be357a00bc003002a001a007c0070002000c1f696a90ebe003c16f40158ebe0b7a007c00700061f94000800f00230f4400d8046801f000c003800107da5aa43af81270bfe2faa003c0030bfe17ac003801b0c75001e3f282408007001c02683430006003c14a8409254e006c3ff801507a2048c0178010801f001c02683e50686000c00a800f07a2005c012801d00aa0aac3d7829905aa276c20480292c8e47aa00ec007001e000c00a804d07a2005c00e816d0006079c04e8a4b124e49848bd84f30b9a0e14168826524de019a00ec00f000e000c0538648802f001c001800f00020722007c007009a0d0c0018015001e0eec0008011002e276c16a86d9016a0c1c0358099005200cc27192a12d66007412f87190bd226640a84033802a001c00189db05aa01341a1806b0132102410e8187052d00a60268343000601ac04c8409289e172ca1180d504760a3414b4017802a001c001800f000200441dd8783009a0d0c00b84090f5e513a00ec30d0d3a19a4367869b0ec614bc3bf83a4802f1f0c37d801727a5003e00a83d100fe003a00bd4eb00e9003e00a83d1002a1db40038783002e01341a180030f860074051805f11d601dc19b81ff06be082c37b8a1b0052019c00880ed310a292c67d8923001e1c1a014c6d904fd007600a89db000e013400187c305aa007437d8265069208cc3618067002203b41d78a4b1246246c46a9271268e1a44380850100aa023c46f8dd4803b0d0c9f584090689005e08a8024800f00540038001002e0f440234017800e00541e88123050a005c22b8d4f0bea004a00bc015000e0f440918285002e0aec35e8067075e00f200bc4550076199c00980671b5217c43ae8d8d0f0e1492003c01d002e001c27a801507a200a42e8803b284600ca014c015000e13d400e8399050a005c149803700521f1c22a94d1020e01ec277851a806f0e6414283d10f662d0a00ec017002a0e6400e80670052006c17e801329a2199c0b589f110561a8200ec0170ba207a40f5800709ea005405a83d1098a13a41088204802f195c00384fd0bb9001e00a8399050a005c32b81e7003a00dc0038587007224f48b14039a6ae0f441c4400787320a1400b801d000e195c0f3860d09960b5c1568060800f001c00a4037803a005c00a8399050a001c014401d802e195c00a801d005226fc567401d802e005400e83650589007600b865703ce02b41cc8285081a483c10e914c802f00541cc8285003a005c05680370072103490787870b12144428b8504807300ec01bc0170036004c00a839900ce00a408386bf093e518c0b59731119a22a425f844f0cce1a8200bc01507320a1401b8017005100663ca801b0eda00ec01f81dd0032047c0994037802a0e6414283d1056615fc3d98068802f0bf41e487c7071651dc3c494d10e8e525447789db0b1201ec00b81a106ea2d0c3318096805f1e0c3e1876d0db202d404c83d100ea00bca38977f019e53ac19885d10369005600a804d07ca014c17a80390d7a000403c87612a3e600449c837d11b24fe4b67892110de22341bc81e303ca06e412e869104c2219c2158037069a525c4d782d105b201243bf81ff04464bc47db884f00ce13fc4064079809a0d0c15780010d7a013403c806701da1f4c1b989231236235493893470d22021460880550e01021600086bd0fa6248c46a85010e0101e600086bd009a01e402a81530b62036203cc0010d7a0bd41f2807927ea05c460885e917dd01e63af850f184d00e600a805300f200a406580850cc200e42ef8522807302d433081e7009a0f941a185cb094a16c4c018bc92dc2084c20480390a6e4fdc18c4085809a0df41de96af011218dc0f38d3d0976071444785cb300621c40424089809a0df437d808903ce12ec2ec85e90bad022637d80890bb219ca044c5f50c7502161be96af29561a4a029c015009a) (q (ReplayFast.packedGroup 6 0x14007800d004e0024000400d8002004c000800f0c82002600485e9002900260068011001200042f480208023005c00085bd0d6200442f48022801b00042f4800c801f002401c80010bd2000c00b802500460084b688145001d00760c0801f2429006600181088027177c00940178032005c00d85e90001005e001801705da007405085df0001002e005870c804f002c0ae40138016004a012c00b18b5008e0058b8a8043002c656401f8016103a00ec00b0c15006600585dc802f002c2e3401580162fe2007c00b1af100360058d4e800b002c00f80050316068c00b80911eaa002c00182750572103a002c00b002e001400f8003001e008c04893b7032e4ed412c800c801f002c00f800f0b96005c00285ad0006059c0008019002a02ec443819106b6167c01381488033007c00785cb0002001442180170f361ecc00c835b06510066005840d081e0afc1ba815f05f6007200bc00b003e0094002801f000600640c5869502ae08a423880170b55006600f847100020014421815b003e000c0b3801702f60064c7680210456021c08d80be8043210c0cb807b003b052444340198002210c001816709a50016005801f0006059c00c8005092a35cc04990af0c8a008404f85650ace022c0d6802930ee11c41ad814501de16840a4927908860074152840f04da0b32014c00b004a007a010c00b0006059c00284950c8a007c00c80931ae61e1c05d802320160084012c5cb1ea90086005847106b614d42a78148800b0064001800501ba0082002c00516f600643c3801f0006059c01487410ade122401240298f0e1ed430a80e5079e11c2012c78700061d043b6856f004a04d498e4025803e11c444d85ab06b60b3a002c019003e000c0b38035005a13243228021000a009409881ec804b002c00182a91321008609a8f4a803f002c7aa8003003e1e240a2800b2dc600042f4855f0bd635e4081824d30061774360817d0292019c02c8024803f002c00085e91eaa157c2f583352dc61e1c12698030bba079c1f28bf90de20ada00bc7c50e821d2429a86c88023002c001801104ca08e47aa4015802a216c3e040158312068c0b2401180060c3c00080670b7e0024008814304ca013c12b80c1018e005401b80170042007c071981c8043000c00080670b7e004401c81430f1200840dd814504aa1e8442683ad0b3a11c2010cad30001005e033800100120994001804f061e16fc0088257028607fc01c8015006e005c1dd80c1018e00840d780df15a6012a010c00b0d8a1d8400085bf0faa24844338009061e044418f82f30bbe00842f58cd48043000c01b80c1009e031c3e285a700960b1c03b87890f4215a200bc0010006031c0cb8189276a5a340d387ad0c09005601486fc8023002c001804f018e0994a7c97f5005600440d581930249004600180c1009e09940ef828e801307f400340018016000402b86568003002400a8003001e000405c81c111be019a004c00b002e000c00780090c8214d400a81350f121f1402781c10376089c03384ab09520f64362845b184e03b43b58df3263e37b2004c00b0022002461180150006005c00797c119be0bcc1ef87611b8e04d46fc877d000202e40a380328013002c0088001002e1e24001800f0f8a005406387290a7a14ec05c800900a2019c01088df1be500863e280bd08be0f12008c001002e0d0c001803b125a203c494801100060054007803b125a203c0178017026a5f045ea8021017100ee1f68003026a17f4be1402f8ec200043e786c50065005e005800f002e00ec01e802f18fe31945e0898303fa30ea017c00b007a000401d80170006003c00a80c7005e308c6e38761295621bc43294f103fe07f4027826502861034a7c82ca805f00f401d8127005e2f5461387ba807b002c00b841c8077002c00b841d001602e400780151046005c3af803b007a337cb1c8dc6807b003c00a88230f7617f4660403b8016005c63f85fd18c9005e01d80168073002c2068003015200e200bc00b002e000c007801503fa02a466f8c3b024e2f5200bc00f002e00ee0058003001e14d400a8397081a09c401cc16329f2098a01bc0c701fd00863af801500060f84c6a80210dca1ddc094931b10be1b140fd806703823042019c1c100cd00866e08983183900560198021002a003c0018037007207f42e24039801637e400083f70d8205146f64037800604d2019c00b2a0100be0fe800e8043002c0108015175e0fb406b8ba90053000c0a24021801e07f4007801500320fa4010955b00ce02e400586c50c7a00043af87d70252246c66f88cf1ae10086005840f001e005400083e92796007429a95a700ce00840768f5b26b90086005806700c647b200ec197031606a200cc00b0abd00560078015002f07f432440158016195c31b83eb001e000c00b8665002a006200bc00b072e195c00180170dae19842598777003304d432d40178c82081a00ac21f05ea1bb412f931b25b224c449792cf10e20082008c145040e0202007cf550017000c0d840078006001c00581b10142042414e8041029e09a400183cb001a1be409e814b01661044444400b800606c4003826900060f2c006800b0e861d2c0078011023216a49da8201150e071c0114011800e002c17e800304d20f2c00680c1248e013c0e182190515003e00182690796) (ReplayFast.packedGroup 2 0x801b0002000c0028019053a023400480070f6608c4097821b003900260018001001200c40f640098002000c020810a800b00042c98003000207a403e80a10012006c002800a801300040018072800b000c000808d091601c2000c0010bd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39395 : (runProg 6 (evenMask 217) (s39395,get4 s39395 0) p39395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h86 h96 h103 h106 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39395 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3298,Z6942,(R u1 Z8 1)⟩,⟨Z879,Z4368,Z7759,Z879⟩,⟨Z1590,(R Z5376 u106 106),Z1590,Z1590⟩,⟨Z2454,Z5856,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z173 68),Z3594,Z7146,(R u68 Z173 68)⟩,⟨(R u86 Z1115 86),(R Z4526 u103 103),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u4 Z1831 4),Z5495,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2715 116),Z6250,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3829,Z7358,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z4652,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,(R Z5662 u103 103),Z2044,Z2044⟩,⟨(R (R Z2880 u52 52) u64 64),Z6520,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z645,Z4245,Z7578,Z645⟩,⟨(R u32 Z1405 32),(R Z5260 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2266 u60 60),(R Z5748 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3015 57),Z6784,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3359,Z6997,(R u65 Z26 65)⟩,⟨Z938,Z4394,(R Z7814 u64 64),Z938⟩,⟨(R u32 Z1617 32),Z5401,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2495,Z6006,Z2495,Z2495⟩⟩,⟨⟨(R Z250 u14 14),Z3645,Z7192,(R Z250 u14 14)⟩,⟨Z1137,(R Z4556 u106 106),Z1137,Z1137⟩,⟨(R u53 Z1885 53),(R Z5533 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2740 117),Z6314,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3876,Z7428,(R u78 Z478 78)⟩,⟨Z1314,Z4686,Z1314,Z1314⟩,⟨(R Z2078 u103 103),Z5680,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2905,(R Z6598 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z693 78),(R Z4276 u106 106),Z7643,(R u78 Z693 78)⟩,⟨Z1471,Z5286,Z1471,Z1471⟩,⟨Z2330,(R Z5772 u106 106),Z2330,Z2330⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z6828 u64 64),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,(R Z7030 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4472 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),(R Z5443 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6100 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z330 u103 103),Z3729,(R Z7247 u64 64),(R Z330 u103 103)⟩,⟨Z1174,(R Z4586 u106 106),Z1174,Z1174⟩,⟨Z1947,Z5552,Z1947,Z1947⟩,⟨(R u53 Z2758 53),Z6382,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3954,(R Z7452 u64 64),(R u4 Z548 4)⟩,⟨Z1340,Z4720,Z1340,Z1340⟩,⟨Z2140,Z5704,Z2140,Z2140⟩,⟨(R u121 Z2933 121),(R Z6670 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4308,(R Z7677 u64 64),(R u15 Z710 15)⟩,⟨Z1507,Z5320,Z1507,Z1507⟩,⟨Z2365,Z5797,Z2365,Z2365⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6886,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z7113,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),Z4497,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1762 u106 106),(R Z5472 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2639,Z6170,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z366 68),Z3778,(R Z7289 u64 64),(R u68 Z366 68)⟩,⟨(R u86 Z1211 86),Z4622,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z1972,Z5573,Z1972,Z1972⟩,⟨(R u53 Z2809 53),Z6462,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4214 u106 106),Z7475,(R u68 Z587 68)⟩,⟨Z1377,Z5221,Z1377,Z1377⟩,⟨Z2198,(R Z5727 u103 103),Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6730 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z758,Z4337,Z7718,Z758⟩,⟨(R u32 Z1557 32),Z5355,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2406 47),Z5828,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3208,Z6917,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3314 u96 96),Z6962,(R u1 Z12 1)⟩,⟨Z894,(R Z4377 u103 103),Z7772,Z894⟩,⟨(R (R Z1600 u79 79) u96 96),Z5383,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u47 Z2459 47),Z5865,(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3613,(R Z7166 u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1121 86),(R Z4536 u103 103),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u68 Z1851 68),Z5505,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6262,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R Z7369 u64 64),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z4660,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,(R Z5666 u106 106),Z2052,Z2052⟩,⟨(R (R Z2885 u52 52) u64 64),Z6534,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4252,(R Z7596 u64 64),(R u78 Z681 78)⟩,⟨Z1423,(R Z5266 u103 103),Z1423,Z1423⟩,⟨(R u124 Z2274 124),(R Z5754 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6789,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7003,(R u65 Z30 65)⟩,⟨Z954,Z4402,(R Z7829 u64 64),Z954⟩,⟨(R u32 Z1627 32),Z5410,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2499,(R Z6028 u64 64),Z2499,Z2499⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3675,Z7197,(R u86 (R u78 Z262 78) 86)⟩,⟨Z1154,(R Z4562 u106 106),Z1154,Z1154⟩,⟨(R u117 Z1914 117),(R Z5538 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6326,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3880,Z7434,(R u15 Z512 15)⟩,⟨Z1320,Z4693,Z1320,Z1320⟩,⟨Z2082,Z5685,Z2082,Z2082⟩,⟨(R u57 Z2917 57),Z6610,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4282,Z7652,(R u78 Z697 78)⟩,⟨Z1475,Z5292,Z1475,Z1475⟩,⟨Z2346,(R Z5778 u106 106),Z2346,Z2346⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6835,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3491,Z7056,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4477,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1718,Z5453,Z1718,Z1718⟩,⟨Z2579,Z6118,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z335 4),Z3735,Z7258,(R u4 Z335 4)⟩,⟨Z1178,Z4592,Z1178,Z1178⟩,⟨Z1952,Z5558,Z1952,Z1952⟩,⟨(R u117 Z2781 117),Z6406,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4190,Z7456,(R u4 Z557 4)⟩,⟨Z1349,Z4732,Z1349,Z1349⟩,⟨Z2149,(R (R Z5710 u103 103) u106 106),Z2149,Z2149⟩,⟨(R u121 Z2937 121),(R Z6686 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4312,Z7688,(R u47 (R u15 Z714 15) 47)⟩,⟨(R u78 Z1532 78),Z5326,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2378 78),Z5806,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3158,Z6902,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3569,Z7122,(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4509,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨Z2665,Z6194,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),Z3784,Z7298,(R u68 Z373 68)⟩,⟨(R u86 Z1221 86),Z4628,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z6478,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,Z4221,(R Z7485 u64 64),Z595⟩,⟨Z1385,Z5228,Z1385,Z1385⟩,⟨Z2225,(R Z5732 u103 103),Z2225,Z2225⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6742,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4346,(R Z7729 u64 64),(R u78 Z797 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5362,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5834,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3244,Z6927,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3337,Z6975,(R u1 Z16 1)⟩,⟨(R u86 Z901 86),(R Z4382 u106 106),Z7787,(R u86 Z901 86)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5390,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2467,Z5962,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z212 65),Z3617,Z7177,(R u65 Z212 65)⟩,⟨(R u86 Z1125 86),(R Z4545 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u68 Z1859 68),Z5524,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6280,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z440,Z3841,Z7412,Z440⟩,⟨Z1296,Z4670,Z1296,Z1296⟩,⟨Z2067,(R Z5671 u106 106),Z2067,Z2067⟩,⟨Z2894,Z6554,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z685 78),Z4258,(R Z7604 u64 64),(R u78 Z685 78)⟩,⟨(R u124 Z1435 124),(R Z5273 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2285 124),(R Z5762 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3039 121),Z6800,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7009,(R u65 Z34 65)⟩,⟨Z964,Z4413,(R Z7845 u64 64),Z964⟩,⟨(R (R u32 Z1632 32) u64 64),Z5417,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2503 u111 111),Z6043,(R Z2503 u111 111),(R Z2503 u111 111)⟩⟩,⟨⟨(R u78 Z269 78),Z3691,Z7218,(R u78 Z269 78)⟩,⟨Z1160,(R Z4569 u106 106),Z1160,Z1160⟩,⟨Z1925,(R Z5543 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2749 117),(R Z6348 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z529,Z3884,Z7439,Z529⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z6630,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4292,Z7661,(R u78 Z701 78)⟩,⟨Z1495,Z5301,Z1495,Z1495⟩,⟨Z2350,(R Z5784 u106 106),Z2350,Z2350⟩,⟨(R u124 Z3097 124),Z6844,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,Z7076,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z4481,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1734,(R Z5457 u103 103),Z1734,Z1734⟩,⟨Z2585,Z6134,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z345 4),Z3741,Z7266,(R u4 Z345 4)⟩,⟨Z1182,Z4604,Z1182,Z1182⟩,⟨Z1961,Z5562,Z1961,Z1961⟩,⟨(R u117 Z2785 117),Z6422,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4197,Z7462,(R u4 Z564 4)⟩,⟨Z1364,Z5201,Z1364,Z1364⟩,⟨Z2158,(R Z5717 u103 103),Z2158,Z2158⟩,⟨(R u121 Z2941 121),Z6714,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4321,Z7697,(R u47 (R u15 Z718 15) 47)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5331,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u78 Z2389 78),Z5813,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3181 u64 64),Z6907,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z7129,(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),(R (R Z4514 u103 103) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1814 u103 103),Z5483,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6210,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨Z384,Z3792,Z7334,Z384⟩,⟨(R u57 Z1239 57),Z4642,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z1995 47),Z5586,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2833 117),Z6498,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z615 15),Z4228,(R Z7511 u64 64),(R u15 Z615 15)⟩,⟨Z1389,(R Z5247 u103 103),Z1389,Z1389⟩,⟨(R Z2237 u111 111),(R Z5737 u103 103),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2979 121),Z6756,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4354,Z7743,(R u1 Z814 1)⟩,⟨(R u15 Z1565 15),(R Z5366 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u47 (R u15 Z2414 15) 47),Z5841,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3260 u111 111),Z6934,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z6983,(R u65 Z22 65)⟩,⟨Z914,Z4388,(R Z7802 u64 64),Z914⟩,⟨(R u32 Z1609 32),Z5396,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2491,Z5978,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z219 65),Z3635,(R Z7187 u64 64),(R u65 Z219 65)⟩,⟨Z1129,(R Z4551 u103 103),Z1129,Z1129⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5528,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2736 53),Z6298,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,Z7423,(R Z462 u14 14)⟩,⟨Z1305,Z4674,Z1305,Z1305⟩,⟨Z2072,Z5675,Z2072,Z2072⟩,⟨Z2901,Z6574,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z689 78),(R Z4270 u103 103),Z7634,(R u78 Z689 78)⟩,⟨Z1450,Z5281,Z1450,Z1450⟩,⟨(R u47 Z2299 47),(R Z5767 u106 106),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u124 Z3085 124),Z6821,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,Z7018,(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,Z4418,Z969,Z969⟩,⟨(R u65 Z1692 65),Z5423,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6077,Z2507,Z2507⟩⟩,⟨⟨Z304,Z3713,(R Z7237 u64 64),Z304⟩,⟨Z1164,(R Z4574 u106 106),Z1164,Z1164⟩,⟨Z1937,(R Z5547 u106 106),Z1937,Z1937⟩,⟨Z2753,Z6362,Z2753,Z2753⟩⟩,⟨⟨Z543,Z3926,Z7445,Z543⟩,⟨Z1336,Z4713,Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z5696,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z6652 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4298,Z7667,(R u15 Z706 15)⟩,⟨Z1499,Z5315,Z1499,Z1499⟩,⟨Z2356,Z5790,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6862 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3538,Z7085,(R u4 Z152 4)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4490,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1741,(R Z5462 u103 103),Z1741,Z1741⟩,⟨Z2611,Z6150,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z352 4),Z3762,Z7279,(R u4 Z352 4)⟩,⟨(R u32 Z1200 32),Z4616,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1965,Z5567,Z1965,Z1965⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6448 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4209 u103 103),Z7468,(R u68 Z580 68)⟩,⟨Z1372,Z5208,Z1372,Z1372⟩,⟨Z2162,(R Z5723 u103 103),Z2162,Z2162⟩,⟨(R u121 Z2945 121),Z6720,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4329 u106 106),Z7706,(R u15 Z722 15)⟩,⟨Z1553,Z5339,Z1553,Z1553⟩,⟨(R u47 Z2402 47),Z5821,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3200,Z6911,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3587,Z7137,(R u68 Z169 68)⟩,⟨(R u86 Z1108 86),(R Z4520 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6232 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u1 Z396 1),Z3823,(R Z7342 u64 64),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z4647,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2033,(R Z5656 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2845 117),Z6514,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z633 78),Z4234,Z7540,(R u78 Z633 78)⟩,⟨Z1393,Z5251,Z1393,Z1393⟩,⟨(R Z2241 u111 111),(R Z5742 u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3011 57),Z6780,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4364,(R Z7753 u64 64),(R u65 Z849 65)⟩,⟨(R u15 Z1569 15),(R Z5372 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u47 Z2418 47),Z5846,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3292,Z6938,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3301 124),(R Z6945 u64 64),(R u1 Z9 1)⟩,⟨(R Z885 u22 22),Z4373,(R Z7762 u64 64),(R Z885 u22 22)⟩,⟨Z1592,(R Z5378 u106 106),Z1592,Z1592⟩,⟨(R u47 Z2455 47),Z5859,(R u47 Z2455 47),(R u47 Z2455 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3595,Z7148,(R u68 Z174 68)⟩,⟨(R u86 Z1116 86),(R Z4528 u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u4 Z1833 4),Z5498,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),Z6254,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3830,(R Z7361 u64 64),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z4653,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2046,(R Z5663 u106 106),Z2046,Z2046⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6530 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z651 u79 79),Z4246,Z7579,(R Z651 u79 79)⟩,⟨(R u32 Z1406 32),(R Z5261 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2267 u60 60),(R Z5749 u103 103),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6785,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,(R Z7000 u64 64),(R u65 Z27 65)⟩,⟨Z940,Z4396,Z7819,Z940⟩,⟨(R u32 Z1618 32),Z5402,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2496,Z6010,Z2496,Z2496⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3671,Z7193,(R (R Z253 u14 14) u22 22)⟩,⟨Z1146,(R Z4557 u106 106),Z1146,Z1146⟩,⟨(R u117 Z1903 117),(R Z5534 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z6316,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3877,Z7429,(R Z490 u106 106)⟩,⟨Z1315,Z4688,Z1315,Z1315⟩,⟨(R Z2079 u103 103),Z5681,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2909,(R Z6600 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z694 78),Z4277,Z7646,(R u78 Z694 78)⟩,⟨Z1472,Z5288,Z1472,Z1472⟩,⟨(R Z2342 u111 111),(R Z5773 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3090 124),Z6830,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3441,(R Z7033 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4473 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,Z5445,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6106,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3730,Z7248,(R (R Z332 u79 79) u103 103)⟩,⟨Z1175,(R Z4587 u106 106),Z1175,Z1175⟩,⟨Z1948,Z5554,Z1948,Z1948⟩,⟨(R u53 Z2759 53),(R Z6398 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3958,Z7453,(R u4 Z551 4)⟩,⟨Z1341,Z4729,Z1341,Z1341⟩,⟨Z2143,Z5707,Z2143,Z2143⟩,⟨(R u121 Z2934 121),(R Z6672 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4309,Z7678,(R u15 Z711 15)⟩,⟨(R u32 Z1513 32),Z5321,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2370 u14 14),Z5798,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6895,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,Z7114,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4498,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1763 u106 106),Z5473,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2646 116),Z6174,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3780,Z7295,(R u68 Z367 68)⟩,⟨(R u86 Z1212 86),Z4624,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z1973,Z5575,Z1973,Z1973⟩,⟨(R u53 Z2810 53),Z6466,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4216 u106 106),(R Z7478 u64 64),(R u68 Z589 68)⟩,⟨Z1379,(R Z5224 u103 103),Z1379,Z1379⟩,⟨(R u47 Z2207 47),(R Z5728 u103 103),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2954 57),Z6733,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4338,Z7719,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1558 32),Z5356,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2407 47),Z5830,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3209,Z6920,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z6967,(R u1 Z13 1)⟩,⟨(R u86 Z895 86),(R Z4378 u103 103),(R Z7775 u64 64),(R u86 Z895 86)⟩,⟨(R Z1601 u96 96),Z5386,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u47 Z2461 47),Z5868,(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3614,(R Z7169 u64 64),(R u1 Z186 1)⟩,⟨(R u86 Z1122 86),(R Z4537 u103 103),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u68 Z1853 68),Z5508,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6270,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,(R Z7387 u64 64),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z4666,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,(R Z5667 u106 106),Z2053,Z2053⟩,⟨(R u116 Z2890 116),Z6538,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u78 Z682 78),Z4254,Z7598,(R u78 Z682 78)⟩,⟨(R u124 Z1424 124),(R Z5267 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2275,(R Z5757 u106 106),Z2275,Z2275⟩,⟨(R u121 Z3036 121),(R Z6792 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,Z7004,(R u65 Z31 65)⟩,⟨Z956,Z4405,Z7833,Z956⟩,⟨(R (R u32 Z1628 32) u64 64),Z5411,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2500,Z6034,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z263 78),Z3677,Z7198,(R u78 Z263 78)⟩,⟨Z1155,(R Z4564 u106 106),Z1155,Z1155⟩,⟨(R u117 Z1917 117),(R Z5540 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6330,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z517,Z3881,Z7435,Z517⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z6614,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4286,Z7655,(R u78 Z698 78)⟩,⟨Z1476,Z5294,Z1476,Z1476⟩,⟨(R Z2347 u111 111),(R Z5779 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3094 124),(R Z6838 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3493,Z7070,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4478,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1720,(R (R Z5454 u103 103) u106 106),Z1720,Z1720⟩,⟨Z2580,Z6122,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z339 4),Z3737,Z7259,(R u4 Z339 4)⟩,⟨Z1179,Z4596,Z1179,Z1179⟩,⟨Z1954,Z5559,Z1954,Z1954⟩,⟨(R u117 Z2782 117),Z6410,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4192,Z7457,(R u4 Z560 4)⟩,⟨Z1358,(R Z5197 u103 103),Z1358,Z1358⟩,⟨Z2151,(R (R Z5713 u103 103) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2938 121),(R Z6688 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4313,Z7691,(R u47 (R u15 Z715 15) 47)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5328,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u78 Z2383 78),Z5807,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3178,Z6904,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,Z7123,(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4510,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1790,Z5477,Z1790,Z1790⟩,⟨(R u116 Z2693 116),Z6198,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u68 Z377 68),Z3786,Z7302,(R u68 Z377 68)⟩,⟨(R u86 Z1224 86),Z4629,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u47 Z1982 47),Z5580,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2820 53),(R Z6490 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,Z4222,Z7490,Z599⟩,⟨Z1386,Z5230,Z1386,Z1386⟩,⟨Z2230,(R Z5733 u103 103),Z2230,Z2230⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6744,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4349,Z7735,(R u78 Z799 78)⟩,⟨(R u32 Z1562 32),(R (R Z5363 u103 103) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5837,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3246,Z6928,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,Z6976,(R u1 Z18 1)⟩,⟨(R u86 Z903 86),(R Z4384 u106 106),(R Z7790 u64 64),(R u86 Z903 86)⟩,⟨(R Z1605 u79 79),Z5392,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2469,Z5966,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z213 65),Z3619,Z7178,(R u65 Z213 65)⟩,⟨(R u86 Z1126 86),(R Z4546 u103 103),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5525,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2731 53),(R Z6290 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z450,Z3854,Z7415,Z450⟩,⟨Z1299,Z4671,Z1299,Z1299⟩,⟨Z2068,Z5672,Z2068,Z2068⟩,⟨Z2895,(R Z6566 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z686 78),Z4265,(R Z7617 u64 64),(R u78 Z686 78)⟩,⟨(R u124 Z1436 124),(R Z5275 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2287 124),(R Z5763 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3040 121),Z6808,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7010,Z35⟩,⟨Z966,Z4414,Z966,Z966⟩,⟨Z1659,Z5419,Z1659,Z1659⟩,⟨(R Z2504 u111 111),Z6054,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R u86 Z270 86),Z3696,Z7220,(R u86 Z270 86)⟩,⟨Z1161,(R Z4570 u106 106),Z1161,Z1161⟩,⟨Z1929,(R Z5544 u106 106),Z1929,Z1929⟩,⟨(R u117 Z2750 117),Z6350,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z535,Z3886,Z7440,Z535⟩,⟨Z1330,Z4705,Z1330,Z1330⟩,⟨(R u57 Z2097 57),Z5692,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2926 57),Z6634,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4293,Z7662,(R u78 Z702 78)⟩,⟨Z1496,Z5305,Z1496,Z1496⟩,⟨Z2351,(R Z5785 u106 106),Z2351,Z2351⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z6847 u64 64),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,Z7077,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z4482,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,(R Z5458 u103 103),Z1735,Z1735⟩,⟨(R u116 Z2598 116),Z6138,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3743,Z7268,(R u4 Z346 4)⟩,⟨(R u32 Z1187 32),Z4605,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1962,Z5564,Z1962,Z1962⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6426,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4198,Z7463,(R u4 Z566 4)⟩,⟨Z1368,Z5204,Z1368,Z1368⟩,⟨Z2159,(R Z5718 u103 103),Z2159,Z2159⟩,⟨(R u121 Z2942 121),Z6715,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4322,Z7699,(R u15 Z719 15)⟩,⟨(R u86 Z1544 86),Z5332,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u78 Z2390 78),Z5816,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3182 u64 64),Z6908,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z7132,(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R (R Z4516 u103 103) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6214,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨Z387,Z3801,Z7335,Z387⟩,⟨(R u57 Z1242 57),Z4644,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2000,(R (R Z5653 u103 103) u106 106),Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z6502,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z624 u14 14),Z4229,Z7527,(R Z624 u14 14)⟩,⟨Z1390,(R Z5248 u106 106),Z1390,Z1390⟩,⟨(R Z2238 u111 111),(R Z5738 u103 103),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2981 121),Z6758,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4356,Z7744,(R u65 Z840 65)⟩,⟨Z1566,(R Z5367 u103 103),Z1566,Z1566⟩,⟨(R u47 Z2415 47),Z5842,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3261 u111 111),Z6935,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,Z6986,(R u65 Z23 65)⟩,⟨Z917,Z4389,Z7804,Z917⟩,⟨(R u32 Z1611 32),Z5397,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2492,Z5982,Z2492,Z2492⟩⟩,⟨⟨Z225,Z3637,Z7189,Z225⟩,⟨Z1131,(R Z4552 u103 103),Z1131,Z1131⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6302,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z3873,Z7424,Z464⟩,⟨Z1310,Z4676,Z1310,Z1310⟩,⟨Z2073,Z5676,Z2073,Z2073⟩,⟨(R u116 Z2902 116),Z6577,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4273 u106 106),Z7637,(R u78 Z690 78)⟩,⟨Z1461,Z5283,Z1461,Z1461⟩,⟨Z2320,(R Z5768 u106 106),Z2320,Z2320⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6823,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,(R Z7021 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,Z4420,Z970,Z970⟩,⟨(R u65 Z1694 65),Z5424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6078,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z310,Z3715,Z7238,Z310⟩,⟨Z1165,(R Z4582 u106 106),Z1165,Z1165⟩,⟨Z1939,(R Z5549 u106 106),Z1939,Z1939⟩,⟨(R u53 Z2754 53),Z6366,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z544 u79 79),(R Z3934 u106 106),Z7447,(R Z544 u79 79)⟩,⟨Z1337,Z4714,Z1337,Z1337⟩,⟨(R u121 Z2126 121),Z5697,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z6654,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4300,(R Z7672 u64 64),(R u15 Z707 15)⟩,⟨Z1500,(R Z5316 u103 103),Z1500,Z1500⟩,⟨Z2359,Z5792,Z2359,Z2359⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3539,Z7109,(R u4 Z153 4)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4493,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1744,(R Z5463 u103 103),Z1744,Z1744⟩,⟨Z2613,Z6154,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z353 4),Z3763,(R Z7282 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1202 32),Z4617,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1966,Z5568,Z1966,Z1966⟩,⟨Z2806,Z6450,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R Z4210 u103 103),Z7470,(R u68 Z581 68)⟩,⟨Z1373,Z5214,Z1373,Z1373⟩,⟨Z2189,(R Z5724 u103 103),Z2189,Z2189⟩,⟨Z2946,Z6721,Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4330 u106 106),Z7707,(R u47 (R u15 Z723 15) 47)⟩,⟨(R u32 Z1554 32),(R Z5352 u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2403 47),Z5822,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3205,Z6912,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3589,Z7140,(R u68 Z170 68)⟩,⟨(R u86 Z1110 86),(R Z4521 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u4 Z1822 4),Z5490,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6234,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z7347,(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z4648,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2036,(R Z5657 u103 103),Z2036,Z2036⟩,⟨(R u117 Z2847 117),Z6517,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z634 78),Z4236,(R Z7551 u64 64),(R u78 Z634 78)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨Z2242,(R Z5743 u103 103),Z2242,Z2242⟩,⟨(R u57 Z3012 57),Z6781,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4365,Z7754,(R u65 Z851 65)⟩,⟨(R u15 Z1570 15),(R Z5373 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u47 (R u15 Z2419 15) 47),Z5848,(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3293,Z6939,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3302 124),Z6953,(R u1 Z10 1)⟩,⟨(R Z887 u22 22),Z4374,(R Z7765 u64 64),(R Z887 u22 22)⟩,⟨Z1594,(R Z5380 u106 106),Z1594,Z1594⟩,⟨(R u47 Z2456 47),Z5862,(R u47 Z2456 47),(R u47 Z2456 47)⟩⟩,⟨⟨Z175,Z3596,(R Z7151 u64 64),Z175⟩,⟨(R u86 Z1117 86),(R Z4532 u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u4 Z1836 4),Z5502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z6258,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3831,Z7365,(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z4656,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2047,(R Z5664 u106 106),Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z6532 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4248,(R Z7587 u64 64),(R u78 Z679 78)⟩,⟨(R Z1418 u60 60),(R Z5263 u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2268 u60 60),(R Z5752 u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6787,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7001,(R u65 Z28 65)⟩,⟨Z941,Z4398,(R Z7822 u64 64),Z941⟩,⟨(R u32 Z1620 32),Z5406,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2497,Z6014,Z2497,Z2497⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3672,Z7194,(R (R Z254 u14 14) u22 22)⟩,⟨Z1151,(R Z4558 u106 106),Z1151,Z1151⟩,⟨(R u117 Z1905 117),(R Z5535 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z493,Z3878,Z7430,Z493⟩,⟨Z1316,Z4690,Z1316,Z1316⟩,⟨(R Z2080 u103 103),Z5682,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u57 Z2914 57),Z6602,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4278,Z7648,(R u78 Z695 78)⟩,⟨Z1473,Z5290,Z1473,Z1473⟩,⟨(R Z2344 u111 111),(R Z5774 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3091 124),Z6831,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3488,Z7038,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4474 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6110,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3732,Z7253,(R (R Z333 u79 79) u103 103)⟩,⟨Z1176,(R Z4588 u106 106),Z1176,Z1176⟩,⟨Z1949,Z5555,Z1949,Z1949⟩,⟨(R u53 Z2761 53),(R Z6400 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3967,Z7454,(R u4 Z554 4)⟩,⟨Z1346,Z4730,Z1346,Z1346⟩,⟨Z2145,(R (R Z5708 u103 103) u106 106),Z2145,Z2145⟩,⟨(R u121 Z2935 121),Z6673,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4310,(R Z7681 u64 64),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5323,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2376,Z5800,Z2376,Z2376⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3564,(R Z7117 u64 64),(R u68 Z159 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4506,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1764 u106 106),Z5474,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2649 116),Z6182,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3782,Z7296,(R u68 Z371 68)⟩,⟨Z1215,Z4625,Z1215,Z1215⟩,⟨Z1974,Z5576,Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z6470,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4217,Z7479,(R u68 Z590 68)⟩,⟨Z1381,Z5226,Z1381,Z1381⟩,⟨Z2219,(R Z5730 u103 103),Z2219,Z2219⟩,⟨(R u57 Z2955 57),Z6736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4340,(R Z7722 u64 64),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5358,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5831,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,(R Z6970 u64 64),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),(R Z4380 u103 103),Z7783,(R u86 Z897 86)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5388,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u47 Z2463 47),Z5871,(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3615,Z7173,(R u65 Z202 65)⟩,⟨(R u86 Z1123 86),(R Z4538 u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5521 u103 103),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2726 53),Z6274,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,(R Z7394 u64 64),(R u65 Z431 65)⟩,⟨Z1282,Z4668,Z1282,Z1282⟩,⟨Z2055,(R Z5668 u106 106),Z2055,Z2055⟩,⟨(R u116 Z2891 116),Z6546,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4256,Z7599,(R u78 Z683 78)⟩,⟨(R u124 Z1429 124),(R Z5269 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2276 124),(R Z5760 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3037 121),Z6794,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,Z7005,(R u65 Z32 65)⟩,⟨Z958,Z4406,(R Z7836 u64 64),Z958⟩,⟨(R (R u32 Z1629 32) u64 64),Z5413,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2501 u111 111),Z6038,(R Z2501 u111 111),(R Z2501 u111 111)⟩⟩,⟨⟨(R u86 Z264 86),Z3684,(R Z7201 u64 64),(R u86 Z264 86)⟩,⟨Z1157,(R Z4565 u106 106),Z1157,Z1157⟩,⟨(R Z1919 u103 103),(R Z5541 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2747 117),Z6334,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z522,Z3882,Z7436,Z522⟩,⟨Z1325,Z4701,Z1325,Z1325⟩,⟨(R u57 Z2086 57),Z5687,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z6626 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4288,Z7656,(R u78 Z699 78)⟩,⟨Z1479,Z5296,Z1479,Z1479⟩,⟨Z2348,(R Z5781 u106 106),Z2348,Z2348⟩,⟨(R u124 (R u116 Z3095 116) 124),Z6840,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3495,Z7071,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4479,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1726,(R Z5455 u103 103),Z1726,Z1726⟩,⟨(R Z2581 u52 52),Z6126,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u4 Z340 4),Z3738,Z7261,(R u4 Z340 4)⟩,⟨Z1180,Z4600,Z1180,Z1180⟩,⟨Z1955,Z5560,Z1955,Z1955⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6414,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4194,(R Z7460 u64 64),(R u4 Z561 4)⟩,⟨Z1362,Z5199,Z1362,Z1362⟩,⟨Z2154,(R (R Z5715 u103 103) u106 106),Z2154,Z2154⟩,⟨(R u121 Z2939 121),(R Z6698 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4314,Z7693,(R u15 Z716 15)⟩,⟨(R u86 Z1535 86),(R Z5329 u103 103),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u78 Z2384 78),Z5810,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3179 u64 64),Z6905,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3572,Z7124,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),Z4512,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1805,Z5480,Z1805,Z1805⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6202,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3787,Z7303,(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),Z4632,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1984,Z5582,Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R Z6492 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z611 15),Z4224,(R Z7500 u64 64),(R u15 Z611 15)⟩,⟨Z1387,Z5233,Z1387,Z1387⟩,⟨Z2235,(R Z5734 u103 103),Z2235,Z2235⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6749,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4350,Z7737,(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5364 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u47 Z2412 47),Z5838,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R Z3258 u111 111),(R Z6931 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z6978,(R u65 Z20 65)⟩,⟨Z905,Z4385,(R Z7793 u64 64),Z905⟩,⟨(R u32 Z1607 32),Z5393,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2472,Z5970,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z214 65),Z3620,Z7179,(R u65 Z214 65)⟩,⟨(R u86 Z1127 86),(R Z4548 u103 103),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u68 Z1862 68),Z5526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),(R Z6292 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z456,Z3861,Z7418,Z456⟩,⟨Z1300,Z4672,Z1300,Z1300⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨(R u116 Z2896 116),(R Z6568 u64 64),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u78 Z687 78),Z4266,(R Z7622 u64 64),(R u78 Z687 78)⟩,⟨(R Z1441 u96 96),(R Z5276 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2290 u106 106),(R Z5764 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3041 121),Z6818,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,Z7012,(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,Z4416,Z967,Z967⟩,⟨(R u1 Z1663 1),(R Z5420 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u111 111),Z6070,(R Z2505 u111 111),(R Z2505 u111 111)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3710,Z7229,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1162,(R Z4572 u106 106),Z1162,Z1162⟩,⟨Z1931,(R Z5545 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3910,(R Z7443 u64 64),(R Z540 u79 79)⟩,⟨Z1331,Z4706,Z1331,Z1331⟩,⟨(R u121 Z2121 121),Z5693,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z6638,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4296,Z7663,(R u78 Z703 78)⟩,⟨Z1497,Z5309,Z1497,Z1497⟩,⟨Z2353,(R Z5788 u106 106),Z2353,Z2353⟩,⟨(R u124 Z3101 124),Z6852,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3506,Z7078,(R u4 Z145 4)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4488,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1736,(R Z5459 u103 103),Z1736,Z1736⟩,⟨(R u116 Z2601 116),Z6142,(R u116 Z2601 116),(R u116 Z2601 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3756,Z7274,(R u4 Z347 4)⟩,⟨(R u32 Z1190 32),Z4613,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1963,Z5565,Z1963,Z1963⟩,⟨(R u117 Z2787 117),Z6430,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4200,Z7464,(R u68 Z574 68)⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨Z2160,(R Z5719 u103 103),Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z6716,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4326 u103 103),Z7701,(R u47 (R u15 Z720 15) 47)⟩,⟨(R u78 Z1545 78),Z5333,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2394 78),Z5817,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3183,Z6909,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3579,Z7133,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z4517 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u103 103),Z5486,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6218,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,Z7338,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z4645,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R Z5654 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2836 117),Z6506,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4230,(R Z7530 u64 64),(R u78 Z631 78)⟩,⟨Z1391,Z5249,Z1391,Z1391⟩,⟨Z2239,(R Z5739 u103 103),Z2239,Z2239⟩,⟨Z2999,Z6760,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z843 65),Z4361,(R Z7747 u64 64),(R u65 Z843 65)⟩,⟨(R u15 Z1567 15),(R Z5369 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5843,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3263 u111 111),Z6936,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R Z6991 u64 64),(R u65 Z24 65)⟩,⟨Z924,Z4390,(R Z7807 u64 64),Z924⟩,⟨(R u32 Z1612 32),Z5398,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2493,Z5986,Z2493,Z2493⟩⟩,⟨⟨Z228,Z3641,Z7190,Z228⟩,⟨Z1134,(R Z4553 u106 106),Z1134,Z1134⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6306,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3874,Z7425,(R Z466 u14 14)⟩,⟨Z1311,Z4677,Z1311,Z1311⟩,⟨Z2076,Z5678,Z2076,Z2076⟩,⟨(R u116 Z2903 116),Z6578,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4274 u106 106),Z7639,(R u78 Z691 78)⟩,⟨Z1469,Z5284,Z1469,Z1469⟩,⟨Z2326,(R Z5769 u106 106),Z2326,Z2326⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6824,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z7023,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R Z4469 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z5427,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6088,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z328 u79 79),Z3726,Z7239,(R Z328 u79 79)⟩,⟨Z1169,(R Z4584 u106 106),Z1169,Z1169⟩,⟨Z1942,(R Z5550 u106 106),Z1942,Z1942⟩,⟨(R u53 Z2755 53),Z6370,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z3935 u106 106),Z7448,(R Z545 u79 79)⟩,⟨Z1338,Z4716,Z1338,Z1338⟩,⟨(R u121 Z2128 121),Z5701,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z6658,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4305,Z7673,(R u15 Z708 15)⟩,⟨(R u32 Z1501 32),(R Z5317 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2360,Z5794,Z2360,Z2360⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3540,Z7110,(R u4 Z154 4)⟩,⟨Z1023,Z4494,Z1023,Z1023⟩,⟨(R Z1760 u106 106),(R Z5465 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2634 u52 52),(R Z6166 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3775,Z7283,(R u68 Z361 68)⟩,⟨(R Z1205 u22 22),Z4618,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z1968,Z5570,Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6454,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4212 u103 103),(R Z7473 u64 64),(R u68 Z583 68)⟩,⟨Z1374,Z5215,Z1374,Z1374⟩,⟨(R u47 Z2194 47),(R Z5725 u103 103),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2951 57),Z6724,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4334,Z7708,(R u47 (R u15 Z724 15) 47)⟩,⟨(R u32 Z1555 32),(R Z5353 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2404 47),Z5826,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3206,Z6913,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3591,Z7141,(R u68 Z171 68)⟩,⟨(R u86 Z1113 86),(R Z4522 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u4 Z1825 4),Z5492,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6236,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3827,(R Z7352 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z4649,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2038,(R Z5659 u103 103),Z2038,Z2038⟩,⟨(R Z2857 u103 103),Z6518,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z635 78),Z4238,Z7574,(R u78 Z635 78)⟩,⟨(R u32 Z1395 32),Z5257,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2243,(R Z5745 u103 103),Z2243,Z2243⟩,⟨(R u57 Z3013 57),Z6782,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z859,Z4366,Z7755,Z859⟩,⟨Z1571,(R Z5374 u106 106),Z1571,Z1571⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5849,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R u124 Z3295 124),Z6940,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3307 124),(R Z6958 u64 64),(R u1 Z11 1)⟩,⟨Z888,Z4376,Z7771,Z888⟩,⟨Z1597,(R Z5381 u106 106),Z1597,Z1597⟩,⟨(R u47 Z2458 47),Z5864,(R u47 Z2458 47),(R u47 Z2458 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3603,Z7159,(R u1 Z176 1)⟩,⟨(R u86 Z1119 86),(R Z4533 u103 103),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u68 Z1848 68),Z5504,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z6260,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3832,Z7366,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z4658,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2050,(R Z5665 u106 106),Z2050,Z2050⟩,⟨(R (R Z2884 u52 52) u64 64),Z6533,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4250,Z7588,(R u78 Z680 78)⟩,⟨Z1422,(R Z5264 u103 103),Z1422,Z1422⟩,⟨Z2273,(R Z5753 u106 106),Z2273,Z2273⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6788,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7002,(R u65 Z29 65)⟩,⟨Z945,Z4400,Z7823,Z945⟩,⟨(R u32 Z1623 32),Z5407,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2498,(R Z6026 u64 64),Z2498,Z2498⟩⟩,⟨⟨(R u86 Z257 86),Z3674,Z7196,(R u86 Z257 86)⟩,⟨Z1153,(R Z4560 u106 106),Z1153,Z1153⟩,⟨(R u117 Z1907 117),(R Z5537 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6322,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z505 15),Z3879,(R Z7433 u64 64),(R u15 Z505 15)⟩,⟨Z1317,Z4692,Z1317,Z1317⟩,⟨(R Z2081 u103 103),Z5683,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2916 57),Z6606,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4281,(R Z7651 u64 64),(R u78 Z696 78)⟩,⟨Z1474,Z5291,Z1474,Z1474⟩,⟨(R Z2345 u111 111),(R Z5775 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6833,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3489,Z7042,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4476 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1717,Z5447,Z1717,Z1717⟩,⟨Z2560,Z6114,Z2560,Z2560⟩⟩,⟨⟨Z334,Z3733,(R Z7256 u64 64),Z334⟩,⟨Z1177,Z4589,Z1177,Z1177⟩,⟨Z1951,Z5557,Z1951,Z1951⟩,⟨(R u117 Z2780 117),Z6402,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3971,Z7455,(R u4 Z555 4)⟩,⟨Z1347,Z4731,Z1347,Z1347⟩,⟨Z2147,(R (R Z5709 u103 103) u106 106),Z2147,Z2147⟩,⟨(R u121 Z2936 121),Z6674,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4311,(R Z7684 u64 64),(R u15 Z713 15)⟩,⟨(R u86 Z1531 86),Z5325,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2377,Z5801,Z2377,Z2377⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6901,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3566,Z7120,(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4508,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1782,Z5475,Z1782,Z1782⟩,⟨Z2659,Z6186,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z372 68),Z3783,Z7297,(R u68 Z372 68)⟩,⟨Z1218,Z4626,Z1218,Z1218⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z6474,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R Z7482 u64 64),(R u68 Z592 68)⟩,⟨Z1384,Z5227,Z1384,Z1384⟩,⟨Z2224,(R Z5731 u103 103),Z2224,Z2224⟩,⟨(R u57 Z2956 57),Z6740,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4342,Z7723,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1560 32),Z5359,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2409 47),Z5833,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3233 u64 64),Z6926,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,Z6973,(R u1 Z15 1)⟩,⟨Z899,(R Z4381 u106 106),(R Z7786 u64 64),Z899⟩,⟨(R (R Z1603 u79 79) u96 96),Z5389,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2465,Z5954,Z2465,Z2465⟩⟩,⟨⟨(R u65 Z206 65),Z3616,Z7176,(R u65 Z206 65)⟩,⟨(R u86 Z1124 86),(R Z4540 u103 103),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u68 Z1857 68),Z5523,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6278,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z436,Z3839,(R Z7410 u64 64),Z436⟩,⟨Z1288,Z4669,Z1288,Z1288⟩,⟨Z2056,(R Z5670 u106 106),Z2056,Z2056⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z684 78),Z4257,Z7601,(R u78 Z684 78)⟩,⟨(R u124 Z1430 124),(R Z5270 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2278 124),(R Z5761 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3038 121),Z6796,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R Z7008 u64 64),(R u65 Z33 65)⟩,⟨Z961,Z4408,(R Z7839 u64 64),Z961⟩,⟨(R (R u32 Z1630 32) u64 64),Z5414,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2502 u111 111),Z6042,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3690,Z7217,(R u86 (R u78 Z268 78) 86)⟩,⟨Z1158,(R Z4566 u106 106),Z1158,Z1158⟩,⟨Z1924,(R Z5542 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z6346 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z523,Z3883,Z7438,Z523⟩,⟨Z1326,Z4702,Z1326,Z1326⟩,⟨(R u57 Z2089 57),Z5689,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z6628 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4290,(R Z7659 u64 64),(R u78 Z700 78)⟩,⟨Z1485,Z5297,Z1485,Z1485⟩,⟨Z2349,(R Z5782 u106 106),Z2349,Z2349⟩,⟨(R u124 (R u116 Z3096 116) 124),Z6843,(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3498,Z7074,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4480,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1729,(R Z5456 u103 103),Z1729,Z1729⟩,⟨(R Z2582 u52 52),Z6130,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u4 Z341 4),Z3739,(R Z7264 u64 64),(R u4 Z341 4)⟩,⟨Z1181,Z4601,Z1181,Z1181⟩,⟨Z1957,Z5561,Z1957,Z1957⟩,⟨(R u117 Z2784 117),Z6418,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4196,Z7461,(R u4 Z563 4)⟩,⟨Z1363,Z5200,Z1363,Z1363⟩,⟨Z2157,(R (R Z5716 u103 103) u106 106),Z2157,Z2157⟩,⟨(R u121 Z2940 121),(R Z6700 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4316,(R Z7696 u64 64),(R u15 Z717 15)⟩,⟨(R u78 Z1536 78),(R Z5330 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2388,Z5812,Z2388,Z2388⟩,⟨(R Z3180 u64 64),Z6906,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,(R Z7127 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),(R (R Z4513 u103 103) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1813 u103 103),Z5481,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2696 116),Z6206,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u68 Z379 68),Z3789,(R Z7306 u64 64),(R u68 Z379 68)⟩,⟨Z1235,Z4634,Z1235,Z1235⟩,⟨(R u47 Z1986 47),Z5583,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2822 53),Z6494,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z613 15),Z4226,Z7508,(R u15 Z613 15)⟩,⟨Z1388,Z5234,Z1388,Z1388⟩,⟨(R Z2236 u111 111),(R Z5736 u103 103),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2977 121),Z6753,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z811,Z4352,(R Z7740 u64 64),Z811⟩,⟨Z1564,(R Z5365 u103 103),Z1564,Z1564⟩,⟨(R u47 Z2413 47),Z5839,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3259,Z6933,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z6981 u64 64),(R u65 Z21 65)⟩,⟨(R u86 Z908 86),Z4386,Z7797,(R u86 Z908 86)⟩,⟨(R u32 Z1608 32),Z5395,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2480 u64 64),Z5974,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3633,Z7184,(R u65 Z218 65)⟩,⟨(R u86 Z1128 86),(R Z4550 u103 103),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5527,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2735 53),Z6294,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z7422 u64 64),(R Z461 u14 14)⟩,⟨Z1302,Z4673,Z1302,Z1302⟩,⟨Z2071,Z5674,Z2071,Z2071⟩,⟨(R u116 Z2897 116),Z6570,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u78 Z688 78),Z4268,Z7633,(R u78 Z688 78)⟩,⟨Z1447,Z5277,Z1447,Z1447⟩,⟨Z2295,(R Z5766 u106 106),Z2295,Z2295⟩,⟨(R u124 (R u116 Z3083 116) 124),Z6820,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R Z7015 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z968,Z4417,Z968,Z968⟩,⟨(R u65 Z1689 65),(R Z5421 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2506,Z6074,Z2506,Z2506⟩⟩,⟨⟨(R u15 Z301 15),Z3712,Z7234,(R u15 Z301 15)⟩,⟨Z1163,(R Z4573 u106 106),Z1163,Z1163⟩,⟨Z1935,(R Z5546 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2752 117),Z6358,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3918,Z7444,(R Z541 u79 79)⟩,⟨Z1335,Z4708,Z1335,Z1335⟩,⟨(R u121 Z2123 121),Z5694,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),(R Z6650 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4297,(R Z7666 u64 64),(R u78 Z704 78)⟩,⟨Z1498,Z5312,Z1498,Z1498⟩,⟨Z2354,Z5789,Z2354,Z2354⟩,⟨Z3105,Z6859,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3536,(R Z7081 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1013 68),Z4489,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1739,(R Z5460 u103 103),Z1739,Z1739⟩,⟨(R u116 Z2602 116),Z6146,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u4 Z351 4),Z3761,(R Z7277 u64 64),(R u4 Z351 4)⟩,⟨(R u32 Z1191 32),Z4614,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1964,Z5566,Z1964,Z1964⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6446 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R Z7467 u64 64),(R u68 Z577 68)⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨Z2161,(R Z5721 u103 103),Z2161,Z2161⟩,⟨(R u121 Z2944 121),Z6719,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4328 u103 103),(R Z7704 u64 64),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5334,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2395 u106 106),Z5819,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3184 u64 64),Z6910,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3586,(R Z7136 u64 64),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),(R Z4518 u103 103),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1817 u103 103),Z5487,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6230 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,Z7339,(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),Z4646,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2032,(R Z5655 u103 103),Z2032,Z2032⟩,⟨(R u117 Z2843 117),Z6510,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z632 78),Z4233,(R Z7538 u64 64),(R u78 Z632 78)⟩,⟨Z1392,Z5250,Z1392,Z1392⟩,⟨(R Z2240 u111 111),(R Z5741 u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3010 57),(R Z6763 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4362,Z7750,(R u65 Z845 65)⟩,⟨Z1568,(R Z5371 u103 103),Z1568,Z1568⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5845,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R u124 Z3291 124),Z6937,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z6992,(R u65 Z25 65)⟩,⟨Z935,Z4392,(R Z7811 u64 64),Z935⟩,⟨(R u32 Z1614 32),Z5399,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2494,Z5998,Z2494,Z2494⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3642,Z7191,(R (R Z249 u14 14) u22 22)⟩,⟨Z1135,(R Z4554 u106 106),Z1135,Z1135⟩,⟨(R u53 Z1879 53),(R (R Z5532 u103 103) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),Z6310,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3875,Z7426,(R u78 Z472 78)⟩,⟨Z1313,Z4678,Z1313,Z1313⟩,⟨(R Z2077 u103 103),Z5679,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u116 Z2904 116),Z6582,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4275 u106 106),(R Z7642 u64 64),(R u78 Z692 78)⟩,⟨Z1470,Z5285,Z1470,Z1470⟩,⟨Z2328,(R Z5770 u106 106),Z2328,Z2328⟩,⟨(R u124 Z3088 124),Z6825,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R Z7026 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R Z4470 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),Z5430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6098 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3727,Z7244,(R (R Z329 u79 79) u103 103)⟩,⟨Z1172,(R Z4585 u106 106),Z1172,Z1172⟩,⟨Z1945,Z5551,Z1945,Z1945⟩,⟨(R u53 Z2756 53),Z6378,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z546,Z3942,Z7449,Z546⟩,⟨Z1339,Z4718,Z1339,Z1339⟩,⟨(R Z2131 u106 106),Z5703,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z6660,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4306,Z7674,(R u47 (R u15 Z709 15) 47)⟩,⟨(R u32 Z1504 32),Z5318,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2362,Z5795,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6884,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3543,Z7112,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4496,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1761,(R Z5466 u106 106),Z1761,Z1761⟩,⟨(R Z2635 u52 52),(R Z6168 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3776,(R Z7286 u64 64),(R u68 Z365 68)⟩,⟨(R u86 Z1209 86),Z4620,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z1971,Z5571,Z1971,Z1971⟩,⟨(R u53 Z2808 53),Z6458,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4213 u106 106),Z7474,(R u68 Z586 68)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u47 Z2196 47),(R Z5726 u103 103),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2952 57),Z6725,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4336,(R Z7711 u64 64),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5354,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5827,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨Z3207,(R Z6916 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3593,(R Z7144 u64 64),(R u68 Z172 68)⟩,⟨(R u86 Z1114 86),(R Z4524 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u4 Z1827 4),Z5493,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6246,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3828,Z7353,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z4650,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2042,(R Z5661 u103 103),Z2042,Z2042⟩,⟨Z2859,Z6519,Z2859,Z2859⟩⟩,⟨⟨Z644,Z4240,(R Z7577 u64 64),Z644⟩,⟨(R u32 Z1400 32),(R Z5259 u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2264,(R Z5746 u103 103),Z2264,Z2264⟩,⟨(R u57 Z3014 57),Z6783,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z864,Z4367,(R Z7758 u64 64),Z864⟩,⟨(R u15 Z1572 15),(R Z5375 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z5852,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R u124 Z3296 124),Z6941,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39395 ok39395)
