import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s37916 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1024113) (lf 6936768487716607623190) (lf 90117)) (node (lf 86441664369572614550798350) (lf 105557411676167) (lf 8117450199120411656248) (lf 86441664369572614550798350)) (node (lf 12685107373) (lf 112158508154932) (lf 12685107373) (lf 12685107373)) (node (lf 119311441649815) (lf 7969732107153134878732) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1253521) (lf 3326245) (lf 8560117997202043240474) (lf 1253521)) (node (lf 10847144904496058220550) (lf 112159112527948) (lf 8560289163674697580624) (lf 10847144904496058220550)) (node (lf 869298094524989600) (lf 918836586887086138) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 69825364418639) (lf 6936669404126758780942) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 14026940557) (lf 3408207) (lf 7674701306558673305632) (lf 14026940557)) (node (lf 8707709976289488486564) (lf 139646903238780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 130857454854342) (lf 6124994653782087483412) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 50031738707987) (lf 3391869) (lf 7969822193439333613606) (lf 50031738707987)) (node (lf 29140480991253) (lf 837764092583641132) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 846759199962005526) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 7969840197942238478356) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1204359) (lf 3260681) (lf 7969840199041750106134) (lf 1204359)) (node (lf 105014032031887) (lf 927843786880041018) (lf 8117423179721670639676) (lf 105014032031887)) (node (lf 12953575611) (lf 1144046255204073524) (lf 12953575611) (lf 12953575611)) (node (lf 52233044189267) (lf 8191183108030599725068) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 11476770955) (lf 3326257) (lf 8560226083593100328986) (lf 11476770955)) (node (lf 7046897705) (lf 117656804573268) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 1144016568390025274) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144036915530088606) (lf 7674566188674247294990) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 10182836929063844724740) (lf 3277145) (lf 8191291205416773091360) (lf 10182836929063844724740)) (node (lf 12819193999) (lf 1144001175226843166) (lf 12819193999) (lf 12819193999)) (node (lf 1679437) (lf 981897976786665550) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 6936669407425293664276) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10805797005) (lf 86865042718727) (lf 8191291208715307974694) (lf 10805797005)) (node (lf 65425170161703) (lf 7896071249239915102252) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965263) (lf 972880880249536572) (lf 7583965263) (lf 7583965263)) (node (lf 132507191877809) (lf 8560226080294565445652) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1613957) (lf 3178773) (lf 8117504223624242528278) (lf 1613957)) (node (lf 4362346527) (lf 927847081589604357) (lf 8560289152679581302844) (lf 4362346527)) (node (lf 35738356228145) (lf 105561438289974) (lf 35738356228145) (lf 35738356228145)) (node (lf 120960977551514) (lf 8191291194421656813580) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 13758734477) (lf 3440955) (lf 8560027928508030550048) (lf 13758734477)) (node (lf 3959775243) (lf 1144031962157006934) (lf 3959775243) (lf 3959775243)) (node (lf 127007486189767) (lf 927847084676726848) (lf 127007486189767) (lf 127007486189767)) (node (lf 6241853473) (lf 6936804512115580141582) (lf 6241853473) (lf 6241853473))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 8117360116132747804708) (lf 7895918115861830975622)) (node (lf 11215908654132547092496) (lf 8855301933377975222302) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510062301381) (lf 126452159529044) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 6789140490831622602772) (lf 614443) (lf 614443))) (node (node (lf 14832279693) (lf 94566925893676) (lf 8191201142220318539824) (lf 14832279693)) (node (lf 1531963) (lf 981879285088993324) (lf 1531963) (lf 1531963)) (node (lf 1080978823225868432) (lf 6936642381429482881036) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13651140118577370775602) (lf 7674539171474529533974) (lf 13651140118577370775602) (lf 13651140118577370775602)))) (node (node (node (lf 204817) (lf 3408159) (lf 8117288053041151606810) (lf 204817)) (node (lf 29140078338083) (lf 105562042564672) (lf 8191291225207982391364) (lf 29140078338083)) (node (lf 96716463925156082222497824) (lf 131949717749814) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376087639) (lf 6124994650483552600078) (lf 6376087639) (lf 6376087639))) (node (node (lf 1140973581) (lf 3195205) (lf 8560081971703559094304) (lf 1140973581)) (node (lf 90673421238059478307651620) (lf 8322318343) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 105561438584896) (lf 5436416069) (lf 5436416069)) (node (lf 13134568226422340206660) (lf 8560172033800502018062) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 10805780631) (lf 3391851) (lf 8117450188125295378468) (lf 10805780631)) (node (lf 106114751766673) (lf 8043744273325080887326) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523106831) (lf 1035947769384976474) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 8117360107336654782484) (lf 8389501005) (lf 8389501005))) (node (node (lf 52229017165847) (lf 1144008872412823596) (lf 8117540266714912718896) (lf 52229017165847)) (node (lf 104466155389082) (lf 927843783054671924) (lf 104466155389082) (lf 104466155389082)) (node (lf 12544200348022960848916) (lf 8117261023746805940236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389369917) (lf 8191075027137100775446) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 8191147084731138834454) (lf 548871)) (node (lf 88521357615247) (lf 119855693643830) (lf 7969930289725995352120) (lf 88521357615247)) (node (lf 35738356244535) (lf 8322187316) (lf 35738356244535) (lf 35738356244535)) (node (lf 118761685827734) (lf 6936768482219049484300) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 1646745) (lf 3260711) (lf 8191201130125690634266) (lf 1646745)) (node (lf 15503515811) (lf 1144026464464650316) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 927843786141843514) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 7674539167076483022862) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1204243) (lf 3244369) (lf 8560145022098342395936) (lf 1204243)) (node (lf 8707709976289488437388) (lf 774706000950558750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521091) (lf 1144026463994675276) (lf 6107521091) (lf 6107521091)) (node (lf 130857387475110) (lf 7010438369321756573716) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10671579283) (lf 3506557) (lf 7010609516003201613862) (lf 10671579283)) (node (lf 33538661720085) (lf 1080958476085526572) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 846764697520144416) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958119) (lf 7674701299961603538964) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597579) (lf 3178765) (lf 7674701301061115166742) (lf 1597579)) (node (lf 122606218043535) (lf 1080966172666970119) (lf 8117450201319434911804) (lf 122606218043535)) (node (lf 17114341567) (lf 102260219002934) (lf 17114341567) (lf 17114341567)) (node (lf 52232909840411) (lf 7674692288364302270476) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 13624270987) (lf 3359031) (lf 8560280126788628873242) (lf 13624270987)) (node (lf 15637749927) (lf 8926494804) (lf 15637749927) (lf 15637749927)) (node (lf 109964384813188) (lf 9372026955618059157562) (lf 109964384813188) (lf 109964384813188)) (node (lf 6376104025) (lf 8560009904213916385294) (lf 6376104025) (lf 6376104025))) (node (node (lf 83572884127876) (lf 3473755) (lf 8560262115688654241824) (lf 83572884127876)) (node (lf 855780697633505422) (lf 86869740535838) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51132727140365) (lf 1035941172315209806) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145129) (lf 6125039689778361270292) (lf 16175145129) (lf 16175145129))) (node (node (lf 12684845205) (lf 864777998933950494) (lf 8560280133385698639910) (lf 12684845205)) (node (lf 93696104730988573316399126) (lf 864785694777147436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858317001) (lf 5534662810227242549260) (lf 114912858317001) (lf 114912858317001)) (node (lf 132506789224625) (lf 8191345242015231868948) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 319495) (lf 3293461) (lf 8191327228716233981974) (lf 319495)) (node (lf 12953329823) (lf 105562042433600) (lf 8560181067388035842110) (lf 12953329823)) (node (lf 4362592305) (lf 113258019799094) (lf 4362592305) (lf 4362592305)) (node (lf 6241869901) (lf 8560289126291302236172) (lf 6241869901) (lf 6241869901))) (node (node (lf 9961376916589078724614) (lf 3195197) (lf 7969741125347505913888) (lf 9961376916589078724614)) (node (lf 11611234443) (lf 1080983766396960858) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 1080969471202066496) (lf 127008023044291) (lf 127008023044291)) (node (lf 729169) (lf 7010609502809062080526) (lf 729169) (lf 729169))) (node (node (lf 1253401) (lf 3359079) (lf 7010591500505180471332) (lf 1253401)) (node (lf 91882494649641645356941328) (lf 918821192113684510) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510062301325) (lf 139646433460308) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 7674584206371291693076) (lf 1941675) (lf 1941675))) (node (node (lf 990879889287708812) (lf 864785695515344940) (lf 8117423173124600873008) (lf 990879889287708812)) (node (lf 94905178124558541550665770) (lf 1035922480617537580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107619411) (lf 6493929530858903093260) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 8559982887014198624278) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598041) (lf 3178785) (lf 7231862351899992031258) (lf 598041)) (node (lf 55528894341157) (lf 105561438289925) (lf 8560280149878373056580) (lf 55528894341157)) (node (lf 106115691389105) (lf 7600923351756606799930) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376054863) (lf 7010438366023221690382) (lf 6376054863) (lf 6376054863))) (node (node (lf 2214731789) (lf 3162439) (lf 7674674284960909033504) (lf 2214731789)) (node (lf 97318390292621) (lf 1080990361923141639) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 9371981922920320254016) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 7969930266636251168782) (lf 1892455) (lf 1892455))) (node (node (lf 12416393365) (lf 3457393) (lf 8191291207615796346916) (lf 12416393365)) (node (lf 132504104607889) (lf 8486484145493424947230) (lf 132504104607889) (lf 132504104607889)) (node (lf 100948774286038799349235726) (lf 126452159529060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177901) (lf 7010591491709087449108) (lf 16175177901) (lf 16175177901))) (node (node (lf 17044242358287) (lf 105562042269748) (lf 8560289146082511536176) (lf 17044242358287)) (node (lf 68723839311931) (lf 1144016568389681204) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232775721031) (lf 6493974566855176880140) (lf 52232775721031) (lf 52232775721031)) (node (lf 115457101795695841518534718) (lf 6936714444521079078934) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 7969822184643240591382) (lf 286739)) (node (lf 105014166282391) (lf 8926494774) (lf 8117540271112959230008) (lf 105014166282391)) (node (lf 69823350956087) (lf 1144031961552699444) (lf 69823350956087) (lf 69823350956087)) (node (lf 5973401685) (lf 7969786150348663422988) (lf 5973401685) (lf 5973401685))) (node (node (lf 1006739467) (lf 3440941) (lf 8191210137324945391642) (lf 1006739467)) (node (lf 3288670247) (lf 963883579015348302) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 1144016568389894202) (lf 1613893) (lf 1613893)) (node (lf 122610245034143) (lf 8559982882616152113166) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1812127763) (lf 3473749) (lf 8117450185926272122912) (lf 1812127763)) (node (lf 12819243175) (lf 8486276979910565527582) (lf 12819243175) (lf 12819243175)) (node (lf 14698520779) (lf 9372026965513663807564) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227529) (lf 7969669061156398088212) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12550627475) (lf 3408255) (lf 8560136018197622521894) (lf 12550627475)) (node (lf 31339772796967) (lf 864785690750533676) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191291231262545068174) (lf 846767996055027750) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 8560145015501272629268) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 8560145016600784257046) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 102262903357447) (lf 8191246184813662093372) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 1144016568389681206) (lf 140200551866527) (lf 140200551866527)) (node (lf 104576584816600607743361050) (lf 8117423153333391573004) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1155085) (lf 3506487) (lf 6789140497428692369440) (lf 1155085)) (node (lf 12416589993) (lf 139646903238740) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 7896125303430559924288) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376071249) (lf 6936768483318561112078) (lf 6376071249) (lf 6376071249))) (node (node (lf 47832447049751) (lf 3375457) (lf 6789149506826970382372) (lf 47832447049751)) (node (lf 1071961176731336846) (lf 837756400431480862) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947084) (lf 1144027563506499662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 7010483405318030360596) (lf 892971) (lf 892971))) (node (node (lf 14832607387) (lf 1080950779503951879) (lf 8117396151526836600880) (lf 14832607387)) (node (lf 31339772813337) (lf 9371864818334892130348) (lf 31339772813337) (lf 31339772813337)) (node (lf 132505178595473) (lf 6936615359831718608908) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 6051225692985136201750) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1368199) (lf 3227927) (lf 6125039693076896153626) (lf 1368199)) (node (lf 1335331) (lf 963875882299736128) (lf 8560226103384309628990) (lf 1335331)) (node (lf 4362575929) (lf 117656066375734) (lf 4362575929) (lf 4362575929)) (node (lf 68725718605901) (lf 6493920524759159963662) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 10671497359) (lf 3162431) (lf 6789194540624220913696) (lf 10671497359)) (node (lf 12550758563) (lf 119855828140122) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 8486466149786613104704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986931216839938277408) (lf 8191201123528620867598) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 5972893719) (lf 3506535) (lf 7010609514903689986084) (lf 5972893719)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 117656066490454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723052202) (lf 6936723450620822208532) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 990895282853150860) (lf 1080958476085460999) (lf 8117450194722365145136) (lf 990895282853150860)) (node (lf 94905178124557991190806554) (lf 1144008871808827436) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51132995624981) (lf 7674521151578461880332) (lf 51132995624981) (lf 51132995624981)) (node (lf 1908921) (lf 6789122477532624715798) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1187975) (lf 3359011) (lf 7010555466210603302938) (lf 1187975)) (node (lf 88255274414894044227608580) (lf 1144019866924613637) (lf 8191327255104513048646) (lf 88255274414894044227608580)) (node (lf 106115557171361) (lf 864793389747929146) (lf 106115557171361) (lf 106115557171361)) (node (lf 6375989279) (lf 7969669057857863204878) (lf 6375989279) (lf 6375989279))) (node (node (lf 5436088337) (lf 3293511) (lf 8560118000500578123808) (lf 5436088337)) (node (lf 103915728511117) (lf 1144040758250029158) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 8855365009061525962828) (lf 14564270279) (lf 14564270279)) (node (lf 65427989127207) (lf 8117540248023215046670) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 14564139161) (lf 3424627) (lf 8560280132286187012132) (lf 14564139161)) (node (lf 3557187619) (lf 86869740912670) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300615) (lf 139646433460324) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 7969822183543728963604) (lf 7584211047) (lf 7584211047))) (node (node (lf 52228882915343) (lf 131950455947316) (lf 7969840217733447778360) (lf 52228882915343)) (node (lf 35738221977645) (lf 963875879145439284) (lf 35738221977645) (lf 35738221977645)) (node (lf 65427317907527) (lf 7305631306099873546252) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114579134) (lf 6494001593950499291158) (lf 17114579134) (lf 17114579134))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 7010609507207108591638) (lf 1138821)) (node (lf 122608365609119) (lf 864793391962521658) (lf 8560289150480558047288) (lf 122608365609119)) (node (lf 69823216705567) (lf 8322318388) (lf 69823216705567) (lf 69823216705567)) (node (lf 14564384969) (lf 6936804511016068513804) (lf 14564384969) (lf 14564384969))) (node (node (lf 2885902347) (lf 3211569) (lf 8191246166121964421146) (lf 2885902347)) (node (lf 3825541157) (lf 1144027563506122757) (lf 3825541157) (lf 3825541157)) (node (lf 55531042054213) (lf 981886980059775034) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699579551) (lf 6936696425724523053070) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 84672462880915) (lf 3424599) (lf 8191246169420499304480) (lf 84672462880915)) (node (lf 16040583345) (lf 864777994169122846) (lf 16040583345) (lf 16040583345)) (node (lf 13893197963) (lf 8855401038958056620110) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960348811304) (lf 5903651739295679725588) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 102815008776339) (lf 3539327) (lf 8117450189224807006246) (lf 102815008776339)) (node (lf 31339772698647) (lf 8043618180232095678508) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 855787289937690684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 8191246162823429537812) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 565253) (lf 3244303) (lf 8191237156723686408214) (lf 565253)) (node (lf 8191210140077751713934) (lf 1144016568389681159) (lf 8560226102284798001212) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 963875879145439286) (lf 35738356260921) (lf 35738356260921)) (node (lf 122610245001371) (lf 8191237151226128269324) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887797121270329483268) (lf 3277113) (lf 7674584212968361459744) (lf 9887797121270329483268)) (node (lf 1400875) (lf 117656804687958) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 918839885421969472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376005665) (lf 7674638246268285353998) (lf 6376005665) (lf 6376005665))) (node (node (lf 84023517546408279848181766) (lf 3490145) (lf 6936768495413189017636) (lf 84023517546408279848181766)) (node (lf 35737416605713) (lf 864777995511398430) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301387) (lf 119855089664084) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 8117288049742616723476) (lf 909355) (lf 909355))) (node (node (lf 12684894349) (lf 86869740339207) (lf 7305757426680649449520) (lf 12684894349)) (node (lf 11511056563710483300376) (lf 94566322176044) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 941365585509941392) (lf 8559928838321111941132) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 6936669408524805292054) (lf 974931) (lf 974931)))) (node (node (node (lf 204807) (lf 3162395) (lf 7010483408616565243930) (lf 204807)) (node (lf 11476967587) (lf 981890280809250880) (lf 8560280146579838173246) (lf 11476967587)) (node (lf 35737953509409) (lf 8322318390) (lf 35737953509409) (lf 35737953509409)) (node (lf 68725718556749) (lf 8559955861018387841038) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13892706443) (lf 3547567) (lf 7674638256163890004000) (lf 13892706443)) (node (lf 33538393350181) (lf 126452897726564) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 981890278594658368) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 8191210130727875624974) (lf 811043) (lf 811043))) (node (node (lf 3825475609) (lf 3260777) (lf 8117414159328276348964) (lf 3825475609)) (node (lf 16174817457) (lf 981871586225848350) (lf 16174817457) (lf 16174817457)) (node (lf 8707854107422429315212) (lf 9372026971011221946454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 6936768486617095995412) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636831121435) (lf 94567060701228) (lf 8560181059691454447664) (lf 34636831121435)) (node (lf 104466222637226) (lf 8321941556) (lf 104466222637226) (lf 104466222637226)) (node (lf 48933972254741) (lf 5903651734897633214476) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 7305631311597431685142) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1187973) (lf 3195173) (lf 8560081968405024210970) (lf 1187973)) (node (lf 94569275629700) (lf 112159246417996) (lf 8191327260602071187536) (lf 94569275629700)) (node (lf 869299194305118384) (lf 9371810782835944980538) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 52232909938719) (lf 5903651735997144842254) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 11879456911) (lf 3440973) (lf 7969840204539308245024) (lf 11879456911)) (node (lf 130304812884133) (lf 1144046255204073477) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 112158508220492) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 8560289127390813863950) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 50029859659795) (lf 3449251) (lf 8191147093527231856678) (lf 50029859659795)) (node (lf 3959840803) (lf 1080950780309930014) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 1144046255204171888) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 7010609506107596963860) (lf 7449927759) (lf 7449927759))) (node (node (lf 52231030431767) (lf 139646903238708) (lf 8117423177522647384120) (lf 52231030431767)) (node (lf 11658630518499585720364) (lf 105561438289972) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 103367511405016791359471638) (lf 8191075021639542636556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040509) (lf 7674593214670058078230) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 90119) (lf 8389533761) (lf 7010555464011580047382) (lf 90119)) (node (lf 86441664369572614550765582) (lf 105562176487478) (lf 8191237175415384080440) (lf 86441664369572614550765582)) (node (lf 12953559213) (lf 1144026463994478644) (lf 12953559213) (lf 12953559213)) (node (lf 122609976533143) (lf 8191093036038052151308) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1384593) (lf 3162407) (lf 7010609509406131847194) (lf 1384593)) (node (lf 88859811120682653817520134) (lf 112158508154887) (lf 8191345279398627213400) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 9371864826031473524794) (lf 1597507) (lf 1597507)) (node (lf 52232641437727) (lf 7010456380421731205134) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11879587985) (lf 3440975) (lf 7969849211738563002400) (lf 11879587985)) (node (lf 8707655931444491223180) (lf 139646433460231) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 981896877275037772) (lf 5302231115) (lf 5302231115)) (node (lf 130857454854310) (lf 6493929535256949604372) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 50031738707979) (lf 3416479) (lf 8117396146029278461990) (lf 50031738707979)) (node (lf 33538930286629) (lf 864785690750517292) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609439695047) (lf 846759201572618262) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974511) (lf 8117414150532183326740) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1597575) (lf 3293449) (lf 8117414151631694954518) (lf 1597575)) (node (lf 122606218076303) (lf 102260219002885) (lf 8191210156016643063868) (lf 122606218076303)) (node (lf 106115691405471) (lf 139646433460276) (lf 106115691405471) (lf 106115691405471)) (node (lf 52233044189211) (lf 8560117989505461846028) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 13624254603) (lf 3375413) (lf 8117540254620284813338) (lf 13624254603)) (node (lf 11342766245) (lf 119855827861588) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943859833552900) (lf 1035930177198932026) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1144036915530023070) (lf 7969714093854136991758) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10182981044251920580612) (lf 3359067) (lf 8560226086891635212320) (lf 10182981044251920580612)) (node (lf 12819161231) (lf 837756396002263070) (lf 12819161231) (lf 12819161231)) (node (lf 51132458688525) (lf 9371927887421373104206) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638257865) (lf 7674539170375017906196) (lf 15638257865) (lf 15638257865))) (node (node (lf 12684894363) (lf 837756396002066439) (lf 8117540261217354580006) (lf 12684894363)) (node (lf 93694038668630720082395158) (lf 8043645201829859950636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965261) (lf 990895278759051324) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 8117540251321749930004) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1105927) (lf 3195157) (lf 8191291199919214952470) (lf 1105927)) (node (lf 10625612834976808763408) (lf 927847081589604359) (lf 8117450202418946539582) (lf 10625612834976808763408)) (node (lf 35738356228129) (lf 1144019866924613686) (lf 35738356228129) (lf 35738356228129)) (node (lf 122060489179290) (lf 8191327223218675843084) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 7527046280383705464964) (lf 3473723) (lf 6789149504627947126816) (lf 7527046280383705464964)) (node (lf 1417387) (lf 119855693725786) (lf 1417387) (lf 1417387)) (node (lf 127008023060679) (lf 9371873836529263165504) (lf 127008023060679) (lf 127008023060679)) (node (lf 761937) (lf 8117396132835138928654) (lf 761937) (lf 761937))) (node (node (lf 963853893275631750) (lf 3457381) (lf 8191147092427720228900) (lf 963853893275631750)) (node (lf 11216124835161333661736) (lf 864777998195752990) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 130306155323589) (lf 1144040757645852756) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 6936714443421567451156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607381) (lf 837764097616855084) (lf 8560136023695180660784) (lf 14832607381)) (node (lf 34638710399003) (lf 9371927868729675431980) (lf 34638710399003) (lf 34638710399003)) (node (lf 5839167571) (lf 7231790286609372577804) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 7969687076654419230742) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335889) (lf 3440927) (lf 8191075029336124031002) (lf 335889)) (node (lf 55528357404707) (lf 105562176782400) (lf 8191327254005001420868) (lf 55528357404707)) (node (lf 106115691421881) (lf 1144046255204073526) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376087631) (lf 6493929531958414721038) (lf 6376087631) (lf 6376087631))) (node (node (lf 2214731791) (lf 3227973) (lf 6936804522011184791584) (lf 2214731791)) (node (lf 90673421238059478307651596) (lf 9060712548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 1144019866924908608) (lf 5973286981) (lf 5973286981)) (node (lf 13134568226422340206628) (lf 8117459183229922230286) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 12416393367) (lf 3457387) (lf 8191246171619522560036) (lf 12416393367)) (node (lf 132504104607917) (lf 963857189998084126) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232238784527) (lf 1080983765658763354) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 8191147083631627206676) (lf 8389500973) (lf 8389500973))) (node (node (lf 34636831121423) (lf 8925921332) (lf 8191327243009885143088) (lf 34636831121423)) (node (lf 1548349) (lf 981886979388424244) (lf 1548349) (lf 1548349)) (node (lf 12544200349672429617172) (lf 8191048000041778364428) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 14020088513050138345532) (lf 8560009908611962896406) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 8560081966206000955414) (lf 155659)) (node (lf 105014166282395) (lf 9060515894) (lf 8117504242315940200504) (lf 105014166282395)) (node (lf 35738356244511) (lf 139646433132596) (lf 35738356244511) (lf 35738356244511)) (node (lf 999917878962077846) (lf 7231916387398939181068) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 1646761) (lf 3309863) (lf 7674701303260138422298) (lf 1646761)) (node (lf 1035920284480454790) (lf 1144026463994478599) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624713411) (lf 9371873833230728282170) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 7969687072256372719630) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1543675923) (lf 3375445) (lf 7305793446681575456800) (lf 1543675923)) (node (lf 11879669927) (lf 6862963501421172195358) (lf 11879669927) (lf 11879669927)) (node (lf 6107521035) (lf 1035940072803582028) (lf 6107521035) (lf 6107521035)) (node (lf 1908841) (lf 7231799298206673846292) (lf 1908841) (lf 1908841))) (node (node (lf 10671579275) (lf 3539325) (lf 7231970444888118886438) (lf 10671579275)) (node (lf 11363464596172608782372) (lf 94566321913900) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 131405532684431) (lf 936836690067718176) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 7969849205141493235732) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1335443) (lf 3195149) (lf 7969849206241004863510) (lf 1335443)) (node (lf 122608365592727) (lf 1080966174210916410) (lf 8191237177614407335996) (lf 122608365592727)) (node (lf 140200686117023) (lf 981886979388424246) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961290) (lf 7969840193544191967244) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 11476885643) (lf 3408183) (lf 8560289133987883630618) (lf 11476885643)) (node (lf 11879653541) (lf 8322187271) (lf 11879653541) (lf 11879653541)) (node (lf 112163408068740) (lf 1144016568390221882) (lf 112163408068740) (lf 112163408068740)) (node (lf 6376104017) (lf 6936714440123032567822) (lf 6376104017) (lf 6376104017))) (node (node (lf 1237015) (lf 3490139) (lf 8191345248612301635616) (lf 1237015)) (node (lf 1071961176731369638) (lf 1144001175226859550) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 51132458639373) (lf 9371981930616901648462) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 6493974571253223391252) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14832328853) (lf 963857190602063902) (lf 8560289140584953397286) (lf 14832328853)) (node (lf 1515577) (lf 9371810775139363586092) (lf 1515577) (lf 1515577)) (node (lf 132505178595533) (lf 5682236762817187397644) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919587536) (lf 8560280123490093989908) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 581639) (lf 3326229) (lf 8191345243114743496726) (lf 581639)) (node (lf 12953329817) (lf 105558753935367) (lf 7969930293024530235454) (lf 12953329817)) (node (lf 4362592289) (lf 1144027563506122806) (lf 4362592289) (lf 4362592289)) (node (lf 8389369947) (lf 5534689832924518449166) (lf 8389369947) (lf 8389369947))) (node (node (lf 81605370651179753903570950) (lf 3244349) (lf 8117315077937450762272) (lf 81605370651179753903570950)) (node (lf 1400995) (lf 119855089664005) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 105561438453824) (lf 127008023109831) (lf 127008023109831)) (node (lf 5973352481) (lf 7674692289463813898254) (lf 5973352481) (lf 5973352481))) (node (node (lf 1677910037) (lf 3408231) (lf 7305739405685070168100) (lf 1677910037)) (node (lf 11879686313) (lf 918821193724297246) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323533) (lf 8855419057754612645974) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 8117306064141126238228) (lf 1958091) (lf 1958091))) (node (node (lf 990895282853200020) (lf 981879282806915079) (lf 8191210149419573297200) (lf 990895282853200020)) (node (lf 94905178124558541550665754) (lf 9371981911925203976236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839151123) (lf 6789077436038792790028) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 6051252714582900473878) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598057) (lf 3211553) (lf 8117306067439661121562) (lf 598057)) (node (lf 88253503491431971867082756) (lf 105562042761280) (lf 8560289157077627813956) (lf 88253503491431971867082756)) (node (lf 106115691389089) (lf 864793388674187322) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523604055) (lf 7231799294908138962958) (lf 8523604055) (lf 8523604055))) (node (node (lf 3288473613) (lf 3211591) (lf 7969822190140798730272) (lf 3288473613)) (node (lf 103915460059301) (lf 126452763689062) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047159881) (lf 1080969472007602240) (lf 7047159881) (lf 7047159881)) (node (lf 65428391796839) (lf 8117504219226196017166) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14563877013) (lf 3482023) (lf 8117540260117842952228) (lf 14563877013)) (node (lf 8855301943827363070096) (lf 8855419026968287068190) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 100949364581849158054887438) (lf 1144040757645852772) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906480301) (lf 7231952420594004721684) (lf 15906480301) (lf 15906480301))) (node (node (lf 34636696870935) (lf 105557411659783) (lf 7010609525898806263864) (lf 34636696870935)) (node (lf 33539064504365) (lf 918839882200645684) (lf 33539064504365) (lf 33539064504365)) (node (lf 65427317923927) (lf 6789122472035066576908) (lf 65427317923927) (lf 65427317923927)) (node (lf 140203773386943) (lf 8117306065240637866006) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548883) (lf 3326211) (lf 8117396137233185439766) (lf 548883)) (node (lf 122606352326807) (lf 8321941511) (lf 8191327247407931654200) (lf 122606352326807)) (node (lf 69823350956063) (lf 1080983764853276724) (lf 69823350956063) (lf 69823350956063)) (node (lf 5973401625) (lf 8117360102938608271372) (lf 5973401625) (lf 5973401625))) (node (node (lf 1812045835) (lf 3457325) (lf 7969876230037792391194) (lf 1812045835)) (node (lf 3825541159) (lf 981897977524863054) (lf 3825541159) (lf 3825541159)) (node (lf 55530505150531) (lf 8486466146488078221370) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612319) (lf 6125039686479826386958) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10134659219) (lf 3490133) (lf 8191237162221244547104) (lf 10134659219)) (node (lf 11879637135) (lf 774706005648179230) (lf 11879637135) (lf 11879637135)) (node (lf 13758980235) (lf 1144026463994871884) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227497) (lf 8117243013746342936596) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14698111123) (lf 3441023) (lf 7674701309857208188966) (lf 14698111123)) (node (lf 34638441930791) (lf 94566321930284) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781587041621250719886) (lf 999890383385903142) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584210993) (lf 8117450179329202356244) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 106501) (lf 3326221) (lf 7674728322658879438870) (lf 106501)) (node (lf 8191210140627843104918) (lf 102263642095674) (lf 7969930291925018607676) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 918839882200645686) (lf 17114325151) (lf 17114325151)) (node (lf 104576584825607806998102042) (lf 8191210129628363997196) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9887652990688889487364) (lf 3178809) (lf 6936714450018637217824) (lf 9887652990688889487364)) (node (lf 15637815465) (lf 139646433132551) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 8043699256020504772672) (lf 56630687948871) (lf 56630687948871)) (node (lf 778329) (lf 7010555459613533536270) (lf 778329) (lf 778329))) (node (node (lf 84022336846697872777953286) (lf 3408225) (lf 6936723459416915230756) (lf 84022336846697872777953286)) (node (lf 1071961176328683662) (lf 9371783745845017919518) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344827939107644646129676) (lf 117656066375764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 7231844334202947633172) (lf 909411) (lf 909411))) (node (node (lf 10805747853) (lf 1080950781048127518) (lf 8191183127821809025072) (lf 10805747853)) (node (lf 35737953542169) (lf 927836089560449068) (lf 35737953542169) (lf 35737953542169)) (node (lf 132505178579145) (lf 7674485122781442850828) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367650955440) (lf 6125012669280108625942) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1630343) (lf 3277079) (lf 6493974574551758274586) (lf 1630343)) (node (lf 2617548835) (lf 963875879145439239) (lf 8117540274411494113342) (lf 2617548835)) (node (lf 35738221944865) (lf 1144031961552699446) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820749) (lf 6789068429939049660430) (lf 6241820749) (lf 6241820749))) (node (node (lf 113810124972175) (lf 3309887) (lf 6936768493214165762080) (lf 113810124972175)) (node (lf 12550758539) (lf 1144034161046044762) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 8855401031261475225664) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 827491) (lf 7674701296663068655630) (lf 827491) (lf 827491))) (node (node (lf 2214797333) (lf 3178857) (lf 7305757420083579682852) (lf 2214797333)) (node (lf 12953460905) (lf 8855364983772758523934) (lf 12953460905) (lf 12953460905)) (node (lf 8117504253868195217548) (lf 1144031961552814166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 7010510426915794632724) (lf 1941613) (lf 1941613))) (node (node (lf 1302559) (lf 94566321848325) (lf 8191237171017337569328) (lf 1302559)) (node (lf 105016045559979) (lf 102258474139700) (lf 105016045559979) (lf 105016045559979)) (node (lf 46734814781461) (lf 8117243009348296425484) (lf 46734814781461) (lf 46734814781461)) (node (lf 1777849) (lf 6936696430122569564182) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1253511) (lf 3424547) (lf 7674638252865355120666) (lf 1253511)) (node (lf 774711505958748292) (lf 1144019867394883648) (lf 8191345269503022563398) (lf 774711505958748292)) (node (lf 106115557105825) (lf 8486367067296275890234) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523603999) (lf 8117243010447808053262) (lf 8523603999) (lf 8523603999))) (node (node (lf 5436219409) (lf 3342663) (lf 7010609512704666730528) (lf 5436219409)) (node (lf 130304812916909) (lf 131949717749765) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 927853681746493516) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 8191327224318187470862) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7969822190145161576596) (lf 3473779) (lf 8560289139485441769508) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 1144001175227236382) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945547) (lf 1080990362728530022) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523751535) (lf 8117396136133673811988) (lf 8523751535) (lf 8523751535))) (node (node (lf 52231030431771) (lf 8321925125) (lf 8117414170323392626744) (lf 52231030431771)) (node (lf 68723839311925) (lf 981890277923356724) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232641372183) (lf 7674566187574735667212) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203706269886) (lf 6789149499130388987926) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 7231970436092025864214) (lf 1204357)) (node (lf 87421577519247) (lf 864793387331960839) (lf 7231979464182001549372) (lf 87421577519247)) (node (lf 69823216672799) (lf 139646433263668) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564384921) (lf 7231952416195958210572) (lf 14564384921) (lf 14564384921))) (node (node (lf 80396297311661228071944203) (lf 3244337) (lf 7969930273233320935450) (lf 80396297311661228071944203)) (node (lf 7046766629) (lf 1144027563976278094) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 981886981670387770) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699514015) (lf 7010483402019495477262) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1220629) (lf 3473751) (lf 8560181050895361425440) (lf 1220629)) (node (lf 16040468623) (lf 981871586225586206) (lf 16040468623) (lf 16040468623)) (node (lf 14698504387) (lf 963883578277150798) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960214593576) (lf 6125012668180596998164) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 120409073901723) (lf 131950321729543) (lf 8191237165519779430438) (lf 120409073901723)) (node (lf 65424767508519) (lf 837764097012875308) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 882808887701962812) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 7969930269934786052116) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1155205) (lf 3260687) (lf 7674737329858134196246) (lf 1155205)) (node (lf 1318945) (lf 1144016568994218042) (lf 8117540273311982485564) (lf 1318945)) (node (lf 35738356260913) (lf 981890277923356726) (lf 35738356260913) (lf 35738356260913)) (node (lf 122060556427466) (lf 8191246158425383026700) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 11610988683) (lf 3309881) (lf 7969732118148251156512) (lf 11610988683)) (node (lf 3020251171) (lf 117656670666838) (lf 3020251171) (lf 3020251171)) (node (lf 98531217821735768226848774) (lf 9371864829330008408128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 778273) (lf 8117360104038119899150) (lf 778273) (lf 778273))) (node (node (lf 118208171548823) (lf 3514795) (lf 7231916400593078714404) (lf 118208171548823)) (node (lf 62126769446957) (lf 7896071241543333707806) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724082829) (lf 1144034160575987796) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 8191075026037589147668) (lf 811083) (lf 811083))) (node (node (lf 14832377997) (lf 86870479306782) (lf 7674692308155511570480) (lf 14832377997)) (node (lf 12953526441) (lf 1144008871808499756) (lf 12953526441) (lf 12953526441)) (node (lf 8855378520966094717072) (lf 5534689831825006821388) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974899) (lf 7010456384819777716246) (lf 974899) (lf 974899)))) (node (node (node (lf 335879) (lf 3244315) (lf 7231844337501482516506) (lf 335879)) (node (lf 11476983971) (lf 981890277923356679) (lf 8117459212916736180292) (lf 11476983971)) (node (lf 4362543153) (lf 139646433263670) (lf 4362543153) (lf 4362543153)) (node (lf 14832853197) (lf 5682272792713718054926) (lf 14832853197) (lf 14832853197))) (node (node (lf 13892837519) (lf 3359043) (lf 7969786161343779700768) (lf 13892837519)) (node (lf 26941055082509) (lf 131950455947364) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 8855419045659984740416) (lf 5436416071) (lf 5436416071)) (node (lf 59930430971973) (lf 7969876223440722624526) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 5972959257) (lf 3309929) (lf 8191201135623248773156) (lf 5972959257)) (node (lf 16174686353) (lf 1080950779504394270) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 1144031961553010774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 7231916391796985692180) (lf 8389501029) (lf 8389501029))) (node (node (lf 52229017165851) (lf 1144008871808172037) (lf 7969930285327948841008) (lf 52229017165851)) (node (lf 104466222637210) (lf 139646432886836) (lf 104466222637210) (lf 104466222637210)) (node (lf 51132995510293) (lf 6493947545257412608012) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040507) (lf 7674566193072293806102) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253509) (lf 3227941) (lf 6936804518712649908250) (lf 1253509)) (node (lf 1368103) (lf 112159246549068) (lf 8560262142076933308496) (lf 1368103)) (node (lf 869299194305118368) (lf 7600977394952135344186) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 69825364451407) (lf 6125012664882062114830) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 14026940559) (lf 3457357) (lf 8117414157129253093408) (lf 14026940559)) (node (lf 130303739076749) (lf 1144046255673950320) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335817) (lf 1144026463994544204) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 5682272796012252938260) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 32437673615371) (lf 3187075) (lf 8560081975002093977638) (lf 32437673615371)) (node (lf 3959840787) (lf 9372026940224896368670) (lf 3959840787) (lf 3959840787)) (node (lf 114912858267791) (lf 846753702403866636) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 7231970434992514236436) (lf 8523735119) (lf 8523735119))) (node (node (lf 52231030431759) (lf 139646432870407) (lf 8191210153817619808312) (lf 52231030431759)) (node (lf 11658900736126696767532) (lf 1144019866924613684) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 103367511432038389123694614) (lf 8560009903114404757516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523849793) (lf 8117315072439892623382) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 155655) (lf 1024065) (lf 7674638250666331865110) (lf 155655)) (node (lf 86441664369572064459407374) (lf 113258757996598) (lf 8191246182614638837816) (lf 86441664369572064459407374)) (node (lf 105565801365676) (lf 113258019799092) (lf 105565801365676) (lf 105565801365676)) (node (lf 122060287959238) (lf 6936723446222775697420) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 1646737) (lf 3211559) (lf 7674692296060883664922) (lf 1646737)) (node (lf 10847144912192706764806) (lf 112159246745676) (lf 8560280160873489334360) (lf 10847144912192706764806)) (node (lf 4765294659) (lf 927843784531230778) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418591) (lf 7231817309306648477710) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 14027071633) (lf 3457359) (lf 8117423164328507850784) (lf 14027071633)) (node (lf 8707709976289488486540) (lf 139647037456508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107537483) (lf 9371927886321861476428) (lf 6107537483) (lf 6107537483)) (node (lf 1071984270166769830) (lf 6789077440436839301140) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10404224882845061103626) (lf 3441021) (lf 8191183122324250886182) (lf 10404224882845061103626)) (node (lf 33538930286613) (lf 927836086473228332) (lf 33538930286613) (lf 33538930286613)) (node (lf 113813078204559) (lf 972859989528608790) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 8191201126827155750932) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1204363) (lf 3326217) (lf 8191201127926667378710) (lf 1204363)) (node (lf 122608365592731) (lf 981886979388424199) (lf 8560145037491505184828) (lf 122608365592731)) (node (lf 140200686117051) (lf 864793387331960886) (lf 140200686117051) (lf 140200686117051)) (node (lf 51133398278171) (lf 7231970430594467725324) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 10403045515) (lf 3424565) (lf 8191327230915257237530) (lf 10403045515)) (node (lf 11879653543) (lf 126452897726548) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943860034904068) (lf 9371981919621785370682) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144036915261587614) (lf 8117288046444081840142) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 83418980840614172431630340) (lf 3391835) (lf 8117540257918819696672) (lf 83418980840614172431630340)) (node (lf 16040386703) (lf 864777994169139230) (lf 16040386703) (lf 16040386703)) (node (lf 51132727140421) (lf 113258019979342) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257833) (lf 8117261028144852451348) (lf 15638257833) (lf 15638257833))) (node (node (lf 14832378011) (lf 864777998799732766) (lf 8191327237512327004198) (lf 14832378011)) (node (lf 93696104730989123407855654) (lf 864785693166534700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5436448785) (lf 999902478013808700) (lf 5436448785) (lf 5436448785)) (node (lf 132507057856689) (lf 8191327227616722354196) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 122887) (lf 3227925) (lf 8560226081394077073430) (lf 122887)) (node (lf 10805829785) (lf 927847085414924352) (lf 8560172060188781084734) (lf 10805829785)) (node (lf 4362592313) (lf 112158508154934) (lf 4362592313) (lf 4362592313)) (node (lf 1810525) (lf 8191345237617185357836) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 3506491) (lf 6936723457217891975200) (lf 1171471)) (node (lf 11611234467) (lf 119855827943514) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 963875879145603136) (lf 118211393151171) (lf 118211393151171)) (node (lf 6241787937) (lf 8191183109130111352846) (lf 6241787937) (lf 6241787937))) (node (node (lf 963857191877664902) (lf 3506533) (lf 8560081973902582349860) (lf 963857191877664902)) (node (lf 11216124826914660876304) (lf 9371810767442782191646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912724033677) (lf 131949717749844) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 7010501419716539875348) (lf 1958125) (lf 1958125))) (node (node (lf 14832607373) (lf 837764092583575559) (lf 7305766433879904206896) (lf 14832607373)) (node (lf 33539064422427) (lf 94566322307116) (lf 33539064422427) (lf 33539064422427)) (node (lf 6107603027) (lf 8559955859918876213260) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 8117261029244364079126) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598033) (lf 3490079) (lf 8560009910810986151962) (lf 598033)) (node (lf 55528894275619) (lf 1035933476472012864) (lf 8560262135479863541828) (lf 55528894275619)) (node (lf 106115691421873) (lf 139646433460278) (lf 106115691421873) (lf 106115691421873)) (node (lf 8523604059) (lf 6789077437138304417806) (lf 8523604059) (lf 8523604059))) (node (node (lf 3288473615) (lf 3293509) (lf 7010591498306157215776) (lf 3288473615)) (node (lf 90673421238057828838834188) (lf 139646903238756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 8855473088855513284672) (lf 7047028805) (lf 7047028805)) (node (lf 107598382910851810972958756) (lf 8191246159524894654478) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 14563877015) (lf 3506539) (lf 7969930278730879074340) (lf 14563877015)) (node (lf 132503030833297) (lf 9371909846634584522782) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232104501263) (lf 9372026973210245202010) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 8560081965106489327636) (lf 7315497005) (lf 7315497005))) (node (node (lf 52229017165839) (lf 3624304647) (lf 8191345257408394657840) (lf 52229017165839)) (node (lf 35738222026805) (lf 1080966172666970164) (lf 35738222026805) (lf 35738222026805)) (node (lf 1761367) (lf 8559982881516640485388) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 6493992586751244533782) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286731) (lf 3227907) (lf 6936804516513626652694) (lf 286731)) (node (lf 122606352326811) (lf 126452763508790) (lf 8191291218610912624696) (lf 122606352326811)) (node (lf 69823350956091) (lf 981902372551442484) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060220711062) (lf 7305703363693911605260) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 7379454317793767374980) (lf 3326247) (lf 7969849208440028119066) (lf 7379454317793767374980)) (node (lf 1384489) (lf 1144026464598868044) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 102261292957754) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099679) (lf 8117261024846317568014) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1812111379) (lf 3391829) (lf 7674728328156437577760) (lf 1812111379)) (node (lf 12819243179) (lf 7084324430306089467934) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 9371981929517390020684) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 7305586274501646270484) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12550660251) (lf 3359103) (lf 8117414160427787976742) (lf 12550660251)) (node (lf 11363446580124630417428) (lf 1144008871808237612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 131406606491791) (lf 846766896543399972) (lf 131406606491791) (lf 131406606491791)) (node (lf 2089199) (lf 8117423157731438084116) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1597587) (lf 3244301) (lf 8117423158830949711894) (lf 1597587)) (node (lf 122608365592719) (lf 102262903357445) (lf 7969885255928744820796) (lf 122608365592719)) (node (lf 12819325087) (lf 102261292744758) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 8117414146134136815628) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 13624369291) (lf 3424567) (lf 6125057710773940551712) (lf 13624369291)) (node (lf 12416524453) (lf 9060712532) (lf 12416524453) (lf 12416524453)) (node (lf 112163609419908) (lf 7600977398250670227520) (lf 112163609419908) (lf 112163609419908)) (node (lf 778333) (lf 7231862345302922264590) (lf 778333) (lf 778333))) (node (node (lf 47830836387863) (lf 3539291) (lf 8560280130087163756576) (lf 47830836387863)) (node (lf 1071953479747289230) (lf 7084387480700872769566) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344827939109294114947140) (lf 1080977168588996686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893027) (lf 6789122476433113088020) (lf 893027) (lf 893027))) (node (node (lf 12684845197) (lf 963857187447488519) (lf 6936804530807277813808) (lf 12684845197)) (node (lf 35737953558581) (lf 918828887621337132) (lf 35737953558581) (lf 35737953558581)) (node (lf 114912858316945) (lf 5903597691702104670220) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367919587504) (lf 8560289130689348747284) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1171591) (lf 3162391) (lf 8560280124589605617686) (lf 1171591)) (node (lf 12953329809) (lf 105562176651328) (lf 8117504245614475083838) (lf 12953329809)) (node (lf 35738222010417) (lf 8322187318) (lf 35738222010417) (lf 35738222010417)) (node (lf 51133398294605) (lf 5682263785514463297550) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9961593089371192508422) (lf 3277117) (lf 8191102054232423186464) (lf 9961593089371192508422)) (node (lf 1532075) (lf 119855693922394) (lf 1532075) (lf 1532075)) (node (lf 7896134315035445444742) (lf 1144019866924777536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 729121) (lf 7969840194643703595022) (lf 729121) (lf 729121))) (node (node (lf 2214797335) (lf 3424615) (lf 7674674287159932289060) (lf 2214797335)) (node (lf 12953460909) (lf 9371864810638310735902) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629957) (lf 981902374833176662) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958059) (lf 8560027921910960783380) (lf 1958059) (lf 1958059))) (node (node (lf 990895282853200012) (lf 94564711235589) (lf 8560145030894435418160) (lf 990895282853200012)) (node (lf 94905178124558541550600218) (lf 1080958476891324460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107586627) (lf 6936651388628737638412) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 6125039690877872898070) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 79791760605869320014184452) (lf 3244321) (lf 8191102050933888303130) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 105561438289927) (lf 8117504250012521594950) (lf 88255274378863047984037892)) (node (lf 106115691323553) (lf 7896071256936496496698) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376054815) (lf 7305586271203111387150) (lf 6376054815) (lf 6376054815))) (node (node (lf 5435957261) (lf 3227975) (lf 8117396142730743578656) (lf 5435957261)) (node (lf 103915460059277) (lf 126452897906790) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 9372026958916594040896) (lf 13490512069) (lf 13490512069)) (node (lf 61029942616103) (lf 8191291195521168441358) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 12416458905) (lf 3359091) (lf 8191327236412815376420) (lf 12416458905)) (node (lf 3691421747) (lf 981871588507598878) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465358) (lf 131949717749860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957301805228) (lf 7305739396888977145876) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 52228882915351) (lf 9060384820) (lf 7231970454783723536440) (lf 52228882915351)) (node (lf 68723570860085) (lf 927847081589604404) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232775720983) (lf 6936696424625011425292) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114710238) (lf 8191093041535610290198) (lf 17114710238) (lf 17114710238))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 8191183113528157863958) (lf 548899)) (node (lf 105014166282383) (lf 9060712502) (lf 8191345261806441168952) (lf 105014166282383)) (node (lf 34638576148511) (lf 119855089664052) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973385241) (lf 8191147079233580695564) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885787659) (lf 3522861) (lf 8191237158922709663770) (lf 2885787659)) (node (lf 7046766631) (lf 1080977167783411719) (lf 7046766631) (lf 7046766631)) (node (lf 55531042021443) (lf 963872583160873018) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699579599) (lf 6493974567954688507918) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 10403094675) (lf 3359063) (lf 8560172043696106668064) (lf 10403094675)) (node (lf 16040468647) (lf 9371720695450234617886) (lf 16040468647) (lf 16040468647)) (node (lf 13893198019) (lf 113258019848270) (lf 13893198019) (lf 13893198019)) (node (lf 108807456308923179341512744) (lf 8191029990041315360788) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14698111115) (lf 3473791) (lf 8117423167627042734118) (lf 14698111115)) (node (lf 34638441930775) (lf 1144008871808253996) (lf 34638441930775) (lf 34638441930775)) (node (lf 8781650092566125297806) (lf 846773493613166640) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 8191237155624174780436) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 172037) (lf 3162383) (lf 7969876227838769135638) (lf 172037)) (node (lf 8191210140627843104910) (lf 1144016568389681157) (lf 8117504244514963456060) (lf 8191210140627843104910)) (node (lf 1144019871287689374) (lf 927847081589604406) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 122610379350219) (lf 7969876222341210996748) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9887797105876965343236) (lf 3211577) (lf 7010501426313609642016) (lf 9887797105876965343236)) (node (lf 15637881001) (lf 139647037456468) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 918839883811356736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6376071201) (lf 7231916388498450808846) (lf 6376071201) (lf 6376071201))) (node (node (lf 84023517438318590189256710) (lf 3440993) (lf 8191102056431446442020) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 7527136360068471586846) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 1035947767908483156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007727) (lf 7674566191972782178324) (lf 1007727) (lf 1007727))) (node (node (lf 12684894357) (lf 86869740339205) (lf 8560118009296671146032) (lf 12684894357)) (node (lf 94298575369917379513745432) (lf 9371873825534146887724) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 132505178579089) (lf 8117206980551277395980) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085497268139327664) (lf 6493947550754970746902) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 57349) (lf 3293463) (lf 6789122479731647971354) (lf 57349)) (node (lf 87650737709102135901454371) (lf 963875882433953856) (lf 8191327250706466537534) (lf 87650737709102135901454371)) (node (lf 4362575921) (lf 119855089664054) (lf 4362575921) (lf 4362575921)) (node (lf 8389369941) (lf 6936642382528994508814) (lf 8389369941) (lf 8389369941))) (node (node (lf 13892722831) (lf 3350935) (lf 7231916398394055458848) (lf 13892722831)) (node (lf 1417261) (lf 1144034160575987719) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 963875881695756352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 7969849201842958352398) (lf 843875) (lf 843875))) (node (node (lf 3825410069) (lf 3211625) (lf 7674692301558441803812) (lf 3825410069)) (node (lf 16174686377) (lf 927828392979054622) (lf 16174686377) (lf 16174686377)) (node (lf 8707800064226900869260) (lf 1035945570361720918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 8191102047635353419796) (lf 7584194661) (lf 7584194661))) (node (node (lf 18144022454295) (lf 94566926483500) (lf 8560172052492199690288) (lf 18144022454295)) (node (lf 105016045559963) (lf 105557411676212) (lf 105016045559963) (lf 105016045559963)) (node (lf 51133264076869) (lf 8191029985643268849676) (lf 51133264076869) (lf 51133264076869)) (node (lf 15638143161) (lf 7010483406417541988374) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1384583) (lf 3457315) (lf 8117360110635189665818) (lf 1384583)) (node (lf 92370051022980) (lf 1144019866924613639) (lf 8560289158177139441734) (lf 92370051022980)) (node (lf 106115288670369) (lf 8855301948771138011194) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909938767) (lf 8191029986742780477454) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9731956877) (lf 3375437) (lf 7231970441589584003104) (lf 9731956877)) (node (lf 130304007577741) (lf 131950321827952) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 9371873843126332932172) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 8191345238716696985614) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1269787) (lf 3506547) (lf 6789194543922755797030) (lf 1269787)) (node (lf 3691405347) (lf 1035914784036143134) (lf 3691405347) (lf 3691405347)) (node (lf 114912858300559) (lf 9372026979807314968678) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 8191183112428646236180) (lf 7584211023) (lf 7584211023))) (node (node (lf 34636696838159) (lf 8926494772) (lf 8191201146618365050936) (lf 34636696838159)) (node (lf 68723839311917) (lf 105559827677236) (lf 68723839311917) (lf 68723839311917)) (node (lf 103367511432038939215151174) (lf 7969714092754625363980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203706269886) (lf 6936723451720333836310) (lf 140203706269886) (lf 140203706269886))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 7305757412386998288406) (lf 1335429)) (node (lf 105014032031895) (lf 864793392096739386) (lf 7674701321951836094524) (lf 105014032031895)) (node (lf 11732696719620923932702) (lf 126452159529012) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 119311374549144) (lf 7674674273965792755724) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 9597722763) (lf 3260721) (lf 8117504225823265783834) (lf 9597722763)) (node (lf 3825606697) (lf 1144027563506122759) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 9371927876426256826426) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530088654) (lf 7231844330904412749838) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 46732801122323) (lf 3490135) (lf 7969930276531855818784) (lf 46732801122323)) (node (lf 12819194023) (lf 1080950779504132126) (lf 12819194023) (lf 12819194023)) (node (lf 14698504331) (lf 9371909873022863589454) (lf 14698504331) (lf 14698504331)) (node (lf 16175145191) (lf 6493947549655459119124) (lf 16175145191) (lf 16175145191))) (node (node (lf 8043618172539877081226) (lf 774706000279355399) (lf 8191246172719034187814) (lf 8043618172539877081226)) (node (lf 30239992635415) (lf 9371783753541599313964) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465229) (lf 891816086956720188) (lf 5436465229) (lf 5436465229)) (node (lf 111225344864161882050265136) (lf 8117504222524730900500) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1220741) (lf 3293455) (lf 8191246163922941165590) (lf 1220741)) (node (lf 2214846489) (lf 918839882200645637) (lf 8191327249606954909756) (lf 2214846489)) (node (lf 35738356260897) (lf 105559827677238) (lf 35738356260897) (lf 35738356260897)) (node (lf 122060556427418) (lf 7969930265536739541004) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 11611021453) (lf 3359035) (lf 8117306070738196004896) (lf 11611021453)) (node (lf 3959791659) (lf 117656066375687) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768159698950) (lf 7896134310629814681664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6241853521) (lf 8191147080333092323342) (lf 6241853521) (lf 6241853521))) (node (node (lf 118208171532435) (lf 3375461) (lf 7674638258362913259556) (lf 118208171532435)) (node (lf 62125695672337) (lf 8043645194133278556190) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849541) (lf 8322318420) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 8560009907512451268628) (lf 811051) (lf 811051))) (node (node (lf 14832607393) (lf 1144001175697211422) (lf 7969840213335401267248) (lf 14832607393)) (node (lf 12953526425) (lf 963864886579478572) (lf 12953526425) (lf 12953526425)) (node (lf 1080978823360118928) (lf 5903624713299868942348) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811059) (lf 7231817313704694988822) (lf 811059) (lf 811059)))) (node (node (node (lf 598023) (lf 3277083) (lf 7674566195271317061658) (lf 598023)) (node (lf 93469629776035) (lf 981890280943468608) (lf 8560181070686570725444) (lf 93469629776035)) (node (lf 4362543137) (lf 126452159529014) (lf 4362543137) (lf 4362543137)) (node (lf 14832845004) (lf 5903633721598635327502) (lf 14832845004) (lf 14832845004))) (node (node (lf 7600770206283894702214) (lf 3457347) (lf 8117360113933724549152) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 8322318341) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 981890280205271104) (lf 5973286983) (lf 5973286983)) (node (lf 59930430971941) (lf 8117450176030667472910) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5973155865) (lf 3342697) (lf 8117423166527531106340) (lf 5973155865)) (node (lf 106114751766697) (lf 86869740781598) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 119855089746010) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 7305703368091958116372) (lf 7315693645) (lf 7315693645))) (node (node (lf 18144022421519) (lf 1144008872278605868) (lf 8117504237917893689392) (lf 18144022421519)) (node (lf 855787295844155546) (lf 864793387331960884) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12544200349672429731908) (lf 6789095450437302304780) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384581) (lf 3260709) (lf 8117396139432208695322) (lf 1384581)) (node (lf 56628540153895) (lf 1035940073541779532) (lf 8191345275000580702288) (lf 56628540153895)) (node (lf 869299194305052832) (lf 918836585276473402) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 52232909873183) (lf 6493947546356924235790) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 10805715085) (lf 3490125) (lf 8191201133424225517600) (lf 10805715085)) (node (lf 130304812884109) (lf 1144046255204073479) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638077641) (lf 963882478765523020) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 5903633724897170210836) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 50029859659787) (lf 3219847) (lf 6936804525309719674918) (lf 50029859659787)) (node (lf 33538661834789) (lf 1144001175227432990) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606508239) (lf 846754801915494414) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194343) (lf 7305757411287486660628) (lf 16175194343) (lf 16175194343))) (node (node (lf 86440483642843358226989070) (lf 139647037456436) (lf 7674728341350577111096) (lf 86440483642843358226989070)) (node (lf 106115557187757) (lf 927853678659469364) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610110881991) (lf 7231862344203410636812) (lf 122610110881991) (lf 122610110881991)) (node (lf 1040497) (lf 8191102048734865047574) (lf 1040497) (lf 1040497)))))) (node (node (node (node (node (lf 286727) (lf 925761) (lf 8117360108436166410262) (lf 286727)) (node (lf 88521357615255) (lf 9060384822) (lf 8560181064089500958776) (lf 88521357615255)) (node (lf 1564735) (lf 1144027563506122804) (lf 1564735) (lf 1564735)) (node (lf 122060287959190) (lf 8191102043237306908684) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 1384601) (lf 3227943) (lf 7969840201240773361690) (lf 1384601)) (node (lf 15503532199) (lf 1144026463994478597) (lf 8560289170271767347292) (lf 15503532199)) (node (lf 97322144410151951708749891) (lf 8855364999165921312826) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364353055) (lf 7305604285601620901902) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 14027202705) (lf 3490127) (lf 8191210140623480274976) (lf 14027202705)) (node (lf 8707709974640019669132) (lf 774706000816341022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 112158508351564) (lf 6107553867) (lf 6107553867)) (node (lf 127558852591782) (lf 6936651393026784149524) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 10404368998033136959498) (lf 3473789) (lf 8560118003799113007142) (lf 10404368998033136959498)) (node (lf 31339638464533) (lf 981879282806980652) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609439694991) (lf 846761398985261082) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911055) (lf 7231979442191768993812) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335435) (lf 3522827) (lf 8560136009401529499670) (lf 1335435)) (node (lf 105014031999119) (lf 981886982408585274) (lf 7969876248729490063420) (lf 105014031999119)) (node (lf 12953575583) (lf 927843783054671926) (lf 12953575583) (lf 12953575583)) (node (lf 52232909905947) (lf 7305757406889440149516) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 11476787339) (lf 3473717) (lf 8191345245313766752282) (lf 11476787339)) (node (lf 12416524455) (lf 8322187269) (lf 12416524455) (lf 12416524455)) (node (lf 918844288368394372) (lf 1080966173472718906) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9371950412022486253726) (lf 8191075022739054264334) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10182981059645284720644) (lf 3440987) (lf 8191327234213792120864) (lf 10182981059645284720644)) (node (lf 16040583311) (lf 981871586225602590) (lf 16040583311) (lf 16040583311)) (node (lf 44535388872717) (lf 1144027563506303054) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 6051252713483388846100) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403094669) (lf 864777994168942599) (lf 8191345251910836518950) (lf 10403094669)) (node (lf 93696104730989123407855638) (lf 8486367059599694495788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553901283135817486237712) (lf 1044938474623098940) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057660081) (lf 8560262109091584475156) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 188423) (lf 3277077) (lf 8117540252421261557782) (lf 188423)) (node (lf 10805829777) (lf 105558753935365) (lf 8191246185913173721150) (lf 10805829777)) (node (lf 35738356162593) (lf 1144026463994478646) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869909) (lf 8560280119092047478796) (lf 6241869909) (lf 6241869909))) (node (node (lf 43432789811215) (lf 3522875) (lf 7010510433512864399392) (lf 43432789811215)) (node (lf 12550774955) (lf 1035947770123173978) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 981890277923520576) (lf 127007486173379) (lf 127007486173379)) (node (lf 761889) (lf 8560117990604973473806) (lf 761889) (lf 761889))) (node (node (lf 963857191810515078) (lf 3539301) (lf 6936804524210208047140) (lf 963857191810515078)) (node (lf 11216124835161333628944) (lf 7600977379558972555294) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 130306960662733) (lf 1144046255204073556) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 7231862348601457147924) (lf 1941707) (lf 1941707))) (node (node (lf 846764701211852940) (lf 864785695381127212) (lf 7674701315354766327856) (lf 846764701211852940)) (node (lf 34638576115739) (lf 1144008871808630828) (lf 34638576115739) (lf 34638576115739)) (node (lf 5704933443) (lf 5903633720499123699724) (lf 5704933443) (lf 5704933443)) (node (lf 8523800631) (lf 8191048005539336503318) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335897) (lf 3522847) (lf 6936714446720102334490) (lf 335897)) (node (lf 55528894308389) (lf 1080969472745799744) (lf 8191345268403510935620) (lf 55528894308389)) (node (lf 106115691421857) (lf 7527136375461634375738) (lf 106115691421857) (lf 106115691421857)) (node (lf 6376087583) (lf 6936651389728249266190) (lf 6376087583) (lf 6376087583))) (node (node (lf 5435957263) (lf 3342661) (lf 7231952427191074488352) (lf 5435957263)) (node (lf 103915728511147) (lf 139647037456484) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973352521) (lf 1035933475733815360) (lf 5973352521) (lf 5973352521)) (node (lf 13134568224772871192612) (lf 8560181040999756775438) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 10805780629) (lf 3285391) (lf 8117504231320823922724) (lf 10805780629)) (node (lf 132504104607913) (lf 981871586896986142) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929465414) (lf 1144034160576266330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177933) (lf 6936804515414115024916) (lf 16175177933) (lf 16175177933))) (node (node (lf 52231030448159) (lf 102263507337268) (lf 8560280138883256778800) (lf 52231030448159)) (node (lf 35738222026797) (lf 102262903357492) (lf 35738222026797) (lf 35738222026797)) (node (lf 52232775721043) (lf 6125039685380314759180) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800687) (lf 6789140491931134230550) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 7674674279463350894614) (lf 548875)) (node (lf 88521357582479) (lf 131948911968263) (lf 8560226100085774745656) (lf 88521357582479)) (node (lf 35738356211743) (lf 117656066375732) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777753) (lf 7674638245168773726220) (lf 1777753) (lf 1777753))) (node (node (lf 1138699) (lf 3375405) (lf 8117423161029972967450) (lf 1138699)) (node (lf 2751782949) (lf 113258758045774) (lf 2751782949) (lf 2751782949)) (node (lf 111063963566275) (lf 102262903570490) (lf 111063963566275) (lf 111063963566275)) (node (lf 140202699612367) (lf 8191048001141289992206) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5570207763) (lf 3424597) (lf 7969876233336327274528) (lf 5570207763)) (node (lf 11879669903) (lf 8043555122140730982430) (lf 11879669903) (lf 11879669903)) (node (lf 13758980291) (lf 1080976069077368908) (lf 13758980291) (lf 13758980291)) (node (lf 57731273498697) (lf 7674521155976508391444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14698143899) (lf 3383707) (lf 8191201136722760400934) (lf 14698143899)) (node (lf 11363464594523139899412) (lf 837764092583657516) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8781650092566125297862) (lf 846766898154012708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958095) (lf 8191210134026410508308) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1597603) (lf 3260685) (lf 8191210135125922136086) (lf 1597603)) (node (lf 7010483411371519295630) (lf 102263507877946) (lf 8117459208518689669180) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 102262903357494) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 8191201122429109239820) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7453250302387237781643) (lf 3473719) (lf 6493992592248802672672) (lf 7453250302387237781643)) (node (lf 15637749925) (lf 139646433132549) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 918839882737614912) (lf 1630279) (lf 1630279)) (node (lf 6376103969) (lf 8191093037137563779086) (lf 6376103969) (lf 6376103969))) (node (node (lf 30238650327059) (lf 3318163) (lf 8560289137286418513952) (lf 30238650327059)) (node (lf 1071961176731369614) (lf 8855274911780210950174) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344237589254090412032012) (lf 9372026966613175435342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 6936696429023057936404) (lf 893003) (lf 893003))) (node (node (lf 14832328845) (lf 981871586225405959) (lf 7674674293757002055728) (lf 14832328845)) (node (lf 31339772813353) (lf 918828890305691692) (lf 31339772813353) (lf 31339772813353)) (node (lf 132505178595529) (lf 6493893502061884063756) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 5903651740395191353366) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1237127) (lf 3211543) (lf 8560289131788860375062) (lf 1237127)) (node (lf 864779649745617040) (lf 963875879145439237) (lf 8191291221909447508030) (lf 864779649745617040)) (node (lf 35738222010401) (lf 139646433132598) (lf 35738222010401) (lf 35738222010401)) (node (lf 68725718605909) (lf 5903624714399380570126) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9961593097067841052678) (lf 3309885) (lf 8560036935707285307424) (lf 9961593097067841052678)) (node (lf 1400971) (lf 119855089664007) (lf 1400971) (lf 1400971)) (node (lf 8486430125394151096454) (lf 963875880085143616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 663585) (lf 8117414147233648443406) (lf 663585) (lf 663585))) (node (node (lf 3825410071) (lf 3457383) (lf 8117396144929766834212) (lf 3825410071)) (node (lf 11879686289) (lf 7896134291938117009438) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 9371927891819419615318) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 6789149498030877360148) (lf 1663147) (lf 1663147))) (node (node (lf 990895282450497676) (lf 94564711235591) (lf 7305793455477668479024) (lf 990895282450497676)) (node (lf 94905178115550791936065562) (lf 9372026947921477763116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586579) (lf 7231799293808627335180) (lf 6107586579) (lf 6107586579)) (node (lf 1908953) (lf 6493974572352735019030) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1106053) (lf 3277089) (lf 6789194537325686030362) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 105562176979008) (lf 8117540278809540624454) (lf 88255274414891845003001860)) (node (lf 106115557171377) (lf 8043645209526441345082) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604047) (lf 7674521152677973508110) (lf 8523604047) (lf 8523604047))) (node (node (lf 3288604689) (lf 3260743) (lf 8191183119025716002848) (lf 3288604689)) (node (lf 97318390243469) (lf 1144040758115811430) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399367) (lf 1144019866925105216) (lf 14027399367) (lf 14027399367)) (node (lf 65427989127239) (lf 8560226076996030562318) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 14563942553) (lf 3391859) (lf 8191345250811324891172) (lf 14563942553)) (node (lf 3959857203) (lf 9371927861033094037534) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644899552838074382) (lf 1144046255204073572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7674674278363839266836) (lf 1957999) (lf 1957999))) (node (node (lf 34636696870927) (lf 6711312389) (lf 7674692312553558081592) (lf 34636696870927)) (node (lf 68723570860077) (lf 105558753935412) (lf 68723570860077) (lf 68723570860077)) (node (lf 48934106488855) (lf 7231844329804901122060) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114710206) (lf 8560027923010472411158) (lf 17114710206) (lf 17114710206))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8560117995003019984918) (lf 77978150488493595035746308)) (node (lf 122606352326799) (lf 139646903238710) (lf 8560280143281303289912) (lf 122606352326799)) (node (lf 69823216705591) (lf 1144034160575987764) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691760790363645214744) (lf 8560081960708442816524) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1812062219) (lf 3178801) (lf 7674737332057157451802) (lf 1812062219)) (node (lf 3288670245) (lf 113258758373454) (lf 3288670245) (lf 3288670245)) (node (lf 46734412161093) (lf 9371909862027747311674) (lf 46734412161093) (lf 46734412161093)) (node (lf 122609976598687) (lf 6789122473134578204686) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 10403111059) (lf 3408215) (lf 7969885240535582031904) (lf 10403111059)) (node (lf 12819243151) (lf 837756396002246686) (lf 12819243151) (lf 12819243151)) (node (lf 14698537163) (lf 8043744299713359953998) (lf 14698537163) (lf 14698537163)) (node (lf 13282128667113555558440) (lf 8559964871516177481748) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14698373275) (lf 3506559) (lf 8191210143922015158310) (lf 14698373275)) (node (lf 65425170178103) (lf 7084387488397454164012) (lf 65425170178103) (lf 65425170178103)) (node (lf 8781650092566125265038) (lf 846777891659677752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161841) (lf 8560172037099036901396) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 303109) (lf 3211535) (lf 8117450180428713984022) (lf 303109)) (node (lf 8191210140627843072142) (lf 1144016568860000314) (lf 8191291220809935880252) (lf 8191210140627843072142)) (node (lf 1581121) (lf 105558753935414) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 8117450174931155845132) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017446539126980612) (lf 3227961) (lf 7231862355198526914592) (lf 81000834017446539126980612)) (node (lf 8560118009301034123428) (lf 981902375571374166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 778321) (lf 7305703364793423233038) (lf 778321) (lf 778321))) (node (node (lf 84023517546404981246148614) (lf 3473761) (lf 6789194542823244169252) (lf 84023517546404981246148614)) (node (lf 62125695672361) (lf 7600923336363444011038) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724082885) (lf 1080983764853276756) (lf 114912724082885) (lf 114912724082885)) (node (lf 909387) (lf 7969714097152671875092) (lf 909387) (lf 909387))) (node (node (lf 14832378005) (lf 86870345089054) (lf 7231970450385677025328) (lf 14832378005)) (node (lf 11511056563710617518104) (lf 981879282807242796) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1080978823360118984) (lf 8190993956846249820172) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 974947) (lf 6789095455934860443670) (lf 974947) (lf 974947)))) (node (node (node (lf 139271) (lf 3326231) (lf 6936696432321592819738) (lf 139271)) (node (lf 11208532131) (lf 981890277923356677) (lf 8191345265104976052286) (lf 11208532131)) (node (lf 4362575905) (lf 1144034160575987766) (lf 4362575905) (lf 4362575905)) (node (lf 8389369933) (lf 8191020979543525720078) (lf 8389369933) (lf 8389369933))) (node (node (lf 113810124955787) (lf 3440961) (lf 7305703374689027883040) (lf 113810124955787)) (node (lf 26941055131661) (lf 1144034161180262490) (lf 26941055131661) (lf 26941055131661)) (node (lf 1646665) (lf 9371909865326282195008) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 8117423154432903200782) (lf 811075) (lf 811075))) (node (node (lf 5972893717) (lf 3228009) (lf 7969840206738331500580) (lf 5972893717)) (node (lf 12953460881) (lf 9371873817837565493278) (lf 12953460881) (lf 12953460881)) (node (lf 8707854109071898132620) (lf 1080981566635507798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 6789194534027151147028) (lf 7584194637) (lf 7584194637))) (node (node (lf 18144022454287) (lf 94566321848327) (lf 8191246178216592326704) (lf 18144022454287)) (node (lf 105015911211163) (lf 117653515976756) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133264076821) (lf 8559964867118130970636) (lf 51133264076821) (lf 51133264076821)) (node (lf 15571026104) (lf 7231844335302459260950) (lf 15571026104) (lf 15571026104)))) (node (node (node (lf 1646727) (lf 3178789) (lf 8191147086930162090010) (lf 1646727)) (node (lf 94569074278532) (lf 1144019867529101376) (lf 8117540284307098763344) (lf 94569074278532)) (node (lf 7121298999747529801888) (lf 864793391358541882) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825364451415) (lf 8559964868217642598414) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10805715087) (lf 3391821) (lf 7674692299359418548256) (lf 10805715087)) (node (lf 103915460010125) (lf 131950456045680) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 981896874993287244) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 8560280120191559106574) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 32437673615379) (lf 3252619) (lf 6936768496512700645414) (lf 32437673615379)) (node (lf 3691405331) (lf 9371981904228622581790) (lf 3691405331) (lf 3691405331)) (node (lf 122609573945543) (lf 1144040757646032998) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735143) (lf 8560117993903508357140) (lf 8523735143) (lf 8523735143))) (node (node (lf 52228882882575) (lf 139646432870405) (lf 7674701319752812838968) (lf 52228882882575)) (node (lf 68723570810925) (lf 1080969471201902644) (lf 68723570810925) (lf 68723570810925)) (node (lf 103367511432038939215151126) (lf 8117288045344570212364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523849841) (lf 7305658333195195957270) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 7674692293861860409366) (lf 1138823)) (node (lf 122606218076311) (lf 918836587625283642) (lf 7969849227131725791292) (lf 122606218076311)) (node (lf 11732696719620923899934) (lf 131949717749812) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1794139) (lf 8117396131735627300876) (lf 1794139) (lf 1794139))) (node (node (lf 10403029131) (lf 3309873) (lf 8191291202118238208026) (lf 10403029131)) (node (lf 7046832169) (lf 1144027564110495822) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 102262903701562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 7305631307199385174030) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 46732801155093) (lf 3211609) (lf 8117504229121800667168) (lf 46732801155093)) (node (lf 11476983951) (lf 86869740519454) (lf 11476983951) (lf 11476983951)) (node (lf 8043708269824413548682) (lf 8855419053356566134862) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 6789095454835348815892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10805797013) (lf 86870344515614) (lf 8117504232420335550502) (lf 10805797013)) (node (lf 34638307581975) (lf 7527136367765052981292) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843434573) (lf 936852083230507068) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 8191291198819703324692) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1351813) (lf 3326223) (lf 7969930271034297679894) (lf 1351813)) (node (lf 2214846481) (lf 918839886160166976) (lf 8191345264005464424508) (lf 2214846481)) (node (lf 4362592317) (lf 1080969471201902646) (lf 4362592317) (lf 4362592317)) (node (lf 999920078253801626) (lf 8117504218126684389388) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 13758505101) (lf 3391803) (lf 8191093047033168429088) (lf 13758505101)) (node (lf 3959775267) (lf 117656804884566) (lf 3959775267) (lf 3959775267)) (node (lf 118211393167559) (lf 8855365002464456196160) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 8560081961807954444302) (lf 761945) (lf 761945))) (node (node (lf 711652314142883974) (lf 3391845) (lf 7969786163542802956324) (lf 711652314142883974)) (node (lf 62126769446929) (lf 864777996585140254) (lf 62126769446929) (lf 62126769446929)) (node (lf 121509793849485) (lf 139646433263700) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007691) (lf 6125057704176870785044) (lf 1007691) (lf 1007691))) (node (node (lf 12684796045) (lf 1144001175831429150) (lf 8117414165925346115632) (lf 12684796045)) (node (lf 105565532782744) (lf 9371909854331165917228) (lf 105565532782744) (lf 105565532782744)) (node (lf 1080978823360086160) (lf 6493920523659648335884) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 679987) (lf 7305604289999667413014) (lf 679987) (lf 679987)))) (node (node (node (lf 204805) (lf 3359007) (lf 7969714100451206758426) (lf 204805)) (node (lf 1351717) (lf 105559827677189) (lf 8117504248913009967172) (lf 1351717)) (node (lf 4362477601) (lf 1144040757645852726) (lf 4362477601) (lf 4362477601)) (node (lf 1826911) (lf 6051207674188580175886) (lf 1826911) (lf 1826911))) (node (node (lf 1187857) (lf 3178821) (lf 8191147090228696973344) (lf 1187857)) (node (lf 33538124849165) (lf 8926494820) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 9371927879724791709760) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 8191237152325639897102) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10268893333) (lf 3359083) (lf 8191210142822503530532) (lf 10268893333)) (node (lf 132503030833321) (lf 1144001175227105310) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232238784583) (lf 1144034160576069722) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 7674638249566820237332) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636831121431) (lf 1144008871808172039) (lf 8191291214212866113584) (lf 34636831121431)) (node (lf 103366643761306) (lf 918836583665713204) (lf 103366643761306) (lf 103366643761306)) (node (lf 12544200349672429731860) (lf 7674539165976971395084) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007675) (lf 8117288050842128351254) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646725) (lf 3309861) (lf 8191183115727181119514) (lf 1646725)) (node (lf 10846928731713944436742) (lf 112158508154885) (lf 8560280156475442823248) (lf 10846928731713944436742)) (node (lf 869299194036617376) (lf 8855355991966666555450) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364451359) (lf 6789095451536813932558) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 11879456909) (lf 3359055) (lf 7231979448788838760480) (lf 11879456909)) (node (lf 6936768500368374268044) (lf 1144046255808168048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 9371909871923351961676) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 6051207677487115059220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 50031738740763) (lf 3375485) (lf 7674674288259443916838) (lf 50031738740763)) (node (lf 33538661834773) (lf 94561624293420) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609573945487) (lf 846758100450377748) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114734831) (lf 7674692292762348781588) (lf 17114734831) (lf 17114734831))) (node (node (lf 86441664369572614550798358) (lf 105562042269750) (lf 7969876246530466807864) (lf 86441664369572614550798358)) (node (lf 12953559227) (lf 1080976068271767604) (lf 12953559227) (lf 12953559227)) (node (lf 122610110881943) (lf 7674584201973245181964) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040449) (lf 6789194535126662774806) (lf 1040449) (lf 1040449)))))))
set_option maxRecDepth 524288 in
private def p37916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c3e053d7a7ae01b29f7d3ef14214ffe187831707c14ff603693d701714fee2008306a7f31dfc3f753f3931e22f41e453ef95be4fbc9f953f58efa1c0a9f7c9f500f601f403f8437075a0efc3eb861d27ea26dc9f793f78d324d7a9fac43700f601e401f804103a6090412790b121e21b7c87353f394d64fc63c183590f5925364a6897912054fbe3ff8b00a7db25ac4a153eb8ff227729f4c7f913f14f9e20d8c24a7cb1fe45a246f58eee1bd240fc977103e01b2484c90900d94f8e4a0897913094f860b1808ca7bf17f43008236909b25ec42653b582da4ed24b7c98312de1f029eed3bf172e0fb45c153bf87de0fdc5ee52e7a77e2142421c97d108520ae41592e706914f6e5c683ed17394f6603680b327af4eec40e53d58ff22bc29e9c10b02694f4633086630cca347268bcd171a9e19a46914d178cd619bc68b53cf80da207c4bb889b068d4f369e686470c9233e29e6cd030ca634e29e5c165027d4f261a383b7116e226a984d30910554f1e026805106594f16632840919dd4f0e3e187cb18c94f061b7837317b122b64bc88ac92e325e44b887c0906b25ec41a53bf92ee21b29ded3bd18ee105c62053bd881a1044617532f8f861ddc30486070cbe12bc3f4932f0de94eee4be882aa7731ffc63b53b782de4ed6081808ca767036c35053b18ffe29aa9d7c7f914e527061f783ed13814eb6082808ca757101c23f53a9905625f44274ac5808e213c09a4ac3958a2b0c04653a78ff220146714909903e25dc484487b92ee21ea9d2cae515ce02329d1c0fb01194e860b8808ca73f105c62c492b8f8a19dc2e4862d125624ec4628997079a1ce43f4436986d20d9c046539d86a24e6e3c1832ea733041412780890b7d4e5e0c6939588024a724afc78d12bd4e4e3ee837302fe4ab431692b7918e23644964923a56e248a9bdc7cd26f54e46081824e923325e448c538f9276241a9c6c10701194e2e46c88c6929f25ac4a7531d8fbe105c98e53898fbe0dcc20a83c8a70f132c3805385a57225fa9c1c7df08124c729c0c5c90cc218aa9bfc7df02fe199c31748ff931e23fa9bec0f901b94dee09883a8a6f312cc37a53778b56164a9bac50d0aa14dce27c808ca6e34da41ef536f830a4db6434885992f621629b5c86f1043208403653698e9e19029b3c86d116f25dc45b48bb925e22ea9b2c5c90bed4d8e3b387aaa6c31e0c3d8496392c61d0a9afc77f0fd94d763b4935b8a2e4d0a4c0c7830655205640a8980a6b30b3421083dca6af0b343a8535581b616529a0d34112314d4e217878d0fe94d3e3b5934ea6a30b1c200934f81820c129a6c98f12451fce3bf87f292731e0497b4817902e24e29a5c117028d4d2630885f6a68f10c43fa534583364cb29a1c7810ea14d064bc8992a67f146428a80308df31b5437c533d8f0e132c384533b8a1a4ca24afc42f0fdd206640c895f0e854ce61ac847ca66f205c495533581820c1a999c98312494cc6289850f006116f62de8924a65f4c844c9532d8d1a190a995c98711f725ac47d53298ed64bda993c5c50c9a18aa992c0db059a10b4197532387fe0f62990c979129925864b087429237253c4b5891aa63f1d0c494896b12c54c761b983c8a637170c2fa5319a632248a4c6c98d2633263c47a53178f361e548f453159246263c4bf53138f120a2a5c4c11302511fde5c48b8d0fee2e2a988c3b700da22e4410c96710414c3e24484cea61b00fc151825704e94c2e421930992fa21aa983c0e904854c16001800503094c0e27785790b754c0698090d105424382980c29d053e43c297fc03d02d2023297ec6fd09e64b9237fc6ff0ea14bee029848d0a1a133297cc5730b71448e97c911509c2448a885d10b2236136488a510b89be139488552f989d2139488645838b064be426984d10aee12242a852f989da13bc2a845838b06135297bc2c70ea14bd60b884ff25dd4bce3c3850d0ea142b685690cf051e4302856c295053642b2978c03b05f6152c06152e580a24b92977c051054e0232976c78d08694bae161876b25d314443a852e792fa2262972c28b005e1342971cb9d08422eaa970c4ef0aee16fa96fc05309e6023296ec7970f36448a96dc46f05e20daa43cc97d10f10076028801ca5b30a8c0288257051537766ee907b034238626eec1b90346377200ec28b003a023296bc00f0006000403684b5103623a64bd88e8a5ab1f643178923103225fc3f152d38fb222f44628819102e25fc495862f0e5e1f8a968c78d08521fba967c3bb077a0232966c7db0f8e106c3f452cb89fa0232964d2c90fc625fc40c88bd12da0f2439e87c0a5931cb439887c107924b1e4b8897911814b16040861ca58723f43a1881712c94b062e186110be94afe3c78598a57b186430252bba536190c28d84cea573263c45e52b7931e24c22dec815132116de2db80850b794ad62ce85030a614ace2628030a53f1b4c3af929ea56308cc18b8230a55f144432052a3a54635d2956c17f07a14aae09881fea5531a24953c5170c754a96344929aa5471fe46b952a1932222fe4c188bea53f09a4373529d858e0f7294dc5170c8525864c18960a5330dcc1e75297884e08d294ac7dd0b8a193c3155293891213b425452918fba05fc1e6528f902e265a946c6530bb9135624684d4a51719a428184b30acd4a26040808706d5) (ReplayFast.packedGroup 6 0x9c2142c0490509048e01a812292831f7c94c44b7809612da25cc04b097112d602584b4897b012c25e44bb809612ea37bc6d50ded23de4c188f6921b260c486493f930624fa438c98f10e1209e4c788269047263c4114915931e2452454c98f1151217e4c7885e901f259c407488992ce222243ec96710f920be4b3882e9277259c4ac489d92ce227241dc967107523be4b388ee901b25dc40648ed92ee255a471c97711c5221e4bb888690a325dc428484592ee211246cc97711d9026e46c809a912b236444a486791b2219a48ec93b1239244e49d891291fb24ec47e486592762192497c96b12c5121e4b5848684ab25ac12a490f92d625a2412c979104922964bc88a491e725e448748e792f2250246ac8d511cd238646a895c91bb235447948db925e256a469c92f11a5233e49788ce913f24bc44f488b925e222a43fc92f10fd202e4be880a91a325f447048c992fa2322404c97b1011220e4bd88d090eb25ec44147c192ea1f02439c9730f8121c64b687c08e8725943a1448791ba121a413c8db090d095643a8254904b21cc12a482390e2095204dc827013501b6412806c903b208c036481b903a01b2409c81b00d9005e4098016901f203c00b48119022005a406c80d002d202e4058016a87f126c3ae853301620c1c12f86e6918f231c46c943d93321fa2492c67f083205fc1e587bf0fb60f343a087bb0e721fa44c88983124a18ca1e4c7df07910f463ef83d087971f7c1e543cf8fbe0f3a3f1c7d90fc51fa63ed87e88c5f1f7431746338fba18ca315c7dd0c5518b63ee862c8c631f7431846e38da61b8a372c6d30dc91b9e36986e6a853014ca14542b80a650aaa13c04d284d4ebe3b493aea797013c9e5537d809a4df2506c5ab1419250e3b38942a6a31dac9a8539d85864e72989c05126252e2601e8b88a61f014c98753258f1e4c929a5c04f26954bf615492fca5e30404978428b80a20a2a268c05309a1133e02984ce899b014c26644d380a6134a26ac05309a9050602781408287013c0a14147809e051a0a2c04f0289037602680dc818700ec0614129807a04a209fc04f027d09ce01f827284f300fc13c4275807e09d213bc03f04ed129e02084a68957010425544a9808212a2256c041095950be026942ea84b1f64a1254178fb2505aa04c76928114a4e0209292a8770fbca1cc17f25a64a42404c809002d50de0548750a86b50d487b86c921f150d636786cd246550ce8bb91ad07324002a18d43121c6116c869543188ba117c8d6514b83a2072c04f80c2a2630eb44a4826922961bcc898528f8fb61dec2b687e9120f4a3c483542f81f615d4a13542d858603ec080832d25b20c0aa15c57128531234267542781520372a12c7dd0fbe326aa11c75f04d20b82a10c6730cca2db2a0bc7dd0fb6359a9f9c7810e3a4e1a9f5c6d30daa35a29f4c5030b3a15b29d7c36511794c8e22d845f21dd4be63e187c51aa9346e337866b1a35416e943916f0dbe499a577d1110dbe42f251bc66f0cca348206bc51901ae02ba50bc4f109ee123a506c7810a1a1652504cce7096633524f3d0bf1e760e1c87749e39d3a3f5c0f4905a938341847ef81e91d49250e3c085ab0f6122f63c085b10f6118963c087270b5e1eaa037ce9508b63a5a00ec94300de2bac4e0806f25a2250c97c8a3700f201f403d93f10e3a01fc00e83590f062bac38592d1275e0cac15c874f13ce285c31289e3082e4fa2312c6d30ec61f64134836f26461b8ca1084171282263c5068979117a25b43e18985079e1f043f181750c4a19143208a08942f1b4c3b187d9142e27e4577836d0f9609a437194211282263c4bc88bd12da261494c87c10fc605d431286450c822b4a9d7c7630f064b443ec8407275d4fa63b187d9275f279c9f49323857a09a41b793f328414be603792d128124fac4a14aeb859a10849914a378ff22b924f3c7f9146d270e29c92f8938300ec01f83e314c227044f383f7138529861b1830893d3055498849c78eb61b4c3ec893d114625fc373838f0bb61f8a037c06f15d627a2037d40912862bac53089c707ee09a4a0b840500de4ebaa10c6d3127a223c37182e10e160cd43d6406f807e01ec03c801b00de01f403f93f9283a27fc1df8433003a04fc899541795d6505c4af8a72a267451c7f483992265507e453889392d6224aa0ec7830e3a1c0c188940ca837141c94a53f58e3a4fd2a0bc7f9128550561738750a81f08940ce540d8e3a1df43d65225a81a4892482c96b1209503636f921aa7df00f401d801b003207440e3863703392bae4028942929309a4a0a4943a7de1c74575870b15be250c3c1940913aa503c1ac92d1160250344fa87770f861f6c3af86d30dc624f44c788bd1292505c37b827b06560ae41668a2f06de0fac1e48419049226daa0cc1bd0ab1250e9f7871d15d61c2c56f86d30f0650244ea875f281e0d649688b010f861ddc4fa82690dc624f44a1898f12d622f44a488a70dee09eca0b847d08fe0cac1f183ab059a0e2c9e08a2ea82f10845088a2f057a0fac98e540f95be50244ea93ef0e1629aca078a1113ea50563af86d307e20db41d686e328270e2ca08c94312d6229aa07d40913aa2b7ca06c26913e9502e15e83e72705502601d803f06a20b0c181540785c250164a089791121500e3a687b0a80344043649102a58f)) (q (ReplayFast.packedGroup 6 0x543e3ff87f919d554364be895f29ed25f64be8637291d0dc62e1887084c30dc4130838ea9ef53dc67655018b86177aa4bc161028925f64be895f292e540466d550b82425426421884ea92f25f40e994971ac5541e0f48e9aa9b7103ca6d54f9a9f21b42a82c36d2995540e14d8820aa031ffc6b254ff8eba35d2a7ec82f108d53ee1b783e5079553d628285329243208449054db82621f34a6d49219242185aa78c117028125f64be864529ea53c4a7d8ca702fe102c9bf862d0e821cdc28387b90f7e17241e88d2d1aae4e2c34a89990fd235e2a7dc97d29e2257c3ff8d78a9f3245449854f592fa1ffca7a54db875a0db41d34c87859a536a63fcc870b3a31faa7ac97d29ea53de4028d78a9eb25f44af94f502fe201465354f592fa30fc207892d271653c46538373079653ce1f28c1ea9e320144be54e98d9214b24bec97d19d653a43fc8ceca70f1e1c9c354ef8e820f42a76c7bb0fd125f60e9861f12f953ae1fe949aa9d330fc9688ceb12be31d4322841506e605fca5b83ed17ed539e39887e2a9cb0b0c18254e385860cbaa70c2c30ea1537607480b8a8db05fc1e7546984d20e2aa22c5c50c5935d624d86e692fb191461f897d16f2358c6ba8ca7082a0dcc0bf94451af251a431787410e6e25cc95092cca8d30dcc20a9468a65314149bf4d7592fa35d46b18c3f29ba35e43ee932916f125f64be946d288b35d4a2254a5913622dc1dc549792fa35d49a9946c92fb1fe46ba897d288a2dea4bec645187e4b444be8ca91a8e05fc2e289790e621d0496a83ed18414d963c3949692fb4b446a38c21187e0db43ec86450cba4d946ac897d1a5e4e4c99b8989298252945e753658b8a04c43e6861126ca245c999896f29bf1cec31554c18ec65302a6ec4250fe1536e1f081b107b153663bb94cb13264b32a6bc34d08f953563bd92cca9a71d843f154d18ec25152a67c131096617ea6bad2d11aea2de43fc8b7aa99b057c09f4d75a5a2505c6ba8d63187e35e4994d3291a8951a649693372716265c4b9873925994ca63228c1f0b8a1f1c1b6932928d218aa6bad2d11aea51b63fc8d6492fb25f461f54698e6e1ceca3492cca6531f1c493933712e2265c39992cc9aeb4b4435086a3282e30fc32e87f912fb19146a385c51aea32a420a897d12f22f3c15c8403265135d66a385c50c8a0ffc6ba946d0c5953061fb87e2a65303043b594c09aeb24a49f6892718420db4a6593291ae9532e36a87cb12e14ca6286878709964ca43808bcf0e1635bc3b194c984d21b8aa63c4151951531615e83ef2711530e060876b058653061a68304a05707540ec902aa6d74dac121547786e64dea2fbd4770bed52fe09887cd2693170c9a454bd8e9e0c12a5dc1310f9a4d92a5cc373079552de96983caa96b05940a254b38a1a1a7aa58c7ef0e9a0f62a57c78d0fdd52b604085c0a9571004a3054a9a092077477942f985f21d42a53c161027d52961a69350a9471444a4854a1857a0dbc1e7549f8f1e1d42a4ec3d50869526e16383d89213144432d86408b4f24242d3549987fe51b2a4bc4cb0b1d52563c287eca927108449254918ed603042ab5341a68217daa47c3ff26b152362578700a9174cdc3165489832e0f7aa43c19726e152163c48700a907065c1ff9370a9031224266547f83aa17daa3ec75d0c22170c329947b893651e62ee852d11f62442a3bc91d0f8151d63c284f109fe1c02a39c7230e0151c63089278a8df127446a806ca8db05d49ac546b8fb610641b787e928d325bc4c85467a66e1f02a2bc49b28ad519608b946382c604faa30c2c707bd517e15883be92a3141c2e4894b12a24ccc9c7891d0c6615bc0f485faa8bb222c13f545b865e0cc4165828aa8b317d448c8926924b0b341ec48c78832231c492512986de0f2a864d0c90de644a296dc75d25b5515e326937912b1515698a87e2a8a71d8c3f1528d893618442e1928ca8a3202c41b544f909a204aa26c0870c361cac3eb544b814a03721abc35706a60232a24c6490a0a258aa23c649277d511621487f0a8871e343f654418dc250ee2ee942d9226251261fcc3f18c61fe4630496d8b3a25b261fd2d1187e201463053fd920a24a29e9c5c90ca24efe282862aa6230a7498853b5855609e29c9c5c52703141c315436186c20d7404653798bba4cd64798926a65f00b409f489f822e04fa1a4c81d113e0d22993c2b30e554b6e24d86e0a5931d6c3f152bb8f161fb2481c903123217d22c8c74b0b214ab624484d0a5334cdc315528b9012204a4acc50512b129863ed932e931f00cc9fe49838fb24b224bec2bd287525ee1a7942c92f310549c9492b8fbe24aa4bbc7c926f1160e029858292eb014c95d49738fbe4ab24b6c779251525ae1fa93be92d3011c9e946f58daa1bd24b3c76914c1259615893b492c71f749c0495d82c60efa4adc76b266925663ee932692af03fc96d43cd8fbe0f32370c6d30dc1048601a812084db00dc136426f806e09ba135c03704d5128e01c84a2893f00e424f449d80721272250c039094102de01980b6816700cc05940b5806602d205cc033017104de0238136826b011c09a4139808e04e2099c0470265049601a81248193011406440cd808a0332065c0450195033e02280ce85030124140428380920a0a13fc04904fd049e01a8126894b00e42524271806e) (q (ReplayFast.packedGroup 6 0x5b06129827ead7f00e42708820ad7b13c4046566b812e59aab5dc1ef2cd55ae62c482172a595ade46e806cad5300acb5456b58a4202d2b59c7910b6d5976a96942f2cb95ac62bf96af81f603729ebc09301da4f5cb4e56ad91760ee2184c38707710bfe17f874906115aae04880652776210c05a8497024559860b79660ad530a2caa1d3130e01247e37e828a8c2f185caa1891ead4f04849858242ad4b122427684a6ad4715142dc56a182de5a7e27b861cad3b03b429380b4ad37084c0a25699812602d2b2cc6952cb15a5e26d84b4ad2b0ad4046563188521a92aa2c14b2a8a58c2b49c2a7077d5a463a38598ad1f038429385632a5d53c610394f0ad1b4b44352568b81220384065536784864d9c1db568989e21332b43c5f309695a1615792dead07044c0a149bd937e26f404656818036008404656738032007c0465551843e59ca419d3bb2aa1004e009800b0a5620cc05a567f8a5602d2b3ec04703aa4daab3dc4fb020a16e2245c48b094d59e627d85770bfa1332b0dc1e12c3559de3c38702aceb054caa540a38142028c3a856738bfe598ab38c4fb02ca17fc30e566f89f212a2af8c2a32be159b64368242acd715840655669818600a4253566783d2545aac2c0352b09599624286f3096d02de0488527016d598e0b294f0acc300ec07e808c9a6b152c69a565f8aea59762c08750acb7234447556598f161fd2b2bc50d2cab1e3c2c753cd8d2a4aea67bd655279a195432b8cf6acab192c9e656538b0a162c3a85651861e0c6c3a85563821a176cab1564f8bde04d2b26c1010a76028c061564b821a0e1c0905649810202242df87670b710ed614983b4ac8f13cc37e9428ac8b00bc01584a9011204a2b21c11727954b1604292c4ac830a3c129826eaa8f052c08581ed2a8d58fe2df85b92c7b1d9c2ac52cb820e4b2ab1dc4f52c7315042535637812e0322a92c0e32a4958d61c28155024158ce0a59631821604ca1dac393076958be1c493dcac5b211c091562b807e00ec183562981d2589e04980b291972114465555190865542b12c8530269588e49788c3079d58860708820ac3f20d4064561da572228ab0dc14d026958660698594a8831d7424d9440ac2f236c40e561589ea129ab09c4f5020215142e0561185160caaabbc1012aed583e986832aac1b04042dc560b8e4e1eaab04c2ad04e9581e36f838aac0b0d443d65603856a0efab00c92d27160f2aaffc4fd0f5257f608385beabf706540c98030abf31d143a4832eaa9f0594aa755f7891212a2afac5170b2957ce153828a9713057c5c455f184ae09caaf7c2d107b157b63b58306abd70414083847cabd338bc8ad82db2381579e3b385b501fa155a9b8c1970cb64dc2af2c7a70f421d42af1c04f009a08e2af0c8db1091577e0cd95dd87c2576e3a78642abb34b3c04687290fad575e24d95b6abab144431d55d3805609d2ae8c77d0e3a1eaaae7c2250d45534641d885ca7a74f4c32894d08f6b0da43d9c7b50e8a1eca4bbc6d512ed57360fa8e98ab970db43e68870ab9304c47f055c782c60512ae2c4cb0c09570e2818566868b02ccadf8344ab8303ac1a080b32b7f4eec44c55bd86760b82addc92f10e556e69f68928ab6f1b8429695b591fa2512ad9c2af04f156c627c84acab5f0af41e455ad88364aaaad5c16f2b53041412755a7832e24225dbd5a7176e192c5dc55a78c8e19545e055a58b6e170407d8598ab4716fc38e84d2ab4307a4a97559f870e09aaacec50d0f1e5382acdc4b5107f237441f559985960a243c4832aab2f00ac10794a6ab2b059430081408ab71d143a585548aa71c24395454f8ab61d1c2a9453f8a9e14fc3a8559385a20f7aac8c121076a22ee45d8848aac7136424281232ac61272ac7c6f30501563600180b4ab171bcc14084bb11ba2232ac4c03301da204aac3c543094d5616aa1881aab0713f42e095818f461e7c3a8459791ba215a2c8c5910b2d55fe0258047207955f63c287f490ef556443b4833893a2354419557b811602241df5579820e1702abbc5490b8155d608085beaae7556c2e055718266004413f556faac6048aab6c18f0c7955ae27984d2aad31e34ab3c4330fe955963a2874b0aad53863b594e0aac7235442554198e961d140dc9418aac3022c04185beaabf1c3424f555d8e8e1d3c180555b8a76152c3a8555990ea0a02aabc0f51a6955560858122aaa715ec26955518242002c059554f8c02050aaa6c5e50c39552e0868122aa9315dc30184ccaa8f25a4aa2c84f2a87210c0915541801602d2a9fd539024d54f6141953b90ea21daa9cc87f109154de1cc8253050554be048952eaa6b4eec41b55338242542409a5531810216e2066c091019954be065952f106d216e0888187026a214442d552fa77602d2a96c09d01ea0372a95c5170d22190a959c6070c0a04f49595529855609d2a93c36d075a0e2aa92c1dd029a545c088883910a204d29b9c04126e5548e5fc8ba907d631daa90cbe707ce2e2aa8fc3f107ca2e6a69ac09d0185334632a864b1a69324e6688c9307d23552a8ec5c90b8634e2a8dd23d24661ae487c5519822204caa8bc09701953d1e01a8039006e3d1aa8ac2910509544e0b6824eaa23175c091550d903a236c38d52ad89da4ab29eec25304d52e06177827292d74f744b583e907e62e024bec97d2a1a) (ReplayFast.packedGroup 6 0x4d3abf6c4f509595fae08d817503955f6624d97d8aa17042c0a5950aa89f513c09a57e982de093abf0c6472fc15f9e3c28700afcb13dc25652c3a5860cc2562c80b02962b12ab3c78d0d32559abf1c18d07b55f863319392afbf1c2c9c354578b8a515abeec25706055f6e2888556afb3261447985dcafaf261c24d88fb0a595f5636a87790a0e24babe0c6590c9e3412bd0c3732f811ef62e197a08e7b1cf43de83c8af83170cbe057d3901220a22f5c5eb12e15f4636f849eaf9f00ec01e81c8af9b193ca2257578c9e5d5abe5c49b06615f263c78594af8f10b41ee57c584be549abe1c1e91de95f063e68982af7f01440298708af7b1d3c18157bb9112214abdcc67d27255e662e29798af6f141429857b5807200cc29a57b3821a0482a85d50b02655ec601a80390bc15e8636a97a0a9f74adca7d542da85a1b9abd7c5d922495eb63af86e0af57177448987c0af531b543bc892ea9eb1934a7a57a78e820f32bd2c741079d3876254854e9c3738742928e1aae335c6490857a3aaae0722bd0c7c912e15e7e3c28702af3b0454094579b8fbe249c496897127161cf41e8577797120722bb3c4f7094d4846326976692a312cc4a88976a3ff47fcbbb9210af33141c3185797a25e3aa40fb8fe2af2b1d1c3a78306af271b4ca335791807e00ec17f578f8a1a155abc6c02d03395e2e59883e71625387e90585271c3d4ba63b392e8af1309a46b857638c9a5d8abc3d0dd1d76077480357858a0614cabc1c0ff01855e0686f905303da3f3a7ebc765125d3a7674e81f71fad5dfe7ee81f71d455df689585d7224d5dee74c8fd303ee43f28ffd2110bae176c8ff57799d4a3f7c0fb912aaeeb5dd481281e51ccd5dd60f081dd1da13b167629774aeef3dac2ea8f70aeeb43bc7e881f71d2d3b16762901503ca3992bb9cefd1e7607dc72757719bf236b40fb8dc6aedf47948f185d523a55db62e2867d0a0e18cabb5c1e51cc55da616683dcabb7576c1ef576389365d8cbb3c5c52ecd50fe9f688fb287d5d9e2828630aecb21c449e5763ab721b9abb0c7450e961542bafc4f709513b3e76790fb03ba408abaec1d521b9132602984c900615d36155974caeb71c346bb57599d7e15948ec532f81124cba908d2111ee6176490057578b8a18c2baac04f009a08daba9c10706d54df6195937d06655d469e5860cae9f1f742e2896eae9b03e41b5574b81b608d27b0d1e11ec217648e853558f1e4d52ba4c2cd085a0f82ba3c3632e8b1da43d85743989e10545af5741ae8210342048c4eae8332442088c28ae7f044c0a0573d8eb61b8ab9dd7392bf618f2b9cc51b0c755cde28880c10ed61562b9ac769058e0c02b11c7df2c455cce16187690ea157b627984cc92731da428b8938aa531dacaf6952906095cc6282865125a92eb63ae875f17595cbe0c78642ab5f0dbc1f595aeacfb0534b3e5573820255ca959c6972565298636a8a60ad57054cb555631845a58c230bc1570c2d5cb6277861cab4713bcad1559182aa56424a8c67d12a153663ed94d8ad77039cb5d55ad8d0a56b2ad0c0e12b415cae27a85b8918f19fc463544d81125132b90c3732e415c3626e970ca75b013c9d6564b82aa592ab35c0e72cd559962729664ac9f0544b2740b781ce02dab17c28f2c5d5ca60a98122aa5f0384a97558f852a563aacfc2992b3d543e3fe950e92fb197c4be48278dae209a412c6d91049095636c825490471b6441144878dae121ab8bc0ff2e2d5bfe27996feab0f13f4ac346fb89e61beab93c2af04e934d607a8d34ae4b13e4253491f8552247a9eec28f27b95c8e0b4812892ef1de44bb554989de5522066c0e1019953561558b80a987100ca6146878d0e53524b4c14b12d11bd63e186f492af0ac44ab561f81ca0d1cb0f8896a90313b4a40542b89de50aa987c4ed261d5c8615e841707913b160ee81e11d894cc6998819107bd5c7e1a894e4ae3b091c122808cae37144432d863eae334adc1e753a185624e82b8bc2ab05de0daab8ac2ab04e55c4e4b788ab07495c46277857709a55c3e10d944aae1b17a42af84b4ae17022c04282ef1702009c0615709808e054440f5707811602143c1836aae0b0a5436f825304d95c0e2778700ae030b3c1929436adff1bf426756fd81f615fc111944aadf71d1c2ca56f58f1e164aa88c10d02ae5442afbc15d103d002601c88e3103e002424e50278e9a1d3c2cc501babee406c272902709c65bd2b7cc5770bfa568ab7bc45f048557deafb901d09be409c26e96f58f9e4082b79c02309515bc62a284acaddf1d143a68300addb227443756c782d604a2965c1012d8d02b615992ca815702b40558750add704142e056e98a6e150c3a846fb8df615e426756e78a8a5a92afbc4d72bed02be16780aeadcb041c2dc563b891258eab71c57f2dc303ec2dc56df8f021434b6ec7670ea15b6e3b085050ca214b29d6c16127595b663c684330fdd5b5e3b3850d2ca22832198c5030a590ca6198874d065156b6ad6886713324b32b6ac71d0fad5b4e07b944aada31a2c31d56cf86b24e6ab66c641041a18eab65c68d0c7555160859544ad93082c10c863ead0f1384242855f2d0d55560a59554ad8f1514061558b81ba1574ac55677899a59dc26856c581225b12704c0e11c115b1607080b4a8bb517442a56978abe5a5ab61c4e51041)))) (q (q (ReplayFast.packedGroup 6 0x5cf2262c4c50b1d64ae92b81e31de9635621398d4b25356d4c5a55018c2254024a0c2bd12815b2e288865b2d95649e33394e8b24b19f4c8f57ebaf9a5fac2ef5923857a10641e659218bb23de2c8fd41b0c9e5152961c49b0eba194c961591d8f8e1fa2c8dc647288953b62e194ecb233063c48459178b8a126c32685e0b22b1da4b7787b0a44b48948a859138cb61542a76c6110bb924be3ed877b0a0624bc461899529da0f22961c59d25855d46ba88604a58f1f6c1b992c7263964462e186110bef1f7c1b981310f9a17da4a8c7c912a1643e32c92db27c61f8ab53c1532d4d643624d92db0f2a5b6ac85c78325d164263b39356b20f327ca2b8c80b20b1674281947ca9d3256449488fb0a0a126c3ae94e928ad585eb0b8718b2072564adc94feb05f196c954534f89e21342652c40306c64d3a651c363305d31ce65187f9100a32949688c72b20300940a058ff822e02940ce569589fa5a52c7ec517316d63ee349935eb1f31a6c95d58f7a58a537aa95c18f2a5563d621593f8b1e70cd43d8496f86da25bac78c16f011a13c427d8590a767163c9d98592b1df1d9c640557190a2221cab858ed81220322c75c23b31d65d54225845f239611748fd82b10ffe201436686cf24aa493c0b884fb020e0234ab48b00b1d7112c22f91cb08ba47ec15887ff04821b3436798eb24aa493c27d8107288626f2c75c44b08ba47ec0b898e98d9a4952c73c0ff06d5639628685ab0aa1638e3ee94490b92519a42ec80f10ba0612be3c2cd031a5f1ac34d4c107ee09a4c348984b1c3065c95258df99d24e1c66b549f859a527ac6ec5c90cea4e029e9c67527a5636e0859584b1b30fb41f48bfab11f0a3cc4757d189ca5f42b5dc0972d751a063e28680a947196ca5146f98f861be2bf1c4232fc55fd63b397f4a9931d7ca64558b852a562ac6bc403069a1202c63c249318d625e1a69896b1ab092423b54138ebe53241349412b1a71d9c3d658d182a65612c67c75d3169633632c97a0a9af100ca6b58cb851a0a02c64c18726da4c1ac63c4272671537e27d85b88e5b171432794df0fc61cb43978971124e4a52c36c36330d963161439882b18716ac2c758c18ebe4c7ac3ac76330e962fe1f58bd0a5db1fb497687f0b17b0aac24045f98096011c2fc58bb882a0f42c5cc655197161b69a7874d30d962d624d98b4b16f036c95f52c38a064b0ac5ac59d066162ce3298d12875309ec1d458b18856600ac57d34d2fc162b60c78230aa67042ca9958ab8cca358aa77c8bf266653bab02c7690f065812c54c7830f59629e3c08592b14b092421386972e95628e5d786531771628616e95c0ab7f56fc1a0589f8b42343aae1c59d2b855bb6b768242a9df53bc319589d84ae5c9a5fec74b0ab119ee2d18bfc8b7b622433d85bcb13704c45de5899aaae5e0c28c8594b12f0b0c180588d8f1e6232c4ac2c30f060d441955893a716266446293370b9219dc3f487370c6562463c1832cb11f094c43b826eb11b036c1965027884e409ac45cfd7118555e63c09578b1131dec33d87e88d031dec34087e8b10f0b0c19658858e8e1d2c3d658838f121c0ac40c1152d8d5eae369849b2f5561fe09e8118b02b6054bff587d86e60f42c33c02130cd61ee3b487acb0db1d9c201836330da1eb2c3cc4fd2c1961dec3983c8b0eb0fbca629873a70a1f8ac38c74b065961be9a58908b0db0d8c060934f12ce61ae1629726b0d322941c5586780e604a2c32c2b125fd618e262848ea04f1a5c06d9026b0c3020c068945aa9bf26144bf8971269a537aabcc5ab26c5409e3c7938709964afc81385910a1a0cbc27e83592af1539e45f881529ce0f22c2fc3290552516a31fc18f0c7d617627e85b8b0af063cc2b585b8d161812c2cc7810f613f5e3ef82bd0a063f5ac2bc4cb2b8a590c30658558e821cec9638972b0a710541b9817f2f3561463af8742b09f0d644a1584d86c6250ac25d405284561261b7838eb08f0cd41d5847eb08b09a4a649411071d610e9498550ac3b0dbc15e8269079e58741c75841883256ba9b0c35926c151fe342947eb07f1064c1f95af0e664b1ac1fc4190d0a1cf44c887e8b07b25c4493862aa66b177c99a862aab771f6c36a87772b7560de95c893c931705fc3279291118a4e2c99b898b306d60ee3f787f10f161a7ac1cc40306c611f2c1bc7e30e5e5d5a973c359065104e69738138b06b4aa40d292a4b0671d3418258318cb65752181c769060514760ca851d0c8560be3b48304afc70ffcbf146f98eee1be2b68c5112da15cde32d9736b05b4ae4a36582b81ee0372c14c1972955260e32c8982b04f4c34196581badb2606ac12c18f3031608ebff818f302958ae3a7851b0a3a58ac01858158e966052c10c68b26bd607e0cd9818b03b1a4cab4581bb0124bb4bff463f8a2e1a4431f58198d1a18f2c0bc63b0362190ac0ac68b0c85604eb68874b2ffd5cfe0af973eb0234cdc4ac580f8cf64e4ac06d33329bd1cf63ef88bf0e79283606d8a0ca5d71e0c97545bd8b7a4e029abc78326ad5cce3c19732b0175b5c4a158098d161fc2c03c78d25d5601634792bab0071a643f858018b6612a2bffc68b0fd91cf639e896ea68f1a649a357fd8d265fee0c7971aaf1f1d9c2d5978eaff34adca2257f79dae40b40ee9104afeb16acbf9c50d0aa95fc61a897ef8586) (q (ReplayFast.packedGroup 6 0x4a7a2b7c3ed30e60f2a26ac34d2f210d16ae98128830b121403688dd2a9a12d202ac0fb3405010e0228e7500923ff4191902f0626402402a80050006015c02c805d00b6135496c8fed068a0b54021902505fe10ec1a08007112e0e2442c8f15034e06cc7e38fe103b20f0c0c24043868a010c17e8dd505aa011473a80491ffa0c8c81783132012000c02d84032b82111c2208fe1202a05b4b49434580923ff426a92d91fda011473a83132012010c1a282db05b237548128d35038a06e4821904b0d8a3f821a2c345008a39d40248ffd0646010c3a289d10ffa1fd44ef434580923ff426a92d91fda011473a83132012010c3a3800300ae016c3c897330ece555c6ea82db068913560248ffd008a39d4189900900861d1cabf86fd209e1354b9987672be2555c7f68dd505b6273c36f96a520711356abf80491ffa1bf482780451cea0c8cabe86e9205e0c4c804879700ae017402d8a0f15fa10440ccc347113623b438c4043808a39d40248ffd2afe010c04280f901f6410c18f8323064a034406a902f0ea2591ca14904f0f5e55f40cc8c3f15fa106c4d84199b40a1e648044043808a39d40248ffd2afe0c7c1898323064a5c04b299009205e1d4406e9647209e1e5c3d6957f091a1404021899b152a681c2b784d5051255f4507803115fa105c51481992e9115be02280490096130cab38ae915fa1de42b75a07933612340219429099a0a1c144957d011a181c2648a0f15fa05bc20b8233033228a2d02c0451cea01241898ffcb40713bc2bd85baac4300cc0229620ab3f567ca9cd5392c956316c6299f2b40307bcb1b56bf81ce5afaaebc75d2bad67fe2369390b3fb019403188db0e2d67e6030806533f204d2cfdc48509695176a2e8132b3f3214c47784b4b3ef0434ac25309a61202e29b9c2b526e567d615a92feb3e715ec98759f185b65702c50c291314154ce0a59532b3df08643f759ed906a0332103c161022e081c09f58db8296636a42dc88b1079188e31185f310b557de26e95f697c30fbc3f14b8597c230141f78b84a9e30584a7859ebaa6a02cacf4cd03190205fc5a54cd199a235043238d60ad07057cb4159d7829e0e64ceb99e7876e222644488b8b3cb08a430459e3812603ac05959e190da22dc184c15505320c22cefc16d28bd677629480b8ae135c2441c59db841e093acecc049052a206acebc293073209faceac1592ddb03bcb768340b3a7103c2048b32b3a32004632470f8e1e4f3ace7c0932b8152de0bf86670c9652dace6c2bd30ed672e154828ab393038cce3d9870191668616d80912b81661e41a8869048562fe9ed8cab317e308a199c225066553dea7b998733415d4e1589752b38b664c6a4599d9ade667461059c3900a2c12cc3c805330d6706a6498372b5d66fe4ee89e1330966f69dd94dca7b74f6c1fb83ef17d1643e3ad990ea81350244ee59bb97a232ac1f38ceeb373020c043824eb3370584ccd45358a0e14d2cdbc103333566d632a865719f566ce31b86a2b363201453b59af990e1012cd6c6491acd5d6ebad8d70b35709a45e859a9870e5642cd3c64b0cae3412cd2c4ff0aa5668e1b783ed071566864008ceeb33f06941ef599d84d22f3accdc211049d66661c2838722b1665e27d85beb32b665436786cd24ed665689286c9223d62a61ad98a8b32733344018d46b3231d243a687acb31f03a4cc6c15304854e8e27d93a2b31742f486e82db1bed66263fc8cdcb30f201c6bc56fb8e8a5beacc2c7270e520232b48c7452d21660e93e8ef50ac249cac49c51731254dde3c08053009a14349bb59819466660440292d1143966063fc8a3ab2ff1e14bdf597d8f021d1c2b987aab2f713c427d858eb2f344bc3799118b2ef1c743805685807e5a12cbac4f12a9e180401684cc824b37c46e3954f1be90046092801104dd65ce02780530c1965c6a2880cab2df2d044028b78a6071ac48804a4994922934046457189de4c0c2dd85710ea165b61cc8282a99b044ca6656bd80a65af2cb5c50d0a8a12242c9596987fe4dc2cb3c6c92499633e32998ceb2cb194cbd559638aba19a42ce85b724f1658610e9642a7930a749e4595fa4523e0c2ec923ab2bb264445f8993114a265444993ed0ebe0af41b783eb2b5e09a4a64931d05c20e2cc97838f081a1b9c272829f13d15e9ebd392d4a8ef1054a3b595b9f9e116c7e8595983ae3b62c49c78b0b3119de33b85c9312653bc1e8899132af1ce43f457c98a1a5f22caac97b0b71654e1b79876b2a31f0c3f4594fab5e65369508680b29717144b845358cfa18ba297c5350e5e14babdbc7610ca25edaca4c98727da5322ca3c75d0ca21f8ac28c6d30fbe0af4c2859458d1660c2ca1c2af04e50b4616883e0b283075c760593f9e0e077472a593d8a1e6422764cec921e6077480c53979d820774806494d88464e5a2b7c6f9129a15ba9c2d385079d64ee35c924ab1873e042ed9226a5871b4c961553d8a1a630a003c2970682226c43d881f000e09aa9eec2532a7a4f729b1c77f26c564e60bf946d0f7e18b2319c5c902fe18cac9bc3ef1755644e2888767322564a63ae92db0ca664a2b8fc7692e3d64d62a881c50aa964ce29c87aaadcb1eacb7287acada71c2cabc420984125b4a691c6711a4564c63c0858eb0871d9c28680db0b56610cb7a592f85ca03ac170592d8532) (ReplayFast.packedGroup 6 0x63545a2867119856356339866f166d5f3e1a698d4937f013402997cf0b2226fc851c6a10a2e5bd24dfc9bf21465e463fc89baa1475f3c4df979132653bc68518ef103d2411ac99d2a9316f1fe45685791b16e5e44324864714f15e46be798b7137e0134029983700e601c4c999791049e1fe43fe936115ed64ce3fc8a84af23008c03b84a72f2264cc3fc8aacb267126c3fc8ae2b1b7075c73958b7af9e014c02698738a1a5bd2b61d8730c965b0ac39caa30caa2b424dfc9bf2f9e1e0457f984b90022c124dfc9bf009a014cbe785930a1a145c5468ad70c922ad4c938ae6b06f1d143a38592af9f5f3cc1b8b04b08b1d143a4832cb06f5f3c402880114ee2bfc9e3c78326c20d643a493c6af9f1fe43fe87ff14de2bdc9b087f90ffa2bdc5718a97004601dc3b384a7150a167455697af8ca6126c92f4fd980a601340278e5d0ac23f62bc8c04d009e4444ba1cedd03ba40dab98cdf7223e149c888570180a6013c30450339dd607748204dcf9b9e14a481956dd83c6077c73a46bd8d7a4482b61c64715595a5636386c32241591e8eb911908b24812adcc9592b724b6a9fed44927fa25b2b00c7670a1a4d5aae9d2d90e3a5814af8559f84a6567a2c6c58d0b0e1d42ae4c5ff296955fe23a93908beb1dec33785c90a0e16f42fa86bd0acd55363b389d527ea5034ae8871f06164becaf2550785ba678aa81d42f01ba16fc2dc80a70f065b72a2ac66f0cc62dbaa04c0192d294fbe07c80dd0a1a59426d5c4df1b554f860ea8134a7630554cf09306a65b1e9c3b644b5907623bc065800f09694c7e24284d909414c6e15695d32e454c6601980e1102549762bd80dca28750acaf24d3f803202b43d49288928f00643c784cb0e1262dc144933f027a183244ac0e92d311e4e27084e924b9148e01a80331b79004e69f82690ebe1b4c3ef836f057a0fac00994c913366114a099143127a251c0aa829d257222541e7992f05ca552c423889d105e5a646a485230f260d1a963d527189d004e1f582bd06de34fc134875f1566352498c94c1258e668c1c7931b054205541e788c327da224c94f992f05ca139400952c78ebe2acc98c94c10c8a1c2c1f582bd04d2229c9f68893253e0b841728491066a1e5c058852b1a8e33ec96387b3128616cc3a585b52c7d4c6e3af8d4915660fac15e836f04d22abccd1838f054205540868123108e4c6c46193ed11264a7cc9796c2a6370eac6a495af080e11146669743049211fc1ac88011a8d4c661f582bd06de09a43af8987130a25fc9f68893114a4ae494f82e1325e668c1c783cf09ca0a740aa99f6a58f0fac15e82690ebe229c45293ed1126261494f82e105ca530419a852b31a633ea926c76727e1450e1f582bd1336504c22099c09e87138c24e4db581ca03ac6da4f11843a51926d5c0372a0536160a881349aeb0b341954b0185fe0c1457dc25904e92bd600c804f27c12b960738561019d2b7e1ca963295a74934718852724852b3632794552ead1c7e3b3877d0b661c7c3d54abb83ba36aa554c74f0aa92a563c587ee9513078c0fa8fce95030e1c857401380265612539c5fd0c3929260bf85c90c9227e2517d8cf26325f82508c507263e5f824fad9332dc9148e1fb8761127a251c4738819112a26141728523298127563be997689ab0db44db403f8c9e1d84a2a895880332a2400c403d89361964558401d9e763e7c3658fa480332aa400c84371492524a00cca2f1422135400e89d5152a2b7c36980190f8e00f401f82bd13ea0fac13492c71576174c7a1401d94e6135456f83e300322a5457a801d0ece2a0424d8abb93aa27d4b909837253d135626a8aa8956353049f1929e955300643fc93b095374cdcc284a9580321fe45544a898ff20062539c7fd003129ae02398da94b31f1c9634a51893609a48b043e7857a0f9c1e44a4987fe29aa514d607253d2866086861693ff2a542ac49b78da625c24d5c2dd228526969bf87413271267e3b0973080ff07c40f48fe080fb3a9c0f68e5c80f7149cb62406f80de656c0f4905508b6414a03cd0b10712438a01dd0592a0e3f5200cc0190075010633695c8803301fc968807b00fa01e400c8a49100a2aa200cd2d10032257c50c8805145d006e0d892a480330f04968807b00f25b643c68019049e01fca2197ff0fde4fbc30e840707c6010403d801b027e26944db899f13561954bd049a5900a28445148aba80335b64968878d00f601e400d801912be510c3f7819d0cbe101c12793ef2f9e0f8c3228a51134a29644ff8a190b8a0dcc0bf89f894a32014b6c895f28864b4403d8079049e4fbc1f1878d0fde101c00d8019033a28bc56697cf0c8a26dc2e2865f02fe27e41b98a1093f3580431649dda2225ebc79c404180f6006c0a18a1913fe294451489a480772ac44fc8b0113ba2b945398ad304d21d8c1fb8ab100f601e401e803b007e010403f86550fc6261c9f6929f1aea2a2432d85110a9e3d2cb1f85d9305e18748b54a7393ba09a43b183f70076010432787e3130e25fc9f6934d1aea2a24bf08a9b2fea200457d49dda8122bec4ee84d5100629ca26ac40309a92bbe1ca8f1095d32bbc8964a958a1a16fa514c1310cda18446c29910941f12cc98d49d18ec667324e7c09101c267acc7649b1831e4cb24cdd4c907d6612a2b7c36f0cb21d842b747f58936))) (q (ReplayFast.packedGroup 6 0x3384b528a4094af1f9c9fa871d13aa0f444cb8a4f0f8e62243ff8cc12c02574c26384c11972129c3248ce12486457436f9258949f1ffc62047e78b7a0f443328997147a251463987e711631ffc67347e7859a1e0c2108359065630749868d692e6a2f24a6482690e164574c6986491a1516f62de877d0e3a265c33287e70fd21ffc3e38c4118b20d6462698d329d231123f3c5bd0fce1ffc38e88c52c0a22c45d495af17f122c69fa82870ef61ce43be95d30e3a27541e8866506b2634c3d996a51162312462c8c450aee2906324905a9163275438e87b309de4fd413d877d2f7e22c44628373074a4c741d583e32daa12040b78105011916f63328997147a231462e87c706e61fa43ff873919ce25cc52083c887a30f442de87f9189916f61e88665132e1ff451e861f0f8e62243fc85bd148f1fe43ff8cca8b7b16f46a24a4196ea1c7e1f198c68b7b19743b3871f148d0f4652087f90b7a0f443328997147a187c32e8767149e295c0bf871f318e2dd252bc665132e28f42de87f91482187c32e8a4f0ece0f440ba93590e3e31ca527c7670ffe1c7c6734a418ff216f41e889970c8a1ffc33287fd147a1f94951817519d62904653817f16f209245348af70b8a199439b877b0c5634b4493894701b6109c48c8d57045e1f14095934894834d6467545bd8ff216f456e86650c3e1ff44628a5f2a1e100c60f95af179916f63fc8665132e28f4462861f0b7a2904201865d14be1d9c38f8bc92b5e3072520c665132e28f43ff87f919ce187c579865c8b7b1fe44cb85bc87a319944cb861f07a2293c3fc8a570b7b187c32e86650ffa28f43f282cd249a4a8cb6f924d0cca28f42e286451a5229042de524d8c3e197456e8af38ece1c7a56ec3ff2a1d295e3fc8a5e8e3f1e244ea871d27ea1c7c52b4a5f932e28f4639865d0ffe1ff463b8a5f194d29a63f487c718c1295ea06957913ea0c2c37f4a4f949e1ff43fc87ff0b8a191430f8a570b7a1f1c32e8c611882297e38e924c94af0f4452787fd0ff2187c52b865d194e32249f9954c94af187c32e8a572926543a52bc767321214e4ae84a4f8cca265c51e83d118e6187c3f28a4f0ee61dec951865d0ff258046944a4f8cca28f43f487f914831f1c62e4a3d8eee65421e8c8c50c3e1f9451e87390ee61ddc3bd83d106de1fe43ff8a412546339c523c65d309e34a2520c61f0cba307c38e9579180928f632285c50cca265c4628a3d07c6187c3f487f90f761f1c3fe83d1057a197463097f1172528f64fc83cd0f76655a1bfc6d307120dfcbb286e6945b5a94bf286049447330c4f9c8051a6127be2d896188317028c06140d78316035a4e9c4fd0b812736287848e8f7f093412599848dcb28f41f183ff08061b949f189cd27c627bca608985114a1efcc248a228dcb100c1ff83e3006600dc01a8a2d13e6274c15e836f283e0f8c39887530eb22bcc9f88033006e00e43858add0ebe1b94a0282e4947b68645348a4714825e1432d8a3c9483295cd068a41149d291ed068a4f3436295c5348a41b42e297cd0a893d269a4f3452097e1148d5e16bc28a5eb43768345278a690ff2604c5385a0db41a68665348655148d6836d0d8a5eaf0b1d74d0a89450ff223f45389a0d2f0a6862d0dc03514d268544a289132a02291ad0cca57300a2902d0bc7f914e168363b09a0cb42b00dc01c875b0dcd684e08085bab42313d42dd5a0f855a0efa3dfc037006a1efa9f1c75b27c64b229a0c68502624d04d0754678fb21714a33941a914323844505a0f8d0a4b32d06c033007214143288532b09300dc01a83ed309156d6ada929eb4171714bd8541f871e507c17247bf91e62294bd887bf071d4f8e9f19a08af0b00cc01c9784b41300dc01c86e697bf68241f983e917bd682663383ed17d5174608785d10245681e4239624a7471f2425987790cea141c2e489030acd006600c93a2b30b0064cc2571d80325c72b5ec0192d791ed600c87b4b1e30064c7844c980321322b9dc0192e754eb600c93aca663006499853a180324e82afdc0192bf502b600c80acabb30064aec52b380324aca1abc01906ad452e00c914a86c300641b053b780324eda4b2c01912c90da600c8368a67f006499f52ef80324bba97ac01925e94b7e00c92de80630064018408d80320232967c019259d374e2938dd2b40b01cc1274dff85ba0b646ff5a0389b20612cfdc6d312dd4e3600c84fb271967de0a78132b2c71484cb159118cda6442396c7d90e59652e3ee994aabef012cafb59d78526675aca9c3ed32a519de3e28676af971d74be559278c8e649aa74c64729d136ae0258daa928f1a5c4a356bf808a5afa4cdc2bd13352f863b18be0b36f11b4cdb59d38822674ac2bc68930ad4f7614793dc92a31de44a854bb8cf252eab0ec3eb2c395d8e3ae9762ac4b052cb1259eb821a58d2abfc16d2afd497607d925cb39b1364cfd56c1851e5b02cbbc68b0c0d63f634898fcb1271a3cc4958ed81c263b2021c0470085656e3459972b27305a40b587d6ae6b0d8c1fe9734ab17137cac5547f8f8a51faaddc7c32b7558ae3a3962aab7b1d64ade56f989fa5be2b81c4fd2e0564ce00c84ff05664edab12c10b0241028608097832c9a0dac05095e4896b07dc0a5810b0be612d4b12578bb2665e2c5a15933b2660fa41fa8b0ab2672cb41f78b0cb1ab) (q (ReplayFast.packedGroup 6 0x39c6d65ab19be603847504db381d203c40718db2a38f46bc1ca91c6b537201cd4d4ebd83ba078475e5aaf82b2053478240f5809a03d40465aad80fe6922d55d0d90f2a43827afcf650f2a3d7ad54cb2d082e2d127aecf631ca215947ae5aa79d2a3f3c0fb90de9b5f03a40718daeb54b1484b625aa398e631a44bb8c6cb543201c63b5a9f9982339c4a88cdcb523201cd4849ff93fe1702d4ec45528616a6e4008b429e331e44d444efb890205bc126808c9c9b393478c81dd1df550de167943706595296a528340b3c7039475057258a8a5c927f7d9e31bae0b6c7f75a9980a613b40465a979d126a560ee8fc0b5270b6c05c5a91900229bad47c0451cd96a3607280eb1b596a2e0858136b513543ca7b5a8783ca07748275a8583ca077478a598783ba3752065d987019540c60ee81e3206156feadf80b8b507045c0a15a8182021702d3fc21d269569f63018146b3c7375ccf18fc89f431e6c7d059db82c203dcced5a7b82aa5ab409358e58ece6392d3cd3f106b257e2a84c9692a125552d3bc5212d49348e3338d22b4eb2f8c6b35455a8aa2d5a9ebc4e127ad46c636186b71f51461e1779782a2f745ec8d88297229d45ee14c829d228145d68bd9175053e0a448c35175a2f645d414a91b4a2f70a4c150829d22f569ce14a82a12185433e867829321e169c68778293219937ae6f382931bd545261c2838922910fe6227838507f169beaad80c2b4db0594b5e5a6b8a8e52b2d34c5ef2c9e165c25d59f9890a67e2424d7b307862124467c8cf07f1611e2e193418f8a4d02926c5c52499266e1b783eb1336611ca095a678f2e3f22d32c7971d21415e74c905703d23f4ad31cfbb20b207747414cbf997e07bc0ec81eb1cb932fe01d81d703aa39a203fc07d00fe07540ed8e74896b159425a407d997e01fc03e4cbf9cf23ebc0fb9062996f32dc2ce8cbeb4c30a4414e8ff2b4bf0554ac259efb3de1fb2ad0c5290ac25682d2ec8392d15696e32397f8a653192499454598b925164c6e5a5982da0414a0453158c9e5f3498a94528033013400c5a57890a2364471955f096d695612c8272b4a71584b5d883f096d69466f782db216d00460aa83870021693e02984f333e95a8e08084f52d45586e085961ab49b17bc0858616b49705bc30e54fb88164dfc0bf94fa80ff075c03f5a499cfa414c0ee8fb4a80b09a4a11940529fd691e8ae91f9070e3e329d9c78f2765533e2e187cd299d691609589c103aa07747465a43a21a14ac6f95a419c42149c9065169a2d20e1c9065a3f8d9e3e7ad1ec36f06e62f6a950d2a12e4168ee16d959eb473426c367905eb42f0dbcd0b5a3781f20232d1ac6cd0d9e459254ac6a1152a1a7abfcc66702fe5fe4a365a3380a20aa40465a3184f256cc1dd87d6b17b09e41dd98bcb0fb1a84112847aabd3089435055b5b19e126cada4e29857a61f26ffcdff1c51380eaf489ab93560b6416f8e14935726ac7014a2987d628a2d17c6cf0d9a49e27c2d22b1f0a176491e5411a8d2504494f4c7f8dbe2e9263dcc7f0b46168463d50a1b45e1e6c3cb90a0b45f41cc3ca90789c53455416d8e28b45b0b6c7155a2b81b657e2d14c79723bd353e13499508027302c5dd801319212d865b086730cda199c6a74b6196c22dbc3308b6496c319ac3328b60b44f1ff461f5a25807200dc0198dfcb447688c91b86bb21ed688e35b86cf21f96886af8827906a60caa9e8c70d338142d635d86b3220528a61b799c12b5e1c2c46188c10fae4fb445283ab14513476338866d1a392d3e5a78b570cd22d925a7c6730cde19ac5a74d17a7a2345a7c3cf910dbe3e1a798d0e5216a0e1c79855b786de1d7496d849b127a56dc95c874107915006a0086cd0d9e492a5a8c66f0cca19cc5a85a1f9f8e07747475a1d8116021c30e5a1b932628f2d0ccc3106da2fa2d0bc36d171d6856190942f0ea157d63c095f4978f45448f583871ef12f16ca58926974b2e945e387f917892e969688ba5100a2f12d06c081077d67fe38694c8b35348dc7cf838922d1655e7bc8f6707263d42ca8c5c50a0a126ca7f99032876251435888fd0a5950ee24d943b29fd52b604494acb25b16c41ad80d5311360dc3d842c9900a359a05dc0bb0592035ac2bc801184161264028cba97c7201466f4b87970e0fbc5f149b786de26dac1ec66b0cca35329b7c2d9089a0e0c5c1443d8222053421e83c326de090ac08c2b1055a0bfabc2c10d33515cd60859634ad3f1514253561981c2589aab8c03301d62082a45d85725491cde39b87333079517608881e9030d4e3e0cb95dca49b0f44332948aa4870f4433298109a530eaca344af3854264b256ec03502a603bc4094a69852255c441c80c900160034a2e4a5f82d65a7a52bc5ff04265cfa520c21933fd1f9e08885ed27c1033e2b180ce8f8306bc95445f587a224749c784b30be916f63e383d1266e19943ed86470b8a18ac39b873b0fd225bc4c843d18cca1f6c4cb87fd0ff20f442de87e90e66307c630836d0f8217146a245bd8f8e1ff43fc8c6107a30f4433287e50b7a1f9c520877d27ea1c744ea861f06b24fc4ae998d30f665a9452795f9084e10846408c9f0c92416c2bb86a2949f13bc2bd96e094831f9c3be93f50e3a27542de83d1132e199452787c731121ffc66095d3148231dc1888a569483634c3d98cb90aee) (ReplayFast.packedGroup 6 0x601467b8791258a6ae4b6c97e903920bcc7f28eeb223e3bbc84e4fe58f9e1e4e3cd91e685e7555c17e82c30b190b9e9629a1d2db21e4434f9aed0c6a1e4c968836b05e60b9c3c687508f275b64d7681bd0f2216dc9629a1d0f263f9406e92d10f1a00a4a5a87ef2d126c041919a9b0f2e3fbc3e7914db1b642827f7c791334a4b727f2d2d10f9e4b74d7c90a08f274b44b6c9ab535da06f43c885b7038a687496294b535fa03744af878d0052009c3f796892ece0c8ccd28dc31be64b74850879303aa1f4c2028275229a6a0c16a8fe5105a1e647f75aed8f225b6434f92c5343a6bd4d7690b925a20daad76d2d12db21a7cd7a87910b6e6bb43ea94b5039254b4d7f9afb3602117cc5c9032b60341ccd4d5affb56a6bf63cd9a48b5f7436488f90e908b662e2d76d6d90d3e6bd43c885b725ba42840e4952d35da6be675c8eef83ae6a6a75cceb90f2e3bbad76d52d0f2216dcd5a94b535e26bb2d7bc79b1d656bd696297e908ce1fbc3a58640a3cf1e548f35af3a3ba1e5c93f51f7a2ce47dc7ce5af183ae07543cd8e6eb5df1e6c7505a49b4926bb6d7681d703aa398ad76ce9503d23f3ad75c0f72fd169164af8404aebb401cbae90749d433f6c75081e920b9636e0ea9044a0676a6c4e0d033348a636c4e04ed383d63b4ad74c80114116aae392808ca5bb4b74d555ae7a14e07548255ae583be078c7335ae38caa191c5b65ae19fbe07d47525adfa13a07548205add8caa191c66e5101a2023f6c0f5905cb51f145c286865cb50f14a46e6568fb50e6a3c73b519fa082482c8cf8eeb14d3053c5344e139d76384c8e8968f23c96b6e04f80c295531d245545ad98a9e00a42545ac3a27a3d244009ac2b5af18dc32e5ad39fc644bc0f69064b1736b4cc5c8caeb5a7194c32b8ccab59f01dc039861c94d30e645345acbb59618dc34997e9038d6b2e0e881cf358f05bc106824ea35f011c8d75a8f83c23be2d41d1751fee207a819da451f8938fe8198e3eb4e70594d41559fab3e07840ea9076a82b0bcca0a4e3f9c7e273c77559e3856668da984d309260d671ecf199c6b3db0ba4c19c2f50ea152f63a394bcab1b1d14c194efdab1a3bf2bdecf17072a3dda17cc4f109a50bae17582f8af0b1dac2ab5673ace6110422c9106ace7472c22190deac470af4b114d6b8da61b546b542b7856e0cac12cc25904ed5846ce98b23081a2caa9f3c41927cd4946b4096730339481e9039250ab431e34196520f804e029cb085207a41e0e5482251c78b4630028a2c5a3188942063248cdca02f471c8024ec7a01a47ac1cf917c9c47481c90b8ec7202e4204ad08e22a0f31d1cbde4f65a28a3d9483c978523695e36845924f03e23b4a585cb0b07da2c4abacc03526cf054c9b5514d82a6453289ed13d21b145360ac9ad2941328246604f27aeb247a203cc0791e4e3cb41c18f2e9eff663498596749e933d248a68f7f070e45528fbc387241542e60e482f103953cd685c8f3495033cac54090d09e9345341c283831e9142e68748387217147be2d18cb8a3b305649b3514da29a3dbc1c491ee9c1f009cd654dc3806a00e40198dc29be7383c6f951af80966a3a77eda731dfa053c796467b8b4219ea818d0311ded44f68dd913d33da46ba007c52b001d383e0778e0e9be7383c07980eb1be542ae014978c9f933f240ea81db209d3f267e481e12155464e8ec90d0995b16842d18caca2133aa47f181f5221145fe2fe87088f27136c3c95171b58e0a6415091709ff33fe48fb90290732464a7fcd17f201e0e4c7fc517f872a0e7c8bf5a63a06e413436f8feaa3070e541cf9182a1870e541cf90c28077698c01d5acb80560672065c09701956b2614e82911e9d3a46d438e90b5872fe419d8b8a9f7b011cd644e859d0a07747de5aaf83ca396acf1dacf23de114c8d759c7a1b243a422690f6a12f16542c8851509a13fde0238ff6a07740ec0ea9096997f21ac121403b807632fc73c81f51f5d59fe1c98fccab3f3ed40ed90089fe307540ef81e121213f967da8fff1e063f94acf8ff0ab1b054cd574139829a04e412150b1852e0a7485851d581e6678a007c00923aa003aa37c09103ba671a007c039103e20b4295967f001e51ba8eccde921aa3f3c87090dd35863a54019814f09ca6b2a8eac82d2b19473e8e791d509b247628e7c4e509be473ad6ac0df0b82383a055c0ab00616b4e7ab87991eed6b4614c838734f56b3e227845923756b36227838317d62fd45fc86df0cae497acf6c44f070625ac5fc5319b3da4c62d65c81f012220b4b3f4ff7809601247fb5ac9809201147305ac7a29e0a6c90b4abb83aa2aead61c047358542ce02882a501193f9ed638fe70712403203cc079070a0e1c8594f4d9e9a3ddc14d8f409e9b0a641508f4cb58f0e141c38fe8b58b01147395073a1b241cc0ea9004a00707bc0f49002b45f1ae436591e29c9f1aecd174e4d9c9e3932d61c0451cb93f0e7e181df21196b060ee9004b57f07a48055a7382aa054c0a58fd0a19f69cc8675abd89c21282d1bc04d346d6aee6f987951bf5393e72781d703aa392a727cefd03d2393ad31ccbf34c6078c0ef8e5ab57313ec2e0462383da188ad5bc79520156ac675c87951d7d383ed5880e901e2383ad58cde901da43626d7cdaf1d2a03846f44db39b666accd585ab58b4616845a35ab381da))))) (q (q (q (ReplayFast.packedGroup 6 0x41e63b590790ab15dae331866f19bd413e81e904f0de63ff2a2ec09728b93fee1ca83931ff512d626f84b4ae6347943cb9286ad1f60f46b35259a4b21e5c8e453178ffa612a940d31734524a02b3bc8012ce71ff45be50d181c603bc75d4e399c7249f4722852724cd42c685890af05324342b38c48b2d4a4afa8fed0ef089a43f2765d673236647ec22390ee9c373b2cb9845299c3614a429591fc9c7359c471c85251c8159c6294852b24c1558e3a287490655476689790df0f324482765cecb34850d3e1a780f101de477a1a7d0df01e644821a5c34f069602328e6d1d7236641dc8f28f6323a60554ab14eed81e2038c77651b5831a065c350500b872a47627a5cf831ee60e0c7a549e9806a27a27b2cf65239a46d41ca900aaa47548cd7381db03c23f12a91d0611fbe07b489554b392d6548a91ad235198151d677b925903de42a22ddc4fb0b753bae775926ca8631514d0851a98fc246a437052e1820a665a93fc80726d548d664483e51809485e2a485b6a28b6a748a2520ba25e3aa42b2911aa3bb3af43cb968f2f2d3f267e49ad2a387699c7da45bb81f616ea8d4c93d25720f2a8cfc5c513f146460b8861ca2cf15040e84ebd9d7a6a9a6d7d1911b5d40262828acc9d7b3af4bb59008a28b467ca18513d8f2216dc7424eeb8aca3baa748c07f00fa6ab43cb8e90a00b567cbc0409f813e510a7a4c4fb0a9d0b9e870900b03ba3afa04fc09f31020b9a765c5290a4a37ba75ccecb03ba407a711ce23200938fe3ca879b23850dae58c8b0d06d60fdc5a1409fa5a2027a6ffc801163d027e3c8809f258a665c3c59ab90a1a4b844af94e10fde101c3e788072fce200475091dd1751027e3e7809e8fd720045fc409fa5a20b9c6ff81af343a027c6ff94750f220304c738fee813f0b9c6ff9475035a4b140d79adb295e1fac04f86390fa638fc18698329c7f4b743c996713171027ea3a8dff295e5f9417381ad035e027caa88e8519ee461c18887d3228a48d4905916724fe6b3488f4dffadb251d417395511c7e4534a5987eb343a3ae40e886370d3e257c85587d31bfe0c5c96e959d04f21b3cd614dff8fa6164c27892932cee1554188930d0ed646a489e8f49338e37fc5c151a9a5ba6a6c3cd9ab10f2a07748054eb983620f54bc284049c7f4b1471f9acb1c7e51d432e81d09c7f52bc3f582e707aa38fc31c8405282a0b9ca3a8e3f0d1e18dcb6c92c5289655443c998b925ba1b1496e8eb908be6b04d4d4e3fa95e0b9c1ea94752aa206c43e984051d0a33dc16a83170622451471f911ea28b20043ca9145242e46a41cc904cb077020c1df567188ae50c2a59d83b0fde18dcab2547585ce4b149689ac6a3cf153c7afc4a9005a5b1a3b6c03b08ca1db21b5cb39167a2d0cc8f8b3685cf0b9c3c89a1d258a3d7c27d9671332e1874d2598f9300a15fc0b591e725a21e44b09854901820dacd4d8e4d349227044f18bb70bb60cec9e8cccb0c96331a8f3d2d10f224b147af999731f26014c1d84fb0c3a05acd2581c705ce14343c581c90a8e1d441e9959d08093d7e9688f5ea29b1444a594b07963e2c1c1f78b169ebf0b9c4849a1d258a1e44173914d01820dac3c687ef2db252d4bf48f5f0d3d4536b6c82e7258a5fa49e8865b0d3e1e343f794b5343a1e448a68f5f9ebe162419199a523cd45363c687ef229a5674c03869e997f22549dd8807197d4f462a78a5f039147766738ce127a22fe28c8c0ef351940ee81d81caa15b1dac182503b839203042024bfd8e8a2ff2750c80118ed3a268ee90ad01ca3baa173d2d105cd39be7508e6f03ae6a52737ce8903aa39ba819c29323213b4e8198ed31cdd40ce0f781e920510bced5a87950f366afc75f42e7adb21e44d0e92c505e60dac161878d2fd20b9ca3a816b0c3a13fc17396d9258a5fa41799a1d0f220dac3c682c3296a51d40b596bd0fde0c4418b9ab92f3e40cc3479a9b31b64214750845735d240eac6dc7950d9e5d9e754906503d23f8a819c65d206551d60e581c70cba0bd431a875085e71e449629ab92db25fa4179816b2e7e187427f91e7a08a6a6a179c2e72db20bcc3478791258a6ae4bf49acb2a5a52d47af42f38f224b14d5c97e90cba33dc0e5973f05e53a1632e8e8485e70bccd4d519f88ae11448685081a10232e28a6c42906d5421680f8ecb03d2421284ed0070f36427482081e91dd5401e75d900703d241d2856d19f23b9411696e90a103aa4114839c79b356d411696e90730f2e45327d0d52d1ebf1db4d4d4e238f2e411255dc5872ca119ee23397e887673d7c3cb8fa085cf0b9c0e191e702d6297cd679a1d258a18749c696bd09ae51d427f81b5037e04a45c4802b04ea5b644af92d10f1a1014a2f82d520660a2c3f783170d1e6a6c4e089e331720ecc2928abb1d410ece1208db31f7a42b4d5d8ea1131e1e5433d83b31c4540ce67b983b062e40ca55dc5250a562aec6e84cb597d632d463399c1173d479e17391e702d65d7627d861ca3cf0b9c0b5861d09fe06d47f7c7931fcb1b1c96e4eef853a4daa742ccf70f271e4cd7949e393c63a140eb81d51cd51db6d249afd35de6bc4d4b42f3aeba1e6cd6f911e85cf5b6496282e7300a60ec1798465062e5fa4a5a865d19ee40ca179c2e7300a19743c892c52db20b9cc02983b0f160bcc233840303921db40c542f385ce) (ReplayFast.packedGroup 6 0x391c42688692ded37266e487971bad348e2f29017029a348c7f28f1d1e4625a2691c14d0f221794835845f28de59dc6919a64a0d705340888e47109e21349dd88692c520cec1215017830a1e448e18f17197e14842db8fefa54a197278bc1531e061e5c78b4e23a0e6388a7f2c14d1ecb044409a8f23909a21a4769c8070485377e434886b109a4eec6ef88951f8225a47914ddf9bbe3744742c1111c8d384e9ef85909a474f34bc247938afe5e120c2c7cf03090bce3fe88011a2506167f78d23030a186470987931da60bcc2ff860125021f4c23f81b903460934850863d16b23a140f881f335b2595c06e9af72f193b4e6918fef036a11c63e9847e85e7348c0c287931fde0bcc2388fe485e7348c2018437030a186c30c8e1308fe06e40d1824d21423d94c0492a9255e1904a1382f31da659da7b2c7931d0a5b0cab2854f011a1fbcbaf828d005e09dc88490170f2a1e6c7b25017a40e1e5c80b4fef8f9e348c23381851fdd411696e90a1208a076c2ff9280a09b06b48558e1ca063427c0ec924ea00f5dd4bbd500381da67727dac41327cd3c960759a929def191c926407f82ea01fa759c7dd2fa934763398d1c9d2368f4d0c49ef8f0227ba3e0c7c12549033e07380ce8fcf056c3f34e7d8f0664b2731c4032f9d391e0a693e09c631ab4b4a428f851e54da6f0c21b31fd36ae0a59a8a951303bc8ea4a8181e26aca4ffc4f52d3d26963c0953c8fef0ab413946f782c266da28ac51530c5001e01b80068c1b199c4d242e7880661b215bc74f26610616691861b0c32384c3c882e725524f340c2804f0bfe183407d801935724b3c1ff8403171263fcb3b86f70372119c15b89ff34660abc3fb9075239207cc8f247f795022a240f98f251bc241f483582db070e1fda544ce31348e457416d87f69503429c7d492151c8a469cd1d916e93ff4964b9881f321521e5c83a42b78c32013c07d92cf0f9e4aa4c7f8b890f2203ecd5c85210c3600642c086010bfe0adc4ff99c70a861ab48e649ff976e1e5c356917305b6392215bc2a3056d1bde2c086f68c1b061430085ff05ce186470987910c1a5bac2868599209a5062306ce130c320b9c0c286010bfe2e24b21879103926a0429d92be830b0b9c0c2857f0af618323b8d02d211e07b492b46f788fe07242a59a14830b348c20183ff05ce4f3430d86191c260f8cb3b818508e206e408281a308ce1bdc8038797150251d237bd3cd255218643e7938719a2442437b8771200641bc7da839520e11dc67598e6303d639f237bc7cb0ee24aa45db93cd0f221e5c3c783292bf20cbc13d89ff05721bdc248984b12964c8432f88bf127e264c9c497ad259a3282540da33065106167098d2305ce4f34b3b8437030a27040d481ad1b5e2a0477e87cf1ded2a063ea8463151106167098d2305ce4aa49e6967708060ffc3c88cf70b5a0614b0981bf035a278c72685db0ffa004a0c2cd230c324aa4b6192cf0c3602341468403176e384c2ae93cd2cee0ffc3e78a81035242ac707975f04ee40c46e18efd1b5e17f48d786c7232669448858797030a446a540da490f2e1b1cbb342e79a4610dc30c8e130f2216dcbc295752ac24b8474896d130664abc2fe85ff0352100c3e787d304f259dc77e8daf1c8e0b9c84e8f2b215e435c7e78a811b56681a84ed09d10021b1c3fe91412f12308a723cdaf0f2e391c36393011bf63aa4cd090c0a2131ff4ce8509d90021ff45e84e919a464b44748507983c20794739504da79600b4baf4ef7af0e391e3cb8ef71c8e44b4a37904c9d23384c35187912f0a4b8483c81a9299a1f3c7489676a0f31f3c70987910c3255d497081c92c861e449708e130d465e14818d1dd2ced3aeec95912a95134964818879715123aea818d03122112d66d718b590c962d72691da671a4606fc30c8d2320f21f3c8f38e84a0f318643c899ef0f223c649e695610b6e348c30c8f5f2d8e00ac13a907934893e860ed81e51d19348e7d08d23037260643e7879331b64b727d0cd23035a384cc0c8d230bfe06e478c93cd1f41348ed33909d303244f25a8d45516a2348aa2acb5128a9427684e96d11e314276c0c9565213a17fc3f68f18a13b60647099a4303466bacd4d9a292139690ec0c87cf1fdd606630c879133de1e44c0c95333486699ec098f18b4871e44ab08e130c3656a40e49a4312be3c62d21ce0f2156101413a975f20f168a6403880135ba332acf7d5332ae9671e2c080192cbe685418f82b6b34b4abc35158db8d5e4a02709c7d31c2560ce95495d50b6d60662db9533a79a3c62709ce13037254ca45bc8b7076d54ceab397971e313a2602580451dc5384e7448e133066606489ec7cf1d09384e7448e130a9e13dc7af4e899c263a240da97969d13384c3c88b891d12036cbc24e89b066384c0da82310d323c62709ce1301b6669470993cd306654ccce381c89c27384cc1981c9042a0924c6d4e13b34a60ccc0c81d30c32186ccf7913d19ee0724124824734663c6434c98030422612c744879b1c2567becd298332aca0724cf79a28b34b60cccd281c9279a68a61248f18b38f119c78c59a58f224b840e455338d2e16443008238a3ef47dc7ce95332081639e11785ff0469636ec018f18b067559cc198f18b0974a4c306583383465e5e213847ea3274c048c9578581f6665abc0c6471acd)) (q (ReplayFast.packedGroup 6 0x382cb658ddb1212197c2fe81751c261fe470ecca7179a37fc15e83cd2716266451e94852545384e6108d791952351c5e782bd06de19549c294529c170ffc2018619030a382c70987f91c2f329c20b8c609c27061420183ff0c32382c3fc8e0d983e35146b185bd18c1382e6b28c211af232a457f8d47179e192ca6082bd0ec6654c4bf8407269a11fcbf092cf0b5a34ba6ffcca708322de26f4caff0ff22bda6f2c6471ac534de3258d369bbf329c6b68c1f33822f326e1c6df311d36fe28696512f9136e6a1396508edb1db42ab4745ad8a54d4c76434b82de4e420c2c745030a6a4478c86190c360d2cd224d238b46168467a49bf8c3618641a599ae8edb143c70e47458e8a36fc0c24745937e06146918dc30a1a11cc2328db9279a377c2ff85fd0b261d143b696769bbf06146918dc30a1a11cc2328db9279a16442ca86010e8a01f4b3b4db98d2e384a691c1851b7e348c4dfcdc325a236e46ef85ff030a119423996770c3200ecd6b89be9b730614c588db89bbf061423287f11b734c5c6dc4d23830a348c6dfc04d1b7318646dc4d238c3206142328dbf0fde370c69187458e961d140d681b10aad348e0c28d231b7e100c23287ef0e961d146e19935276a6024c5885ff0a4211cc2f2803b1bfe2d646f28f5f08ca11cc01d846f086e377c0e285a123ed37964008b549bbf36cc77e8ddf0b423cd26efc2430d9e377a4dfc9bf1b7136fe6df81849baf1adc88f4d23830a11943f88dc31a46375c6edc511302d375e0c2847308ca08dc1ff818508e659dc3b681b12099348e69181849b930c3418c87509b8b5de483c904b03ba3bd26e1cdc30f22061427d95332bf9370e0c2879109f657f49e68dbfa62e36e630d83569a47013c0b2835691df07c474d485389b6694a41dc48509b212e20c2c7cf03091e4e0bf8ef688bf23a425c407f80fe3a1c0ee8fbe80ff075c0ea8e6c80fb01fc03e9a1f03c26aba19bc17f233d06160c281bd0c3618640c287910bca1e4c2ff8601066e4b7422f81c30f224b74abb85210a8e14e42a0910b1076214c6f490e121be435c86a8e950aca695c41696c490a7375c3cb911b222a3aa490599cd11b220e4066483ba5ba1e44bc280190b02157441d90e121ae4354b2f8485339a23ac46897d1215e0bac12c483b851a148c6eb80eb0f2e3cf488d9115339a37944758155277643c479282ad21810cde0c2879110a60cdc22fc01b0b6d0cde3c88619030a214cabb87930c0217fc0e185e50a42151c2a08dc3066e117c8e7883b1a4636bc3e98dbf1b8a23bc8f481e51d7d23be6dc88ee9b8b054c0ac8f5691df012c40d806d11a223744774dbfa3a6079475a4db985360a848ba930d226d348e30091cf0c36006414687912f0a15742ff8601107618642f2823d047e012c6e192d7103637949dd80b51c1520ee0e991d703ca079c75b8d232389117e6e186010bfe186c30c87910bca03bc3cb845f1cee20ec6df8db91b8a372414882970ce245cc98691aa9b9336e426c804b01de207c41696c50ce23be26e2c0ef1e2d36e672481e51b7136fe93581e51dc120eebc280190b0215741468de503a649acd0a81e72489117e0e9927503ca079c7738d2324910cde29087910c32061442995770f2618042ff81c3066e117c41d8e1701d23834793952f1d7d20ee0c281c30f2617fc30087910c32214cabb8521066e117c2a091cf0bca20ec6d78dc502a636fc7ad8f5d1ca2695cd2e4dc59b8a3b4c434886b11d24eec46896c511de3ad241dc601239e370c2ff861b00320a346e2883b02a605643e98f569b8b1aec70a483b809603a493f445f8d76475a19bc5410a421e4430c95770c0217fc30d85e501de1e5c6e48e0d066e01a40a98dc51f2e39647d684850aca566cb4543378f2e370c19b86bb1c910cde025879708be376c78e84d9066e39642b28fac866f663c41d833710d53c7693585651dc1376e3cb80ef1bb63c5ece68de511d60cde19b99bc9c1b150430c95770bfe186cbc280190aba0a347068e7782a605643e98f769c1b370c6ed8de58096680a6edc6bb24d5372635d92748037006c32e4d23af0a1604d0a483b81de20ea65fc86b331d23be242955f0971214e3c985ff0d764a0241dd36b0676263a3c9c185036206140e186190f22179465f92dd1a4620ec429879734921e4c80248539f921e4cbb3483b8f224b74abb8dc91bd2414c7958969109e214c9dd883b11de376c06f8daf35aa665c2a0855d0af64354ce690d69bb75a642909ab90b6e03ec2ae96671d2937266e4879720c937266eb80eb1b91375e3cb8dfa9b931e443cb8dfb1e7a25a44278853277620ecb4c8521357263b407d8ea89a473f8c3cb8fce997f06140e186190f22379465f81d31b92348c0ea81dd34ca5e1407d87930b0217047f885473429348e3c88dc92386075c3cb8d229b9369243c9959e9a473f243c98e76997f1e4430c818503863794abb85e5197e037c07480ef1b5e665c2e08dc91bb615742bd854102223834cfc8e0a997f06140e187910c323794abb85e51a4632fc2908e46997f375c65f814d1da621a4435884d2776550409a4e47b57216dc07d8697046137960c283b31bca07146f94de59c4617948228969109a21a40a68ed29a4717946918dd6997f470c78b8cbe9baf37240a68dd71eca376a6ebcdd70f2e37926ebc14d0222) (q (ReplayFast.packedGroup 6 0x2bfc00d87ff264a34126a7c7ff1a0b1fe46604aff9a9e034c3878aff0ffe341257fccf700361da4a068afe9a0b034c3378d4f19ee1974387801b1a0a4fd44ea871d0bfa5a94af8905b274e338257fc7ff15fd353e38780d31bfe1ffc682c01b18376b7457fd989301e249c3fc8c4119ce2fe43e386d506da652a069c01b01a6288e6a78ccc8593310c66f8bfb197633a4671836d0b8a1f2ccb240d38592275c387801b0802288c7098401169227cc60b86970c3618641f18aff01a6306c3d94c179ace34145e18c17007a357a60dc59b0c1e201460d4e1399de2eac5fd8cbb007a338a511c94314450b264eb801b0802384c1f182c91bf9384e4eb870f00360f8c2008dfd0c3618643078a9b1c171e0cc694dff8ece50326feccef19be5dac7368baa9bbf14e43d84d4f900a3522164c2c92fc224a440288fb1ae2633c68940bf8ece66142da80bf0ed9306e2e28d711a26141424d875d28f12eb62048c5696931954bc04b478ed2101257fc9ef0e8e22f2069c0d3160a66122adc55b0f6124be00d892e9537670c3b399850b6a02fc3d8876d0ab6191424882c90b8a4de4bf04a51900a32aa51bc7cf3109275e00d870f125f10143e79604918f10442de470fb512006e968801a8dcb00fc5a38b490bc71d6cc8f45c7969628bc5b84471b02606c4c0a42d793a261dc09cc75b1749034e394870b330a4e94c878a8c8037006c06987cf0f65034e0698139030a1fe41ff840307c6329c60f8d45179a343c70b92431ac63a54696866f0f6d04e60698403030a30846bc8d47179e344401e8d6e81a7034c3fc80d307fe061409c982f1c8d04e60c280d307fe100c1f18d2d0cde04e41ff8e4682735b2c6ed89091bfe17f40ba8e1d0e16377a069c3ff080618640c283e3184235e46548aff1a8e2f3c709836f0caa514c0ba89d112fe101c9a689091aca3924bf0824931ce34bc23f80d3259d006e60d87f918362a6c705859b07fe100c21b8619030a0f8c307813929be4fcc00d8e9519ee5f9437282d7175e2ee45d285c717810b5e67b93eb05ae34f467c8c09191e34e46a08bad06de14143bb87c32c46231c0ba98a516b90b5e16b82bd0bc60dbc238823b049250843688933266622fcad783cf083267a44ac8b6c8bc7300460a8c190b8f1994a2b4471857a0dbc2388d071aba35a43b285050b8a56ea238c36f057a10dc134875f08e2126c528940532a2504488895b301de2b3c6b0829d02b21c3c93444719506340c5428d0b32ba199496793ab14790b5e64d86651a9d04e660d87db1536382c2cd83ff0806183c04180df0b62041407d810104f25f94d128139175e275c5dc8bb331462e6c5c58ba509361dec281866f3252633c96188f911ea23ec15f82c111ce23cc47f893729fe178c2ee85670da20a6c0a9811d0b8e137c9454139830a04e41ff840307c60b5c69e8cf91a2a323c3698bad0cde0af4238892e85af5f94d1287db07fe0b5c15e8a371802301460c877b258528debf283e3146e341c692866f273e1ede3bd8765057a56bc497938b0f6e50f251bc43704d228dc24d90b71d5a194c13482bd07c650141b7849b28220a7452881b120d2025c0eb961e946f2a0c679995d0cde28dc20b8c44946f28f43e78d0b310a27542fe981685af1f6c6448c8117ce327c3bd826909364b0c89d82d71bf904e6bf283ff080610dc1f1865d19ee28dc09c8a3719ee34f467c8c091a2a323c3698bad04d20dbc3bd8503057a24bc8b79623080e1a8c0ba98e68273183c6a7813918023054a2b8c1882730af41b781391a0e357492197192ff2101c0ba98e716e104e61b782bd0bca1b4c1348a51217a45bc68185ff0b8a5fe47f58a590271353ec838c9a98372a6c705859b07fe100c30c83e31a9e3a542dc967b002639dc32a8c1b176a2ec45d292c92656633a60dc40307fe004c1f19453130e23ec72c8c03180e5f2c60d4e5988060ffc0098e87190639645f44e779cee308a74ac01b255139de5e88d491a2616c469895b51ae1353e2cd83ff08060f8c67b8d4f1cee004c74a8bb117862e943b085052fae4b2274ac40307fe004c67b83e30c1e1d8c15e9453130e25fc4c488fb2572205c74a836f32a60f3c743823b04923aa40f986d09d532d3401e8b729d2b300c60b8c1b09365b6a743c2bd0ec6654c238c40708e139de6418be9192239665ce803d1941353e67b84031a26308c6b38d4917a21d946a78d709c170ffc2018619030a16dcb759a8100364aa470587f91c8f385c7064e0b8b6e006c954818507c6384c72481752eee391a54dc61b0c32382c3b385b51536196c2888909035a15649f88e51ade6661254dc76712860ffc2018e510ff24fc4cc296c3152e2b8c4ec8aad15a26604c07877b0a0e2a6a728c767281a250c1ff840307c6183c7288e59080e39dc23f82491d0e634ca0c84910026349e32a8d27182e2f0c5588d5e9a4f19542e285dd121623cc9a689852fc24b246934e878e526614cdf89bd00262a7c56b8763324939de3ea93f09cb339649f84e6d8ec6647a72cc70b0e526614cdf93a513fa6704cc04e519ace35246bb8bd1195634c43bc85072fc24cdcc288d709c170ffc201818507c61f3c705824925c260d49c392a30daa39243bb87c30ff2329cc558c1f1a8a358c5bc85c528d539266b28ca916f605fc7094e0b8f9e0ffc201818507c6) (ReplayFast.packedGroup 6 0x2f42587d449266e0f4222acbe3161e115472c4e77b07a39dc6ad445588aa3374743c7ff1acd115622a8cef19aa543ccca8ead31ba51247434eada66e4ef41e84e87998216ac65c44558ffe115c22a94f733760d4486e4b0f97c63a1c5878e958ffe32aa743ce6d17c62c6c1f28e7f8ffe308a73bc6612d1d39b635f86c721f12f8e5f188050ff231e25f1cbe31c92396691d86cd21f539263fc98d897c7192c3fc8be2817f1c9c05f4e13991216746404e0f9d4e07d47f04e0b81f6537a6fec76926850b263c085ab0592250a6ebd55b0f61357e35d8dd69a9f34442ce8d2e9a4f03eca814c1b8efe5d1260bd04b2f86429a5b4c10134dd2d9e840864b0cae32ca5a3c1ef03ea3f12055ce0f2156045c0554b278f06617c3d64b1bb5ba4f42587cc770c9631ba54dcfb71cfe077482a4a4789fe13ec3d74a37946e077c0ee8ed6946f40b40f18e7294471e042cc49bf81de03a470a46e5853e0a7490c45c7a2e257c48ba455b89fe13ec3d9451589ee3d22238c7670ab50b46c759106859359442c9403f809a014c2c8401b88e200fc37286192b4e065c74a801b0c821d1c3a587cf2dc9006e01f84712b4e3a54164863507fe1b940cb82d10d16034c2ff8401003614542e3804d062e26fa2e3c34b0c1e00ec1e995e51cde1b3c2e387ff1abd171e7058805274e2eac6618bfb2b6a32ea28ac47107fe1b9401f95a71d2a0b44164868b06d72a6c70e42c988e2065c37286190c7a0b24c0b42d18c32607c9a282c98e8e1d2c28a403f85a21b94238801b0c320f8c30783ff08020d2c164877f27f24d7c9e683d507a60c5c32f85ff0bfa1f4c3e789d5276a0c44511803f06d627045db8cd127a220146048c4d226234f21b5c5c706d500fe01f89c1176e3344d6e86470caa30546ae913118a900fe3bf8b5906d6291c01f876726c61d44aad85010392046c51b4a4796ce2da458d8b0f22622c9a51bc5c526690dae5a18b0d0ec60daa511c65d0ece27d43a8498b9dea075c85342c980360b4423883ff06961004372861b0c32183c52393f31316197c2ff8b470cba33dc16487ff1c910b26a2f8c1b1446505c1648c17146e0904882844521d9306e1ea835506b64ffc4e089bc968f1f3cabc498b8dca006c168898a948f006c16886e50d46262e30d861906aa0d6cb4096bd2ea114563e789f485a31b9423882d10efe4d1a168c4710dca063460d81b9037a06d46fe898b0d2e5e3caf197e50a2a0b441f082d330fe00c24c5c6e508e2100400d818d1bfa0b44b8a86190c36306c08190b327ea0d64a2f8d270bfa291c9fa840107c6262c5118805168d349e200818d05a25c5430c861b020642cc9fa81bd06b206e4a2f860f2bc666141f087490e9a1d3c18787ab047258fc3008491148e0f8c4c58d271445306e238818d003637f4c73830f07c1291e5238d4f0ffe306a6fec42d08e12d1e6fe8cc2931735dc6328bd119de308c8988d708dcb11c44af86e488e311c400d8351168e11c49fc801b08ca1012238cb4708e239647098b47030a0f8c4c5870e9cb34b445a34e13aace2d1a6ffc7ff1c25376e1aa835b01192d1e6ed87ff0c32186c00d86e5168e376c6ff8e13199139261aa835b011a384e3fc8a6e9bff2d1c2024ddb968e1b9400d861b0c3237fc30d8619100a2c146ed4dff94ee376e2028cc986be0d940464b478dca0d6400d46e5b512006c30d8619030a37a41ab45c7900a2d7201fc6e50b8e2d5200dc01b12be00fa037c24100dd24be20394ae8aaf4c8c8d9845d21bd006e01f801b030a24bc2ab870f0efe2d1a497c471007d155e4978556968f2d1c3e787ac96930dcc62045578aae00fc00d818507c6262e4c583e3030a20145bc8ca71ac6307c333840b0c8e0dbc19b498b98ea2d04d6e8ceb19b605fc33385c50c5a4cdc4c487e30f1a1cc43f7840713151c3e6a288051991155eab3803f803600fc069ca47144500fe2ab87ff0aae00fc387801b01a63a545a48d5f8ff22fe465c8cc108022ea4ada8ce096931fe43ed8c77198232e43bd8ce132524b0c38582bd2c0a2ea2069c55700361c3c069803f13ae2d24ad3803e969319cc3fc8c771abe0f8c6ed89090bfa05d44ea8ce7147a264445f83cd0572642a2abc03f01a6006c70e8557007e006c1f18cef0caa37fc01f95a7007e034c387801b1692384c2abc2410aae3a544028e489ca31d1c3a587b09c93183c705cd131a62194c338859d0da224dc47d97cb1ae1155e387803f0ece144430d86190cb624240d685570ab216d47288e0a9c27006c38780d3007e384c5a4c3e3168a33bc32a8b4925d637fe74a8cbb19861d842ce87e3130e23ecbe58ce2969333bc63c8bab30ea310a01fc0d30e1e006c30d8619007e291c30c861b00361c3c069803f169237fa682c7f916d92d2630c861b00361c3c069803f15361ffc332860f0ff22d2468289431c8f32e4a2b8ce096935f8499b89970d0e310254dc7ff13af1fe45a1403f94460f8cd3a860f1c3a199c01f824115362014698894313ad2a6e5a497e1269a201449886d10b3616743d98a9b1a2500fe70e866719de00fcc8f875b19c538765a28e13900a2df26ffc7ff3311357e5a18aff883231da51bcb4d28ae2dca4ebcd1328ae35c201fcb4519de337c6618667007e250c65d40d38e1e275c0698a372689034e0698aff0036291a57fc9d701a6)))) (q (q (ReplayFast.packedGroup 6 0x3c5e78b86a91eb9379604898a0996f0d8cc3d4cad995a32da69bcd370caa379285bc03500663702857d57b295a60ec2e0508f811202042df504580e268127e0cfc1220134de69b8d44968f2d1c76b902d03d2423a5a3cb471d1a07ac7394f9b99aa31b41f68bf09d6f411475b83e907e62c5a76aced520be440c0f58fdc9c9f393c7cd5081a1023b640f58e74a0fb477c84f92371c823e7c83e920ca0bb1b3482e50ab8586583a854c29d2b81393e727906a9f37393c89386b7223938f68ed92331c7a426c7cd907d241142860018005030d3a2e74591031d16417c0f78ea2a13b564c169811900614246a17908d8f4e5942845d12703b24952840c1ef1db141f6cf594fd2a0d2c1e5858b06a0f30414a894559abe21562772c04b008a3b922a1d0530a853b6676c909103d240ba3b8d0a7209607ac3b85075a4aa41240f590a49ebb3d748f250738d7e659a229c4f93465113e229844f236541c677981d7214941be83781d932b141be84881e31d1d414e8298ff11f8e079c7dd49d3820e1ea44e9506b8d921acc890506983da07cc7ea50658d923f6a82ec6c920b9416e8c382ef004e5c5282acc090c22303a7e0cfc103b207548144fc1a116077c7e0505383b2075481740cb83ae032a826c1d703aa399a815c0e128ba5344b334cbd997a335c3348cc29f8703fccf6818a9dab40ac7e14e8b9d1642340eb8ed49d1707640f18e8aa08b2c645a183ed16592c2e58583eb07ee2cc272bda851cad405e1638ca29b6f37e4cc38db6a0233b6481781dd220d3dee7bd995e946f28dcd7097f69fd756c43eb4fe589fa6a027f1cfb709013deec6185d50bae3dea7e7c5db2a893efe17793b49eef05440ae8fd09c0305640a6901088ab38048ab9a2d2379045622a81152d06072a22ac45508ad150e83181eb1fc1115608a85430d421a7422a822f0afe39da22ac5430d42109c22a4115822a115a7aed1e30d82437a757ceaf1fda077485f41158a86045473b869d2bd211542d6847a822b045422b4f17a3ca478435a90dc822b04542a18e770d42062422a8f6503a25c8c7df41159cee150c08a8f169bf703a49844de79bce3ddc6fd41158182115408a8fbe9e2f115c78b8f5d295a16dc2a186a10ae615f40c4812933da07427aec54308aa115caf4847c822b074408a8f5c9f7f61f422b4f178a863c5c22b4fb786c61da44b3830530220b1413a4f1788aa57a4c1c4e6d89ea122a2d6c5ad0b524b3a72cce6d1cb13b4e7db8f169c2338447694f498a22145c2db45438a8639da691cd231a9d3b9e58a8b95082a2e72769cc3f298e2dea708cc3f082e3f3a31fd89b17251566d2a832c8a8718fc957818f0c7e3d2470881070a860ac422b86a50afa16a497f81d12c26556c1658fbe8a87115c0c78ed31c2218fc28884550d4a16a42a1802f08f612a4b9b8559276a1d24188825c8a8718fc0c786a51c22144422a8ee70a86372423d4fcf88362cba7dfc18f2e763b9c3524e119da607440c984552e461202700ce011c220b7c89f4e0185ba0b647004ed388ae18fc7a49613031e1a942be8ee70596556a31fcf490b6e18fc7a485b70a2e3b4c3204ee78a2e5cec77395fa9f6f3edc35a86a922093ede92986af22053d76b9181d09da73d747a481931da53eb6cda98b31a913dde3798df09ecb0404d6d4f5f829e3f72769d4ad1da604a4d4081d09ebb3d242db8f5d0afe115a7aecf490b6e1e3c22a834d05860cb428b94831eba584cd4084ef091e57ec1448f5f0ff235ac4008d4718c62dec6ac991119513d7e9f58f5f0ffa329c5bc8d451aae644461f4f5f9a922df46ad8cab322231927aec34d0586609c17f4f5b859a1084b674f4988aa3d2422b8f57318e1a9209cc76302713d5e28b86409e9311540c784571cee1a9479ec5af0b624b3c77c87d69e4f106420d8c2e9df31ea424046ab8d563be239ec36f07ca1cf24dbc7df136d26364c698ce9e2f441c92a86c124ad3b4e04280890252452a75fc6410c7a145c352445588aa6a2275bcb3107ca2c7a73bced33329115e73b8eb688ab115ca4384548d7b19ccc5f44578d7a665435e8e591e4e1af478b845508ae3afc21a4f278d7a3c9c72c4ef99e7a3be435a86b924ed3cf6892912b0d62447a793cf1729653ad68fe90de8d7b1154a438eb48d571aac35e4eb59d6a39da792c5b50b66023275ace6d1da63c5c22a94b31d6a3afe0c781cd2c9a190275ace6d1da61a94bc585ab0b5e16c42bb914b048239b47698eb513aa67d40b492ef1d7d3c8e04495309e3b0a7ca864eb79d6e1acc35d9124997b19bc3358cbc9e2f1154975878306a20b0cb8f96052e8a4d74c3c445788ae10fc8824ef9a4fa1b2c9414ef78d8e1afc8814ee78aee123a769c6c30d8e1afc88e4ebf8d7e445c3f087ff219235da75ad1450f521f5a73bc6ad1d691af673b86bd224d1aae35486af0d56447273bc6c10d8a49e222ada891d7e39dc22a8ee7332a3adc350869d0afa3b4c8da81cd1dc21d241ef4ee78cbe2d840c681cd03965a0c11894ab2aad032e07180ca9dc304040c54ed3858e0f7c112949a9d7f39dc22a96011a2e1a7475bd2830d9a44aa73bce6d0fc239da756cbf307ee2e8a73bcead19de543c5b38e7708aa580434e8eb58d7e1b1c8934ead9d0e3ab43ff94f69d5b192473b84550ffe344cb00869d0d7e115c8934be387e2) (q (ReplayFast.packedGroup 6 0xd4416197332db24fe49af877f0f6268542b995a1051600bc01391830182147a5ccc77f2e6625ec4e14b87a8ea2e1c1fb83ed173151d664d8bc107d63052a39c10b28df176c091545d87ee51a2a2cc5ab0ece1444ae8980b0592644c34492aca8375c6c32d99a4a217250c2868dc88e6b1cd4885538387d2506cc8f892d0e624e2c9c1543d88060d8cba384811f6e0304b0654279eb64d8467ed42f26ad1836325860c996333f465887f925a233fa658ccb1100a33f2a0cc2bd06de0facd2d51758c32006c30d9174a80f245c2fd485b90b663b2a02ca1d14de0fbc4e454038eea20629ffd93718f14f9e91e832ca2e713fc860997aa12f1decc234409881245ca73cc18d046923be3c090968a87150c4778e78a7c337243d852f78ed24bda9efd0e112d5131699f84c500613ebe7d78c82a7af636463c83f317d1449620b8c368823449420853d1a1c24f16b99942f273933666598ba317e600f466c47b787d61eda5f2c3e907e62f92950c17f06de0fb43f18acd12fe1d04c1651d5a54228f28b9c3e92f41407680e917323a94eae0988c40a74b0c9cd0a53a3822e227ca31944ca5ab03eca25497788d211bc1ec491b82fe4b52341c683123625da9cfcccb301e33029cbc48509714e263b987771ae5442e88592cc8e931d243a687aaa70b051c0a28025010203729bcc51b0c854dae28b9654a5576a7c66a506f89d65c22834cd5b0cf2359a57fc41315fd395e72b97729b7303e46dc5059881e4aaa738d0592efe07940f08e70a0b352a48934ff18826106c6204f5d9f3e17649304e798a8641a47ae8ff11f7523be0f38f5c83b7076c47781f303ce07ec73c48ef83b641bc83181ef1d4d076e9b581db11de41620edc1db03ca3a0a9b5d06f220d3ebe650990f192116467d785909e2f183c78b508182ea42029b1c64732a14d0e22c9342a0d3076c8344d5f86e662ea356c6ad1abd4d6e30c8606a68f19b4a5f513da5a2606a80bc7c522790ff61fe90168e4b1e2439253458a6e39b2805c1df201527d63a389f4a41f483ca2d4737806a4f5a12cc25934411cd639a8736a6870a74cea533589ba69a233ac67528b11a0e34194ce80230a64008533189ba693221ec1eb087917d63e485f488bf117c4094f7f8bb23dfa995c10709f64e8200cc17100314c962bf963093a30fbc4e853218bb229aa98ccc091802126c60c5317900a2bda7f7cfef29bd4c4e0b8945e917722ec18453098d3e10c434e53018c06051297fc22b2b8d25aea59896b2a3e54824a8cd391a2a3504699895116b94be617b87f68b8301dc03885c0a5bb0b6c00352d78f06516a593d5f9164d48c62889230a5871dfc96145878b0e1e042bf92c3aca21ec261ac611274530ce61a859d1865377e3b38ddf0ea101fe4f184e309b201fc88b52bf917222741a350e58d424d6c3524e978f021d442b987b095372a6c8728e9703d23f42872c1d703aa3992863d0c721c9417682e9a38a18f0e64863528589de497a93fd39721c53a067dc81dd1d0149ae9578f22a4bf1524b065259870e001a929c15d2791493628b8f22a4931d9cbed51a98eb646a27afc76930b13806c0090d482b7056c7008f5f21d548e614e8297228d47169fc86a2860b0bfcc358304a37742acaf84e3f9c7e48e43cb91baa3134b7c3044ec7a38a3b1c80c8399231137a698b8de8a48b181496f87d6a483006c3034f358d6e3cd291ec749280548ce3c096fb0f6148c6728985d310940ce1509032a38b3b1c1ca83931fe9460e12d97dc9ff7460c7fd901295d3662c5748ba4a2b73c147a7839f1ed131fe920915b2456380c63f5181853a4f3a7d5c1551f5543dea8d90f72389432e148829d23013eae0a78f0685db0bb417e87509a4749dc7ce85d924bd32b67d592850bb249a263dcc7b1a4610346564eeb82760efa2b1c5631dd53b8e75290cb1fbe43b453490dc8ac7157c2b18ee2a45b03ec91650db8d62436a2a6c54d0a7a594c37f930ea21b0b6c1364f779eee4474271910c9eef139c270910e82b7056c7bb522d8af6479a90cc03500723e52905c61b0c320232903c047008a399a391c723355547f6b3f8fd0a29345247a283831ed147de8f091f0a3d30a9c98950f78d6a1ac487b51e789de16fa8f0cf81070e455a2f5c5eb088a116c8e551d5a47a17bc81251cf810668328e6c1571e0d2c063b58b008bd747ec22491b28bcf179c2f551c984d21d7c17250538d3a414a507c7c9141d304e4008c12a38b48dc36590fc978b2f149c9499b933667028e1c7fd194d46d62ce989e99d3330c2598ce8a33f1ff48c9c7f91aad461e3fc8c1ea2eb0da423c51738bd217cc81051718846577a511c04d00a6288a8a0d857184544fe22590dea27b1f243e68c5ea2771f3426a499b880e266a89bd3bd278944c69e192f91aed13063c384c128e51c9614387250e051046637841118554496206841718751fee3fd8c96a03b48c491685ed2039447e4018c78a237622ca0551158ebe09a4abc89430e160cd4a0394c8a217264c4c8980d3295441621b9a888e7b170c39e5101845a621a87cc0db34562c9a878c7cd06e625c2870c78306a25d1286bc29d29493ad62278eb4a1ab1444b1e50c9808a4c62534c0e514d143063a3874b0f55414e68b923e9f5f65f4c5345438a86414c883444f889e47d422c91c09ebb41a482c81f91f5d) (ReplayFast.packedGroup 6 0x15b25f2d3d719560f946774b7fa7ae308a180c2c52e3e1e0ca96876906a2621c12b83008fd72f7c60045359cfe026e5fc8bdd1c9214d404d8bf30fd6270e347935e8a6b1fac4b583e30a6a5fc45f5453597da1674281853517f61fac04d8bf330422fd45f8947d17dd1fae3f589c28a6b1fe45fc409b97ba2fe4724896b17f2026c5f68b7f0fc23adc5ee853517d92f5ea6681ce96ff141c5ee8bf90c961f643fc880117f62fdc9fb8bd517e22fd41b987cd0b925e4c4b1409b97de2fe4325861f17ba25ac3fc880117f62fdc95d93f931f2197c75b8bf502fe53a404d8bea9387307c5f28bf692631d9c88593f8905f1da4a3a45f98ed24384b02973306a250344bd84fd138514d60bf8535125a4e2c99b89890bf20f8c1f4880117ee58141a897f12e3e306c393960c8bf305fc497929107961cc43f193c086f72dfc1f78bd881371434203865f279a1e2c16a876b01821d4415c8bd7182618442e18521288a249c496934d11e624649c5893112e61eec1bd83792f6253b4a8092c1269217e424884852c4a5fcc42088470b36202441786d10a1653740ee809a97af30342e2897917ad304e60a880517e6613460950458b8a1414a3d501fa9465cdc27a80c12ac257f45804edfa2263b7c0ee9038a01307cc0f690189fa3359c83489589eef05fc99492b71c513cb61f197f12f153ca695b93289beb50dc06e47358b8a1f1c1b687349be35d1c65b84fd30ba0934a1e4def8ec24022539c4f114e515f627e8081138656048479a6b0afa1d426f5c1132e45379e0e98131086a44f452a4dc784324112682c01b25892c46860993095270e14b569734931f566ca8b49778b2e3a124adc01b0c39233e0b19692919b0e640a695188c47024c31148cb8afe349a428c2ff2b1a42aa3c2c4fd34650626052857b261e4974a40822103125664264476d8aee5202395c57f09ea349a37bc2b525bd14f6361904286cb53340e840b995261004ac9818d203e4cecaf7937111962a4c16384012b261dac80f875101824cec9c195ef26a202e437b81d10a720d92291cd0516dd13ce90983851f491096365921287f31ae435a920886cb4d4437b818d2c86393a05cc40126e22a4c80f933b058e564c0c6876b0ea24e0c9a895ef01820fe41b2876d09e6069429184250d4602e2291c40126a22a4caf79593031a1dac80f933b06ca0304163875127061db427981a50a4625dc04483f913ea02e48a6861b0fa205ca05cc0c10ed610045499593031a009c9a893ef1b66148416a83c12ee2401cbb988cd01723b14418838508a2233a291c40126e22a4c01782c712b6095caf79593031a1dac013935127de407c3a8933b27061db406084f3034a0fe429e82ab05aa2c4466493131dfa36cc2918fbd0a425154351914d0bca379c39587851eee371c05c898f105a21144288def1bd63cb41498f289bd737ac08590f52c6a439a6f7cfd105263f326f5d6251b5655541d785d921d5371e6de8def1b8e37d46f593209bcf433c891979f00da263c26788dd1bde379c9cb8df0a8ab1fb4d445313a8be4d42588c40115260b1caf79593031a1dac80f875126764e0c3b6876b2c1625de2179a888edb4cec9a880c108021db21b2c4011526407c99d82c72b2606343b58751270657bc9a880c106ca1db629c95ff03a255fc23695ab0fad0d962008a93203e4cecac9818d0ed64e0caf7935101820d94279c1d10eda11b4044939086cb0fe43b584011526564c0c6802726a24fbc163895b04ae3ef49b8901f26761d449c195ef0556030429082d5034a14f46d989771dfa0d9421286a328aa44846fc911334e213844c74365a6760d9435194551e7643bcd118fe1297e0e14a8543658fda45341b281730c121f5c2798cc916226a6c61f497788022a4cac9818d26a2069480f93712bde0b1c4bb933b26250fe620093711526407c99d82c72b2606343b5875127064d44af780c10476074429c83f912ee4c4e98988cb1c9d23369a882c708022a4c4bb95ef085e5fc4d4443f988024dc4549901f2676009c1639593031a1dac3a89383047603040e8853d26a24fbc29c895b04ae57bc16a83c107f2232e21786a286cb482c1b28b1128f22ca21fcc6bb04763bf4d1f9a23298e232c1fc8ffd1cea410c81c88cd05265afaa63c6cf2419232e1fc88cb2e694e0e200959326a203046a081ab025205a4b2296c70a9e57fc3eb52ed81d20384753517f8bae4cc280fc40115264d4418c95ee9a830644a554a9381821004163952895231964a694a8f92b2249c47999030712645a531c9c107aa3b3a51fccb10cf22d32510cd49147a3502502ca6314ba2934adc8a3e88132a5c5228a05152628845478a910c9e10225b5daa90836105463c4b5ba5b2095caa1413382220e7c09941e383c6111cce44b538f1e1e249874b2fa03e6a1c8114b11962210a42178b2d165e200c5984b11a79a10a420383c106e64bb432f868b06222c448bf8b5306a227444028b0c96a76a6c5ad8b4116a64e0c5b54b1187824bb434593cd35362d0c5ae8b7916aa2db4bf0835127ea17141b987df124e24b4a65938b28162c428bfd17f16b152fea5f86cf21de3f841cc90cca97f410c9068399234152ce36691a4a9531b3c7ee54a58e9618d43f6549b8cba33dc4e05479900230fa8bfc64530251e16a4a878522fd51d6b0287290e3a))) (q (ReplayFast.packedGroup 6 0x26ce8cc91a31353126c3088cb08de71bcc5f88a048a5f00fc2e0807100ee16e42ae859b00a601440268ab5160a2a347d68af115ce3e6c24d925b1dba4664379926925b6643c3d4894523a223f46f2852e92f31c7c204803f00a601344bc8ab51bd22c147cd865513aa16ac9ea8a7715ce2a7c3ad89a9136658f486a874f15ae3294331991f137a27824d9c75b0caa013406089e113662b5c331991f137b0fbc7ad8a3a936703044f0807300e20134027807500ee5b2c48495a7137a06b40d08a3b07de3b3a4d4cab500a62b04d6784b30c2249ba4bcc03f32fe29043bf93f926be16ac32f89792ab6030496882b91b8e26a44d98f5d32b61a4cd6789f114ca014c4028a55149a12cc308865524dd27c6d67805315da2ab45378abf137612cc3088241222d26ce4e487dd0a0e26cc5768aad15c627643bc98c12fc126ce2838a6502723acc4949295100a29324bcca4126be4fe486a8bf1085e25e24d4ca45152d25e66e38021003e619ca0781c88f17072423381ce8e3f008c03b84a8881300fc01180772c7201342048de9160a3e6c38f8f5b14ed1c7e2048a3b156a1914039807100ea01dc6f48ae70eb61c7c4de878b254227f23c5cab5007e01c4026804f00ee2b5c32d85b9151a157428b8a2309366b5c34489e315826b3c0dd8611206a424c76d902b1c691c7e4028a77007e01c4026804f00ee092438f8ad7031e196c11886910b711c7e4028a771bd22ad401f861f0cba16ac54f86630e3e647a204c03f0b3601c403b997f14ba187c32e85390a8e1e2c2df93f912f24fdcc7a8431081226a4532880514aa30d452649a995da2ab461a8abe92f300fc52e861f0cba14e42a3807100ee1e2c2df8bf1007e01c403b85bf27f210bc30f865d0a72151c3bf875105724d7c32f93f9080e65fc3228077173226a455685c512f126a64d989a907d250124bcc9bb146625e450a49a9936650e440289a89367201450e478b8c3e19743c592bb31f24ddc3f78751080e0ae49689a9115ee19144d98adb13e225f43ad995314552976029804d14ba624c32e8ad126ee20045644a5d807e01c403b85bf0b72196c5f88f5c807f297401f8de894bb00fc520d2d135224c5c533403f807e29049e38a6f27f23a82520c03f27f231a44028a40940704c4597491b8ca2246a4e4c6d30daa2b6201fcfd726be00fc74e93c71b8e201421790e1086628744e48a03135261d4363864b1836379c52e4a65900a29927ebce9d0ff23a749e399b09d3b4f1c74e8ea114dd3a76571803f1d3a257c5194e9d8852285402989d515da1de453786d31d3a438418689d9057a1d7ca0588c31d663f5c568990b15093a763bf8051009a4f9a01fc03f152e00fc74e8a9f085229164028a44807f00fc0268053306e3e6c9b08a409f372014750c7ff1609290653787f914ed00fe02680530f026224c53851726ee00fc039869514823a827aecad1100a2972750c07300ee197430e8e769d3b1fe454b4e7f950a2b444ac8aac9cd75904a9d96c09c9301340278249084606341174c6980a201349734c1b809e3f647ed4af180a6014454f8af10f0e1c22606c4b315d917e63c185f897e31dfccbf804d00ea0d64214945a97df145c31d81a525352fb633193808ac7158ccc141cd839a62040e84beb9d3a07940f08e6a926b1f3c9c345a98202030a29ac6b921b513ce8e091bd0d6a434a180cca7183e0fac5e6409b92d60f8c180809b203e6a24347853481370c04d4489350a2e1a3c321809b0b522fac49a8ccb06022fc45fc8bed279a3e6c308809f0d1e52b40c781931d6e04a433690af09e52fb649a8bef279a026c5f5893517de1a3c2d48ccb06022fc46068f9b183619b4a958eb6926b0c042db8bef01362fac5f89235181a16a465c8ccb126a3adc3388bed183631a4bf28ccb24c2126c6704c69b0b649e4cbb96a517123d7260dc09f28e23e6a5f6c09b060216a42db8bef199648d465c868b18363e6a49ac3010b6e60745f745a981362fac180880717e114d632d97372946407c2d4973909510c0604d8beb06020f946048c69246a24d475b818f1212300429a8c0f320a306229ac09b0d1a4d7c29a4935926a6084180809b0ffe2fb249ac09b18d248d4180824117d60f94604896b181e415449a92eb180124d633886530b3a1b4449a8919268e2f62709c77f25d10c064b58c1306024f7c4b5876907c631a448487832e3e0d4405e985d0f5931a64b58c138a2e5cca180cc13013625ac1f183009827026c0c78c130d1a1a447cd9235121232e46658c1bb20a3382609c09b31f62fb40c7971b19724a6c91a98b9199619bc3bd93df0b364ef462087c70fd2265447d97cb19c10c0653781932e660c04b154c0da3de0f948e34bf1983e0f946754befa7be6a225f6cbe518452fae04d8be718ee2fbc4b5809b17e230345f58eb7191219c463b824117da1a2cc188c1326be16da609c68b18ee2f9c89099b9185e0eb490683bf82da0efa5f6cbf1013632545f68c811912327cc828c8e981b166ca518e1297e74b14bf44bf1813631dc5f3980517df1ffc5f24beb81364ee4655869326be6a8465349c38d225fea04dc80501360fb43fc93d717d631d44e1809b07da31ac04d83ed0ff24f5c5f58c7518d22fbc5ef982118e264147cd4bef8ff24f5c5f6d80712d52fae04d83ed1d41167e3ba85030b3e) (q (ReplayFast.packedGroup 6 0x32ec12484570d5a44b400d802090cf1714282864d2b72510435895d68fdb1714326849b322e055c2ee440998161fb4601864d28ae1adc20447ed8d66302ca748c028e6b171415e836f2c3a0f3c46188c527da4cdc94f85db0c611a0e286949e8a6319fc39a4377994e4d7c298868f06ee326a298d6d91662329c9fc877f1912033464098ef185e0ddc64d97ff0a223254aa68dc918e6634c3858683191d0dde653935f06ee322464f86d30cbe4fe406698ef185e507463987cb17ce0db4647864717890dde65380cd126232021bac71d33964f9a066c0cd0f1a1fb432f92d106ea44f49e68a7d100a31c463794e918d50dd663688051929033654b878d0fda197c54f855d0d1e2434614878d0fda197c48687ef25a232340668c6f100a326a066c75d0da604c43e684070fba14142e494490c9224a4493892d11f624644b88867297617ec1bb83750d921b3402597b50a6214b4101849301225144066490d8c2229ec9a38917266624344ac928d19312a7e54b878d0fda197c9688a9f0ca618445508c71190a30b4120859d29f24d1a550d28d320a242c6138915268d2a7e9688c6b100a323a54bd6d925a22cb44028b30951b18446354a858de616c406a8e7d25fa4f9a53ecc891936327c5178c8e94f730ac61494571859287650e801b0c32186c3ea827d2bd617d253cd42d0bb918bea22862f0a0a290253bc66716be2d34bb18b7294df53a4359840894cf4a641e84451848211448774a6582c24e4252ecf232b51295630385770c1101ce03990eb21d21ac48774a4d996e13f4ba34a0f9232283a522c1612b51290667c8a33195e1fe49688cfa9467201467c4a2b9a7228ac5194a3ba47a282ccc84a27944e257c69d4a33900a331a515d2d11a76289e3fc8d388e431df439082870e0526fe4df90df01d637e2511c1651375287e1b983c881731164777401f803e02e250ec01f22e9131600f84c4942b007c9954a0b803e6962391c01f0e45281e00f920a940b007c84e49fd803e61922d6c01f0b5927c600f8f3c822b007c08a49ed803e3c92055c01f0155278600f8dda817f007c05f49d9803e33224e4c01f1df51efe00f87be937b007c9b949bb803e4e324a3c01f128d26a600f966092f3007cc994965803e34fa491c01f28111ed600f99f48de7007ccc24677803e5c722fac01f0f69170600f98f08ae7007cb9d42b7803e0ada29ac01f274114be00f95fa815b007c05644b1803e5762212c01f25650d5e00f835686c3007c1b043f9803e4eda1cec01f12c90da600f836886f3007c99f4031803e00c2046c01f011909f600f92ce833b68bc8ed407780ee430c8634077a3fa3f5203ada2f23bd01ce1fc8425241901c603892550d96493a038c6b53275014e02986cd20c9014ea54903e80a3437c29a90d8809f07d47e3404d83c23a6a01fcfb303ba39ea011c77f0ea1007e00f839d0de626f401f852f009a013c00f86f3073a1f9401181d30d42014c20c8075078201cc03b807124a23b6403e846b086e01443fc817f157e19dc8368fc720fe0de4ceb4023807e278401189ba807f0e7437998b6804714bc124839d12461bcc01f89a9003e1f942e489e115da008c0ce93770d3a2a5cbaa84070be9008e297839d007e17045429447266e008c1e84053873a014c29799811c925e42029c053073a1fe450a4053803e0e742b9839d007e26a402987f915d9014e00f86f3073a1f940e986a1009e106c098902f0a5e014c2108a2680a70e7420d8a3d13224ccc4c98919009e007c37987e503a61a840298131207a12c425980511ffa09f4817804d1cea14bc01f807300e201d403b94bb2892184c8648dd5084228cc9288a1f0c96152460b46f3873a1fe43798517073a248c3f28de914461a444dd839d007e26a45768777155a170c308934114291bce1ce89230cd614bc01f89a9003e1f94038805300ee16e432d9acf13c22ab4379861124e249bc36386a50492445a491c01f073a15ce3fc8abe8047101c634401fb2e62784297801f0492067411d803f00e2008c03b97010c1e15cc34489fd0c6e16e40d08e008ae7197c1ce87e5007e166c35196c326ee1b444918e7e803f007c0cec39d0fca37a200fc01f13da05d432f852f073a00fc4d4819d032e063ccc089c9298610643fc8aed13b228f44c888bf1c5228520cec39d0fca00fc00f85ab13da1a8c0e987f90a5e26ec1128c6880431f5477c401f807e25e403880770b7215cc2e089ed003e1a5c0108689033a4bdc29783ff35ae619c8a549ed93fa27b44f889c893fb00fc03880770d1224242dc49f1873a013402787e529361a8c9bb8de893db0e74026804f045e1a5c346840713c22a5c56883d1266e5b0cc078aac93c31fe41ce49c9af220e724dec66b0cca2ada4d4c07100a601dc4ea89a92f7d26ce74981e920a126a63c385be92f301c403b85b90f02170238fc2691d5d1bce6068a968a5f37fc1ce44098eba41121cec03f00e2014c026807708121c7c4bc85b90b8214bc9e698932576197c1ce8aad15c62b44a748a84873b1f6402989d5073a2a845528aa314f21724a248927140e54144f6439d80a627541ce8ac714fa53a456c439dad866b3c02989d513921bcc039807100a2013c03a8077158629ec55c86110f92638c8d19047073a282a379c8052d866b3c029805113661bcc93789a924b5) (ReplayFast.packedGroup 6 0x23cc9f6934d130a0f243738d130fc60fcc1be8cbb058221c21e4c75b1a25099e2e2870b0da61f742f08d130eb6099c373893d11ce4d344c287e307e60dfc65d82c1929a311c5a695cb0f965ee467f8d0d270e33d2133c4010b8a17842ee82c70e16187c1c48381058214042838cf51bfa34443868d0d0f0e1c04b5282668583344c3ad87e312fe4d344c284010b8a1b4c3ee861f0c56197c2f38cff145a099e32e922884ab0084204861f04aa1b74160897f04ce33ec68997c107da1f8a133c2c112fe242c47a802104aa1b7c20482670dba00dc1b782c505aa14141f88d490b8a1934a7a99170fda177429680ed071213ac581881b2776589c05980952e310b0601082550dbe102413286dd006e0b1416a934d079214142498ab30582352432883ed07e2267c9df89870302060c2e685f08583124c559840900420b1412a83c925721b7c13286dd006e0dbc16a86d30fba157c25d88710b9a173c31386211a9214141b783ed07e20f3c4c382c10be323ec406852d0a6620b407680b289772acc282934d0f72352432883f10c62261c0c0818311f614b429984e901da12ecb13455f89262acc2048021058a09541e48505269a1b7c13286dd006e0dbc16a86d30fba17246a488710ca20fc42f88631130e209c0c0818311f620342968533105a03b4b1344bb905a236440688270abe1bbc25d44938812008412a83c90c9a18ca1e4c36f0da633ec2e292b90dbe1b7430f8d132f820fb495087e3169a261447985dd07921d0428383cf19ea18a4a768cfb1a265f0467f8697145a197493343c986de1f742e2861f2f820fb43f18985269a1c2c94a85e719fe1f7462395051a1a4e1c3318cf484ab10241b782c50c3e095439883c919f6344cbe083ed25421f8c5a68985114a0e2c1d58e6310ce32ea1e4c3c9269a095415f82c10e821cc4204836f26c62acc5578d490ca20fb41f88987130a4fb445286e7071e0e2c24981550a16043c08686308a17203cb164255881209542e28a410dd625fc28546eb84aa1714520875d0a0a2abc55985cf0b9a10241b780210da61f7495c88191a9219441f699530fc60f3c4c28183114a668c1c782a102aa048c42088751012208c376839305090956204836f0da61f741e4825510e10f26204893d12fe0f24a7f850b9a920fc632883ed29a50f2667d8d1307430dbc1f689c684ab10241b7861f2572095467d8d1307da1d6cbe083c90fc6311c4c28397114a668a12ac0210da61f74282875d10321bac12a93631a9109563ae87dd0da6141440c876f08124d341b780210e1619441f694d30c624f8c4c389850302060c9f688a529fe1b9c1c7838b1566350c249815502461c0c420827b04aa2022172c2a106de206c409880b10ea1bc441142c58042102436987dd058a004c2e283f115162a1c5d88c830ebe09a41b783eb057a1cd44b19423325e0b9414f88250a1602d408f882d071e587444388a7114606049f692b910e21b9cad78495101a208c1d086f092c70fac1b782690ebe224444988e7114a261c373838f0bb653046894825857a0fac1b782690ebe171440f8813105a21d44b1811d13be0b94448888f11ce22944db92b907160f3cad78183072e1bc43738825092a2022378c6f10509277e28580b492c70af41f5836f04d21d7cb0e941f030602d239ac5c509d6139453c86498c9e344a285c3eb0126142c39a43f1858a004c20489df12c50b16204861f07e20b141ff86490cba258c13489df1a920fdc8ac82772b265f8c0ba8a77133d277e13489c98eba4d8a4b1c649177618ce53786b729d10fc62048cfb176209a41f88cbb1a260fdc32783ff0c3e19748ac82772b265f8c31943f19a262ec420483f104d233ec32794c1126326144528867aa4e311a319c17514ee4c52162c409058a2eec6668d4904d20fdc32894c1130a229496342c58eba102431982c5175518ce01084090c66276c4ef8bd10dc7193424d875d0a0a0fcc3f18def130e26149f688fb11e653fc29996db0fda099c04984e901da4f62319c75d08120b16134936280430b1417980208b1b19e431944258c8e258a162c0210a0a0b1432685a32bad0b1601080bb90023522010c4090042351c520875d1a92194448680bb199a0fcc3f1898727da5cf412f8a410ca233341f987e3130e23ec6a38bbb06a20b0c18180b12f6e166c87040bb8ca224345dd876901760fb4648894d284d02ee328890d1776100c3b4875d0fc6261c9f6973d04be625a010c8671a22102401089310c1e184467f80bb0bb2344c323875b121a1b845d88805127a239c65d934d130a100cbe687e302ea0fb4a308c828177102401086470c3e1634689865d121a2ec405d83f307da32ec4a68c8281771d6c3f1991f130e25fc67a93ed269a1e0434b80bb0dc64a5491f842504be1404a0a82ed058a0c0a2c6cb4d08120084323861f1a2619743ad890d25422ec46418769058e10046a0858d07e6509c65d458d9f06647c91f8b89025233d42c681671d9d24c64338d110042191c204861f1a2619744868bb10c8e17144028cbb06c6100c4e4825f2e7a24f44a28931269a244c11d97ea9393100c1b18967322a5bbc05e8cb7149a37c413e87bf0e5227244f849318c8e24f44a2934d102e5f843688cf50b363d7a486d9492981008632f8667169a198467f86470c3e344c32e88050d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c15d8be319dd0aeea6082ba8677308c4028bfa85c32f945bf42bb87e62eaa131d9ab18450966c5f92c9184632ac5be941917a1060e67785e3198506063ee8a10813345040c080bb0042060c654809904b232ac32787550b8a1f745ce98bf2982243456689850e161c342838c7319164e1c618913b192d0266655864f19521d5451c8a350b8a1b4c3ee8259173a62fc13494c1121a2ac44c2897f0e161c3424a88a518e61e243808c311d2244ec1c78c97023a132c64599250812026415d885c84b332ac65494c3223d060e010801f05c2098c8a080bb06fa060c0ba864f0eb60b342e287dd04d20fdca608acd130e26143a0850727da224ca118d2f33fe0cd419d8d2b19861e242108c4b04b20cbc1b684d5041261a41d5839708ee06c48ae437d81760b84327875b04c645041be87e3130a22941bf82690742312ca93948f19850e868a080bb04c60b841bf875b0c9e0df4c92948f04d21d6c3f18985114a5d24595952716890dfe3ad864f06fa1f8c4bf934d2fc22ed21bec3e307e60fdc9ac8baa85c3098c8a08d791a62319405d85c500420b846bb801f17a25f8439287890eea141c3ee8929124e4fb4482913b2992356c3858701095e130c2d085670ad6197c33e80c516fa10b433b8e7885c331941b685c50da61f749e1870d10e224f4a64801f17a1098e8a080bb0b8a008436987dd2b3a098c6bc8bd118ca0db41708d7733fe4f0cbb242e1ab3a2f442e286d30fba0b84493837d0e1653244a4893d19de572c6ad894716fa191c333949928890df63c785c50da61f749c387011ab612bc3e6896f122e198496042e191ce44eca6497df1ab5098e3ee80bb0b8a450401082630c9e53044c2898727da0df44bf934d114a224c486870b07ee09a4170837f0742317c62193872b7a314c3a084248743229489d952731bd0dfe631952719d90df6cff950518c50b8605d864f2982243438589850b8a1f7417097e316562ddc89d938716c90b8632794c112fe4d3433394992f99098eace818390022f3a0c0c0bb06fe0f241d08c21171a1d541e085c50da61f74c5f8c230c9e1f8c4c28181347a25c20c0c6d30eaa0af432787e312fe102460385c5130e4fb444982e104c64ae45fd89f713f61eec4e8946d06fa101c59081750302060c12484410a1220444698b2117f662941f8841e88834d34315865f2e9510263ee850728050b8615e87552e7a1e5c17043f18f9a30421d0c3c906fe02ec2e286d30fba0dbc1f88bcf333a2bf43af83eb057a35e432787e3121a2ac4c3489d10742261c4c28499054221c444988a5072e64bc4f4838e87e30f241bf83c10176008429098bf07e220045e843f18c8e0dbc2e286d30fba50641f8934d257221c4bf095af0812224444988a5130e51a4a29839718c910261f892b92b5e1714369836f0fba21c415e82690eaa4724c9789df1062234c20f83972b961f2cc348d5b1aee33bc5be90271a610fc615e82690eaa0dbc49e888f1146271cd0494c9325e0e3c58187110e26047c41243c981760dfc4038d7907821d6c32793db0fc6261c449880318422f3ccce836f057a61a44e8844105c10e06327837d2f320dbc603437fa20a00841bf94c319dd0dfe0108801298633b21bed7a515990b0632792a084cf2dec132c80116f902ee6a480bb1922004c60580210eb60994060826716be0b04162c363080609247f142c1999a03041f682c306a20c0c12f8c4f2a4e22944c2864b0fc5099e64883ed06de530c666840b296d0996cc980bb0026530c01040bb81762d7c12ac18d2e9102ee60582550042074c62780bb1a922eec3b3836d0c9661a41d69427199902ee05d8d4684ab007c010c2651482095464882c500421c2c20482670582351c3b493f08583099405d4267989e0db46a486510eba141466683f3075a651c4c3898511f622941c5960704be14ccce280b1058e1da49fd426584ce28bc1bf84090b8a099c326849b00420b1416083f10bc20474d05875d0a0a095438586d30fba187c1c0837d1a622c0c6328787270e0db43808d5b095e572c89d87cd127a23d4493887329fe53d49088fd1090e0994049885c86fb0b14160826708121714326837c87031024133864d0b8a0b141608d7706fb0df41e4437f8b8a099c32684090936008416282c107e2178420082c70eba141436987dd0e1a124c1bf84bb27da50fca7f8769070235e4ca58985328d12ee369898710e6534c1b68c6489270b14160840104ce19342e2840927860df4908817528c10fc6485934d079348440ba94aa85830b14133849b0eba095416a8021081228d451c8cab0dc631e420182c112224fb447d94ff29ea097c058990d12ce32a2160c26708121714326825519560df44ac849b0bc217741e488f911f6239c4c382c129fd0f26326849b0eba1414358852c86fb126c4948927266e4fb4479898929fe1784160c38929a5099e12a82c500421024641864904ce1b7c36d86490b8a1f7468982c1124e4cdc4c487e307e632ec623836d299634341798d110ed20d8ca0642c19a2619241608cbb07e624c43f142c18c920b1c38586d3129a311c5a6836d2f7233d41608d0d0e1a34441b198851bf90b06160974f122e2d342e28787270e33fc51f8131291a17ea160c7cb0f9a34349c38cfe84cf095464185c5058a008438584090da61f7413389111216) (ReplayFast.packedGroup 6 0x365c1fa8d8902c24eb405690b3051a0aac6d38d911b1a0fcc6d083c912a6255443a8879050609bc1c98d7f1b320844a6643f387e6692a1fac37f072e365c20496831afe1b346d08a2334e60a341558d8707ea3632204c37f07e61b346d043f382ca288c056828d0556369c2048d8c872f0ac41f9437f86fe36246cf8397084b1b2c6d0439786fe36241cb8d971b3e13dc21287cf1b4d10960b280f100be1b6436b82a109d210946c682ab011a68dc07f8d7d1af60114019958901220df4404810902851096150803706fa69ccb418d871afe0fd6a9c826e86ff0e5c6cb86d50da60fd46d084f712f20fe41bf8da720660aac6c88d8d08125a0c6bf841f870e623a204c0370daa1b4c162837d33fa23c21fac10302c20e5c6cb8d9f0db21b541fa90b3011a364414682b31b4e0f24aac895287eb139c0b086d70daa13e42768da71b3a0f244a988e909725c342f2969b1b490e5e158839715ea13dc1fa8d8908ea25721fac3f51b410e5e3e983971b410fd63658d9e87e713d40838af487e3138c1d0426f8db21b4c1c3826e87931b5436982a109d61c5a1d0c6d70da6176425043979b3e040c1c0c6cb1b110dfe15283f886fb18046ce804b00be0b1426f96b686c703c40778d9f1b2a0a944dd433b8d9e367a162c6d70daa17943008d9d09be12e214ac291052a36544bc8da682bb059436b86d30942128cd5e84d709ca14846cf8da7029b041437996ea80d31ae46d2405f80be36240a68d8102a635fc0ac8deb1b2d017e02f82071b02052c0cf8d7e80bf018403486d71b0e017c6cb815d02aa053c6d08d7f1b02295ca6696831b4a074c10785e50c0235f46ce80678aca263a02fcd87067635fc0a58d8102ae3684086805f00b2019c0a486d90dae0d8c4a988751012025c6be82c505c636421b1c7d51b4e01a403386d50da61c5a19dc149067636040a887d31b410cee0d98d7b299a074c10782491afa517cd078d951b1a0b6c4e74305836635ea181c19f1b0d0b8e36c86d505010b1607b82a72b2e4bd4b5e95f323d21c0215dc9d716890986ce98b6a84b32a54320874b0a2e1fbc352418d9db2060e0c181f103da39a20c1ce8303ee3eea0bed921243505e63b987751a6104762eb955481770ac44ae40999e0a0e0c77f4021804202643b3811d0f0216ac0be80bb0182100c1b183050f5d02ee0108099023a05e4b0080bb0c8e62fc12c898712fe4fb4449934d0306197cc0541838b8a18b43158741031a1244bfa80b1030605fc59091c91629060e0c18be8831b1714315872f2da61b820bec021013204740bc96010b56143405d86470ece05f432f89a525264dd4bfa993503760b84d11417d9c3a0b842e2817d02fe511499b898906764b241b78cef081627e20beccab100a31e20bcc02101320474b008021013204740bc818d02fa1a5c506418db09a62fa0bec0210132047405d86470b561e043b3817d184630443ad87e3130e26144bf889311e64d34a76842509221d04bfa80b101822e34c7982e282fb008404c811d0176191c0be8cab192e1d6c3f18987130a25fc44988f3269a53b421284910e825fd405880c1030747245ce417d8042026408e80bb02f2060c0be80c10589060e1b7984d0eb6191c3f189850b561e043b387dd2ba21eac385890d177e1ef45e541798042026408e82e10a1a060c34b89ef02f2281c4a182b32af1060e01080990176191c08e85ab0a1a187c9d992932fea030419d80b105c2060c6778bab18f21d6c3f182bd130e224c8e4418394a220140becbd1057a44520bcc5ab0f0214343b38595134a594c9498aa926ea64d40dd90f6823b05e405d80990c8e008408e817d180e34c4a60875b0fc62ed41f6801f191505f601080bb0132191c0bc811d03061d6c3f183e304c2063400f80c105c209240be418d971a4f6c15d818d0741098616a94c107ea4f6c5fd818d0791060e05d80990c8e171401087dd18462fb4493892d114a4e2c0c18c6509aa0954611836d17a262fc6559469072e56ba0c1cc23003e030416282e119de0b94be28c6482fb0d8c7f1411d8b8a25fc9a6811d17da34c208ec5c512fe4d340be8985114a04740c18bb50182098412f82e586a20b0c1814261803e322ccd18c4b075a530c6614183b15e25fa08ec5c512fe4d340be83f7023905f65f68c06823b25fc9a697e10eb626144799a0b12fe4ae49a688a5130e224c2e28c07153a09a44868ab1093212540be8183023a095464589b7057a56bc1c099a3239264bc1cb809305c9060e452838f06da312a0bec11f0c2a177a0bcc0bb0c8e171401085210c3e2d441bf8183180e2a745ab8a991a6205fc0be81790eb6322c00f8bb507ee5304134890d1562261c4c2897f0932125444988a5269a18ac3a091c9284664bc05a829f105a207c406811f04c1060e05d80990c8e0dfc0ba861f16a200849c98927266e22944c4818306fa1d6cc8f94c307410df649388a5266e26240c1837d18450f2616a83a1a91e4f6a1bfc0990176008430f8b51288a249c99b8989114a1d9c0c1837f18461d6c3f1942707410dfe30f8b51288a249c45293371312060c1be875b0fc60dfc1d0d4c3317d0dfe3b3942686fb0df41f19493298609621becb7d15d609646558ca506de0ae4d2d41838c3e2d4419d82bb2592060c5be8d310a0e53ec655801f04c6549c63242bb85c2)) (q (ReplayFast.packedGroup 6 0x369a099c0011b02011c02f81dd03be35f46cc83171b2a03bc036829106463642034c0171b12235442580011b0201a46bf810b0bb25ca2067c5ef107502de07481a71af501a601c88df11aa005c6c480691b0e005c6c481ab0d82368a034c84d00023604023805f0db21b5c74281d502221f9c2f285ef101236946ce8097012635f46bd85892a5a08b46cc81331b220c4c97e8d951b4e03bc14f806c802f237c01c8069002e36842ec80671afd005e472888b0226238c41688d5007200046c0804700be033c6cf801701be040c07b80fd00da36546be8d7b052a0a5c05b8d911b1a078e16a95f0802f033c6cf816f11ca222c08988df11d200e40008d810dae1b540ae8d9d2d0e20ec25b8da50bca157400b86a525a25fa20aec8d511ca00046c0804700be1b5436984f12d7a0a3403680e701e635f46ca99e333fa369a067c16f11ca222c08988df11d2236c0008d810daa1b4c08284fb011a692c14685e50e2e20ec6d38d9d141668cc06741138002360436a84e309c2139426c8da11b3e369c6ce816f020a1e1450580cfad0a03266c88d97051e3632034c8d5109600046c080692aaa35fa034c8df0072019e0008d81008e1b6436b81b3033e35ec6c380930222202200bc0011b02011c36c86d7041a085c6c38d7d02221022000c0690192369400b8d7f022600046ce954f1b421aa4022c1b71b45000603480171afe53341078d7d2d0617940e980c91b4a081c6c380011b361b5c26c806701c20c1200bc069040e361c0b080011b3600e436c86d7021a033c0e9820f1afa011404b88091016237c41b83f11b42005cd25975d09e2367cb358d9c802f00046cd86d7007201a41038d87021a033c1078d7d008a1b6404b880911be0fc46d0801711ba1b542f2860110763672067c069040e361c08680011b36017c36a94970bca033c475883b1b3a18046d085d92ade0fc2067c069040e361c08680011b3600e436c86d711a20fc46d0860102ba36742ed804b1b46202c04981bb1af5032603481610002366c36a821326025334a4b95c91b3a35fc2f28da109ba4e5cb2d83a080d300046cd80390db21b5c6c4806903a6033c6bf80c91b4a08a410f8d7d1b0e01140718097021a202c41b9636819f01a40e98d890002366c36a96830bca03246d285ff0452087c3018da11afa361c6ce84e301c64e5c46c88392c6d032635d8d8880d33624a668d7f0002366c36a80691b42138c35a85d90742369446f88d511d2212cb3a97291b0e04249a59a7d0bca4e5c6ce4069ab9200da000c0011b3e01a40648d890d961ae46d095c91b4903260648d8700d253346bf837f1b2a529c015825b1b4e1f440f18d9710fa5c9c42380ce84b701a4a4b85e502c253346bf803506fe36540008d9f01e61b5c36a86d3053e13a43cc837d0e2a36844a986b111d2369425c93011b39078e0158d7f0fa2365c14e826f2e4e3632067d64b1b19032603480011b3e081cb2184251b1101a60348da10002367c0648da504260e02064c0011b3e01a43588da080d303240348d868193074c0008d9f0dae554408b9a7304363694aa785e51afa3674b4b883f15c901a60648d890002367c067809700d1033e0648d890002367c06780699afa08a403440cf8002367c1bf8d9500be1ae40f18da504563662064c1d30002367c36c86d70daa081c1088213041e361c6cc8da51afa214c02280971b3a033caa788370212044c40580351afd00061bf8d9509ea00046d0825b1b124eb4103828d1b0e0e5c0e9820f1afa039404b80c91072236443d888705c6364415382a30552365c6c68da704de0b14b418d7e872f081c27a93cb299a00b44ff84a70a82073a12dc0011b42059427a861d000236842ff80378d763692000c4f506fe365402f83971b120f2401b8001299a35fc12d81631b2e0fd414e80ef009613741f988210bca211c308814702125ca21f9c6d70daa137422f425ba99a023444f8101038d00de01a80331afe35ec0af8101011900060008da709d60dfc6ca829f072e362422083f480030e5c6c4837f1b2a0fcc0008d9104b6367401b8441052e62746c64037806e107c6c6802f2e4d110602581d301de017c36b86d51042204c43788e9097217942f496831b4a35fc1158d99088e663220fc0332e4a35ea12dc4890df6561c12d4001852200021f9c397083e362212dc91f0dfa096ca15875087930dfc6ca83971b12020c043828d07e60f246d387851b22000420fc4dd07eb3674244954907e90f260e9828d01de017c27580011b220a9c6cb8459079223b4b36400183a603bc02f80011afa08a41fac6b51b49000602486d90daa0a0443a8887102620e400080c887e70a340438083072e362427a837f1b2a1b6436b889f027e0514a668d87004a04242f28d7f07e600d46cb89bd25de369c6c884eb00920fd456e8d7d0813025c404439789ea0dfc6ca805f0db21b5c0b093ad040e04141468d87072e525ca5394cd0bca00940848d7f006a0fcc6cb89bd25de369c6c884eb00920fd46be80e5012e4a2a1fac6d924ba562c6ce43f39afe1b5436983f31b4e0abc3c28d8d083e36421f9cd7f1b0e13d41e48955108654446d1854109590e5e1038d87051a05841bf8d950db21b54108820f1b3235f40729a011072221c47682811b220a9c2298d970792369a1bfc6d90daa0dfc27a8107072e) (q (ReplayFast.packedGroup 6 0x360436a8a15020e26ec85982ab019104d60998045019e00046c0804700be1b543698953102603a40758d891b2a25e438b8da6826701140b5807b051a26ec6ca829d052e365c98d8d8c808b01ec00b8d9b000236046d08113026a35ec0998da32c76367426e8045036e23746c488571d0a08b209ac11300f6005c6cd80011b025b9c0d981a71b3a36246c384dd12ee0112099c6c11b120c0c08980cf002e366c03d84f50002360402386d90dae0444049880b109e36140e981ed03d236944658d7c8227179403d80171b3600046c085ed0bde36943b68d9c819f005c6cd807b006635ec065c5452fd902e62f28a5e80f701ec19d8d8880f7005c6cd80b91b4213dc6cf80011b02011c02f86d90dae05bc0658d870222033c6bd803301da024c4058809105201ec6be80f7011a0a3440d84db2d3269dc6ce407b8002360408881e900f5025e0008d81008e017c36c8111006a1b5c28580971afa048c42088e9011e1b54a84954703a63694c1596b901e3157425e8d9c819f005c6cd80b91b425f9400b8d9b017236840dd8da309ee26a406586d5255e1c9466840cb834a367c3618da281731b246cf407b81ce005c6cd80011b02011c02f86d90dae202c036884f0aba158409a8d9d0bca5202036c6d90dae65c2022c6d70daa17bc25c40178dae1b4c00b80451b42138c1f8849f1afe04cc0228da10da61b5c00b84e3094217546d183f11afe00046c086d50356361c08881b71b1201a403d806d1b3901eeb278597019d01b60368017008a36841f88d7f0dae1b4c271849f0a4212842ea8da3036e362403480011b0206ac6c381110072011c36c8a4f250a35f46bd8097101620dcc76406d802e01146d083f11afe1b5c36984e3093e148425085d51b4606dc6c48069000236040d58d8702221b542ae93351b3a293c2bb8d7d1b4a17b4a924045802e1b5c36980451afe01b46cf84fb00f636240b781050172127c25085210bb618746d181a51fdd02e60368d9f09f601ec6c4816f020a023414680451afe139426c81131b4e36744428a0b2d0a21e46cb826f1b1901ee0368d9f00f601a600080691b0101ee0368d9f007200046c0804700be1b4c03d8d97142a36543ea80ef1b4e1e5c2728f1c80f701146bf80170002360436b86d300f6368c2ed84a1263e5514a8484e51b3a0e642f28da725fa364203dc06d1b3e02e46bd807b0a8e14e40658459088636546e48d9881971b5c3698017017235ec03d8521093e13946d380e9008a35fc0008d810216017cb538dfb070e0b54ad98d8c80f703a40368d9f000236040228d7f021600e403d84e509b2369c6ce89d3149e36546be84592d5632fa05cc3ab008a35fc0368d9f047613ec01c805f035e55dc2a4925f1b0e1574078807b09ca13646d38d9d149e274c6be9145019501ee0008d81008e017c05c807b1b2a0a844e98da681e31e0407780e31b2a35f43d385751f8501ee0008d81008e11749b3406d808a35fc00b86d70da61384d5e849f0bb6149c6d18d7b03761b3c6c44045802e00e436b86d300f6369c272849f008a36240788d97026600046c0804700be1b543698a151b2a0a7c077806d11c205363cb871481e301146c486d70da6005c03d8da709ca127c250816b007200046c086d50542096c6ca80f11b3e13ec08389bb21660aac6c88d8d051e1c5c470888c808b1b4c36b801700f6369c272849f036635ec295804480f705ac00b80390dae1b4c27f807b093e1284290815d1b3e02b46ca87d51b2e096c0a68d8884b70a740008d8101de1164329967d1b4608b60d58d8682bb1b4c36b801700f603c424f41339b3e03c629385251af607046d1407b82d61b64369806b09c213646cf8d9d015a365401b8d8902260414442968510f2363413682db060900de0008d81006e01a60ea81dd03c2361c6be96fd1b4900de0348d7d01f65be401b406982d602b46ca84ff0002360403487b53466365c5348d9080d31b6436a81011af601a46c8885b050101a60348577006d01a6b7f802f123d005e01c80011b02239446f88d111aa222c41a886b1096005c6c4806909ae01ac03284e309c2139426c8da11b3e369c6ce807b1afe02dc07d81011afa35ec0ee98ec80f721340008d81008e1b6436b810b00f620240e981dd011e49746be40b78002360436c86d502d61ed4d198d9732da364203dc0011b0258ccb12998d075a1f546cb4069802e362446f884d11aa00e40008d8100d2368409982951afe05ac03d80ef01e20d8c05b8d951b3e36446c38a15119a365a03dc03911aa01a46d080011b02011c02f806d00f608b46ca407b80023604023805f11aa00e4036828d00d2368414a8d7f02d623444dd8d9f00f635f4d1b84ff1b4e676412d407b80d2368414a8d7f02d6238c41688df11d200e41628d9d02ba03fc03d8d7a858b1b5c36a837c852b00e446a80171b1204cc0348da111be213447480011b02011c02f86d90dae1b540858809058a01b414a822d1afa36540488d7b01fe0b8c6cb8a150a6a367c2788d9d06fb158425b42e3800236041498adf1b220c446cc42c5802e362446a884b11ca21fc0008d8100be018c07780e901e236546bd8d9f142a51cc6cb8da304de152482d8d8c852b00046c08133008e017c036822d1b2a0a5418b8d98852b00046c09633073e096e1898d90845b0a7414f8d970faa) (ReplayFast.packedGroup 6 0x47ac0aa84371d8e4064099810b01e2454445d812084df62fc3fc87fd060109b695182658ffa20046bb422d96ea1fe45bb415db5a2185c8a884d705560232089c11308e611d42368359045a096c20a8265201a081c9ac815c84cb04ac0fa8ec706263b0212dc18925a2099a116c22d069a11cc9689493317d08b61ac841b03131fe409bc7fd16f1044e04c835902260e1409b895f2282106c3fe8b1c826f4b4404c8113070a04d609a841b082a2fa209acb17082e2c82089c35908e6044c103935925a205747088415082e0992089c473013205541ca847508da10dc763901b06160c4c73381331fce3fa414c811303423734b1088b90611044e1ee8fb903de2c5c20b92d11641026609b846d0132081c239824907b604d423a811332ae0e4c78f83c302bb0d649688e11029b20043fe8caa826f11b404c820708e60924a5383db005611d409a811332ae3c6c7a783c306b20d3496897151c223cfc3fe838317d104d623a846d022611cccab8099049211b4103847307b6525c23a8161026a3e2c3eb80ad0d923e2209ac10308da17fc5038f8f0fe20d7435e8b06823b1c8c3eb86010e0d044e04c810302c242cc1528249292e529c015828b09861c8ca42409988ea11b4089813508e60474099814d01322bbc7b8409982260a941fc816f137625e427b84f109ae04dc7a697bd0f2a057477f80991e163c3436f84850e36255443c88d104e2127c16f85251b7606ec789415d8f2a0e547a08f6b1eda1b7c38d895302ba20d478f96bb0626394a0aec6c3034a3dca0a6c47508da044c09a860f0d9204dc3eb824b015904de7b783951e1d04d618582a508e611d423684371ed23c240a7813301e23d1414c83b9117224ec09a8f8b0fae1b2435f86b31f123e347c7857d015904d61fc816f137625e427b84d71f123e447c387950e3504ce1a695f0823b3d9c7bc83951e0d044e8ad81131ea60e647844113872a0e4c78040cb9ff6032a078d149178d033e0679025211207ac91140cfa012420c0fc8fb8819746547fd902d073247e2064c4ff346502e627f8534816f698c638409782464c2ccc6408f854e518c98087d12d5101ee1c983b511125b02036c7832ca21eb2035c4f10bfa692a034c96513a65674aff4067890a136424e405f822e086ca31404585560fe201bc4fb3495005e2a284f5020259a2000c07b006e35fc0228da10226019c0348d89002e368c2eb80011af6068404b8d86800301146d080371afe005c6d185d700f6019c0348d89020a01ac08980011b02042c067804700be1b6436b86d5023a142c420808f012223a46be925d01e2037200bc07b002e366c27a806700d236242a081050b7215740228da1022600046c080371afe042c06780470db21b5c36a81bb1af601b46ce84bd11d6202c04981a51b0d01b603d8577016e3692035c1d300cf00046c080371afe042c0228da10226361442780171b3601ec36a80670aba4cd46ce85771b4a02dcb738d7a80cf1b5c36c80011b0200dc6bf810b019e011c4058843008a368400b8d9b00f613d4b518d7b023a02446d18d7d0a825b82022c03700f601b403580671afa011400b8d9b22ce382a036c06b00ce35f405c8d9d008a35ec00b8d9b00f613d40008d8100be59ec1048d270a82361c10b8da30c463692035c07b00ce35f407d80b91b3a00046c080371afe005c6cd84f50db21b5c36a855d0afe36942f984bd11e22374445885712d2586c0fc8d891b3205bc191808d31963642033c0b91b3a01146bd80011b0200dc6bf810b019e01ec00b8d9b008e1b6436b86d501c20244408880b111623ac064855d00da12f403384b700d204c46d3806b1b120a0c0b7810508a63642064c6d70db200046c080371afe042c0678047008a35ec048880b106e63b403d80011b02033c01b8d7f021601146bd80470dae1b64048880d105a01a46c49aa52cf502e60228d7b0002360401b8d7f0216033c03d80171b36011c36c86d7091259e46d280b72d12179405c8d7d012207dc56240b98192005c6cd8489008a35ec03d96791b4a02dcb4485e52c76368c0008d8101f65cac29080b903a607b496a8d86819301146bd807b002e366c24496791b4a02dc06f80e901d60384b958d891b2a35f429b908d25c102e601b8d7f000236044b4884f0d5e4eec6c496990412361a05bc0011b0200dc6bf810b019e01ec023855d0af635f4070809103ee01b2033c6d70daa137c25b404580f6005c0658d9a806f005c6cd807b09ea00dcb788d7a806f005c6cd804502d601ec27a80011b02017c01b80671b2a285408380ad216603246cb8da71b22222c26f839910aa3674b9685e50252042409b4067806e019400b8d9b008a033c03d8335016e369c26f8d9d2c761224b528da32cf214846d280b91052019c3578d88817301ec00b8d9b016a5b140498d7d0312361a05bc133008a05ac00b8d9b00f613d436c86d3026a20f405c808d016e0abc4428d8d10f2443209ac133002e366c02280cf00f613d40008d81008e1b6436b888b016e03ec6be8091017220e440681092d8d02e603d81051b1201a407d98ed1af900de0998045019e005c6cd807b09ea00046c0804700be1b5c36a813511d221d40648d9501d6207446d814d1b4e02dc0828d89006e367405c84b8829b04cc36a86d302990326022816b002e366c03d84f50002)))) (q (q (ReplayFast.packedGroup 6 0x43f21cfc39f07263f840b190ee887302e406f843925da3a9c6fc80e521be0ba417a87a909fa16fcd4092f3264d10e605c80df058610e4ace85752b0510e621c89bf018210e44df9879017110e605c84390ed60b0cb2f95fe8873274c05cc06122420d3c07380ed1bf20c4c18b90cd220e10f417782f1217e43f405c90ef070610e403d40b9869e037c05c444b862e5f1c9ca81912bde0de46dc443d869e039c18d912101da37e418795570a7e1b0c89540b98172393a0c3c7d51c9d0566866825301ca3a9c19a834f00c644bc0ac9113030e107619a89bf069e0394753809d2596151427a806501be223446e96152d4a122c241911932f212dc2ae97333421061eac7828122321ba4cf94159a25e43340728ea7066a26fc03080650dbe054c16a82d92aae43f40df81c5035a148479d912b20c604342ed956f0949054e89786df00ca018cb82888111c21c6a073ceed2242039c75340e98a16448492780e9089608b2074c15301d2070c2cb40e982a64484927909f246e056472080e9012610f4a66904282b3054c0e0859682a7493c0ac850b086e061c285909f22423e7c0e3923702a621a4420998d2f660d3ccd4976905de2c1a0c3d09f246e0f0c21b8883291e10743fc8b3082b3142c84f91211f3e04340a9843702b211bc1a7824310d221642cb85cd038a187c7208093030d056621b850b0b2e05642e6d09f22423e7c0a98597038a39040748093260e21ac9dd96b50cb90566285909f22423e7c086924f241a110c0ac861f2bba17340e28e41012663222e6cf9f241a427c91b83c3070a2c5a2cbce3124f915f614480308ad74a0c364927c80eb01d486f4565ab664ed43d64561974a00845e1455f8b8650ea2a8d35b04f900ce14f803301d641bcc7645378e422c9a299d2310c85148e62c88050ff230f49688c5a87d30fa41cb43d987c206b41ec450ba0624482284c995120a570a282d27d0d9e44aa27cd3ab19a913b6075834689d35bf4052925d0c15113691f91e5089a4852273c69d26124fe226fc16b0229136e37987b2811f058c04742bb8f2e1e6c93d422d96860aec1168b3d300a4f92116cb3909b62cec308822d166a1984a2b8b3e89b70aec2738b430ff22d1434a935e8577139c1168b3516722cdc15d8b3f145e641459e9821167508b615d822d0a22137c5a1880116821d9c011865b032e4da2116c22d0576136c59c84df167a191cbf0933713122d0c58c94c1003e2c32116c22d09cf6a6c5a0422d9676137cb00822d166d137e26f8b3b05766a6c5a08b2d16722d0c32a93f9080e3cb4bd08b2489bf6a6c5a082bb0efe2ce45a193cd2ffe4d7c59b8b3d0cbe2cfc3ad8f2d323d136e9e68b3683031dd40c044b38b8625b425986111205136636f871a899735940108d6e8307060c0fc81fb03e6396a261c1fb03f239ca25ece8d03ee3f1225dc02d294d12e692b81f71dad129eccc914f071247ca251d23f1f520e1490a400f8bb613940074365840e0d92250d773350a392c0f08e56893f464c6ac449d85b20e2442442958ece0a5224cd9a7335a344a24ac35908fd0d861b0971480e301c48819303220d124e2498d1f0cc23462249c6690cc6352a244c2612c222c92243d2771a46410493693311f3911ee7c1923b204648bc7bd933088f3011cd6243078ed20c1a23acdcd1c4e17bc7154473891e14ba236c45b2edd1126224913e88bf105c8ea445387de199c0bf92d30c1a4cdc4c48be0888313bc39387b2845b15742f2869f26be2d642208453045a275425785230c2219d43e287cd1655114e3e484b316b2110430886750a4511065ae87f916bd1096c5c87ff1f59107e2d597ec881356c4bf687b287f31964c8789d117490fd67548b1487e7194cc5a43f18362115a1eec3dd01ca38221eeceb101d636c21e4c3c9249e1acc92543c98d921adc92a43b58ce64b321d0c8fb319d0e5e3b0850512350e560ea86c91d450e063ef90f086ff10547bb437d878244da180c3d306010dee0a5947286d30a8c5ad43678132299205dc46901750d2e04c834a86c702649c8435d926a571219dc479013211ea184c2ff18fd0c1622d92528607281c922430187ae2812171c44320150b7e3a589f485a702949f742c5a1c63f4c1cc90c4852b13dcbb0960a851f071cd6b81d0851b35c40108d6684cf1d9c2a8409986b202620bec02116e5042e085817c81334b4404c8267187d0a0e8c38c2084cf02648844189a21230fa085c10b07ee0fb45c7417d972630bc1f58bd882bb2ca459183ef1611042e1bd8bd281334b4404c847308da067c1ed8249021604861ac81138312099a085c46d08ea092404c819f299a06dc0858b470626032a085c11302420d9c0854121849211b423a8099299a11cc0898ec704de0d74085411388ea092404c819f299a059c23982a506b20d34189826f01e21b0c842410b81320924a66816708ea11b43618ff901e302b44dd87d681330924236847508e60264a58810b2bde044c1ed83d929d60c2cb8a8ec701e204840d280cb0fc2307c099c7fd1845048604c8475024211cc23695ef07b20b4c018874f04961efc1b48a170fad0486236847303220f6a085c20707b50266089809908e6040c23a846d086e0d4c1ac834d04964b4413791eb0216525ca5385e5140e00b408487d7243e59bc0be815c82170264239846d08ea) (q (ReplayFast.packedGroup 6 0x54c08880b90182028c0acd0df01ca3a9c06d85b682a7418c87e80b90222030416180a300ce433403d912f00c2054c86f80e51d4e0c8cb2e9107253a0becb09843b078642fc889849d0dbe3cec64f8c7d0382195c8954153a1fa044403390cd06260c441a6929d03b63ada088c0a300ce433405c81111d4e039486f83150616556c2db81111d4e039486f8067219a02e40518315061659343a8969109de55ca088c067219a0abc05c40a380ce433405c80a321be039475382af00f65812051c067219a02e41a880a281db1b7c736911281471e9c3d080a306162da2033c1111d4e039486f80b901be019c07687a70f420d641aa8351014659340508b69259637242d982cb220e054c11040ed80ce43bc0ac81111d4e039486f806100c6094418c9107072603b4142425180ce05640888ea701ca437c05c8251011613bc27a911304da0bbc57d964d2ab616642db425182223a9c07290df0172019c0ac8251222609b41558afb2ae509b605c807b225e42fc1c18dc284a3044405c80df0a8a09b2033c1111d4e039486f80b901be019c889854509ea0944136d671286109461a8966880cf044475380e521be02e41368a1500ce1e9c1a88ee10a92115a033c1111d4e039486f8a15224e0ac40ac807b225e018c06f825105022214446884311a22374033855d2cca446427789fd15ea3cec7f085d92aa9019e50a9127017201ec89780df242e44ac2ea91e72232019c98f85210dbe684cb8590be84a3044475380e521be02e4128825329aa42fa136c1111d4e039486f82b102b202e403d912f01be1e3c3c6878312ae09b488c92172862444c156958f04a2094c5c090be855b223446e883b0bca285408a426d8f061e3c06f91e682b301ec06f997902b215e43c191e68443444c05c807b225e5c5485f86df04410566374807b32f250ac27781111d4e039486f80b902b20b3caf29572844342fc1c18e6a82b3044475380e521be1ba403d9979285602e4cf684ef225e037c2d492cb16d2152488982cb061a441ca6a90bf0dbe054c73583830a6a115a0a9c393073e43bc158808c822302e403d809d02221ba4cbc942b02a6437c18d830f33da2da20a9c11100f665e40a987832459054e19a80b900f60444cbc86e92856054c69a87ad2459054ea70973300a904460a990ef04da02e404e811121be0c3c18b8b69220e0b541778393217e0e0c9ee411182a643bc13680b9013a09ec031833502b22da419582d50222597417d90bf0706094c43b826a8223088411381d320c63f841cc81112a2a5eeccfb4159866a054c877806100c60c848838ecb0726679ca8a41538172054c15a90df04da09ec16c85452ab60b0c0ac82ad15f50566889807b225e42fc0ac86df067a2e9216cc0df0172054c15a90df04da027413d807b225e030c161832b084e59743cb82fb02b242fa15ac09d056a0d34bc142b58a9614ecb28415384da02e40a982b5013a0c3c1a88b68856b054c05c807b225e018c06f97532e2e0b5417a82e9018242fcb2f825334220a04889888510f25c120a9c26d04f6437c0a99107056a09b405c827b00f644bc03183210906556c16a80550e0e0b6485f82530502221420e88792e0a444a16cc3212ab6015488c8483013a4bc417b9a152cbe43f4be382270b763f8430591270bde324a15ad0df0172027403d879102b242fc97887ac82a7437c13d807b080e054c3c88159217e0ab457d898082a709b405c809d21be101c13d80b900f60cac16182cb2596444c15a8339067e10ec0a990fd25f242fa15ac70319ca0cf45d3426d8636437c3c187890f1a01ec897879725450436277955281eb4d1488940ed90ea22cc22283b6817337e497680ed224202e407a89bf021a4aec2db876b2ad236e2086c0b901ea01ec6fc92ed01da4484916810d219a65e4383826c821b26fc6fc831325d903d61a889be817337e4076912125da26fc03d80b90e960c4c86680f50f220d5408687032855043603d912f00ca018c88c99790e32254c43a958f04a2094c13990be81eb37e497680b901da44842ba89bf0e960c4c866807b245a16dc7a4870532f214e4668912a817337e4076912125da26fc18b831306360c3cb289107219a57949968df925da03b4890922d223226fc03d912f0a425ba42a391132256121405c84fb224e17547a188e51116563c12882532e2a42fa05ccdf925da03b4890922d2232121403d9979137e44bc03195fd0aba599447588f111a2222cbe8958f050a42fc128839f06c25d3203dc0b909fa01ec6fc89bf25da1ea415983130636129203dc439017201ec88380f521be03942418ea681eb59344e9854b1b9101ee21c80b9002e444cb2684fd00f602b43d482b32bfe274cabb878f0a9644acab9965106163a9c866839f01ea288c0b58fe11e7607d47e740f5817201ec27e87a92aee115a03dc0df017210e4b2690df01ca3a9c69a82b52aae15248958407002e444c27e806100c601ec07a82af219a0e7c165850b0f22112413990bf2d82221443a8843112e0d0c16c90fd035a06fc8318f3b021a51ba285c0b909fa437c0728ea700c210e4203807b055e037cb268d35056a1d34252d22d0aa50ad627e95812cbe16fa157c09d064a0c7c5b4407ba20e0aa415a82af219a43bc76590bf070601ea241c09d064e0c845b44383a17e43bc1c189e7037e) (ReplayFast.packedGroup 6 0x115c27e8697351201a438e872921ba042494984cf285200bc09e85b9011a58fc13a90bd02a2693c05c4151a1da05cc0df80c126de396209ec4fd0e3a133c017812b03a6020407d960333963b8a084c0ad02561822073c033015a04ac1ed9a890e4e1ca433b40b7806602b409583db0bca1f5c304860725261a5c05b82170432677cd448a3b273502de0e98e7709de6a2405b810713fa02e679c80e72a1102de89690dd310a0a7c05b80df01ca16e4752876700d902de888803909d60544023944f12420424b9180e6806702b409581d3049239dc36680b70fae44b430484ef04fa03ec08081071d4a37dc01990dc816f092473b84570d2e57fc12487d12f2d02b609e824908ae02dc5c480b70452180c34b822b043e04f412498b1027602e473b80ad09fa11fc13e8101039102e63eb8e89086e074c0e581c92fc6100c23782111cee084c08085bf2862135c07380b91ec24344366829f2eb23e8a109c0130ff21ff46a2421193aa2c9a09ec0b7027604f4108821328be580c8e7812904da087c11586970d326a2426d999106c20f8481d426d8422115a109c21108ae02dc09d813d02521f5c108821f04561a641149a890de61c7459380ff0391084605b813b04260844107980304da6a2412383d989b61bcca2f87d684db181427793ad04da6a2205bd047016e1b347ef40b7a08e02dc789860925260f64271903687b71a6430340b78492059c0cf8247036a3f14303902304321a648169a89078610fc379860925261f5c1ed931b016d0f662f29047252640dc2ec86b32096083450c8fc4873f329c1b98c608727358c6878d571a5a4ff46b940a79552029cb58438397d63b7a1b5d90908690d9624d950c86c3473cabd85b8869f2a34636434396be2c841fa8b7c8673470c655432f865e40840a58f80865f05448e640e182ce137a059c09101c220ac05942b7894e3d2a14dcb2107ee2c52128ca63146d007e5c988050ff209445ca40158d861b2491d400f8f061d9c1669357001e1eac2a787b121c2095419c83d90622005415b95b304b900562a781b931ca4ba435187670f561f3c22b400f8ece1e0c16692e931ca16cc2da955b001e10b42179a150d462d4400f801507aa0a6c0e494cd00fa0daa14dc3d50b6a19ecccd9079036a63945a886a306d649043eb8c172a9a1c2c0348b1b053611b48ff429b944e192c4a84015859a1e0c1ef80ed002a41e40cf95a92fd205243eb856500d2380c5db91e5242a3ea4253844d1b6a435a00ac1d10f060dac19f9939200e37142b2806913562eda007c2cd0f06556c2d9876726ae144c97498e507c2249412a82cd0f064f148e28d2726fa1fcc1978b5113c21ea40a481a3035257c41b58ebb0d8e00546fc912f22263cec85f829b001d0cfe3c186f313c21eb219ed3ff33750ce621783d88667088c199431b8ce619b46ad431999ee5fbc5db4315836e067c320430b8de6634a17ecb7d0262319217bc8051d0d0bd640287ff16f90bc6176861118d6449466642ed99ae30e420b8c6c833b0bb472e405180a201d435a819c85df257c65d42ed9d4617bc74f42e9a992148a168c44905a10b665dd8bb5177e2f2c33487c909650ad60ba941a855b065c13042a599d2335a130c26109123ed4618840b18850a2676a803b0d9215fc7e04285a16a63a48834281a57e0ee2138c5c3070109b64f0853684d7104464e8bad19bd03d612080f484a7195c32a8a3281470cec1ac83bb077a275438e847d0f6611040514251a5a22e420f6c1ed33810886134875f1186230444988a5284664bca34838f02aa4f22105c36f08320f2a0f6c2690ebe0af41f5836f118623049f68893114a4a7ca11992f28d20e3c272829d13d10706333867319bd01ee3ee807a831b008467141598f064f820a9c5291c3e4802093d883290a0a2426440e781ce277488785d71e650446201901e81eb0dcc20785c90cf205fca77886120b103b61b28bd681cf27742ea85db1e6d02e665680b924ca176c7d340b98bae17547cb40a3820a023204ed223041643f203dc373082a1724c2a858d0b92614a027d081031a013c747406783da07c473940659d8648540fb901280c302e400a834f1f7e0182031c8b50771018685f8015087a0054073834f062e441c18d831301720274890989505ea0bc406099ed069a112c0308585091a54b463d981d0a3d018600a834f01ce02e417a82f1063667b422590fd05aa0c4c8668253062e441c03d912f22321c14cbc958f18e622141e1887920c658bc0d38f3a802b04441618067219a02e403d912f0182005417882fd035a0bdc20190df217e03947538323064a597411982ed119e03b41c18ecb17e9005608880b901820b5403390cd00f644bc030806321fa054c0d781a722563cec00a90df05de0bd418a90bf1f8603b41c4827110fa211c09385db01e900560ac80b902a6069c79d81af225643f408880c105860b540518067219a01ec897806100ca018c0728ea706460154a96965d220e44642ae82fb087642fc1c48015024e176cbf69112802b210442388e9113a21f41a1826b04e2005438684b682b302e408880c10146056405c8153034e3cec0d790fd0222030416a8067219a01ec897806100c60a9418982ef05ea0c4418a90bf1f8608dc0768389144609c4bbe953e82a7019c866815303820c4c18882348383))) (q (ReplayFast.packedGroup 6 0x624098849f233e20046ad4445a212318221fcd1d169d10f6d20920288771a845b09280867b201419e44399b9e14ac2928dd0883b334c4028d56853f041414f4305a28e44e4899915522ae03cc18243fd97be1fac0da83e519710e9e6f996fd1b5d0e861fa8b7c853f040c07b923283ab170c4c141378e9e61c2088d1bf08b647ca05ec3f5022602f458f811116520db43c88b13080e10dc1fa8b7d136a26e42108b3116162dc415e9721338209a43af88c311824fb444988a5253e508cc97946909ca0a7c095c3b1279d02f605e841d06b2156c3b4940d0256186c870878312f60cfa095c41d06b21da4a068b75025604445b181372fe22d2a09bc3f516fa101c3358a3d13224ccc4ca8905289225b45b68c1303a904ae58f8111017a006c2018b6307c60fd45be89b916262ca41b6842116622dc415e97210da609a43af88c311822964449826d0b9664bc10c411182221f4c05e411187ea2df405e833b00361ff45bc8359092a156cd2540bd817a0fd45be8b29082e2cc4a4980bd07ea2df4594841707fe2cc205ec13716521f5c58f836d07560fd45be811116ea1f0c5ae85bd16da0b9c5b18b71017a04aca3283a712124a944578b4b0742075205ec13716e202f40888b7507ea2df43048a6109de1c345bc83590f650b9e3ed866b0f7a686a09bc0bd0e4e107205ecb29163e02f409b8b6307ea2df43ed836d02222dd41738a3d13261ef45ae42e796c60fd43358b7c826f1f5c38583f516fa04445ba87770f861b5458f8b5d06da2dc417387e90cbe181425786f5129624fcba7813685cf0fd45be87c30daa26544c993ed329604dea6492db16da2c4c5a592eb022502f63e883f516fa02f45b1813704fa0ef40888b7507ea2df42fa85b50b6219ac5a581d5147a241c4b640bd96e22c7c13e83bd07ea2df45ae87fd16f20d642fa81010b6a16c45a581d5017a56d459883fd162502f658f8b7114522c4c2018b1f16e228a4589811116ea2dc41fa8b7d017a3edc17f8b792c121c34015946314c104461fa8b7d163e10e45948b5d16e21f1c5758b31082e28a4589843b0b8617145b18b6d270e07543bd866f0fd2265447d98cf16960b9c088443b88722dc43698b1f16520db41fa8b7d0f8e1f5c1d587db2e2609ec3fe93f516f110e638e841d96f20fd4b3944118496093404643f5a5a20fd4d4d8b7887eb0fd45b6841116c64d7c34f895f16622ca4968822d06322d2ca24892d105e4e2ca058b12863316ac18c4411a5a22c7c9af869503aa0fd45b68b5d2fc2249c452895f166208b41f2836f16e20fd459483ad28d220bc58943f592be4b441168b5d30422d8c30883f516624bac5898b292a9a502c9af980516ea230432f8a0f03a90fd65a5982116ba2d8cc028b71320a075210fc2bd043d07565aa81d50ff22d5a0eacb55100a4b44116403f87ea26cc0ea803e87eb3f347d981d71cc10f6e7d88fcb03ae397a1c9d057209a3a021afc4b92059077e825925703be44aa1a2ce310a090c669af93f90ece45340ac430b8cba0732183c6550c9628aa17ec1970cb90a0e1418133900204ca175c4e509b109c6c8080dc8153009c05482eb04e5019e60b8067097907c613890611d4a07c489542719f42262a136c6d304e1087e20b994d2639086613488e7114a532494f9469071e0a842729a5e842f3ca44b940cb80ee1b1c065421586ae11fa109c47f0fae13f499340bb885a10bc21082cd239e02ecae3946302c6233c3e980253512624426d925d2d621812108c261086a43ca0fbc359084e036c87c871d34f106d60da8c830ff232020dacc8125a2201463341b39a2e027c9af849282bb0bf46ad414f893e280c05c413da082374c81b4093a58a04f4bf496d9349600dc09e819f2fd2024c0a781b302ba5a0c11c41b389e213fc3c7859321826a220aeda4b09fe00dc09e81b72fd21a74d4490c12d99053e09e81b714be06cc0cf97e9042e692c27884ff006e153cd44814f0c7a2c4468b8e3882a30df4655414f829e1fe4c24414f99721ffc689413d836a024c3e9833a81cf2d840734093836a053c09e835501265fa40a781510432085409e815d02ce06cc0db808d0b821454216812912d600ac2b98cf720a505764bc8167036627641af815d068a0c1a0aec4fb0e91054609e80932fd208649af414f81265fa410a8219029e68742e0414f82ce06dc09e81b314be053c5fe94df09b5053e0b3813d09b60c2cb3d413d812606dcbf48219027a5b243a59454827b024c0db81b32fd2085410c8a5f3512027cc7c9495332e0be42a78493072638e46808cf10c96158a049c19f291e10a404941098c96114a049c249033e06dc75f8249033e06dc0d9846b013210dc5b086a10212024c8fa8e21242a0b7418c41098d422d840cf81b70366297c8e0907723ca474c70a87e10a5667a401b854e81271a845b0973f14be0a7409e8e2f211240940848093073242a48c782d52be2380a09ec29d16c21a8452f813d1bc6429c84a80eb05ba14acadf413d8d422d84b9f813d1baa39143f0831905aa380caf88e0707320574617817f18a904f616e8093215104267179089247e47d48e0922b204a03ac2959699029e22dc41640e789f613fc28a8e39250202e668887f91a1d02de3fc8d2c809b07dc02640ad82d626ea019c6cd006602b409583db0bca074c05b80e71cee) (q (ReplayFast.packedGroup 6 0x458c0d4804b240a3e641c389ea842b59540fec043043607541038de1000a015c02d8049009615ec2c0919d22320c4c9a994cd0646017c7658f99248e48148dd916333c20e1ccc689fb083656420eac1d5271e0854952804300be08d428b8215254a010cc1a981704360754b2c8049009608dc189919d219a15ec30081fd234108de76584771436269c20c8a74846b0854021983503aa012c923857b0c0201c210ac04301b6063203bc07708fd084e02b805900ba37e486f89e725ba42fa0eac043044e07540c641fd8d9646920eac0430092012c9529961040e0c8c8d290cd233a15ec0dcc6cb234106369a5929a83130634d3a414f8ffe2014146414b8492108c99c414197f22ea41348ce0823f098c6b840cb9ae22f446118d131a6256d46a440778132119423792d10196074c1ff8495012a01da075c14d195101de1a992d10132119423784950506100c06581d300ee050413c811f1dee03aca668f31348e1b340d88e8a81d703ac01d411f82ca05ac08f8f3082830d4c03b80cb03a64b4405b846f08ca02641ab80f12802006c27890a30d49047e01d81b10d8e28da03bc0cb03a602dc08583ff0196074c96880b708de119404c84950626025403b801b0fae0acca0080f10afe592203bc1d3092a062404a86a50afe047c7fc86cf00ed047eae49400823b1ff43fc8ca682172aec6dc40cb86b2032a079c5a30b4233ca065c0cb0ffa4b4420187f9179a0cd41f1828307fe329c22282bd2e42230c44994231ad9032e12d92d1019620042018bd125a235c419a83e3050609a41ff8cab057a508c44888e71a920a34a7f99191a25032e23792d101320cd41f18d6f08062f3c14183ff19520af44cd94230e1622443eb801b0312351c1368d58816f11943f88359016e032c0798465013252d414283ff012903ce05b80cb08ca026408985430226062422480f31fc2010418d8801093d03ce36386bb0362412a05bc46f08ca0264079823704660d6418980b7031103ce065809901e669cc1f840f98d5a0d12079c465013208d407981651c9e0d6406d908e81e7026423280cb08de0d640a19683005608541a6846f011603c423780992e2a0a0c07989e70d9e45a4d1f40f38d763cd2075c1a902e5039e09d82328197006c1ac80cb08ca026422b8e4f050a039ca56908f0a8e1a0c04a40e788de0264727810706a60c0a065c3590132119406581b1046a03e4119813b08de0c4c00d811d0426393a065c0990036115a05cc3ff1bc102de0d880ca816b227cb2194ad1c9d00d60b780350c3902567088113031210540a6403580161f4c01a81a3067500d600587d3006a0cea048cb5f0caa0e8201ac16f0132093427d84db09ee00d40058249037a06e412c8ebf01cd00d600582490fa61fc419d81bd03460962005c42900160924048803516c24a6c21f409181260934005842108ce101c12480990fa605bc3509a1d006e692c26d84ff0226242475f81bb012a38fc13782ff04ea00ac0a084491c4500d60488093049a10842338099086e1f4c0b791f51eea46cc01a9a1d011a5af426b84ff09f6156c90292810dca4834141826f0096003407982d5023e0d22048c16f0c3a024c005842108ce101c12480990fa613fc27d84f70ab6044c0488ebf0cb606ec04a8e3f07660e141414095893e00342e180b9050619b404a86a509824a8c36a87c9016a35e465483ed06de075205ac66d0ff24e24a358338812b4a6c83e8d4f0b3a02da048c08b0d422d8421d809103761974580826f04f20c22048cd3709460a0a006cd470ff23512005c14f29e2069412481a102ea10842338407049a024c04c84370fa608ec0068001216e0254800900d20463fd47838dcd1b06406cd308fab009203ac40d931110860e441cd85d112e2218c46083cb016a002c048958503fa195459840b59b9a03ac024901b103e20b405a8521165e6ae43c893ce812b00340a781a502de06840ba84670126026421b87d30216052c8d68f671bba45f40758291012a024c3e98f670bb6692c27b91ec829705bc3e984370132024c23381a1034a053c006810b29e23eac0a5917728663d6414983b7116a210c1bd96a1236d052e049846729e200347d5816f0fa610dc04c81a1034a053c085829d02960edc1cc8f511c0a03ac13f8095812a29aa13fc0931ea2176cd2584f72315052e0b787d3086e02640498467034206940a7800d021622d4421814b1b820decb508e24829722e4023816f012a55c2085c047216e46348df8f831c5a47cc1cc814b01d64c4404ac4d70c390036126814f049205bc0d081750842119c04c823b001a4b4422486f327ea6644651810a801b053ca7881a50492068404c84370fa600348098ff31ffe372c3f082911bca03ac16e80bd1cca10a41a0831b113240549dd96fd2006403a006c093029e53c40d28249034205d42038099086e1f4c11d83691e063c046dd9ac91e26379407582dd0fc202f40fe8861068242a445f889b1132003404a8887119209fc6af83fa86d30e14a7881a502de06841268099006e692c26d84ff09ee14547118bff087204f2031c83300c5053ea7881a5049205bc0d0842108ce093404c80c90852687401b9a4b2d7a136c28a836905fe09bc0c481131c7e053a085c10b160e62fc3fc844b0eee56b464a8bbd07d6303a225cc73183a0fac5e444498226) (ReplayFast.packedGroup 6 0x2402194cd000e0c8c192805900ae007400283130006529c09f8089010e0204b8780dd241e55f402a80251a4e1b2c0744025800e0c9402c8057000a0024189952d0152084a001c00900865334003832300b2015c00e860f000a0c4ca968003004a045c06e982b01f603a402886cb00e637e410981e32151016600e8007000a0024021805f28c6009419180dd305603ec07486cb20d5007600e8057886e001c02188cf000e0c4c19185ea8097015c02c805d05b6496200ec007000a0024189952d0086000c02d804b003a65d48f18e4300e267c48b6407180860014025805b0006001c004952d06260074cba91e31c8657c416a95c0803b475c71d95c105aa0b6caf89162801301c400e80070086083c113831300120b4406881d3000a015c02c805b04865bb443782d5113a57c41a38075012e65d48b68fa533c20b6c9098e4302c61bdc15782ba812f010c025927102ca03243cb927480eb2e2402140718d9a002202ac313035211dc50d8a01082e29d200ec0070086083c113831300120b44068831f0436074c00280570096475c8e5907732ea478c00e80552ace01c423b80751ec61b047bf91e523a61534b52407583863c5a02ad97523c65a0ca408f631efe474a00ec16325de13bc03a4009800e0c4c0218227041e0b44021820f00964464003831321be034400e82a702c64bbc37b9a9909de44bc88991d900ae016c1a3889b11da017404b80090e310076021820f00964464003831321be089c10d805700ba016c00e8089010e039c97292fd0dd244bc0cc8043041e0074043804b2232001c04482270436039c972831f000a133424686ff25fa057c18983250f22476402a955b0ed657c4109401d8086083c002804b2232001c18990df01a2015c02e805b003a1e14277912f011a0a8cc6290bf2226025c3c8922c812f015c02d8096803b437c00e828705520a8c987912f23b242fc8898097868e2284175401da1be4b7cd4c912f23b2444c1a3889b11da1c6417580098dd24b6485f4007801210dc0248043000e089c8cb820f219a086c83681fd0786463c05b91790092001c06880090086086c8368227232e10dc10790cd03fa0f0c8c7805703a60164121886f113a025c8c2801d080621ac421804b233a001402d96ed068e0294af6802f0172650c89a40b985b6592c70381bf1ea902968d587992342620c0864097886e012c024919d0086015c02d816308de1bdc8bc91ab0f2e0d1a004c04900964674002801d2902466c0218007044e465c10790cd043641b40e98d932ad263ac02b805900ba016c5368a4314a607f41218a750f8a0f1c1e1886910da216485093d328ce002200ec0490086001c1139197041e433410d906d2ace00740388443088e46148bc82b11dd501c65008a75082e07f200ec043000e04ec107807106ae0072038c0490086012c8ce8601234a433427781b8803b10dc00380430092089c107821b20da016c8bc801d06560b2c16180711c0e673c16d91350fee11fa038c0490096467400380430c0246941139197041e433410d906d03fa1b041e191a7038a463a00ec04922f2010c00382272ac6012c8ce8601234a083c866821b20da03440e9874d0f062d4c8cd801d1c0e01c436091a70a9206e2038c05900b6555c16a96ec803b012c024919d00060164983886b27762254b4e85210ae24682003c049000e4334025919d008602e4a594007800a010c103982a800b015c02c805d00b6012402581d5014a02ec002919d20da162c2bd91a101b600748cb8317064245e4b2981d9219a01c44dc89af1346025c8c783ed07de2014ce78007026a26720ecc0490d9e468205cc601296901c60248005009646740ea80bb014a41b42c5857b2342036c00e91970642594c18b9179008e0314866820310ca01c451281d9231e119c05c41d9959e015c02c805d00b601241f683ef100a673c00389cb026b381c17d913480e301248cb817f1462201450d842907a228e200ec049080e00745188a25134607648668097231e201450d809922f20cac161864b138a469c16e81bb1c0d007602483c3231e01c44dc89af003a025e02481bd0c96469a038c407083205fc3f88ad4803b1b3c86640058646036c05281d50086012c00e9099248e0014038946300560d74af940718176012c00e924703aa029484c80052cb2010ca668f99240a0d7496c9163070e01c2002c04b008653347cc800500ae0164ae39497240a446422181d903fa26e44d689af012e26841e183c70f9a1cb200ec043003a571c97e94b50fad00762c2857b00864d94300801d0056247caf987d680e304d44f2401d8b0a15ec9b292d900861804b2c94cd01760294a53946301d20c4c03884771d961aac00e8073038a084c36590a52116390c9d8916c80e3098403840bb814a0b3405d832307c102ee16680a507c20124210831722f202e48668421008601249a980bb230a116453687f914e907f602b805903b207f2103c025294d07f6982936d048506a619197688173676c02140a583aa010c06281750436378410380a5080e0c5c78883d51d6a10840238a5b134e29b4102886126665f3452540a583fa010c10d81d5022e081c6f080b90b16565405281b10d5502960528117043657bc262934a8173010c0ea8117040e3784024804b233a017c1899647042a0de4af782570172))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc00641358b4219c42b641219002310208ec17f0191045e33484b282271e048b940778a1a01da02ec41700b901360fc804c821b13ec14a40ff806a2fca075c359281903a61ac999081cf146c247400380063b92064d2d3079a1cc4bd340bd9f5e32aa05dccd919b902a66dc8df480ef1d9c16440718ece375a025c0710675003602592d10019017645588ad117e264c98e87393239012e025870e801b0034025c0bb00ba029402587f900ba02ec03b97e3195101de03b8985114a3084025805d0176092421394d700a20eaccce99a280ef012c61083ed017619545f08a91179e530c688405d80ee02f402e8c210782384403b80bd0096195402e80c9015235941b783ed15fa2be405d94e713a2240448b8bcf298634443b08a910ade654c4c3817502ee05ec39c82bf11f6039c6ac92a51a5e353c33895c327d24ad419884852fa65862073c0c9268e30fa064c0bd0225017605e805d022501c602d848080bb02f402e807709950176038805d017501c603880bda5a202ee05d996f2db26a2205dda89295e10bc025880501761074d448c75227a336c0548bf68177012c32a8805351252bc20380bb19b602f463a8c3f01365e8205ec95f351102ee02588050cda170c32a87d9187e4d1c3e68917266618ac39d896f17ed02e6a968392815305fc16083ed06de1cc439783cf256e5d5a02ec3ff00b901e63e2836f307d01de3fc804b817635e403b8b790172101c0258ca7015201e46b1842919d60e7c6a28d3729e60cda05dc0b9080e01e4706407780ee559cd4484270173307ca578d79009601e46b18c611c2e16f46a240b7a44606c40d1801b1da5012e05b842f009502de5759a8880972bac02540a980f2358c0548b793156198c6bc98f91a5902a603c8d6300ee19f433f80b71af101e603c80a91af101e605c80790ce62de205cc0b9017a05d40548d7900ee1a24696877b00f22de461f841b259a26544c888fb117e03246538e29179a6a24a6180ba8193065c05ec0a91af201dc05c86891a5a1dec03c8b79187e4b344ca88fb00ee02e43448d2d121202ee6878d45319e35b205cc0a91af201e45bc80b91a5a1dec61f87c708364b344ca8993120a22b405d86430e9e1d2c2888f491a1e46d484f93e9249e6a2406281e900b61084196839f075102ee0548d79017234b43bd807916f230fc9668995120a01dcc1881931a1e570c2579750817302a46bc807706ba35cc03c8b790172329c20c8a3d132e21944c888bf132a253c47d878f2552191495281750a2e30fc71494b91abe2f3439887412b3a343c3e08d6d017616549b580c501aa12bc25f96a5040a1be404d839904fa10f205dcd0f0b3614b424d8d448173638403b40b7a79a34b2054c0770d16510a03cc077031e605403b868d00f254ac69696cb1a1e16742db8d79351245c470b8427249d01e603b98231af219bca958d2c80ef318403c807716f202a46bc8431295d02a603c807716f25f8ca8740799aae01e46bc8ca7082e02a46878b0f1ac601dc5bc80b7132602e469691b50a063514a3e8d6c8173246433587cd1a8a4b0425798fc816f063c6bc8ca7082e1a046969a890d22036c1249296815301e46bc8ca700ee2de46ab8d450152358c05b89c31a5902de20b8681132609b46b640a9994e35e420b85bd183d029621594ae80f301dcb6c8b7880ef074c03c8d7912be01da04bcfdf0d7e3f7203ccd57183e35141b6841b0d0a1f6c09887cd0b8653646b9878900f209ec9bd88ab115a25bc4c98733323901e63e687091ada12bccfd940680ef2de46ab8c3f0f9a52bc6538415085233ac6a29347122e1cf460f405b884e016a038c11d01d5017e038900680b7017c03b8465013201e40e39a7f00b5017e1888359013201dc2328079038e016c08b805f08d24f2c9d187d7267a57fca1a405b80ee119404c8079038e0c5c0e8805f06b2016c2148469200e18dcae782830d42025c2f282ab06220a3c99e8521289a03c405286cf1d7102967978ded1d323f4c16296c5275236aa03cd4cd00be016c232809900f25e740d5816b1cb101e618b839280ef017c02d846501320c5c03b81a7299a0e4a03bc07706b210a4141805f00b63efc18b846508d2026403c809732c2029405483871caa075c79040a99d56075c833409780f249fcc9f83871fce0774755407786b210a4141831701fe017c02d846508d202643eb82b300ee025c0af8fbf00f21b348fb40a5b28241ea04bc09908d2119402f87d7056603c4a1a40778fae0e4c0d381af02e6462408a405f869a017a03ac1cd0cb60a3a039d29325f61552038cec5070a128202fc35908521084137405da906065c4be95da80b710a4090405982d65af2008c84310f2004202bc1af2fe6197202ac8010ffa356a028c0770675010e4038cc0804b33744038d62801300249688009012a0ffc4924009804a002402194af19dd010e021804ba95e6a22021c009004a4fe413082cd27f24f445d583e1045a05d40cb9a7503824c546664025801200743fc841b1882002400e87f90836689c1ac87831e4e35d41ff95ef0676028caf9401d845a1fe405e400980121ffca5782f5081e20146324009a95e095421b87ff100a0542003c54727490016aa684d28007001c191832500b2015c0028009062654b402194cd000647ec8e58e331f1e012c8dd915e8007) (q (ReplayFast.packedGroup 6 0x53225bc2eb249a1d4217cc1fd052a0be426d87cf061a0d0217cc1fd2ffe601496294df05f212663e7813e8917170c06694410a4663346704489998a32c4667990f19a90e4e2448cc48173007404d84050172071a17cc1fd2ffe4b4412b980509be4b14bf4801d2fca537c14a842d085e1294ae49a1d062e0c4418682f901ce0e4a244ccb10936333a1c9c09b080a09e41c9825d0a5d10b611b827508430c4409f43ed93821b1c4e086bf012e3a8c0f4905e87930b6c05943b9880a452a140c1c921725e0a085c74702160fb20fcc45d03d70a7414041e7a1620ee4d3d88b91b7a3cac44e84ec809f013c00e40cf8af613bc693404f8466033c0274183a55a163c1cf848a819f03dc00e81832b56079c0de81bb2a265da406787d700d221444b541e7803a060cad594af03ce41d435f877083cf56ac30381e683076bac0c1801d079207e40f5909f0d9242920c1d4af030606f4bb48261205e1adc8144183803a060c29e8770830752bc07b97e90c0e060a1f6d42f0891079e32f8b6117de10fa0c1c65f16c24a9c21f404d83ce013473481e51fa9013e0c1804e874300745b086a1029b053480842f58d4233dc32e8dc48553077426584a484df1914a43849884cb30546ae94c917810536b6e8e0e803300641d092bb1e3100661d0805b08d6109c00e842d08c64aec1de85ad2f3a006480391dd0912074417e82f504dd00661d08427003a0ef42d683bb2576118c2bd85810aea03ec00c82a90aa2248c2108323098204cc8848055029a0994098901d07da0c6c827442d80fa401407d8797077a248c7e443a18332069c13e84b7003a10b43e884b7003a06641a884ff07420e740b684eb2d2662321d0c01d2a56181c20298f902f60e8227fc1a7033205c450a92ef06f2623225bc1a7033209f425b44e9a55233da25bc1d302f641e495d8435096e01f417e84251b89131e72186cd1bf1130e8b686cd217d12de0e992bb0aea05ec83c84b70c860d7a25bc43520f252740cb87d309d20e8632e811486870d0c972435f8cba33dca914343898e15f2119c54304660072116cec935ca08b217ad4e505fe4c34c22429b819a1fec64a41f586be130c77a81f5209508b6ae68fd283f7084c9d241e7809a079c0fd8e5c82fb199c6b3409197a22ee45e09243175d007611692d1045a05f400e8403096d007600e880107422c8458a829b0122514c4bf92b905ea0e841a142f587422c5411684b332d2506c599817505e905f61d0817d16dd12de116801d10020d640ee833b312e0b24a17930d026d0e863fc801c85d30ba400f422d874208b2160c1970cb6506c9b482c0890b12dc12b43f583ba06e424243a1900a007217ac2bd06de2c2c1e7401d85ea00741d042f587ea0bd214fcc1519ba0eb462a40b58f2202d2006c29f0019052e0a5800c800b001400640958f2202521acc359001900263c88008804b1e440124319863200321ecc3d90019099e133800c86d70dac00640eb81d600320fbc1f70019028e051800c867f0cfc006400f801e0032275ca3b0019139e273800c89bf63ec00644db9c260032011c02300191366c48800c821b04340064495892a0032269c5330019133e26d800c899733f400644c9a5ae003220fc41f00191026204800c80db01b4006426f8f2209ba220c44100191316526800c897f287400644bd905e003225cca8500190dd61ba800c85cb0b9400644b78bf20032259d459001912c69e8800c82b3056400644a791de0032089c11300191296870800c89474b0c006449f8b0e003224ed5810019124e924800c891f377c006448da1ca0032244c7911fc9121674b800c890748cc0064481a47a003223bc591001911c6860800c88df2834006446dabea0032234d8a70019119e848800c88cb32dc00644598f223d22229d90b00191126728800c888f3be4006407780ee0032222d39b001910f69ae800c88773edc006443993e20032218c9ed001910ae4f0800c817f02fc006441d948e003220cc47100190fee593800c87e3156c006407180e200321e6d74500190f1e3c89ab88787639400643b7b4f200321d9d84f00190ea63df800c81d303a4006439f934a00321cdd5d300190e66aa6800c872362140064385a28600321bdd90900190b7e16f800c86f366440064369b15200321aec6f300190d6e4ea800c86af64f400643558f22658a1a9d84300190d46b02800c86935c7c0064345aaf200321a0d8d300190cee9b0800c867362540064331b0720032192d2eb00190c7ec05800c86275fd40064309af1e003217dd7f100190bae974800c85935ccc00642c592720032160d6df00190afeb6b800c85775b5400642b3abce0032158c7912c250abeb05800c855712c400642a98f225692153d3f300190a8e9d7800c852b4fe40064287a81a0032142c8bd00190a0e312800c84ff4fdc0064275a7ea0032131c9430019096e9f8800c84b34e740064257a6be0032121c791273108de38e800c846b0d6c00642278f52003210dc7a7001908563d2800c84271e8c006420f8f3e0032103c783001908163c0800c83fb1dfc00641e38efa00320eec769001907663b3800c83ab1ca400641c18e4e00320dfc791251106e61a8800c835316d400641a78b6200320ccc5af001905ee2d5800c82ef0d5400641738b6600320afc7b1001905463d5800c827f) (ReplayFast.packedGroup 6 0x58320dfd2d1036f20040928cbb033e06d40088cb3021212f45cf419f824a2bac177419d83721004164955d058e0aa41cd84d8825b0d6410283cd05461314201846504fa0ea422341258ff21ffc6008cb9024a340c622812d0b7a2902096caeb082e06d2092ccb9024a30046838359025a04fc38583a9036e0672096cd0706b204b438583a90382084c0cf828504fa635c0258baf07fe266c0da412d86a20d641c88c45175e04b40d3819904fa1f5ca95801d0ce606fc0259835006906fe1ac83e307fe605c0da80e508be342a096cd07175e09a462287e519e619bc0df8cb103ca04b412494972cf600743529a3102623fb2096ccb106b20e4423e81e1080e3d94ca78643036a04b4b4641e587c60ffc10f81b483c332c41ac847d317a380c203968d329e04b40da41bf99e61dec1ac839101d2341c5418a7f136200741da995d036a0ffca44419f9a0e1c2c1d481c12c1a067c5d781b793362bac0da419f880610ecc6b419d894a2eba092c7e505e504664028be3184503660ec85390ea1033e88083388077007401d8ed50d920a247e086a5019e1822057c0d104610156884813100a900fe00e807d0c6a02bc54084e1059a2bac00a859b0c1e281c352855d0f1e5bd42578a7309e20d0c7de803f065a0a4c0df85a7103e149c41c86cf1bb20494b338dac80630c8419180d902320974018419b88e2190a0bec1d9067500560be99450022027c2cd817d300a257ca51865b1212066c0d1819d12d600520cec19f0346168404f895f002a52bcd18846b170a1b0c15b419b82fa196c008809f0b3639da0bed8050022168c2d0880119e505a600e942102f9053600f841b17a104b6074819b08460f82088d45f01e102ce14b80b28217104c2078c6481ef0074b9f81ab036e01f2047c807052a023c402842f06ed023e40284370022315400e8bd9097a023ca0c801e81eb004432e8cf721f5039611b835b0aee04fa064c2570d361a5418c407fb1f20074072807f00f71f3403d407fb1f24f34a57831901ca4aec32f801d080e6014064807f188231141b783e51491032600e817f295e101c07a864b019103d61f784bd003d0396c7c93cd295e0c6495d865f003a101cc028cb101ea039462840f5803a0e5c1f483ef097a2e82072c37306fe085c0728bbc80ff63e403f801c81cb0ae41fa40b989720704215407f97f203d45ec406f8372621a01cd7711b6e07840f28da880234b4414a807f04ae1a4c00880390c720be4abf8dc9042a1f5a008c06f0136095c349803900fe02e400881a30c6e0be408886bf23e2116c8de40b9b3720efa008c07f0072095c0d081a30d1653c40cf806f0c6e1a3c34982f9002241e424998b9027e56c404d82372ad611ea008c07f0072095c0d081a30d2601bc31b868f0d160be405c82950136101c10494f13372067c0ba801d03fa0f7490390b70ab2039400891e108aa2e0a008c011069d039676091ad1c32451c91c83c880230cbc3eb870b046e55ac00891b91eb246fc8bf9000802348e49e793c9068e07ac80d84e309ba0dcc44c82b709f2454c7be91a90bae004205cc07f0072068c0d0834880ff01bc12b80390c7201fc164840480ff00e417c82570c6e01bc04d8e5880df065c01cc95f052a095c347868b00fe0be448487d7046e55ac968809b1fd6101c34981fd01ca00e403783770172676ca96810b062e03dc1918641062a0f3412781bd2b6605241828141029a04b469e8bb9145230220a6c15b18a2303c1d691ec825b3fdc30884751c7a421c7c09227237a432c39b40b981ca095c349801d0d160be409686410172112436186bf06ce426c81f81e91dd104b600e81bd292e42143649087204207a476640b9803a0534320406f80fe095c17c868b12121f5c07280390d1e08dcab592d101361c2c7f58693003a02e4402848900de04b431a814d88920d9c1b18ef102ce1b24243412d84ae1a4c34792d100fe0be43eb870b0136039401c80b9100a1a2c244806f046e19040de84850e1620142448407196a534c4c38985129e22b4d518159042a0074c22949704f64214a3b8c3280df08ec203801d0cbe07f4062810b062e128c1e687530fc6261c4bf93ed10be080c09882e917a900e6968809b04ae1a4c17c81fd0072042c03740e5a5a2095c347869314ba07ec01c40b984a662e203fd2d100fd029e0da8c9f0936323a03fc07f0a22136c0ec82570d261a3c05c80392a5a128c39580a6817355fc275407f92be095c34586930d1e0be403f408f989a201461b407fab8e0d848e784a52a260f640b480b880df50d42029415079900e60478275052a095c349801d0d1e1a2c17c814d1f7a00fc1f694a500a65c4432d801d00a65fb44f1807f0072056c18e9a4900de0a44072823f047a4f3a072c291033a03949e78613025a3f7218ec21b1b91056e6588393100a34cc24d8d5080df0d84037405380a639bc82e81e90729053612b868f0d261a2c17c8145029a49ac73b414d84ae1a2c3498145028e0be4015829525fe1a3ca52865b0fae0a540fe8f2306ea08540ac408f84ae1a4c34582f9029a023c3eb814703aa08dc015828a829b095c349801d05f20fb4a5282f904ae0a54349801d0d1e1a2c0a6831d09b505360a68feb02b62a6c3eb89e325fa00e418891af00fe0c74d24806f093a2a248c0414d8fa20d84210404d809a))) (q (ReplayFast.packedGroup 6 0x10cc34f4017820a005a007c017002a0034003825716c2093c044951302360b3400a87d7042a003c032c1bd333d003e00a8207001e04940c584ad1c71003e00a83572cde003a00bc015001a001ca898017044e1f5a00bc00d000e544c3eb801d000e0054a89824f02c2095c5b080891a4e046c52e815700ca06040b3820f2b66568c2f58bb70306380c0388017139a0c020c1c01507a65ba40074181889a068c0334065800e005412b8b6114ba093c0ab80891a4e059c0b081492a260074032870b046e4aac3fc818880cb046c58d81f500ca412c7d480670b8e0f54549923e82af005412b824f02c206940a5c53906d6013a08ec20702bd018667b865d003a0d7c0f8973f2f45001e0a5811d002a052c0068257000e045432e8207059a0364727400782962c6c00a825716c200740068181000e1b34030912b0cba06c40e181c50a42418c79d8df902ae5a6441688452a9618443fc8cd6800f095c5b0801d224e4a0c32e81b1214a41c484580071c9d060658d8cd519de337403d85c9224e4a0c0d88ff1214a0f4448e947e823b005412b814e801b095407f8255001a047400a81812cc6007414a86a116c20c7c17e8cf703bd060612a800d002a52d414a86a10465003612a800c82f33ab466e4113961e3372006c14b023a0054089817b034e0664006801d023605e430e8cf702d60594a9183d5229505e608e8015022605ec32e4113802a047408d814b04ae0c7c089812516c205e40c0865d1c71060610295573132120a0bcc2052d4a0d6c0c1400d801a052e4af86a0801b005408e800d2fd1047612a801d002a052c14a86a7258a03fc08e966302ca09c40ed414b84aa52d400a825501fe4b14273811b024206441ea96c7029619748a5414b84aa005427380ff258a04841eb801503b2081c1bd87cf02a24d1406c800e824300741af807d03b20c9c19180a8823b08cca2583a08237095400a819c816b145c344981681633054604976d180900564038014814b1714332864714cd025e32a8bba802b200400a87fd19dd00565fc87e512be002404b959d014a025c4af8c7706de559c00a8cdd1982198c3ba85a10a0e332cbf08929120a159c257892d2716243c58d87e512be002406085c518ee00740bf82c3125e0cdc4b9979b07c61cc485683350f3a1c2c37797e719cd029604b895f0fca0024ace8cc119aa257c63b8ccb002a3374bf0892719c209b409040979996005466e895f18ee2ea4202896b0eb20af40009419003a63e40c08cc0802b1f944af80090cb65b4403d809f2ffa007400a980530de13e40da904704861b1c04b40998c9602564b582070c3e062412b82952db2197c203801d023a03346128bdd18e22e5c092836d121a61a406481d90e160eac34f834106d21f5c021c177140d00963e9804a801300240128125008602946a44009804a3c6400483e3012a012c3e98929024a352404c8d670cba256432f8456813300940218f19012a308c7d6800907c6012cc5f87d319560dbc1d588a7016a026405892a92d66665205ac0251e3200241a698be816304942d187df0eae02c40d792a51a6205e4b598503256a393c82e88f511fa197c34683c511fe00743a193e903ae362a04cc2ff297a097c4d8838d0236071c14780b50c0d025602189371252009478c81250b4632ac11d8249003a4ca46b398351a6219c404a860f1f5a1b4204ac125004a010c65589291e32092400e93291ace60d469885032d66026400483e30b4662fc0a5846b012a492c83981bb10a1052e09287d71f5a35246b880f38e16575a004c0251a9224a446180251e3232ac079840318462f44ad794a1080e05d4004824900860614c528d312d665f84727868d1acd03ce09286531222009478c85a31ae218cc9468d671ab603cc0a58099306a34c4b5999290e1638fa0a5c49b114e3c64655804b18460eac1b79469012a0e2c5e895b704be0d34385879705fe38fc15891b681e709244d8868d08b2688a052c8fb27da35c496d98cf0e165d6c9c38d30808700946ad8c650f9a32ac1b987df024a3eb46a486110b865eac6b84025804a03cc04f819f31f21a4c0528043100e01ea021c14b024a0d5402141b5803a40fc9a59497270a426c88e81d71dd1067e00e8025002a03cc04f8125295e201cc0296b3036a39dc322819f080e027cae387d70e1610a466a8ccb00f6026c24541b5803a525c0cfd2d109f240fc03dccd50c22332a012c07b25a2009203dc0f300f64b440a5c80719a901ee03d94af2db2052a03dc125033e01ec066414b811e10a462040f3a79a4b4440381252ace0074a21868b0296140cb5980f3019a1d5c5b38cdd26fe24a447d852d0922049432e8ccb2f5e33820a5c80725a23302092c14b036e32e440381e5036a07840a581251a2606dc65c81bf011e007420780111a0667a433394b9118a4cdc104ccf70c5d080e217829483cb04940a5895f1a2507860a581251a2607844af81b483c306dc1e083fc837f052c09296d91a2506de092814b25a2344a0a5c8050295067eb6c801c8297052c400819f003a10cc14a414b85e6049465d819f003a06dc0da83ff029506de09281b706e6311a0dbc1251806067c00e812519760924213805107560cc45d88fad30d234220cfc1b7033e06fc17981b5024a311c0968bb11f5a61d2096c207080604b42528349098a) (q (ReplayFast.packedGroup 6 0x18740b5813300aa3c5480a83871fd900b604f8b61258a0494bf28061078e1974d6d8e3880531f4c014826307e200b4c6b92d1343a187413c814902d600c45b086a10cba33dc8958fa923ca45bc90a80ef070e07e2018c7d3005a012c28b98170052098cbf283f1005a4b443e9804b07fe18740b598d7343a09e47a383e3080e007432f80e50062004c3fc8049005d00c600e94b5005200b401f8263024a009c32b803108f21f4c00e94b5005200b401f98d7343a09e41318125004e195c8bd97e507e218740b58f4702924b1421b89c12f0e6b6c1d393cf0f9e125cba18ae8807f098cbf283f10fa6012c30e816b31ae687413c8f47029210dc0929ad7038a00c454d8e4d13c669246d781eb053a0e1c1a383db1136011c422881f092e5552018d325093100be0098c8f18122ee469e995d144100b601482632fca0fc4a5a80bb005a687430e816b005e10d40cb982904f24a6c2c480e7006100be05d800d086900b605d802904c65f9409294b500ba00b40cb8434805b52d400e89e301a6027424d93a680530d640168317005100b6028831e805301acbf28359017652d400e87d3343a4b1402e842d0a2e11b4234805909e2134477e8029005a00bc0ac81dd2e2a5e0c7a3828f086a52747378a9b050200fc4f1406b86b202eca5a817b0436119c02e85171b91017617a801c80a3005413180bb01821a82013c027006a1f4c0288027006a1f4c02e83ff00950176a95801d004e016c2039a1d006a1f4c30780910022098ca5a83f131ae012c09297e504f218741f1814902d63d1c0358193032a01741ad834304e901ae02583e331ae007402d843700d6278c72680ad0bb607144e0406b803a101c191827500bb01746328c2f18a201ac62e405d863601746558c9517ce31cc1b682e680bb4fac02e8d55177a117c6ad405d8b8617da024c04914622c0c5098abd00ba51da056cdaf3492278c54d849b092e0a7457093ce8123009c3e9952b013e00742038517006a1e3c3fe80091ab632ac63294e1268e2f4448b82bd117e287c1f1804a80d74f041734027802a081404e80270a2e1a44cbd861d3496059406d98ac804f01ac00a8205004e077420e9a4b05aa02740668cf70cba04940e980bb0fa65f9406d94e3080e024424d920123a24d0c88840919ae2490c6ae402780d60274066800d343a005405d8027012233dc32e81252fca02b40614091973602445d4840d17a1030e064849b1c6e474416d9160815b09ccaf882cb3119009e035809d019a197400692c5343a00540618027059e6234145835b09820164d2583b880d7027406692c5343a005405d80ad037201ac0618a2334da14649d9406b819a4b14d0e8015017606e40619adb00521464035831104ea4d3c05093b280d7036c11c822f00d600dc9d940ad81ae005404e80cd0cba4b14d0e80e101c6003407a8037015a0ee207ac09d019a5f9406d8cf70cba049400692c5343a1f4c0a98ad3027a03d407f8e1b1b66110c1718cdd19c20a644e440ff841a170207ac0db045e024c20281ce81c7036c9629a1d02ca288cd36835d08ed035ed0e809d061a035c07a8a23002a02741888275343a0c3420380cd2fca036c67b865d024a003405d80f5006e02b411381d105020f8c0ba8225070a038c24d80ff1ae1038e76e8f93206e4444934925b24ce038c25a40ff824a126c0538d511256357207ac015062209d418680db019a197410280f50c3a692c253816b06660a0207ac0db002a0704278847681c300540dc40cd8a1a00540bd9355002a687496280cd0a1a098c0bd81d901c201ac2c4929304ce015c6e4822e81c30054286817b01764eca066c50d02f669b41cf822908d1027600a80bb013a049413180c10d420afa060c50d002a05ec0ec82050cb6124cb2883c332d65d7a04ec521002a02ec00e831b0c1e5f94064849b0eba030404e82c501c2194c06640e1b17233540a085c314f103363078015017603243ff8d5b0b86047ca1d40c999c21ffc6b840c1802a02ec07f87d30c1e030474a8c768183005405d87df018233bc66a85c30f8a2d24cb240c18936005405d801d0816030422e843521fd030600e824121cd027632e8cf70d42499a03fc0d30ec24e9cbec87e280e301c44588d7680e344c40388d310ffe3302038c6d50ef201fc04e8071174a64145de409d8a466414628407f822e3352038d11b0536641464f40458182011404e80c100e210d4c8c807e813b0054086919080ff0054060807105f610d420381d912d6032403f80e102de072c112846f1a2e414c04e8b1b1b92113a064c0c1002a01c417d896b0a1a143c34e8d172d12414c8fa835b060e33445db829f0c8e3524647845f18990306a43800c808b032406680f50a1a04144b580c1297a5e5428a80450399041668b869d20a6041491140f5802a0334064807f01c205bc0e880c112d603d4130810506a6414a082c26b1636191cba040f5a4421b1c87940cd81920054288809b00fe03840b7816503a2072c0c7801d04c2084411692210d8a54b40bd921c8193005405dc071052901fed0e861d086213dc1334071802a07f4008807131f2032400e812512be033425e807f080a25ac08280ff145603d412080ba820b04140ab99b9077e3fac32e8f7b1455041608281578cba3962082c01533720efc0b380b90fad01c600a82570022) (ReplayFast.packedGroup 6 0x5c07c800308ae13ec693801d0036186c03594cd03a2583408081d9067d01ae0088dc5084a575402240178006005c0358a452b56181a035c0110006001400a813f089218ec5a8806a802f00440028003002a10fc00b8a45027e01ae3e7806e802f0044001843f3372001400a806b00f229740b980170732349c21a84c880f30054224806f0022007400a800d0fa65fa4d758435056617ac5b381f480d70044001843f000a0054035813f0382692c037c56b0d861afc93c406bb0622972033c3670696181a002c0110006007400286710ce627ccc6a40058006019c2b9802b00d60014020406b802218f4156806a80830044069801d028e010432a87f92096335c0988c428083004466a8cc119de310403d9096800b00442b9802b003a09043ff880518ca042c0358147000a05746ad80410d7e0d2c824406b802218f40cb809b086a02da033c003003a0114031c01101a6053c0c487f919ba31042988bf880c3004403d8cd519ba330467787c50ce9001600880050039011600880d335ba191c17b400584821ffc402912b02ba0d9c82540038022005400197fb00c60434033824502e2186c68b8005001a0114030855703721012033c015000602fc03380150006018c086842a80c3004400197fb1a2e2c6c03040638006115c00a8245017e1f5c0318067840e0d02031c01503b20e740b982af08e25244b834061802200541ad927300870a943fc8a08800755b400180432c1a16e412384571a0a0c2a021c01119ee13bc27d84f5257a345c933928301a618440ad4003802a03e41228247099e0d7400199df0fad000e07c8015048a091c1ae84cf2ada010c00880f90fa633dc092801503661874049927d250e485406984d709e213dc8d892190b4a0a840aa800306ca499a02ec01103a6506c22981750572357a02dc01133650146a61812c808f1fe4008805b15d6011c1fb87630fb220041ac820700a2322c51c8a350ce23a446188ca104d20174a60890d156261a44c3898513121c2c27283ab05420ec447d88a5102e0d0409f87d7071e04942cd860f29be0fcc36880df31a2585c087950480bb004402d8aeb00a2195464840518022016c575804705aa0144092805d0caa004a02ec01102120fdc0e994c130ea25fc95c94a102ea506c62b405180220af41b7880107ee1d8c3ec865729822744c3a898712fe241495c8051294207cc02e859d0a0615a4bd484af06b6317a02ec0111895016e023805b024a004432b94c1130e23ec3b188050ff2330c67183f301a5016e0088015008e0fdc3b181d3100a1fe4661805b058269d4c9280d280b700445388a75002a0fdc3b182d518f202641b782bd34ea506c0ba94a1118623049f68893114a338c13494c9253e508ca2e8af3044264bc272812a808f011c02e8011008e074c575806100c6101c02d9a1710021fe40be820703b262fc5ce81a902e60d04a5b8ba506ba09f438583a9178612dc223941b0cb6144415c81ad02ea58fc16b84912351018e008804715d6018c3fc98be80c700440238aeb00c61fe45ce4063808e04e41b787f900c2011c031808f12fe01e403380c500de01aa047c011012e1f8a03cc011130e25fc482934d2572019c30682b90e721d045e1813508a5019e00881d3269a4ae430683cf056a2f0a030c011008e2bac031867103a6049432b87610ff262fc5ce87e3130e2414037806704f6018403c93e90e723b9cca940798cae1d843f1897f25720dbc062807903de01ac1e74079818a195c3b0995300d70ae4400844480c3004432b8aeb00c61d843fc98bf0fc6261c47d92b51312205c4bf92b9130a22b44828b9d06de276c2ce8671100a101c03099532252007c06381e92c321ce40eb83a3105a570c36883af2bed019e008804715d6018c09287610cae1fe4c5f806f173a2014033840700c2654c06282b910021362033c12500de074c033806a80df20041ac406b8cae1d843f18987120a0ca4ab180c50b3e0cea033d6b306b2081c194956301f602a2031c0110ff22ed2030c0110ec2195c5758407342e1fe45da98bf25c6654ca73873912024fa202fc05f1b8a06c403e405f834606f40334047808e074c02f8060808f200420181d303ba0d24c4b952d261a011a030c011002a10d412c83392a5a4c34172405f95d6046c02ec011100a1fe45d540598a020d6422483910b3603ca02ad7e5095612b4949932f0c11011e103806e80474ab4c9a401180ba4b44008804704ae1a6405d401180aa00440478c408023011c10180470022509400e8055052a01641bb840706e6017c66e8a2b1aba2f0469083e70ebe0af446193ed11f6633c09281d900c23584bd48501004637241bc870b04c9018613a8311050d017e02a804706ee25ac0bf8373008e0a5420382570cbe016402a801107962304462933710ca646c6658bb91a7a3454555824103fe080409780c7043202c202ec047002212f202cc04704ae1a5405d4055900a011c4af8011060e011c96880bb04fe007400887e5097a025402a8ba330ea30ea02ac047002220146374051ab5e07bca5040498f162e241f64047a5a2005201fc01d009a598c0ed40399d8a3af414e900700fa06bc0d589bf0072017c25082dd00c500c6a0b8c151ace353464d8bc12a3a01e2016c0290fa60054c6b802d0a1a687413c809f16c252d400e878f32f6)))) (q (q (ReplayFast.packedGroup 6 0x21cc4b895cb27da230445194c928d21c2c1d587d7006a11fc025840707fe56bc048401595d60332004c8010ffa01c4049806d002a019c045806b0012520ccb480950c8a049404b87cd06da168c2e1861128fa1cfcbd540098ffa200404b88010ffa0244050806f019a0024045806b00ce021446094a102ea2422042c7fd100201c4049806d0122170c3698084814320043fe800929860052045c7fd004201b2042c381012901c640087fd01fe20043fe801500e22bac004407190021ff400a8071298601ba038d6cb003a20043fe801532d2024404a8415121206540c9817500da38a446193ed00e25324033407190021ff4385812701cd01b640087fd018100e602380388087191432a92a9008e010a034c64509d101366448c0530822eca011c50d004661ca01cc0630176531402f4031822a035a00bc7ff02263352007c10919b9001e9de80f1012100161ac83bd099e04fc3ea824d1ced000e00a8003000a003c0038e4f002e181c09d8031008210ac2dc80390106034411b84c9043a19744ba860480630214045957b0605005e0028255001e001c7278005002a005c06c97fb031e4de47918031010a020c0688235020202bc266968302860d6c0e3802b302e0a2c09b4031800e003c00b80d901de005410380051c9e5fec092985d0b720d44b8180d3100a01c200bc00f000e393c0018015002e06e40bb8069006201b402684c680db1524050404d801e001c02687d71c9e00140e987450a420d82018c007001e393c00a801700d21f5c10d800300da14e4791945e80230044018402f802200ba03fc01100fd034e00880d280e3004403841198022046201dc0110075042e008810a82430044137411f8022053208ec01102d1046e00882c0822f00440c4411580220cf2088c011023d032e00880ca821b004416c410980220bda083c01104c10416008856081ff004414640218022008207dc01105c102f600880bc81ef004424640f580226692079c011202d03c6008837c81df004465e40e780225d6a071c011022903860088fac81bf00446b540db80223a4206cc0111a2d004e008801281af0044cdd40cd802262fa064c0112785031e00893a68187004435240c1802235c205fc011188502ee0088bda816f004460840b380221a72058c0110d4102b600886a28153004463c409f8022335a04ec011198502660088c9c812f00446a4409580223192049c0111ab502460088caa811f00446bb4079802233ba037c01117a101ae0088d6680cf0044611406380222fa2030c01117f5017e0088b8c809f00445d540458022354a021c0111815005e00a8207001e001c727800503a6000c3228039038208dcab5925f098e011429097fb01b21d14026832105a2004402182f1002d013677986cd1d4d0116001800f000e393c00a80390382497c1098237040e0014c2e80d112f601141cd994305961362022c4c7002a473c202896b0986155c70184f301663b4201cc015040e0014001839106825cbc32e4007807201140018645002a19741cc8006802f0044021826b05da405c00b801119860a9433a40438022010c92340458072000c00a86190c361974020c1d9040e10ac19f81a902bd00e60028003002a00e44d886190f9e0b7a01cc015000a5fecc7b818f0336003c962835d02ca4ac426940178ff24ef2007c003002a003c0028245048e0d741bc81a509a61974103848e801f00540028245048e0d74007972f00060b7c045811108e1003e0028015048a091c1ae8003040e003c0a881d90cb9003e00a8177085655ec07840078022053c0c487f914120182002c0110006001c00b81bd034a013c01c80050206019c0078434800b000c00b81a5000a001c02780150902019401f40398022576c21a4017800e00140018039002e013c9c781b10136688a00bc011000600e432d8007003a010400b807c808300147278015062e126201fc011086900e6001865d000e001400e801503b200e4026804f05a6047201cc003000a393c00380150072688c0d88d05024100e600880051c9e000c5a880390faa00743228451086a0044203811b02f206241e893370ff24e7a01cc01503b200fa003c0050006005400381d90072393c3e7803f840e054201cc01506ce06ec09f8419038212ec2544007800a000c00a8007034a0d9c22486430cb9001e001865d000a393c00a81650f9e227c0cd40058006001400384fb2b56006c92f8039299a590c0e340398022005400384fb1a4e000c002801b2b56007403e804d200e00e432e82fd0135001e0028607000e2974002860509de16e40418107002a2e2430284ad007e1d1c1439428807f0044001865d302e190c17e809b12ba034c8a298d51f09001e00186450cb6018c00e40058022000c00a8007000a06940a58a5c807314e41b54005800e00140018015007e05cc2a08d27007100fe00380050006197428e97ed2d5e00e6008801d01ee39c41c184a10bb2034a00bc2fd0869001e0028015000e0704ae387d6800f00445228005003a000c00a8d27028a058cb248f230fae196c29c820f000e02ac1b581da800b52d400895ab09f6349c01f8003087e0074322805f200e18743e998f70292592422885391b9200e2001c0110006007400b80f908ae13ec693806b296a01f40028ebd1b8a10fc3e980452646064c020406b802a) (q (ReplayFast.packedGroup 6 0x1ffc0058001002a006400f8d1b002a302482a8c0f180a2f643bd9847003a5f8c5f38417323a264c1368c18803f002400c800b0002007cc188125004a302460c801d0ca601644d8401f80320004346801d003e24240928025802a2f646048c0518322634343401f8d1a007400c800b000200540ba8197003e0f8c2018c0517ce2e2cc91938b13321a1c5ec401f801218e400c868d00b606540c9801f0016009473b804b077a0b2409480210b520742012c0190d1a016c00f800b049609340d0800906b20aac07684410c11007e00c800b004a1a340138193032a016c31c801b007e092c010801e807f002402581712e4600141dd82c900ea10c42d44027804a1a3400580190002242400f801b001200742ff835907e2012c3ea8055263204fcb7189e2804b002c00c9831003e006c012401f80120d64125824d2cf6133a00cc00900160d6400f9835016a4a94344803508fa3c4400c8187027d007e000800b00120d641318125002a2f646049055181e306498c8409004e19ac946926312161a4448a93470039002e5fc80018016007c16a803f013631dc20280011996010462082bd002a5c8452c938b0b862664c8c983119aa0074344868719810106092800b003e00fc63b8015199633843fa95b5127a330495c952b3082007201fc00b2b4e3384005801f024a00fc4a2891319964a34ada8cd531c2330201fc00b003e1fd4665400b95d6005401f801d003e3c9c0058a13185e61040f685228017002400a801d1e4e19cc1ac82d5001623044c995af0d0e28f40268c730e4a12cca4584c101ca08dc1ad8c9f04f210440c6813f149e1c7a005c015003a3c9c0058991117e56bc00488e706b2327ca64929f0e160de40048453014d002e00488ad114a0db400a87c7003a3c9c33982d5147a002c1d2827b04ea112ca348d688017002400e80150ce63c9c51e86870f8e2294473836d0fb60eac1d883af0016010413484d529924a7c1c784e50ba6043c38c95e1024501060048d251ad21c94259948b09820aec208802900a5002e00482d507c60fac22580a30096322415d9835001500fe004801f03ee063c48480092fc60d6400a87db024a1d9401f877b0cde140c0208407008a240447b805327d6258415e8c9f319e323a029c00906b208dc1ad813f149e0eda022c00927d2570c06284af06b60fea020c0090b3a140c00a866f0ef61d94bf183590fb61edc61787c7323a4a3c4ca80c5120a570c257835b18e65ea415c8427088900fe004801518925f8c64484172b5e230445283eb06da09242138d251a52125200fc03f031e0104029804500ae2e945dc8bbd0c22170c00f836d002a1f6ccb289090249015e00489b1304a5b2c3228125177201645d24053807e2ea4a958003001254ac0ee8207094a06e41928351019e13f4b0682872306672a01fc05300122ea4c14803f0961014e0048015003a19cc1ac8045003e014c5e481e3046e0d6c1a084af024a015c5d9877b0a121a1a02bc00903c608dc1a08125174a0d6cb52801d054e039431f818d2072126c5dc40538012007408f80150ce628f44c988f300a612cc0928ba515d62e6c02b8bbd251a2ee202bc009174a049400a8a3d132222fc4ca93ed06b24a9401a8689177210240ba81932e4653fc24d8f950712082a029c009002a0074339811f147a264445f899511f6007c5d98053024a046c02e8b9a80a72ee4c678ba4808b00240284041801200543e38c4100a2007a01ec009078606ec189403b80121a5c00e817b03b201dc73b849f0c064a4c02b805280630054022803d016d008e0048089002a00ec38582370082008c092803100a22bac125849501b6004c06680bd080e0fe2018c009011200ec11b8023024a1c2c00a806500620f8c03340318012049400a80e3351e0b24035803100cd01ae16682fd07bd019600a806707c6201408b80fb290e0b340324067818e643c069402380120764ace83b30d0605ec131850d1b7e00c4b289873004601cc2c181bb286901063e8803b80120d143eb993902da058c1de8041027e39dc727865d35ae54ac01d801d062e014a020c00906a2021c13c816302da0d1407080810112010407183b907c6095400e845711960942020c009068a12b40928351002a1974a95801d0082321c17e80191196278c063849b01a5010600a8031080a00fc0839225018d005600a80ff0012077402081b9050d0106004804103ba081c1a882c3094a070421e99548083002419240218012081c0ec804102e60aba00ac00900de030404a806702220db400a8079129204641d695270e16504445188a52572235c103940b0122095400e82410216118419a8341012e126c092401580120084049806700de030404a80150756025c07f80350196076432d95a7255e03ac04880cd02ea023c3ef89412c3a032446188c127da13542e9929e806b60d405a804a802b00241ac80210126030400a813f006a03fc0d38199306a02d413e804a802b0254033836d00de1c2c00a9412806b002407480ff08a6032a010c111018200d4010806b07c60464066807932d2048404b81250c22157a01ac067012a0444037803500f2549c45188a92572536ca05801d04aa024201ac0c102220084035806700de01b401a87df01220ffc0cb8d8f2b2609da036c5c3012d00d60048359012a1f342f2836d0da6) (ReplayFast.packedGroup 5 0x19540f340078012002c1ac800107221f5c31d8307001a006c25f804b080e092400e8aeb00a2001c3398667020a036c4e88098800f001c91f400d801200340ec825a801b002400587d706b20e4431d813f006e1254c7b84270059002e00483590016078c1ad82bb046e03941a085fd31ee04fa005c0090cbe0d64000800b027e1f5c2cd860f001a006c30d804b04762bac02880210272049432b86d11266205400387e2801b00241ac800b027e1f5c01b8495084e0024006400b80120ea4005800f2e221f3c73b400f8012002c1d48495080e012c1ff800131ae006c3018e7714aa109c00e80110159002e00483a9092a101c02583ff0002635c0e0800b0036182473b822b041e084c00e88cb001e02ac01a8011808e1fe402f806301b6010c4e8400f8012007473b835900923b8413180f4801700241d484950016109c00482130162030c07b8517083e0b2c2398f56801700241d484951cee002c006c0290185002e00483a9084e1252003c7f901990006000800b000e0034575801d002a3c9c008800f17ce1e4c6044011802a3c9c61787931899003e0048015003a3c9c1e89337023a16f46478aab154e05fc104805103b203ac017400d8012001c000800b023a007400a8acb159e305462a8aeb193601446ae8bc1170e117ccae80111ac21a1c1538d2080170024005800704920d640008207084e11fc1de83bb0042014c2649861011a133ca6f8441001a197422b400db3ca02ca005c007001207da003c00b0002005400c801f000e0034001860f00d219740194007801e006400f81250002001c34b80170029007e00c800b0c1e0054012801f0019009600481d900060d140bd828303aa19dc727401f80321a5c007c00f00330024005860f0002006400f831f00ee02c401d92930079007e0008019003e049400a80690ffe337467086331995007e0058015001b1ffc03d400b8012000400f811d0032002c012800d063e2d9c32e9282801b0024012800b17f2000466e801f0032047400e831f024a2d9c006801b1996197491f8a8f19c1003666e801519aa003457f8b0e804b002c0008cdd003e006408e80b1004a17f400480771c8e332a012c009003e00040058019004a020c0d382a31752050413c9165346a1b0c85d916b020603f40de8454804b007c00080b1004a007c00080b10016337400c801d19c2332c01d992702490096000800b19ba007c00c801d049e05843048ce12526332cc93803d0249007e0038001002a002c66e8bf9188216f4665400f800e000400780d3002a0f4432380a5266e141c9cf8c05118e3122003c255000d0066056800280171ffc00a4001802a))) (q (ReplayFast.packedGroup 4 0x3e0048001000e001440287f9001e0074005851701520b240279875017d003ea958006801b0024259400b801208143228657024a0bac13183c306120c3c165996b0a5e3d5a003c007000a00043fc8116800f201400040058012001c007800b08c6003400287d3087100160048007001a00441de8021040e0d64002813f0906197434480b8801b00240058427003a000400383bd0042049432b805115d6011c3fc80bb00c661d402f400b8012003c0008007077a0084092865700a204e4575820707760d6423e805309920f8c3e995570fc625fc95c801100160074068835d01d20cacaf9802b0252003422b82230391003600081250cae04e43f1897f0fb200343fc80db0026043406f803101e60dc2008c009077a0d6406a827d0332133a007c009000e0ef4010820707760d64126824908d610442678053241e13240cc80dc801b002409f8391086226c432e40078012001c1ac800d049609341d481a50042133c3eb8fef006d0036004800100a204e410380070c8a0d64025849507c6109c3f1801d12fe4ae400582630cba00d401487d701721fe4011400b8012014457580010ff200e2003c0090016001c1d484570382012c4ad816b02ca052400d98d703aa09e407c849506b210dc0008427003a07ec0148ec500fa371402381ad0d8e) (q (ReplayFast.packedGroup 1 0x20143fc80090006001c346809f013a0494c8280c6801300240038005001a0494000800b0ff22014069800f058a6384027809f00c218442e183f700fd) (ReplayFast.packedGroup 0 0x400280090ff22014001801d008e0182001c007031e242400280d30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37916 : (runProg 6 (evenMask 217) (s37916,get4 s37916 0) p37916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h112 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37916 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u48 Z3278 48) 64),Z7228,(R u1 Z4 1)⟩,⟨Z729,(R Z4319 u91 91),Z7708,Z729⟩,⟨(R u78 Z1534 78),(R (R Z5361 u90 90) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2224,Z6801,Z2224,Z2224⟩⟩,⟨⟨(R u68 Z168 68),Z3496,Z7351,(R u68 Z168 68)⟩,⟨(R Z940 u23 23),(R Z4506 u126 126),Z7840,(R Z940 u23 23)⟩,⟨(R Z1658 u128 128),(R Z5530 u126 126),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2418,Z6922,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z373 68),Z3682,Z7455,(R u68 Z373 68)⟩,⟨Z1124,(R Z4730 u126 126),Z1124,Z1124⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R (R Z2660 u113 113) u123 123),Z7040,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨Z618,Z3874,Z7583,Z618⟩,⟨Z1296,(R Z5074 u90 90),Z1296,Z1296⟩,⟨Z2013,Z6193,Z2013,Z2013⟩,⟨(R u117 Z2835 117),Z7132,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3355,Z7252,(R u65 Z25 65)⟩,⟨Z745,Z4380,Z7737,Z745⟩,⟨(R u87 Z1581 87),(R Z5414 u90 90),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2296,Z6836,Z2296,Z2296⟩⟩,⟨⟨(R u65 Z207 65),Z3551,Z7386,(R u65 Z207 65)⟩,⟨(R u4 Z990 4),(R Z4556 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,(R Z5576 u114 114),Z1736,Z1736⟩,⟨(R Z2450 u112 112),Z6940,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3729,Z7476,(R Z461 u14 14)⟩,⟨(R u87 Z1169 87),(R Z4951 u90 90),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1924,(R Z5730 u126 126),Z1924,Z1924⟩,⟨Z2699,Z7058,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z680 78),(R Z4063 u91 91),Z7620,(R u78 Z680 78)⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨(R u48 Z2038 48),Z6549,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2895,Z7161,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3412,Z7279,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u48 Z768 48),Z4425,Z7766,(R u48 Z768 48)⟩,⟨Z1611,(R (R Z5441 u91 91) u126 126),Z1611,Z1611⟩,⟨(R (R Z2346 u105 105) u125 125),Z6871,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z274 78),Z3593,Z7409,(R u78 Z274 78)⟩,⟨(R u53 Z1043 53),Z4620,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1797,(R Z5606 u126 126),Z1797,Z1797⟩,⟨(R u48 Z2467 48),Z6982,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z541,Z3778,Z7508,Z541⟩,⟨(R Z1203 u23 23),Z4987,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1961,(R (R Z5781 u106 106) u126 126),Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z7084,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4126 u90 90),Z7649,(R u78 Z696 78)⟩,⟨Z1447,(R Z5170 u126 126),Z1447,Z1447⟩,⟨(R Z2082 u112 112),Z6738,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R (R u57 Z2929 57) u58 58),Z7182,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3462,Z7303,(R u4 Z152 4)⟩,⟨Z869,(R Z4446 u114 114),Z7805,Z869⟩,⟨Z1627,(R (R Z5504 u91 91) u126 126),Z1627,Z1627⟩,⟨(R u48 Z2402 48),Z6904,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3633,Z7432,(R u4 Z335 4)⟩,⟨Z1098,(R (R Z4687 u114 114) u126 126),Z1098,Z1098⟩,⟨(R u4 Z1831 4),(R (R Z5641 u114 114) u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2581 u58 58),Z7014,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z577 68),Z3803,Z7542,(R u68 Z577 68)⟩,⟨Z1222,Z5021,Z1222,Z1222⟩,⟨Z1984,(R Z5830 u126 126),Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z7114,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z712,Z4188,Z7678,Z712⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5329 u90 90),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2161 u58 58),Z6775,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u64 Z3174 64),Z7199,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7235,(R u1 Z11 1)⟩,⟨Z733,(R Z4338 u91 91),Z7718,Z733⟩,⟨Z1554,(R (R (R Z5380 u90 90) u106 106) u126 126),Z1554,Z1554⟩,⟨(R (R Z2239 u105 105) u123 123),Z6819,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩⟩,⟨⟨(R u68 Z172 68),Z3503,Z7359,(R u68 Z172 68)⟩,⟨(R u87 Z956 87),Z4510,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1689 65),(R Z5540 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6926,Z2438,Z2438⟩⟩,⟨⟨Z387,Z3691,Z7459,Z387⟩,⟨Z1128,(R Z4906 u91 91),Z1128,Z1128⟩,⟨(R u53 Z1888 53),(R Z5697 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2665 u113 113) u123 123),Z7044,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z626 78),Z3878,Z7588,(R u78 Z626 78)⟩,⟨Z1305,(R Z5084 u90 90),Z1305,Z1305⟩,⟨Z2021,Z6309,Z2021,Z2021⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7139,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,Z7259,(R u65 Z30 65)⟩,⟨Z749,Z4407,Z7744,Z749⟩,⟨(R u87 Z1588 87),(R (R Z5421 u91 91) u106 106),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2310,Z6842,Z2310,Z2310⟩⟩,⟨⟨(R u65 Z214 65),Z3572,Z7393,(R u65 Z214 65)⟩,⟨(R u68 Z1006 68),(R (R Z4582 u106 106) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5583,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u48 Z2455 48),Z6944,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3738,Z7481,(R (R Z490 u90 90) u106 106)⟩,⟨(R u87 Z1176 87),(R (R Z4964 u91 91) u126 126),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1939,(R Z5745 u126 126),Z1939,Z1939⟩,⟨(R u124 Z2710 124),Z7069,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4072,Z7628,(R u78 Z684 78)⟩,⟨Z1367,(R Z5125 u126 126),Z1367,Z1367⟩,⟨Z2057,Z6714,Z2057,Z2057⟩,⟨Z2904,Z7167,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3418,Z7284,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u78 Z787 78),(R Z4430 u106 106),Z7780,(R u78 Z787 78)⟩,⟨(R u64 Z1615 64),(R (R Z5462 u91 91) u126 126),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2350 48),Z6881,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R Z302 u23 23),Z3599,Z7418,(R Z302 u23 23)⟩,⟨(R u117 Z1059 117),Z4636,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,(R Z5613 u106 106),Z1805,Z1805⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6992,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z546,Z3784,Z7513,Z546⟩,⟨Z1208,(R Z4996 u114 114),Z1208,Z1208⟩,⟨Z1965,(R (R Z5788 u106 106) u126 126),Z1965,Z1965⟩,⟨(R u117 Z2741 117),Z7089,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z700 78),Z4140,Z7656,(R u78 Z700 78)⟩,⟨Z1469,(R Z5185 u126 126),Z1469,Z1469⟩,⟨(R u57 Z2095 57),Z6752,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3013 57),Z7186,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3469,Z7312,(R u4 Z156 4)⟩,⟨Z882,(R Z4461 u126 126),Z7813,Z882⟩,⟨Z1637,Z5510,Z1637,Z1637⟩,⟨(R u48 Z2406 48),Z6908,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3642,Z7438,(R u4 Z345 4)⟩,⟨Z1105,Z4695,Z1105,Z1105⟩,⟨(R u4 Z1837 4),Z5646,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z7022,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z586 68),Z3829,Z7554,(R u68 Z586 68)⟩,⟨Z1228,Z5031,Z1228,Z1228⟩,⟨Z1999,(R (R Z5855 u114 114) u126 126),Z1999,Z1999⟩,⟨(R u117 Z2783 117),Z7119,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z716,(R Z4262 u90 90),Z7685,Z716⟩,⟨Z1504,(R Z5339 u90 90),Z1504,Z1504⟩,⟨Z2194,Z6781,Z2194,Z2194⟩,⟨Z3237,Z7205,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,Z7243,(R u1 Z15 1)⟩,⟨Z737,(R (R Z4362 u91 91) u126 126),Z7723,Z737⟩,⟨Z1560,(R Z5389 u90 90),Z1560,Z1560⟩,⟨(R u48 Z2243 48),Z6824,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3530,Z7367,(R u1 Z176 1)⟩,⟨(R u4 Z976 4),Z4520,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R Z5550 u106 106),Z1712,Z1712⟩,⟨Z2442,Z6930,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z398 1),Z3712,Z7464,(R u1 Z398 1)⟩,⟨(R u87 Z1160 87),Z4916,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1905 117),Z5704,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2678,Z7048,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z631 78),Z3882,Z7595,(R u78 Z631 78)⟩,⟨Z1343,(R Z5089 u91 91),Z1343,Z1343⟩,⟨Z2025,Z6409,Z2025,Z2025⟩,⟨Z2859,Z7143,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7263,(R u65 Z34 65)⟩,⟨Z753,(R Z4415 u126 126),Z7751,Z753⟩,⟨Z1595,(R Z5430 u91 91),Z1595,Z1595⟩,⟨Z2320,Z6852,Z2320,Z2320⟩⟩,⟨⟨Z228,Z3578,Z7400,Z228⟩,⟨(R u68 Z1013 68),(R Z4586 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1773,Z5589,Z1773,Z1773⟩,⟨(R u48 Z2459 48),Z6972,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z512,Z3758,Z7490,Z512⟩,⟨(R u87 Z1180 87),(R Z4977 u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1948,(R Z5752 u126 126),Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z7073,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z688 78),Z4107,Z7639,(R u78 Z688 78)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨Z2066,Z6721,Z2066,Z2066⟩,⟨(R Z2909 u128 128),Z7174,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3425,Z7294,(R u68 (R u65 Z117 65) 68)⟩,⟨Z811,Z4434,Z7785,Z811⟩,⟨(R u64 Z1619 64),(R (R Z5479 u91 91) u126 126),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2356,Z6889,Z2356,Z2356⟩⟩,⟨⟨(R u87 Z315 87),Z3606,Z7423,(R u87 Z315 87)⟩,⟨(R u117 Z1067 117),(R Z4644 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5620,Z1815,Z1815⟩,⟨(R u48 Z2476 48),Z6998,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u4 Z555 4),Z3791,Z7522,(R u4 Z555 4)⟩,⟨(R u87 Z1212 87),Z5004,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1971,(R (R Z5805 u114 114) u126 126),Z1971,Z1971⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7097,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u78 Z704 78),Z4175,Z7663,(R u78 Z704 78)⟩,⟨Z1473,(R Z5192 u126 126),Z1473,Z1473⟩,⟨Z2143,Z6758,Z2143,Z2143⟩,⟨(R u124 (R u122 Z3093 122) 124),Z7191,(R u124 (R u122 Z3093 122) 124),(R u124 (R u122 Z3093 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3477,Z7334,(R u68 Z160 68)⟩,⟨Z890,Z4465,Z7824,Z890⟩,⟨Z1644,(R Z5515 u114 114),Z1644,Z1644⟩,⟨(R u48 Z2410 48),Z6912,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3649,Z7442,(R u4 Z352 4)⟩,⟨Z1116,Z4708,Z1116,Z1116⟩,⟨(R u68 Z1853 68),Z5659,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2622,Z7027,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z592 68),Z3837,Z7562,(R u68 Z592 68)⟩,⟨(R u57 Z1244 57),(R (R Z5045 u114 114) u126 126),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2004,(R (R Z5862 u114 114) u126 126),Z2004,Z2004⟩,⟨(R u53 Z2807 53),Z7123,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z720,(R Z4300 u90 90),Z7692,Z720⟩,⟨Z1511,(R Z5343 u90 90),Z1511,Z1511⟩,⟨Z2206,Z6786,Z2206,Z2206⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7215,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,Z7248,(R u65 Z20 65)⟩,⟨Z741,Z4370,Z7730,Z741⟩,⟨Z1569,(R (R (R Z5406 u90 90) u114 114) u126 126),Z1569,Z1569⟩,⟨(R u124 Z2276 124),Z6829,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R u1 Z192 1),Z3546,Z7380,(R u1 Z192 1)⟩,⟨(R u4 Z984 4),Z4549,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1726,(R Z5560 u114 114),Z1726,Z1726⟩,⟨Z2446,Z6936,Z2446,Z2446⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3719,Z7471,(R (R Z436 u89 89) u105 105)⟩,⟨(R u87 Z1164 87),(R Z4939 u90 90),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1913 117),Z5721,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2691 u60 60),Z7053,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z637,Z3886,Z7608,Z637⟩,⟨Z1349,Z5107,Z1349,Z1349⟩,⟨Z2029,Z6533,Z2029,Z2029⟩,⟨Z2878,Z7155,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3385,Z7269,(R u4 (R u1 Z39 1) 4)⟩,⟨Z757,Z4419,Z7757,Z757⟩,⟨Z1607,(R Z5434 u91 91),Z1607,Z1607⟩,⟨Z2336,Z6860,Z2336,Z2336⟩⟩,⟨⟨(R Z254 u14 14),Z3585,Z7405,(R Z254 u14 14)⟩,⟨Z1023,(R Z4600 u114 114),Z1023,Z1023⟩,⟨Z1789,(R Z5596 u126 126),Z1789,Z1789⟩,⟨(R u48 Z2463 48),Z6976,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z518,Z3762,Z7502,Z518⟩,⟨Z1196,(R Z4981 u106 106),Z1196,Z1196⟩,⟨Z1952,(R (R Z5766 u106 106) u126 126),Z1952,Z1952⟩,⟨(R u53 Z2729 53),Z7078,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4115 u126 126),Z7645,(R u78 Z692 78)⟩,⟨(R Z1420 u60 60),(R (R Z5155 u106 106) u126 126),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2078 u112 112),Z6729,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2921 57),Z7178,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3441,Z7298,(R u4 Z145 4)⟩,⟨(R u65 Z843 65),Z4438,Z7792,(R u65 Z843 65)⟩,⟨Z1623,(R (R (R Z5497 u91 91) u114 114) u126 126),Z1623,Z1623⟩,⟨Z2365,Z6899,Z2365,Z2365⟩⟩,⟨⟨(R u87 Z323 87),Z3620,Z7428,(R u87 Z323 87)⟩,⟨Z1087,(R Z4676 u114 114),Z1087,Z1087⟩,⟨(R u4 Z1822 4),(R Z5626 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7006,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z3797,Z7527,(R u4 Z563 4)⟩,⟨(R u87 Z1217 87),(R Z5013 u106 106),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨(R u53 Z2757 53),Z7108,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z708,(R Z4184 u126 126),Z7671,Z708⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R (R Z5325 u90 90) u91 91) u126 126),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2151,Z6764,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7195,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3489,Z7341,(R u68 Z164 68)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4476 u106 106),Z7834,(R (R Z916 u90 90) u114 114)⟩,⟨(R Z1654 u128 128),Z5520,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2414,Z6917,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z366 68),Z3674,Z7448,(R u68 Z366 68)⟩,⟨Z1120,Z4717,Z1120,Z1120⟩,⟨(R u68 Z1860 68),(R (R Z5670 u106 106) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z7034,Z2639,Z2639⟩⟩,⟨⟨Z612,Z3861,Z7575,Z612⟩,⟨(R u57 Z1253 57),(R Z5052 u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,(R Z5871 u126 126),Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z7128,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z724,(R Z4310 u90 90),Z7701,Z724⟩,⟨(R Z1521 u14 14),(R (R Z5350 u90 90) u126 126),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2213,Z6790,Z2213,Z2213⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7221,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3279 64),Z7229,(R u1 Z8 1)⟩,⟨Z730,(R Z4320 u91 91),Z7709,Z730⟩,⟨(R u78 Z1540 78),(R Z5362 u90 90),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2233,Z6803,Z2233,Z2233⟩⟩,⟨⟨(R u68 Z169 68),Z3498,Z7353,(R u68 Z169 68)⟩,⟨Z941,(R Z4507 u126 126),Z7843,Z941⟩,⟨Z1659,Z5531,Z1659,Z1659⟩,⟨Z2419,Z6923,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z377 68),Z3683,Z7456,(R u68 Z377 68)⟩,⟨Z1125,(R Z4731 u126 126),Z1125,Z1125⟩,⟨(R u53 Z1874 53),(R Z5685 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2661 u113 113) u123 123),Z7041,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z619,Z3875,Z7584,Z619⟩,⟨Z1299,(R Z5075 u90 90),Z1299,Z1299⟩,⟨Z2014,Z6195,Z2014,Z2014⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7133,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,Z7253,(R u65 Z27 65)⟩,⟨Z746,(R Z4381 u106 106),Z7738,Z746⟩,⟨Z1582,(R (R Z5417 u90 90) u126 126),Z1582,Z1582⟩,⟨Z2299,Z6837,Z2299,Z2299⟩⟩,⟨⟨(R u65 Z208 65),Z3563,Z7388,(R u65 Z208 65)⟩,⟨(R u68 Z999 68),(R Z4560 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1737,(R Z5579 u126 126),Z1737,Z1737⟩,⟨(R Z2451 u112 112),Z6941,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R Z462 u14 14),Z3733,Z7477,(R Z462 u14 14)⟩,⟨(R u87 Z1172 87),(R Z4952 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1933,Z5731,Z1933,Z1933⟩,⟨(R u124 Z2700 124),Z7062,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4067,Z7623,(R u78 Z681 78)⟩,⟨Z1362,Z5119,Z1362,Z1362⟩,⟨(R u48 Z2044 48),Z6553,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2897,Z7163,Z2897,Z2897⟩⟩⟩,⟨⟨⟨Z88,Z3413,Z7280,Z88⟩,⟨(R Z779 u14 14),Z4427,Z7772,(R Z779 u14 14)⟩,⟨Z1612,(R Z5442 u91 91),Z1612,Z1612⟩,⟨(R (R Z2347 u105 105) u125 125),Z6875,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨Z277,Z3594,Z7412,Z277⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4626 u114 114),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1799,Z5607,Z1799,Z1799⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6988,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z543 u91 91),Z3780,Z7509,(R Z543 u91 91)⟩,⟨(R Z1204 u23 23),(R Z4989 u126 126),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1962,(R Z5782 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2736 53),Z7085,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z697 78),Z4134,Z7650,(R u78 Z697 78)⟩,⟨Z1450,Z5171,Z1450,Z1450⟩,⟨(R u57 Z2086 57),Z6740,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),Z7183,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3463,Z7304,(R u4 Z153 4)⟩,⟨Z871,(R Z4448 u114 114),Z7809,Z871⟩,⟨Z1633,(R Z5505 u91 91),Z1633,Z1633⟩,⟨(R u48 Z2403 48),Z6905,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u4 Z339 4),Z3635,Z7434,(R u4 Z339 4)⟩,⟨Z1100,(R (R Z4688 u114 114) u126 126),Z1100,Z1100⟩,⟨(R u4 Z1833 4),(R Z5642 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2582 u58 58),Z7018,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z580 68),Z3806,Z7549,(R u68 Z580 68)⟩,⟨Z1223,(R Z5027 u126 126),Z1223,Z1223⟩,⟨Z1986,(R Z5833 u126 126),Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z7115,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z713,(R (R Z4254 u90 90) u91 91),Z7679,Z713⟩,⟨Z1500,(R Z5332 u90 90),Z1500,Z1500⟩,⟨(R Z2162 u58 58),Z6776,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3183 u58 58),Z7200,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7236,(R u1 Z12 1)⟩,⟨Z734,(R (R Z4348 u91 91) u114 114),Z7719,Z734⟩,⟨Z1556,(R (R Z5381 u90 90) u106 106),Z1556,Z1556⟩,⟨(R Z2240 u123 123),Z6821,(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u68 Z173 68),Z3505,Z7364,(R u68 Z173 68)⟩,⟨(R Z967 u91 91),Z4511,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1692 65),Z5541,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6927,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z389 1),Z3707,Z7461,(R u1 Z389 1)⟩,⟨(R u87 Z1156 87),Z4907,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u53 Z1891 53),(R Z5700 u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2666,Z7045,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z627 78),Z3879,Z7589,(R u78 Z627 78)⟩,⟨(R Z1310 u58 58),(R (R Z5086 u90 90) u126 126),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2022,Z6325,Z2022,Z2022⟩,⟨(R u117 Z2846 117),Z7140,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z7260,(R u65 Z31 65)⟩,⟨Z750,Z4408,Z7745,Z750⟩,⟨Z1589,(R Z5423 u91 91),Z1589,Z1589⟩,⟨Z2316,Z6843,Z2316,Z2316⟩⟩,⟨⟨(R u65 Z218 65),Z3574,Z7395,(R u65 Z218 65)⟩,⟨(R u68 Z1008 68),(R (R Z4583 u106 106) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5586 u126 126),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u48 Z2456 48),Z6949,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z493,Z3739,Z7483,Z493⟩,⟨(R u87 Z1177 87),(R Z4965 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1942,Z5746,Z1942,Z1942⟩,⟨(R Z2715 u114 114),Z7070,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u78 Z685 78),Z4086,Z7630,(R u78 Z685 78)⟩,⟨Z1394,Z5126,Z1394,Z1394⟩,⟨Z2059,Z6715,Z2059,Z2059⟩,⟨(R Z2906 u128 128),Z7168,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,Z7287,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u78 Z796 78),(R Z4431 u106 106),Z7782,(R u78 Z796 78)⟩,⟨(R u64 Z1616 64),(R Z5463 u91 91),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2351 48),Z6884,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z303,Z3601,Z7419,Z303⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4641 u126 126),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1808,(R (R Z5615 u106 106) u126 126),Z1808,Z1808⟩,⟨(R u48 Z2472 48),Z6995,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u4 Z548 4),Z3786,Z7515,(R u4 Z548 4)⟩,⟨(R u87 Z1209 87),(R Z5000 u126 126),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1966,Z5792,Z1966,Z1966⟩,⟨(R u117 Z2744 117),Z7091,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z701 78),Z4159,Z7657,(R u78 Z701 78)⟩,⟨Z1470,Z5186,Z1470,Z1470⟩,⟨(R u57 Z2099 57),Z6753,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3014 57),Z7188,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3470,Z7316,(R u4 Z157 4)⟩,⟨Z885,(R Z4462 u126 126),Z7815,Z885⟩,⟨Z1638,(R Z5511 u106 106),Z1638,Z1638⟩,⟨(R u48 Z2407 48),Z6909,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3644,Z7439,(R u4 Z346 4)⟩,⟨Z1107,(R Z4702 u126 126),Z1107,Z1107⟩,⟨(R u4 Z1838 4),(R Z5648 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2618,Z7023,Z2618,Z2618⟩⟩,⟨⟨(R u68 Z587 68),Z3830,Z7557,(R u68 Z587 68)⟩,⟨Z1234,Z5032,Z1234,Z1234⟩,⟨Z2000,(R Z5856 u114 114),Z2000,Z2000⟩,⟨(R u117 Z2789 117),Z7120,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z717,(R Z4263 u90 90),Z7688,Z717⟩,⟨Z1505,(R Z5340 u90 90),Z1505,Z1505⟩,⟨Z2195,Z6782,Z2195,Z2195⟩,⟨Z3257,Z7211,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3327,Z7244,(R u1 Z16 1)⟩,⟨Z738,(R (R Z4363 u91 91) u126 126),Z7724,Z738⟩,⟨Z1563,(R Z5393 u90 90),Z1563,Z1563⟩,⟨(R u48 Z2249 48),Z6825,(R u48 Z2249 48),(R u48 Z2249 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,Z7372,(R u1 Z180 1)⟩,⟨(R u4 Z978 4),Z4524,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1718,Z5554,Z1718,Z1718⟩,⟨Z2443,Z6933,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z415 65),Z3713,Z7465,(R u65 Z415 65)⟩,⟨(R u87 Z1161 87),(R Z4919 u126 126),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1907 117),(R Z5707 u126 126),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2679,Z7049,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z632 78),Z3883,Z7599,(R u78 Z632 78)⟩,⟨Z1346,(R (R Z5100 u91 91) u126 126),Z1346,Z1346⟩,⟨Z2026,Z6437,Z2026,Z2026⟩,⟨(R u64 Z2868 64),Z7148,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3380,Z7266,(R u4 (R u1 Z36 1) 4)⟩,⟨Z754,(R Z4416 u126 126),Z7754,Z754⟩,⟨(R u87 Z1599 87),(R Z5431 u91 91),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2321,Z6853,Z2321,Z2321⟩⟩,⟨⟨(R Z249 u14 14),Z3581,Z7401,(R Z249 u14 14)⟩,⟨(R u68 Z1015 68),(R Z4587 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5590,Z1782,Z1782⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6973,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z514,Z3759,Z7491,Z514⟩,⟨(R u87 Z1181 87),Z4978,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1949,(R (R Z5759 u106 106) u126 126),Z1949,Z1949⟩,⟨(R u53 Z2726 53),Z7074,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z689 78),Z4108,Z7640,(R u78 Z689 78)⟩,⟨Z1406,(R Z5146 u126 126),Z1406,Z1406⟩,⟨Z2068,Z6725,Z2068,Z2068⟩,⟨(R Z2910 u128 128),Z7175,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,Z7295,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z814 1),Z4435,Z7787,(R u1 Z814 1)⟩,⟨Z1620,(R Z5480 u91 91),Z1620,Z1620⟩,⟨(R u48 Z2359 48),Z6890,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z316,Z3611,Z7424,Z316⟩,⟨(R u117 Z1069 117),Z4646,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,Z5621,Z1816,Z1816⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7003,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z3793,Z7524,(R u4 Z557 4)⟩,⟨(R u87 Z1213 87),Z5008,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1972,(R Z5806 u114 114),Z1972,Z1972⟩,⟨Z2753,Z7098,Z2753,Z2753⟩⟩,⟨⟨Z705,(R Z4181 u126 126),Z7664,Z705⟩,⟨Z1475,(R (R Z5313 u90 90) u91 91),Z1475,Z1475⟩,⟨Z2145,Z6760,Z2145,Z2145⟩,⟨(R u124 (R u122 Z3094 122) 124),Z7192,(R u124 (R u122 Z3094 122) 124),(R u124 (R u122 Z3094 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3481,Z7337,(R u68 Z161 68)⟩,⟨(R Z911 u90 90),Z4466,Z7827,(R Z911 u90 90)⟩,⟨Z1646,Z5516,Z1646,Z1646⟩,⟨(R u48 Z2411 48),Z6913,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u4 Z353 4),Z3651,Z7444,(R u4 Z353 4)⟩,⟨Z1117,(R Z4713 u126 126),Z1117,Z1117⟩,⟨(R u68 Z1854 68),(R Z5661 u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,Z7028,Z2623,Z2623⟩⟩,⟨⟨Z595,Z3839,Z7564,Z595⟩,⟨(R u57 Z1248 57),(R Z5046 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2005,(R Z5864 u126 126),Z2005,Z2005⟩,⟨(R u53 Z2808 53),Z7124,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z721,(R (R Z4305 u90 90) u126 126),Z7693,Z721⟩,⟨Z1513,(R Z5344 u90 90),Z1513,Z1513⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,⟨(R (R Z3261 u125 125) u128 128),Z7216,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7249,(R u65 Z21 65)⟩,⟨Z742,Z4371,Z7733,Z742⟩,⟨Z1572,(R (R Z5407 u90 90) u114 114),Z1572,Z1572⟩,⟨(R u124 Z2278 124),Z6831,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z199,Z3547,Z7383,Z199⟩,⟨(R u4 Z986 4),Z4550,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,(R Z5564 u126 126),Z1729,Z1729⟩,⟨Z2447,Z6937,Z2447,Z2447⟩⟩,⟨⟨Z440,Z3721,Z7472,Z440⟩,⟨(R u87 Z1165 87),(R Z4944 u90 90),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1914 117),(R Z5723 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2692 u60 60),Z7055,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z641,Z3959,Z7609,Z641⟩,⟨Z1350,(R Z5113 u126 126),Z1350,Z1350⟩,⟨Z2030,Z6537,Z2030,Z2030⟩,⟨(R u64 Z2879 64),Z7158,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3386,Z7272,(R u68 (R u65 Z62 65) 68)⟩,⟨Z758,Z4420,Z7759,Z758⟩,⟨Z1608,(R Z5435 u91 91),Z1608,Z1608⟩,⟨(R (R Z2342 u105 105) u125 125),Z6866,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z262 78),Z3586,Z7406,(R u78 Z262 78)⟩,⟨(R u53 Z1030 53),(R Z4614 u126 126),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1790,Z5597,Z1790,Z1790⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6978,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z526,Z3763,Z7504,Z526⟩,⟨Z1197,Z4982,Z1197,Z1197⟩,⟨Z1954,(R Z5767 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2731 53),Z7079,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4116 u126 126),Z7646,(R u78 Z693 78)⟩,⟨(R u124 Z1438 124),(R Z5156 u106 106),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2079,Z6731,Z2079,Z2079⟩,⟨(R u57 Z2922 57),Z7179,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3445,Z7299,(R u4 Z146 4)⟩,⟨(R u65 Z849 65),Z4439,Z7799,(R u65 Z849 65)⟩,⟨(R u64 Z1624 64),(R (R Z5498 u91 91) u114 114),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u78 Z2383 78),Z6901,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u87 Z327 87),Z3621,Z7429,(R u87 Z327 87)⟩,⟨Z1088,(R Z4680 u114 114),Z1088,Z1088⟩,⟨(R u4 Z1825 4),Z5628,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2572,Z7011,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z564 4),Z3799,Z7528,(R u4 Z564 4)⟩,⟨(R u87 Z1218 87),(R Z5017 u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1976,(R Z5816 u126 126),Z1976,Z1976⟩,⟨(R u53 Z2758 53),Z7110,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z709,Z4185,Z7673,Z709⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5326 u90 90) u91 91),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2154,Z6767,Z2154,Z2154⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7196,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3491,Z7343,(R u68 Z165 68)⟩,⟨Z917,(R Z4492 u114 114),Z7835,Z917⟩,⟨(R Z1655 u128 128),Z5521,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2415,Z6919,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z367 68),Z3675,Z7449,(R u68 Z367 68)⟩,⟨Z1121,Z4718,Z1121,Z1121⟩,⟨(R u68 Z1862 68),(R Z5671 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,Z7037,Z2645,Z2645⟩⟩,⟨⟨Z613,Z3866,Z7576,Z613⟩,⟨(R u57 Z1254 57),Z5053,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2010,Z5989,Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z7129,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z725,(R Z4311 u90 90),Z7702,Z725⟩,⟨(R Z1524 u14 14),(R Z5351 u90 90),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2215,Z6791,Z2215,Z2215⟩,⟨(R u64 Z3268 64),Z7223,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u48 Z3280 48) 64),Z7232,(R u1 Z9 1)⟩,⟨Z731,(R Z4328 u91 91),Z7715,Z731⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R Z5371 u90 90) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6808,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩⟩,⟨⟨(R u68 Z170 68),Z3500,Z7356,(R u68 Z170 68)⟩,⟨(R Z942 u23 23),(R Z4508 u126 126),Z7844,(R Z942 u23 23)⟩,⟨(R u1 Z1663 1),(R Z5536 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2420,Z6924,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z378 68),Z3684,Z7457,(R u68 Z378 68)⟩,⟨Z1126,(R Z4732 u126 126),Z1126,Z1126⟩,⟨(R u53 Z1879 53),Z5686,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2662 u113 113),Z7042,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R Z620 u14 14),Z3876,Z7585,(R Z620 u14 14)⟩,⟨Z1300,(R Z5077 u90 90),Z1300,Z1300⟩,⟨Z2016,Z6213,Z2016,Z2016⟩,⟨(R u117 Z2843 117),Z7134,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,Z7254,(R u65 Z28 65)⟩,⟨Z747,Z4391,Z7739,Z747⟩,⟨Z1583,(R Z5418 u91 91),Z1583,Z1583⟩,⟨Z2302,Z6840,Z2302,Z2302⟩⟩,⟨⟨(R u65 Z212 65),Z3566,Z7389,(R u65 Z212 65)⟩,⟨(R u68 Z1002 68),(R Z4572 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1738,Z5580,Z1738,Z1738⟩,⟨(R Z2452 u112 112),Z6942,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z464,Z3735,Z7479,Z464⟩,⟨(R u87 Z1174 87),(R Z4953 u91 91),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1935,(R (R Z5741 u114 114) u126 126),Z1935,Z1935⟩,⟨(R u124 Z2701 124),Z7064,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4070,Z7624,(R u78 Z682 78)⟩,⟨Z1363,(R Z5121 u114 114),Z1363,Z1363⟩,⟨(R u48 Z2045 48),Z6557,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2898,Z7164,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3415,Z7281,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u78 Z785 78),Z4428,Z7774,(R u78 Z785 78)⟩,⟨(R u64 Z1613 64),(R (R Z5452 u91 91) u126 126),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2348,Z6878,Z2348,Z2348⟩⟩,⟨⟨Z281,Z3595,Z7413,Z281⟩,⟨(R u117 Z1056 117),(R Z4628 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,(R Z5608 u106 106),Z1802,Z1802⟩,⟨(R u48 Z2469 48),Z6989,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z544 u91 91),Z3782,Z7510,(R Z544 u91 91)⟩,⟨(R Z1205 u23 23),Z4990,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1963,(R (R Z5784 u106 106) u126 126),Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z7086,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z698 78),Z4135,Z7653,(R u78 Z698 78)⟩,⟨Z1455,(R (R Z5181 u114 114) u126 126),Z1455,Z1455⟩,⟨(R u57 Z2089 57),Z6746,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),Z7184,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3465,Z7305,(R u4 Z154 4)⟩,⟨Z873,Z4452,Z7810,Z873⟩,⟨Z1634,(R (R Z5508 u91 91) u126 126),Z1634,Z1634⟩,⟨(R u48 Z2404 48),Z6906,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3639,Z7435,(R u4 Z340 4)⟩,⟨Z1101,(R Z4690 u114 114),Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z5643,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2583,Z7019,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z581 68),Z3808,Z7552,(R u68 Z581 68)⟩,⟨Z1224,Z5028,Z1224,Z1224⟩,⟨Z1995,Z5834,Z1995,Z1995⟩,⟨(R u53 Z2763 53),Z7116,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z714,(R (R Z4255 u90 90) u91 91),Z7682,Z714⟩,⟨Z1501,(R Z5336 u90 90),Z1501,Z1501⟩,⟨Z2189,Z6777,Z2189,Z2189⟩,⟨Z3211,Z7203,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3321,Z7238,(R u1 Z13 1)⟩,⟨Z735,(R Z4350 u91 91),Z7720,Z735⟩,⟨Z1557,(R Z5382 u90 90),Z1557,Z1557⟩,⟨(R (R Z2241 u105 105) u123 123),Z6822,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩⟩,⟨⟨(R u68 Z174 68),Z3506,Z7365,(R u68 Z174 68)⟩,⟨Z970,Z4512,Z970,Z970⟩,⟨(R u65 Z1698 65),(R (R Z5545 u106 106) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2440,Z6928,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z392 1),Z3708,Z7462,(R u1 Z392 1)⟩,⟨(R u87 Z1157 87),Z4908,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1900 117),Z5701,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z7046,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z628 78),Z3880,Z7593,(R u78 Z628 78)⟩,⟨(R Z1312 u58 58),(R Z5087 u90 90),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2023,Z6361,Z2023,Z2023⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7141,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z7261,(R u65 Z32 65)⟩,⟨Z751,(R Z4413 u126 126),Z7749,Z751⟩,⟨(R u87 Z1593 87),(R (R Z5425 u91 91) u114 114),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2318,Z6844,Z2318,Z2318⟩⟩,⟨⟨(R u65 Z219 65),Z3575,Z7398,(R u65 Z219 65)⟩,⟨(R u68 Z1010 68),(R (R Z4584 u106 106) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5587,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6951,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z500,Z3741,Z7484,Z500⟩,⟨(R u87 Z1178 87),Z4966,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1945,(R Z5748 u126 126),Z1945,Z1945⟩,⟨(R u53 Z2722 53),Z7071,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4087,Z7633,(R u78 Z686 78)⟩,⟨Z1395,(R Z5128 u106 106),Z1395,Z1395⟩,⟨Z2060,Z6716,Z2060,Z2060⟩,⟨(R Z2907 u128 128),Z7170,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3422,Z7288,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u78 Z798 78),(R Z4432 u106 106),Z7783,(R u78 Z798 78)⟩,⟨Z1617,(R (R (R Z5471 u91 91) u106 106) u126 126),Z1617,Z1617⟩,⟨Z2353,Z6885,Z2353,Z2353⟩⟩,⟨⟨(R Z304 u23 23),Z3602,Z7420,(R Z304 u23 23)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4642 u126 126),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1813,(R Z5616 u106 106),Z1813,Z1813⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6996,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u4 Z551 4),Z3787,Z7516,(R u4 Z551 4)⟩,⟨(R u87 Z1210 87),Z5001,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1967,(R Z5794 u126 126),Z1967,Z1967⟩,⟨(R u117 Z2745 117),Z7093,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4165 u114 114),Z7658,(R u78 Z702 78)⟩,⟨Z1471,(R Z5188 u126 126),Z1471,Z1471⟩,⟨(R u57 Z2100 57),Z6754,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3015 57),Z7189,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3471,Z7329,(R u4 Z158 4)⟩,⟨Z887,(R Z4463 u126 126),Z7819,Z887⟩,⟨Z1640,Z5512,Z1640,Z1640⟩,⟨(R u48 Z2408 48),Z6910,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3645,Z7440,(R u4 Z347 4)⟩,⟨Z1110,(R Z4704 u126 126),Z1110,Z1110⟩,⟨(R u68 Z1848 68),Z5649,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2620,Z7024,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z589 68),Z3833,Z7558,(R u68 Z589 68)⟩,⟨(R u57 Z1239 57),(R Z5034 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2001,(R (R Z5858 u114 114) u126 126),Z2001,Z2001⟩,⟨(R (R Z2805 u114 114) u126 126),Z7121,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨Z718,(R (R Z4276 u90 90) u106 106),Z7689,Z718⟩,⟨Z1507,(R Z5341 u90 90),Z1507,Z1507⟩,⟨Z2196,Z6783,Z2196,Z2196⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7212,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3331,Z7245,(R u1 Z17 1)⟩,⟨Z739,(R (R Z4364 u91 91) u126 126),Z7727,Z739⟩,⟨Z1565,(R (R Z5395 u90 90) u126 126),Z1565,Z1565⟩,⟨(R u48 Z2255 48),Z6826,(R u48 Z2255 48),(R u48 Z2255 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3534,Z7374,(R u1 Z181 1)⟩,⟨(R u4 Z980 4),Z4539,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1720,(R Z5557 u126 126),Z1720,Z1720⟩,⟨Z2444,Z6934,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z418 65),Z3716,Z7466,(R u65 Z418 65)⟩,⟨(R u87 Z1162 87),Z4920,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1909 117),(R (R Z5715 u106 106) u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2689,Z7050,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z634 78),Z3884,Z7601,(R u78 Z634 78)⟩,⟨Z1347,(R Z5101 u91 91),Z1347,Z1347⟩,⟨Z2027,Z6453,Z2027,Z2027⟩,⟨(R u64 Z2876 64),Z7149,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3382,Z7267,(R u4 (R u1 Z37 1) 4)⟩,⟨Z755,Z4417,Z7755,Z755⟩,⟨(R Z1602 u91 91),(R Z5432 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2323,Z6858,Z2323,Z2323⟩⟩,⟨⟨(R Z250 u14 14),Z3582,Z7402,(R Z250 u14 14)⟩,⟨(R u68 Z1016 68),(R Z4588 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,(R Z5592 u114 114),Z1787,Z1787⟩,⟨(R u48 Z2461 48),Z6974,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z515,Z3760,Z7498,Z515⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z1950,(R Z5763 u106 106),Z1950,Z1950⟩,⟨(R u53 Z2727 53),Z7076,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4113 u126 126),Z7641,(R u78 Z690 78)⟩,⟨Z1415,Z5147,Z1415,Z1415⟩,⟨Z2072,Z6727,Z2072,Z2072⟩,⟨(R Z2911 u128 128),Z7176,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3428,Z7296,(R u4 Z143 4)⟩,⟨Z833,Z4436,Z7788,Z833⟩,⟨(R u64 Z1621 64),(R (R Z5486 u91 91) u126 126),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2360 48),Z6891,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R u87 Z317 87),Z3613,Z7426,(R u87 Z317 87)⟩,⟨Z1076,Z4647,Z1076,Z1076⟩,⟨Z1817,(R Z5623 u126 126),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7004,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),Z3794,Z7525,(R u4 Z560 4)⟩,⟨(R u87 Z1215 87),(R Z5010 u126 126),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1973,(R Z5809 u126 126),Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z7104,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z706,(R Z4182 u126 126),Z7665,Z706⟩,⟨Z1476,(R (R Z5314 u90 90) u91 91),Z1476,Z1476⟩,⟨Z2147,Z6761,Z2147,Z2147⟩,⟨(R u124 Z3098 124),Z7193,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3483,Z7339,(R u68 Z162 68)⟩,⟨(R (R Z914 u90 90) u114 114),Z4467,Z7830,(R (R Z914 u90 90) u114 114)⟩,⟨Z1649,Z5517,Z1649,Z1649⟩,⟨Z2412,Z6914,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z361 68),Z3671,Z7445,(R u68 Z361 68)⟩,⟨Z1118,(R Z4714 u126 126),Z1118,Z1118⟩,⟨(R u68 Z1857 68),Z5662,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,Z7031,Z2634,Z2634⟩⟩,⟨⟨Z599,Z3840,Z7567,Z599⟩,⟨(R u57 Z1250 57),(R Z5049 u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2007,Z5865,Z2007,Z2007⟩,⟨(R u53 Z2809 53),Z7125,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z722,(R (R Z4306 u90 90) u126 126),Z7694,Z722⟩,⟨Z1515,(R (R Z5346 u90 90) u114 114),Z1515,Z1515⟩,⟨Z2210,Z6788,Z2210,Z2210⟩,⟨(R (R Z3263 u123 123) u125 125),Z7217,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,Z7250,(R u65 Z22 65)⟩,⟨Z743,Z4372,Z7735,Z743⟩,⟨(R Z1577 u23 23),(R (R Z5410 u90 90) u126 126),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6833,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3548,Z7384,(R u65 Z202 65)⟩,⟨(R u4 Z987 4),Z4551,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,Z5565,Z1734,Z1734⟩,⟨(R Z2448 u112 112),Z6938,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z450,Z3722,Z7474,Z450⟩,⟨(R u87 Z1166 87),(R Z4948 u90 90),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u117 Z1917 117),Z5724,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z2697 124),Z7056,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z651,Z4051,Z7615,Z651⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R u48 Z2032 48),Z6541,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2882,Z7159,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3388,Z7275,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u48 Z765 48),Z4421,Z7760,(R u48 Z765 48)⟩,⟨Z1609,(R (R Z5437 u91 91) u114 114),Z1609,Z1609⟩,⟨(R (R Z2344 u105 105) u125 125),Z6869,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z268 78),Z3589,Z7407,(R u78 Z268 78)⟩,⟨(R u53 Z1032 53),(R Z4615 u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1791,Z5599,Z1791,Z1791⟩,⟨(R u48 Z2465 48),Z6979,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z532,Z3775,Z7506,Z532⟩,⟨Z1198,Z4983,Z1198,Z1198⟩,⟨Z1955,(R (R (R Z5777 u106 106) u114 114) u126 126),Z1955,Z1955⟩,⟨(R u53 Z2732 53),Z7080,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z694 78),Z4118,Z7647,(R u78 Z694 78)⟩,⟨(R u124 Z1439 124),(R Z5163 u126 126),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R Z2080 u112 112),Z6733,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2927 57),Z7180,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3446,Z7301,(R u4 Z147 4)⟩,⟨(R (R Z859 u89 89) u113 113),Z4440,Z7801,(R (R Z859 u89 89) u113 113)⟩,⟨(R u64 Z1625 64),(R (R Z5501 u91 91) u126 126),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6902,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩⟩,⟨⟨Z329,Z3627,Z7430,Z329⟩,⟨Z1090,(R (R Z4685 u114 114) u126 126),Z1090,Z1090⟩,⟨(R u4 Z1827 4),(R Z5630 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2573,Z7012,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z566 4),Z3800,Z7535,(R u4 Z566 4)⟩,⟨Z1219,(R (R Z5019 u106 106) u126 126),Z1219,Z1219⟩,⟨Z1977,(R (R Z5826 u114 114) u126 126),Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z7111,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z710,Z4186,Z7674,Z710⟩,⟨(R Z1497 u125 125),(R Z5327 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2157 u58 58),Z6768,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3493,Z7349,(R u68 Z166 68)⟩,⟨Z926,Z4496,Z7837,Z926⟩,⟨(R Z1656 u128 128),(R Z5526 u114 114),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2416,Z6920,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z371 68),Z3677,Z7450,(R u68 Z371 68)⟩,⟨Z1122,Z4719,Z1122,Z1122⟩,⟨(R u68 Z1863 68),(R Z5678 u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z7038,Z2649,Z2649⟩⟩,⟨⟨Z614,Z3868,Z7578,Z614⟩,⟨Z1293,(R Z5056 u126 126),Z1293,Z1293⟩,⟨Z2011,Z6061,Z2011,Z2011⟩,⟨(R u117 Z2833 117),Z7130,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z726,(R Z4312 u90 90),Z7706,Z726⟩,⟨Z1528,(R Z5352 u90 90),Z1528,Z1528⟩,⟨Z2220,Z6798,Z2220,Z2220⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7224,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R u48 Z3284 48) 64),Z7234,(R u1 Z10 1)⟩,⟨Z732,(R (R Z4332 u91 91) u106 106),Z7716,Z732⟩,⟨Z1553,(R Z5372 u90 90),Z1553,Z1553⟩,⟨(R (R Z2238 u105 105) u123 123),Z6815,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩⟩,⟨⟨(R u68 Z171 68),Z3501,Z7357,(R u68 Z171 68)⟩,⟨(R u87 Z950 87),Z4509,Z7849,(R u87 Z950 87)⟩,⟨Z1680,Z5538,Z1680,Z1680⟩,⟨Z2421,Z6925,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z379 68),Z3686,Z7458,(R u68 Z379 68)⟩,⟨Z1127,(R Z4905 u90 90),Z1127,Z1127⟩,⟨(R u53 Z1885 53),(R (R Z5696 u114 114) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7043,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R Z621 u14 14),Z3877,Z7586,(R Z621 u14 14)⟩,⟨Z1302,(R Z5080 u90 90),Z1302,Z1302⟩,⟨Z2018,Z6253,Z2018,Z2018⟩,⟨(R u117 Z2844 117),Z7137,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3370,Z7255,(R u65 Z29 65)⟩,⟨Z748,Z4392,Z7743,Z748⟩,⟨(R u87 Z1587 87),(R Z5420 u91 91),(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨Z2308,Z6841,Z2308,Z2308⟩⟩,⟨⟨(R u65 Z213 65),Z3568,Z7392,(R u65 Z213 65)⟩,⟨(R u68 Z1004 68),(R (R Z4581 u106 106) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1760 u106 106),(R Z5582 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2453,Z6943,Z2453,Z2453⟩⟩,⟨⟨(R Z466 u14 14),Z3737,Z7480,(R Z466 u14 14)⟩,⟨(R u87 Z1175 87),(R Z4958 u91 91),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1937,(R Z5742 u114 114),Z1937,Z1937⟩,⟨(R u124 Z2709 124),Z7068,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4071,Z7627,(R u78 Z683 78)⟩,⟨Z1364,Z5122,Z1364,Z1364⟩,⟨Z2053,Z6561,Z2053,Z2053⟩,⟨Z2901,Z7165,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3417,Z7283,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u78 Z786 78),(R Z4429 u106 106),Z7779,(R u78 Z786 78)⟩,⟨Z1614,(R Z5453 u91 91),Z1614,Z1614⟩,⟨(R u48 Z2349 48),Z6879,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z290,Z3596,Z7414,Z290⟩,⟨(R u117 Z1058 117),Z4632,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z5609 u106 106),Z1803,Z1803⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6990,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z545 u91 91),Z3783,Z7512,(R Z545 u91 91)⟩,⟨(R Z1207 u23 23),Z4991,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1964,(R Z5785 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2740 117),Z7087,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z699 78),Z4138,Z7654,(R u78 Z699 78)⟩,⟨Z1459,(R Z5182 u114 114),Z1459,Z1459⟩,⟨(R u57 Z2091 57),Z6749,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3012 57),Z7185,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3467,Z7310,(R u4 Z155 4)⟩,⟨Z879,Z4456,Z7812,Z879⟩,⟨Z1635,Z5509,Z1635,Z1635⟩,⟨(R u48 Z2405 48),Z6907,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u4 Z341 4),Z3641,Z7436,(R u4 Z341 4)⟩,⟨Z1104,(R Z4692 u114 114),Z1104,Z1104⟩,⟨(R u4 Z1836 4),(R Z5645 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2585 u58 58),Z7020,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z583 68),Z3823,Z7553,(R u68 Z583 68)⟩,⟨Z1226,(R Z5030 u114 114),Z1226,Z1226⟩,⟨Z1998,(R Z5837 u126 126),Z1998,Z1998⟩,⟨(R u117 Z2782 117),Z7118,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z715,(R Z4258 u90 90),Z7683,Z715⟩,⟨Z1502,(R (R Z5338 u90 90) u126 126),Z1502,Z1502⟩,⟨Z2190,Z6780,Z2190,Z2190⟩,⟨(R u64 Z3216 64),Z7204,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,Z7242,(R u1 Z14 1)⟩,⟨Z736,(R Z4355 u91 91),Z7721,Z736⟩,⟨Z1559,(R (R Z5388 u90 90) u126 126),Z1559,Z1559⟩,⟨Z2242,Z6823,Z2242,Z2242⟩⟩,⟨⟨Z175,Z3527,Z7366,Z175⟩,⟨(R u4 Z973 4),(R Z4516 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5549 u106 106) u126 126),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2441,Z6929,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z396 1),Z3710,Z7463,(R u1 Z396 1)⟩,⟨(R u87 Z1158 87),Z4913,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1903 117),(R Z5703 u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2669,Z7047,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z629 78),Z3881,Z7594,(R u78 Z629 78)⟩,⟨(R Z1313 u58 58),(R Z5088 u91 91),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2024,Z6363,Z2024,Z2024⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7142,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z7262,(R u65 Z33 65)⟩,⟨Z752,(R Z4414 u126 126),Z7750,Z752⟩,⟨(R u87 Z1594 87),(R (R Z5429 u91 91) u126 126),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2319,Z6845,Z2319,Z2319⟩⟩,⟨⟨Z225,Z3577,Z7399,Z225⟩,⟨(R u68 Z1012 68),(R Z4585 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R Z5588 u106 106),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6956,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z505,Z3756,Z7486,Z505⟩,⟨(R u87 Z1179 87),Z4975,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1946,Z5749,Z1946,Z1946⟩,⟨(R u53 Z2724 53),Z7072,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4091,Z7637,(R u78 Z687 78)⟩,⟨Z1396,(R Z5136 u126 126),Z1396,Z1396⟩,⟨Z2062,Z6719,Z2062,Z2062⟩,⟨Z2908,Z7173,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3424,Z7290,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z809 u112 112),Z4433,Z7784,(R Z809 u112 112)⟩,⟨Z1618,(R (R Z5472 u91 91) u106 106),Z1618,Z1618⟩,⟨Z2354,Z6886,Z2354,Z2354⟩⟩,⟨⟨(R Z306 u23 23),Z3603,Z7421,(R Z306 u23 23)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4643 u126 126),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1814,(R Z5619 u114 114),Z1814,Z1814⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6997,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u4 Z554 4),Z3789,Z7518,(R u4 Z554 4)⟩,⟨(R u87 Z1211 87),Z5003,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1970,Z5795,Z1970,Z1970⟩,⟨(R u117 Z2751 117),Z7096,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4167 u114 114),Z7660,(R u78 Z703 78)⟩,⟨Z1472,Z5189,Z1472,Z1472⟩,⟨(R u57 Z2102 57),Z6756,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u122 Z3092 122) 124),Z7190,(R u124 (R u122 Z3092 122) 124),(R u124 (R u122 Z3092 122) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3472,Z7332,(R u68 Z159 68)⟩,⟨Z888,(R Z4464 u126 126),Z7823,Z888⟩,⟨Z1643,Z5513,Z1643,Z1643⟩,⟨(R u48 Z2409 48),Z6911,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3647,Z7441,(R u4 Z351 4)⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R u68 Z1851 68),(R Z5652 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2621,Z7025,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z590 68),Z3835,Z7561,(R u68 Z590 68)⟩,⟨(R u57 Z1242 57),Z5035,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2003,(R Z5859 u114 114),Z2003,Z2003⟩,⟨Z2806,Z7122,Z2806,Z2806⟩⟩,⟨⟨Z719,(R (R Z4289 u90 90) u114 114),Z7691,Z719⟩,⟨Z1509,(R (R Z5342 u90 90) u106 106),Z1509,Z1509⟩,⟨Z2198,Z6785,Z2198,Z2198⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7213,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,Z7246,(R u1 Z18 1)⟩,⟨Z740,(R Z4366 u91 91),Z7728,Z740⟩,⟨Z1566,(R Z5396 u90 90),Z1566,Z1566⟩,⟨(R Z2266 u60 60),Z6827,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3545,Z7377,(R u1 Z186 1)⟩,⟨(R u4 Z982 4),(R Z4548 u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨Z2445,Z6935,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z424 65),Z3718,Z7469,(R u65 Z424 65)⟩,⟨(R u87 Z1163 87),(R Z4938 u90 90),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1911 117),Z5717,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2690 u60 60),Z7051,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u78 Z635 78),Z3885,Z7602,(R u78 Z635 78)⟩,⟨Z1348,Z5102,Z1348,Z1348⟩,⟨Z2028,Z6493,Z2028,Z2028⟩,⟨(R u64 Z2877 64),Z7150,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3384,Z7268,(R u4 (R u1 Z38 1) 4)⟩,⟨Z756,Z4418,Z7756,Z756⟩,⟨Z1606,(R (R Z5433 u91 91) u106 106),Z1606,Z1606⟩,⟨Z2325,Z6859,Z2325,Z2325⟩⟩,⟨⟨Z251,Z3583,Z7403,Z251⟩,⟨Z1018,Z4592,Z1018,Z1018⟩,⟨Z1788,Z5594,Z1788,Z1788⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6975,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z517,Z3761,Z7501,Z517⟩,⟨Z1195,Z4980,Z1195,Z1195⟩,⟨Z1951,(R Z5764 u106 106),Z1951,Z1951⟩,⟨(R u53 Z2728 53),Z7077,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4114 u126 126),Z7644,(R u78 Z691 78)⟩,⟨(R Z1419 u60 60),(R Z5149 u106 106),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R Z2077 u112 112),Z6728,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2920 57),Z7177,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3430,Z7297,(R u4 Z144 4)⟩,⟨(R u65 Z840 65),Z4437,Z7791,(R u65 Z840 65)⟩,⟨(R u64 Z1622 64),(R Z5487 u91 91),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2362 48),Z6898,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z322,Z3616,Z7427,Z322⟩,⟨Z1079,Z4648,Z1079,Z1079⟩,⟨Z1818,Z5624,Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7005,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z3795,Z7526,(R u4 Z561 4)⟩,⟨(R u87 Z1216 87),Z5011,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1974,(R Z5812 u126 126),Z1974,Z1974⟩,⟨(R u53 Z2756 53),Z7107,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z707,(R Z4183 u126 126),Z7670,Z707⟩,⟨Z1487,(R (R Z5318 u90 90) u91 91),Z1487,Z1487⟩,⟨Z2149,Z6762,Z2149,Z2149⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7194,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3488,Z7340,(R u68 Z163 68)⟩,⟨(R (R Z915 u90 90) u114 114),Z4468,Z7833,(R (R Z915 u90 90) u114 114)⟩,⟨Z1653,(R Z5519 u126 126),Z1653,Z1653⟩,⟨Z2413,Z6915,Z2413,Z2413⟩⟩,⟨⟨(R u68 Z365 68),Z3672,Z7447,(R u68 Z365 68)⟩,⟨Z1119,(R Z4716 u126 126),Z1119,Z1119⟩,⟨(R u68 Z1859 68),(R Z5664 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z7032,Z2635,Z2635⟩⟩,⟨⟨Z611,Z3854,Z7568,Z611⟩,⟨(R u57 Z1251 57),Z5050,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2008,(R Z5868 u126 126),Z2008,Z2008⟩,⟨(R u53 Z2817 53),Z7126,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z723,(R Z4309 u90 90),Z7699,Z723⟩,⟨Z1518,(R Z5348 u90 90),Z1518,Z1518⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,⟨(R u64 Z3266 64),Z7220,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7251,(R u65 Z24 65)⟩,⟨Z744,Z4376,Z7736,Z744⟩,⟨(R Z1578 u23 23),(R (R Z5413 u90 90) u126 126),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2295,Z6835,Z2295,Z2295⟩⟩,⟨⟨(R u65 Z206 65),Z3550,Z7385,(R u65 Z206 65)⟩,⟨(R u4 Z989 4),Z4552,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,(R (R Z5575 u114 114) u126 126),Z1735,Z1735⟩,⟨(R Z2449 u112 112),Z6939,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z456,Z3726,Z7475,Z456⟩,⟨(R u87 Z1167 87),(R (R Z4950 u90 90) u126 126),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1919,Z5728,Z1919,Z1919⟩,⟨Z2698,Z7057,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z679 78),(R Z4062 u91 91),Z7619,(R u78 Z679 78)⟩,⟨Z1358,Z5115,Z1358,Z1358⟩,⟨Z2033,Z6545,Z2033,Z2033⟩,⟨Z2891,Z7160,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3390,Z7278,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u48 Z767 48),Z4424,Z7763,(R u48 Z767 48)⟩,⟨(R u64 Z1610 64),(R Z5439 u91 91),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R Z2345 u125 125),Z6870,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u78 Z269 78),Z3591,Z7408,(R u78 Z269 78)⟩,⟨(R u53 Z1041 53),(R Z4616 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1796,Z5604,Z1796,Z1796⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6980,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z540 u91 91),Z3776,Z7507,(R Z540 u91 91)⟩,⟨Z1202,(R Z4985 u114 114),Z1202,Z1202⟩,⟨Z1959,(R (R Z5778 u106 106) u114 114),Z1959,Z1959⟩,⟨(R u53 Z2733 53),Z7082,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R u78 Z695 78),Z4120,Z7648,(R u78 Z695 78)⟩,⟨(R (R Z1441 u90 90) u91 91),Z5164,(R (R Z1441 u90 90) u91 91),(R (R Z1441 u90 90) u91 91)⟩,⟨(R Z2081 u112 112),Z6736,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2928 57),Z7181,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3460,Z7302,(R u4 Z149 4)⟩,⟨Z864,(R Z4445 u114 114),Z7804,Z864⟩,⟨(R u64 Z1626 64),(R Z5502 u91 91),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2401,Z6903,Z2401,Z2401⟩⟩,⟨⟨Z334,Z3632,Z7431,Z334⟩,⟨Z1093,(R (R Z4686 u114 114) u126 126),Z1093,Z1093⟩,⟨(R u4 Z1828 4),Z5631,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z7013,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z574 68),Z3801,Z7536,(R u68 Z574 68)⟩,⟨Z1221,(R Z5020 u106 106),Z1221,Z1221⟩,⟨Z1982,(R Z5827 u114 114),Z1982,Z1982⟩,⟨(R u53 Z2760 53),Z7112,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z711,Z4187,Z7675,Z711⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5328 u90 90),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2159 u58 58),Z6773,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7198,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3495,Z7350,(R u68 Z167 68)⟩,⟨(R Z938 u23 23),(R Z4505 u126 126),Z7838,(R Z938 u23 23)⟩,⟨(R Z1657 u128 128),Z5528,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2417,Z6921,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z372 68),Z3680,Z7453,(R u68 Z372 68)⟩,⟨Z1123,Z4720,Z1123,Z1123⟩,⟨(R u68 Z1864 68),Z5679,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z7039,Z2658,Z2658⟩⟩,⟨⟨Z615,Z3873,Z7582,Z615⟩,⟨Z1294,(R (R Z5073 u90 90) u91 91),Z1294,Z1294⟩,⟨Z2012,Z6129,Z2012,Z2012⟩,⟨(R u117 Z2834 117),Z7131,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z728,(R Z4318 u91 91),Z7707,Z728⟩,⟨(R u78 Z1529 78),(R Z5359 u90 90),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2222,Z6800,Z2222,Z2222⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7227,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37916 ok37916)
