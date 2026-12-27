import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s17871 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8322187342) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 1153009475066789902) (lf 12550758563) (lf 12550758563)) (lf 122609976533143) (lf 3227975)) (node (node (lf 13624270987) (lf 9372026978707803340900) (lf 13624270987) (lf 13624270987)) (node (lf 846777897163571348) (lf 6789194535126662774806) (lf 846777897163571348) (lf 846777897163571348)) (lf 1044961022799544484) (lf 1080966174076698682)) (node (node (lf 963853893275631750) (lf 1044959918186889238) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107757) (lf 8191291205416773091360) (lf 8389107757) (lf 8389107757)) (lf 7449731119) (lf 819754091852234798)) (node (node (lf 4228046863) (lf 1022424880303865918) (lf 4228046863) (lf 4228046863)) (lf 963880284776317062) (lf 9445881521099734106334) (lf 837769594571014198))) (node (node (node (lf 1597587) (lf 8322482254) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 8191201123528620867598) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 119311374549144) (lf 3473755)) (node (node (lf 9664848006) (lf 1022407284762116108) (lf 9664848006) (lf 9664848006)) (node (lf 105015642841239) (lf 7674737329858134196246) (lf 105015642841239) (lf 105015642841239)) (lf 66527500755045) (lf 1080981567373705302)) (node (node (lf 12416393367) (lf 1022421579755667488) (lf 12416393367) (lf 12416393367)) (node (lf 1040447) (lf 8191183127821809025072) (lf 1040447) (lf 1040447)) (lf 141303419314353) (lf 117653516222510)) (node (node (lf 88253503491431971867082756) (lf 1022439175163199568) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13490512069) (lf 3195149) (lf 1035927978175676470))) (node (node (node (lf 1237127) (lf 126451891093588) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 1153043559927758862) (lf 1450033) (lf 1450033)) (lf 8523604047) (lf 3539307)) (node (node (lf 14026940559) (lf 1022413881966198798) (lf 14026940559) (lf 14026940559)) (node (lf 94300641405253634983526424) (lf 6936768489915630878746) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 614443) (lf 9060712568)) (node (node (lf 12684845205) (lf 1022420480646676518) (lf 12684845205) (lf 12684845205)) (node (lf 4228325409) (lf 1153024871048380472) (lf 4228325409) (lf 4228325409)) (lf 1126035161941164210) (lf 819754093462863924)) (node (node (lf 88859811120685952419553286) (lf 1153009474932572172) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 44535388872717) (lf 3227941) (lf 1026922977944174650))) (node (node (node (lf 1253521) (lf 8855473100950141190230) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 6493947550754970746902) (lf 12148170915) (lf 12148170915)) (lf 1712289) (lf 3383707)) (node (node (lf 12013756563) (lf 1022418280415428628) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 7010555469509138186272) (lf 105016045559963) (lf 105016045559963)) (lf 7584194637) (lf 9371783753541599313964)) (node (node (lf 2214813719) (lf 140754334122032) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 1153040264479834172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500640313) (lf 963869284357554228)) (node (node (lf 7046897705) (lf 8191029986742780477454) (lf 7046897705) (lf 7046897705)) (lf 117661905731730) (lf 3359035) (lf 117655797940300)))) (node (node (node (node (lf 548875) (lf 1080981565829988430) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 7674593210272011567118) (lf 33538393350181) (lf 33538393350181)) (lf 8191327264458147414166) (lf 3211601)) (node (node (lf 9887652990688889487364) (lf 1080990362728530022) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1499191) (lf 1153018271696814102) (lf 1499191) (lf 1499191)) (lf 1612349146718330950) (lf 9060712526)) (node (node (lf 1677910037) (lf 1022420479841370138) (lf 1677910037) (lf 1677910037)) (node (lf 12685107373) (lf 1153043561135718432) (lf 12685107373) (lf 12685107373)) (lf 1974385) (lf 100063611633710)) (node (node (lf 10551960982613844508686) (lf 140752723623998) (lf 10551960982613844508686) (lf 10551960982613844508686)) (lf 1035945575395639430) (lf 9408965512754617893054) (lf 100063880265782))) (node (node (node (lf 172037) (lf 117655797940308) (lf 172037) (lf 172037)) (node (lf 8707709974640019669132) (lf 1153025967741452302) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 190221619118106) (lf 3514795)) (node (node (lf 2214731791) (lf 1022420478901846028) (lf 2214731791) (lf 2214731791)) (node (lf 135801968320663) (lf 1153040261929697302) (lf 135801968320663) (lf 135801968320663)) (lf 66527500738601) (lf 1035953267681312868)) (node (node (lf 14563877013) (lf 1022439171941974048) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 8191210149419573297200) (lf 8523341883) (lf 8523341883)) (lf 9445818464107210014896) (lf 1080981565829988398)) (node (node (lf 125906229436579) (lf 1044959922616074328) (lf 125906229436579) (lf 125906229436579)) (lf 14027399365) (lf 3326221) (lf 102260219150394))) (node (node (node (lf 335889) (lf 131949717749844) (lf 335889) (lf 335889)) (node (lf 7583703085) (lf 6789095454835348815892) (lf 7583703085) (lf 7583703085)) (lf 1827025) (lf 3457393)) (node (node (lf 14027071633) (lf 1022424877082640398) (lf 14027071633) (lf 14027071633)) (node (lf 101717040857256) (lf 6936804518712649908250) (lf 101717040857256) (lf 101717040857256)) (lf 1941707) (lf 963864884029014060)) (node (node (lf 1548443) (lf 1022435873809694758) (lf 1548443) (lf 1548443)) (node (lf 4094042145) (lf 7969885253729721565240) (lf 4094042145) (lf 4094042145)) (lf 991285) (lf 819754096549871668)) (node (node (lf 1035927981128999046) (lf 1153024868095590412) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 52232104501263) (lf 3309863) (lf 102262903865402))) (node (node (node (lf 1646745) (lf 117656066654294) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 1153006177068728342) (lf 12550824099) (lf 12550824099)) (lf 17248755873) (lf 3539327)) (node (node (lf 10182836929063844724740) (lf 1022435872601735188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 7010591498306157215776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315497005) (lf 1026915279752036396)) (node (node (lf 2214780943) (lf 1022431476971077688) (lf 2214780943) (lf 2214780943)) (node (lf 97926681079912863791333380) (lf 1153040264614051902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2089087) (lf 8486529193584326639668)) (node (node (lf 15637749927) (lf 6493947546356924235790) (lf 15637749927) (lf 15637749927)) (lf 52232775720983) (lf 3522875) (lf 1080989262411497548)))) (node (node (node (node (lf 1138823) (lf 131948912263246) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 6936768483318561112078) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076798001593970114710) (lf 3473751)) (node (node (lf 9731940491) (lf 1144040757646032998) (lf 9731940491) (lf 9731940491)) (node (lf 11437260579666835849238) (lf 7969822184643240591382) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 128108608413863) (lf 126452897726548)) (node (node (lf 2214797333) (lf 1022435873004388378) (lf 2214797333) (lf 2214797333)) (node (lf 4228341807) (lf 1153024869706203172) (lf 4228341807) (lf 4228341807)) (lf 132507192074417) (lf 102262903357486)) (node (node (lf 2617548835) (lf 1022439174357893188) (lf 2617548835) (lf 2617548835)) (lf 5973286983) (lf 3514795) (lf 963870383869182006))) (node (node (node (lf 1220741) (lf 8053801044) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 8560181040999756775438) (lf 34637904994343) (lf 34637904994343)) (lf 69825364451415) (lf 3457383)) (node (node (lf 3288473613) (lf 1022439170599796748) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 6493974574551758274586) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 132506789404901) (lf 125353386246244)) (node (node (lf 6107389979) (lf 1022413883442593828) (lf 6107389979) (lf 6107389979)) (node (lf 140200551866551) (lf 1153035865627951152) (lf 140200551866551) (lf 140200551866551)) (lf 9445818463007429755056) (lf 8322236462)) (node (node (lf 8412490009117514285188) (lf 140753059471464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15638077641) (lf 3277077) (lf 1035930175722389562))) (node (node (node (lf 79791760605869320014184452) (lf 139646433460308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030833297) (lf 8191075026037589147668) (lf 132503030833297) (lf 132503030833297)) (lf 14967054497) (lf 3449251)) (node (node (lf 1543675923) (lf 1022439170734014478) (lf 1543675923) (lf 1543675923)) (node (lf 101716906541208) (lf 8191210137324945391642) (lf 101716906541208) (lf 101716906541208)) (lf 1958059) (lf 810742496027377708)) (node (node (lf 12684894349) (lf 1022420481317765168) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 8191327247407931654200) (lf 1597507) (lf 1597507)) (lf 827477) (lf 837768495059386420)) (node (node (lf 3288670247) (lf 1153002877996924942) (lf 3288670247) (lf 3288670247)) (lf 12396576851988690042896) (lf 3457327) (lf 8322138188))) (node (node (node (lf 1006739467) (lf 131949717749850) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 7010483406417541988374) (lf 33538930286613) (lf 33538930286613)) (lf 1892579) (lf 9060679726)) (node (node (lf 12147925139) (lf 1022405086409916438) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 8191183119025716002848) (lf 1548349) (lf 1548349)) (lf 7584211047) (lf 8486466138791496826924)) (node (node (lf 6375612431) (lf 1022424880169648188) (lf 6375612431) (lf 6375612431)) (node (lf 1026930679425286276) (lf 8560289158177139441734) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1720444884026638398) (lf 9371972909123995729972)) (node (node (lf 12416589993) (lf 6493974567954688507918) (lf 12416589993) (lf 12416589993)) (lf 1540282755513507862) (lf 3350935) (lf 126452159529036)))) (node (node (node (node (lf 1204363) (lf 1035953265466703950) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 6936804512115580141582) (lf 97318390243469) (lf 97318390243469)) (lf 12691760790363645214744) (lf 3277145)) (node (node (lf 3154255887) (lf 1022398488668962828) (lf 3154255887) (lf 3154255887)) (node (lf 105015777091735) (lf 8560136009401529499670) (lf 105015777091735) (lf 105015777091735)) (lf 9076843046387410583718) (lf 139646903238740)) (node (node (lf 5972959257) (lf 1022408385615937568) (lf 5972959257) (lf 5972959257)) (node (lf 516151) (lf 1153030367398641702) (lf 516151) (lf 516151)) (lf 132507057856689) (lf 8322121774)) (node (node (lf 11476983971) (lf 1022435875957178438) (lf 11476983971) (lf 11476983971)) (lf 7047028805) (lf 3227913) (lf 8486529194683838267446))) (node (node (node (lf 188423) (lf 1080989262411497556) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 1153035863346249742) (lf 34637770711055) (lf 34637770711055)) (lf 8523604059) (lf 3309929)) (node (node (lf 5436219409) (lf 1022399588314824718) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 1153009475872096282) (lf 66524279136309) (lf 66524279136309)) (lf 1049465172316979368) (lf 126452897906790)) (node (node (lf 10805797005) (lf 1044959919126413348) (lf 10805797005) (lf 10805797005)) (node (lf 17047216310) (lf 7010609525898806263864) (lf 17047216310) (lf 17047216310)) (lf 2056419) (lf 131949717749806)) (node (node (lf 1368103) (lf 7231790286609372577804) (lf 1368103) (lf 1368103)) (lf 5302231115) (lf 3211543) (lf 8486466146488078221370))) (node (node (node (lf 1646727) (lf 1144031961552732246) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 1153024868632461332) (lf 131953274978448) (lf 131953274978448)) (lf 1777873) (lf 3391869)) (node (node (lf 10403094675) (lf 1022401787740766228) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371881811994) (lf 1153049058291286042) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 9224444023323630321834) (lf 8855256905078282829868)) (node (node (lf 1220749) (lf 1022431476434206768) (lf 1220749) (lf 1220749)) (node (lf 14161584323) (lf 1153025970828460092) (lf 14161584323) (lf 14161584323)) (lf 17114783927) (lf 98964368638004)) (node (node (lf 3825541157) (lf 6789077437138304417806) (lf 3825541157) (lf 3825541157)) (lf 16174948497) (lf 3424567) (lf 131948912214092))) (node (node (node (lf 11476770955) (lf 1035953266674679908) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 1153009475603660822) (lf 103916265447589) (lf 103916265447589)) (lf 57731139018789) (lf 1035926879402246196)) (node (node (lf 5838921751) (lf 1022425977131155478) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504365) (lf 8191210140623480274976) (lf 33539064504365) (lf 33539064504365)) (lf 7449927759) (lf 1026915281094344748)) (node (node (lf 6375563287) (lf 1022439173821022268) (lf 6375563287) (lf 6375563287)) (node (lf 56630687899719) (lf 1153043564893814872) (lf 56630687899719) (lf 56630687899719)) (lf 141304358756543) (lf 9371981916323250487348)) (node (node (lf 3959791659) (lf 7305631307199385174030) (lf 3959791659) (lf 3959791659)) (lf 119311441649815) (lf 3195205) (lf 139646433460300))))) (node (node (node (node (node (lf 155655) (lf 139646433132622) (lf 155655) (lf 155655)) (node (lf 12550758539) (lf 6789140487533087719438) (lf 12550758539) (lf 12550758539)) (lf 135804653068439) (lf 3293511)) (node (node (lf 13624369291) (lf 125352648048740) (lf 13624369291) (lf 13624369291)) (node (lf 828761849185206420) (lf 6936768487716607623190) (lf 828761849185206420) (lf 828761849185206420)) (lf 1062975421309026468) (lf 1144016568994218042)) (node (node (lf 963870386017198214) (lf 1022405086678351898) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11658900734477227950124) (lf 1153035864554209312) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 16175194343) (lf 963869282075574318)) (node (node (lf 6375530511) (lf 1022435875420307518) (lf 6375530511) (lf 6375530511)) (lf 1035937878814244998) (lf 9445881521099734106302) (lf 100063880249398))) (node (node (node (lf 1597603) (lf 139646433427534) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 8560136005003482988558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 190221820584010) (lf 3490139)) (node (node (lf 9597698182) (lf 1022408384273760268) (lf 9597698182) (lf 9597698182)) (node (lf 100617327796375) (lf 8191246163922941165590) (lf 100617327796375) (lf 100617327796375)) (lf 66528037642343) (lf 117656804851798)) (node (node (lf 14563877015) (lf 1022424878290599968) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 1153022671488221232) (lf 4228341815) (lf 4228341815)) (lf 132506789224625) (lf 131948912214062)) (node (node (lf 88255274414891845003001860) (lf 1044959922079203408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14027399367) (lf 3244301) (lf 1080963974449463350))) (node (node (node (lf 1368199) (lf 126452159529044) (lf 1368199) (lf 1368199)) (node (lf 3288719405) (lf 1153049057485979662) (lf 3288719405) (lf 3288719405)) (lf 17114587351) (lf 3285391)) (node (node (lf 11879456909) (lf 1022418280012775438) (lf 11879456909) (lf 11879456909)) (node (lf 101717107974313) (lf 7010555466210603302938) (lf 101717107974313) (lf 101717107974313)) (lf 1630363545496010794) (lf 139647037456508)) (node (node (lf 1269909) (lf 1022421580158320678) (lf 1269909) (lf 1269909)) (node (lf 4228259873) (lf 8191210153817619808312) (lf 4228259873) (lf 4228259873)) (lf 1024121) (lf 819754093865517108)) (node (node (lf 819747502366670982) (lf 1153011673955860492) (lf 819747502366670982) (lf 819747502366670982)) (lf 52232238784583) (lf 3260709) (lf 9371972912422530613306))) (node (node (node (lf 1384593) (lf 1035945570093285462) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 6789095455934860443670) (lf 12148170899) (lf 12148170899)) (lf 2105505) (lf 3408255)) (node (node (lf 14161240211) (lf 1022420479438716948) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 8191147090228696973344) (lf 105015911276699) (lf 105015911276699)) (lf 7315693645) (lf 94563637755948)) (node (node (lf 2214813711) (lf 1022420481854636088) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 8560289152679581302844) (lf 1613893) (lf 1613893)) (lf 2089211) (lf 963869284625989684)) (node (node (lf 11342766245) (lf 8559964868217642598414) (lf 11342766245) (lf 11342766245)) (lf 48933972254741) (lf 3391803) (lf 117656066375756)))) (node (node (node (node (lf 286739) (lf 117655797940302) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 8191102044336818536462) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571222) (lf 3244369)) (node (node (lf 9887797105876965343236) (lf 9372026979807314968678) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 6936804516513626652694) (lf 31339772698647) (lf 31339772698647)) (lf 1612349146718330918) (lf 117656804573268)) (node (node (lf 2214797335) (lf 1022421579353014298) (lf 2214797335) (lf 2214797335)) (node (lf 12685058221) (lf 1153049058693939232) (lf 12685058221) (lf 12685058221)) (lf 62129454063665) (lf 100063880069166)) (node (node (lf 1318945) (lf 1022425980218163268) (lf 1318945) (lf 1318945)) (lf 1646665) (lf 17249067249) (lf 1080963973643927606))) (node (node (node (lf 303109) (lf 117656066375764) (lf 303109) (lf 303109)) (node (lf 8707709976289488437388) (lf 1153029266276384782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1558297154224209946) (lf 3359079)) (node (node (lf 3288473615) (lf 1022424876948422668) (lf 3288473615) (lf 3288473615)) (node (lf 7010591510958326464662) (lf 8560289131788860375062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108807456308923179341512744) (lf 1080989263955099748)) (node (node (lf 12416458905) (lf 1044959918857977888) (lf 12416458905) (lf 12416458905)) (node (lf 4228309039) (lf 1153025970023153712) (lf 4228309039) (lf 4228309039)) (lf 8892402629997261095088) (lf 117655797940270)) (node (node (lf 99517413531813) (lf 140752723837016) (lf 99517413531813) (lf 99517413531813)) (lf 14564270277) (lf 3178773) (lf 102262903504954))) (node (node (node (lf 598033) (lf 1144046255204073556) (lf 598033) (lf 598033)) (node (lf 7583703081) (lf 6493974571253223391252) (lf 7583703081) (lf 7583703081)) (lf 2105567) (lf 3482023)) (node (node (lf 14027202705) (lf 1022425976594284558) (lf 14027202705) (lf 14027202705)) (node (lf 101717040857240) (lf 8191183115727181119514) (lf 101717040857240) (lf 101717040857240)) (lf 1941675) (lf 94564040163372)) (node (node (lf 10805747853) (lf 1044959919260631078) (lf 10805747853) (lf 10805747853)) (node (lf 3825606689) (lf 8191246182614638837816) (lf 3825606689) (lf 3825606689)) (lf 1024101) (lf 837768491838160948)) (node (node (lf 1035927981061849222) (lf 1153035863212032012) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 100949364644900102929465358) (lf 3522861) (lf 1144016568390221882))) (node (node (node (lf 1646761) (lf 1144031961552978006) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 6493974572352735019030) (lf 12550824083) (lf 12550824083)) (lf 17248690337) (lf 94566926450732)) (node (node (lf 10182981044251920580612) (lf 1022439171136667668) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 7231952427191074488352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16175177957) (lf 94566053740588)) (node (node (lf 4228128791) (lf 1022435875017654328) (lf 4228128791) (lf 4228128791)) (node (lf 97926681115941660810297348) (lf 1153043563148984382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 210015244632158) (lf 8855464075059188760628)) (node (node (lf 11879653541) (lf 7010456380421731205134) (lf 11879653541) (lf 11879653541)) (lf 48934106488855) (lf 3244349) (lf 125352379449420)))) (node (node (node (node (lf 1204359) (lf 8053801038) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 7010555459613533536270) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1777753) (lf 3490135)) (node (node (lf 11610988683) (lf 131949717815408) (lf 11610988683) (lf 11610988683)) (node (lf 1396149973036613654) (lf 8191183113528157863958) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 135805189808295) (lf 8926462036)) (node (node (lf 3825410069) (lf 1022439171539320858) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 1153018272770555942) (lf 516155) (lf 516155)) (lf 141303419363537) (lf 1144016568389681198)) (node (node (lf 11208532131) (lf 1044959921273897028) (lf 11208532131) (lf 11208532131)) (lf 7047028807) (lf 3547567) (lf 963870384137617462))) (node (node (node (lf 1351813) (lf 8322236500) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 1153030365788028942) (lf 26941189316623) (lf 26941189316623)) (lf 6376087639) (lf 3506535)) (node (node (lf 5435957261) (lf 1044959917515800588) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 6789122479731647971354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1080992019110461640) (lf 1144039658604183652)) (node (node (lf 12550627475) (lf 1022418281489170468) (lf 12550627475) (lf 12550627475)) (node (lf 12819316918) (lf 1153040263674527792) (lf 12819316918) (lf 12819316918)) (lf 2023651) (lf 125352647884846)) (node (node (lf 8412526037914533249156) (lf 5903597691702104670220) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15638143177) (lf 3293461) (lf 102262635135034))) (node (node (node (lf 1187975) (lf 1080981565830021206) (lf 1187975) (lf 1187975)) (node (lf 97318323159184) (lf 1153009475469443092) (lf 97318323159184) (lf 97318323159184)) (lf 17248805073) (lf 3187075)) (node (node (lf 1812111379) (lf 1044959917650018318) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 1153025968546758682) (lf 1531963) (lf 1531963)) (lf 1859787) (lf 810742499248603180)) (node (node (lf 1319053) (lf 1022421580829409328) (lf 1319053) (lf 1319053)) (node (lf 4765294659) (lf 1153040264211398712) (lf 4765294659) (lf 4765294659)) (lf 696373) (lf 98961684267060)) (node (node (lf 3825541159) (lf 5682272792713718054926) (lf 3825541159) (lf 3825541159)) (lf 12396716465226540187664) (lf 3522863) (lf 117653516222540))) (node (node (node (lf 1812045835) (lf 8322482266) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 7969714098252183502870) (lf 31339638464533) (lf 31339638464533)) (lf 1859779) (lf 8926494766)) (node (node (lf 12147957909) (lf 1022408384944848918) (lf 12147957909) (lf 12147957909)) (node (lf 4094124085) (lf 1153022670414479392) (lf 4094124085) (lf 4094124085)) (lf 8523751535) (lf 8855401020266358947884)) (node (node (lf 6375858209) (lf 1022425979681292348) (lf 6375858209) (lf 6375858209)) (node (lf 125357547602052) (lf 1153043563685855302) (lf 125357547602052) (lf 125357547602052)) (lf 1720444884026638398) (lf 8855473082258443518004)) (node (node (lf 15637815465) (lf 6789122473134578204686) (lf 15637815465) (lf 15637815465)) (lf 1540282755446259734) (lf 3375425) (lf 131949449314380)))) (node (node (node (node (lf 1335435) (lf 125352647884878) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 7010591488410552565774) (lf 130304007577765) (lf 130304007577765)) (lf 103972048106303450790821912) (lf 3342681)) (node (node (lf 5301985295) (lf 1022399588180606988) (lf 5301985295) (lf 5301985295)) (node (lf 135802505339063) (lf 1153024868766679062) (lf 135802505339063) (lf 135802505339063)) (lf 9076870067985174806694) (lf 139647037456468)) (node (node (lf 5973155865) (lf 1022413883174158368) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 8191291208715307974694) (lf 8523341879) (lf 8523341879)) (lf 141303419347153) (lf 117653516173358)) (node (node (lf 12013854883) (lf 1022439174492110918) (lf 12013854883) (lf 12013854883)) (lf 5973352521) (lf 3260681) (lf 8855464076158700388406))) (node (node (node (lf 319495) (lf 125352379449428) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 8191327224318187470862) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825364418639) (lf 3391851)) (node (node (lf 9731956877) (lf 1022405085873045518) (lf 9731956877) (lf 9731956877)) (node (lf 8120639543) (lf 6789140494130157486106) (lf 8120639543) (lf 8120639543)) (lf 1080992019110232232) (lf 1144040758115811430)) (node (node (lf 12684894363) (lf 140752723410980) (lf 12684894363) (lf 12684894363)) (node (lf 4228358193) (lf 7231970454783723536440) (lf 4228358193) (lf 4228358193)) (lf 1859795) (lf 8322482222)) (node (node (lf 56628540203047) (lf 5903633720499123699724) (lf 56628540203047) (lf 56628540203047)) (lf 6107537483) (lf 3277079) (lf 8855401027962940342330))) (node (node (node (lf 1187973) (lf 8486529212276024311894) (lf 1187973) (lf 1187973)) (node (lf 1080961228892078224) (lf 1153035863748902932) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 2105561) (lf 3416479)) (node (node (lf 10403111059) (lf 1022405086275698708) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455803985946) (lf 6789149504627947126816) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1941613) (lf 819749698503360556)) (node (node (lf 1548437) (lf 1022435874480783408) (lf 1548437) (lf 1548437)) (node (lf 13624729795) (lf 1153029269363392572) (lf 13624729795) (lf 13624729795)) (lf 16577781975) (lf 98964100251700)) (node (node (lf 7046766629) (lf 6936651389728249266190) (lf 7046766629) (lf 7046766629)) (lf 131955422724240) (lf 3473719) (lf 8053751884))) (node (node (node (lf 13624254603) (lf 1035953266943115364) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 7969741119849947774998) (lf 103916265447573) (lf 103916265447573)) (lf 128108474179749) (lf 98964972961844)) (node (node (lf 84023517546404981246148614) (lf 1022431474689376278) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 1153025968949411872) (lf 68723570860077) (lf 68723570860077)) (lf 7449927727) (lf 9371981911925203976236)) (node (node (lf 4228079631) (lf 1044959920737026108) (lf 4228079631) (lf 4228079631)) (lf 56630687948871) (lf 140204310388927) (lf 1080962874669400116)) (node (node (lf 3959808043) (lf 7674566188674247294990) (lf 3959808043) (lf 3959808043)) (lf 135804250415255) (lf 3227973) (lf 117653516222542))))) (node (node (node (node (node (lf 548871) (lf 117653784674382) (lf 548871) (lf 548871)) (node (lf 837764100167843978) (lf 1153011674090078222) (lf 837764100167843978) (lf 837764100167843978)) (lf 135804116066455) (lf 3457359)) (node (node (lf 7453250302387237781643) (lf 1144039658134372452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 7010555464011580047382) (lf 846776247694688404) (lf 846776247694688404)) (lf 1892455) (lf 117656804573260)) (node (node (lf 963870385950048390) (lf 1022413882771505178) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399665325) (lf 1153040262600785952) (lf 103916399665325) (lf 103916399665325)) (lf 17114734831) (lf 963870381587218478)) (node (node (lf 6375858199) (lf 1022439173955239998) (lf 6375858199) (lf 6375858199)) (lf 8486466154191170060422) (lf 9445881521099733975230) (lf 963870381587415094))) (node (node (node (lf 7158066364012550996100) (lf 139646433460302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1153024868229808142) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 190221820583962) (lf 3539291)) (node (node (lf 1187857) (lf 1022413881831981068) (lf 1187857) (lf 1187857)) (node (lf 105015642742935) (lf 8191291199919214952470) (lf 105015642742935) (lf 105015642742935)) (lf 66527500754985) (lf 1144031962157006934)) (node (node (lf 10805780629) (lf 1022431475360464928) (lf 10805780629) (lf 10805780629)) (node (lf 4228341807) (lf 8191201142220318539824) (lf 4228341807) (lf 4228341807)) (lf 141303419117745) (lf 8053751854)) (node (node (lf 99517145063587) (lf 140752723771472) (lf 99517145063587) (lf 99517145063587)) (lf 14564270279) (lf 3260685) (lf 100063880609846))) (node (node (node (lf 1630343) (lf 1144040757645852756) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 5903633724897170210836) (lf 7583703087) (lf 7583703087)) (lf 17047478486) (lf 3375473)) (node (node (lf 14026940557) (lf 1022420479036063758) (lf 14026940557) (lf 14026940557)) (node (lf 101717107974297) (lf 8191147086930162090010) (lf 101717107974297) (lf 101717107974297)) (lf 1958125) (lf 819749693805674540)) (node (node (lf 12684845197) (lf 1022424878693253158) (lf 12684845197) (lf 12684845197)) (node (lf 4094107697) (lf 1153025970560024632) (lf 4094107697) (lf 4094107697)) (lf 991333) (lf 7896026217641687826484)) (node (node (lf 1035920284480454790) (lf 1153018271025725452) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 44535523106831) (lf 3309861) (lf 1035930177198932026))) (node (node (node (lf 1646737) (lf 1035945570361720918) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 7010456384819777716246) (lf 12550856883) (lf 12550856883)) (lf 17248755921) (lf 3473791)) (node (node (lf 7748434236364146507923) (lf 1022421578950361108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 1153018272367902752) (lf 105015911211163) (lf 105015911211163)) (lf 8389501005) (lf 1144008871808434220)) (node (node (lf 4228128795) (lf 1022421581366280248) (lf 4228128795) (lf 4228128795)) (node (lf 55531042086981) (lf 1153043563014766652) (lf 55531042086981) (lf 55531042086981)) (lf 2056379) (lf 98964100300852)) (node (node (lf 11879653543) (lf 1153003977508569102) (lf 11879653543) (lf 11879653543)) (lf 1761367) (lf 3473723) (lf 8322236492)))) (node (node (node (node (lf 548883) (lf 117656066375758) (lf 548883) (lf 548883)) (node (lf 33538393350157) (lf 1153012773601722382) (lf 33538393350157) (lf 33538393350157)) (lf 9076770979996205891734) (lf 3408215)) (node (node (lf 81000834017446539126980612) (lf 126452159676518) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1396149973103861798) (lf 7010591492808599076886) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1612349146650951718) (lf 9060434004)) (node (node (lf 3825410071) (lf 1022424877887946778) (lf 3825410071) (lf 3825410071)) (node (lf 103916332548268) (lf 6936768495413189017636) (lf 103916332548268) (lf 103916332548268)) (lf 13577312605488510992432) (lf 102260219002926)) (node (node (lf 1319065) (lf 1022431477776384068) (lf 1319065) (lf 1319065)) (lf 4899528773) (lf 17249059056) (lf 100063611879478))) (node (node (node (lf 565253) (lf 1144031961552699476) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 7674737325460087685134) (lf 26941189349415) (lf 26941189349415)) (lf 1826911) (lf 3408231)) (node (node (lf 5435957263) (lf 1022431474018287628) (lf 5435957263) (lf 5435957263)) (node (lf 9076653869361651925158) (lf 1153043560464629782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 108807751456828358694338600) (lf 125353252028516)) (node (node (lf 14564139161) (lf 140752723378208) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 1153029268558086192) (lf 8523341879) (lf 8523341879)) (lf 9445818464107209818288) (lf 117656066375726)) (node (node (lf 125906229502117) (lf 1044959923018727518) (lf 125906229502117) (lf 125906229502117)) (lf 15638012101) (lf 3195157) (lf 102260621819962))) (node (node (node (lf 598041) (lf 8322482260) (lf 598041) (lf 598041)) (node (lf 91882494582086001678942224) (lf 6789122476433113088020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1826977) (lf 3539313)) (node (node (lf 7674638256168252850316) (lf 1022431474152505358) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 833265998702641304) (lf 1153022670011826202) (lf 833265998702641304) (lf 833265998702641304)) (lf 1958115) (lf 94566321864748)) (node (node (lf 12684894357) (lf 140752723427366) (lf 12684894357) (lf 12684894357)) (node (lf 1441185969646010416) (lf 1153030368606601272) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1024085) (lf 837768492375031860)) (node (node (lf 1384489) (lf 5903624714399380570126) (lf 1384489) (lf 1384489)) (lf 100949364644899552838074382) (lf 3359023) (lf 5637783628))) (node (node (node (lf 7379454317793767374980) (lf 125352647884890) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 6789122477532624715798) (lf 1482805) (lf 1482805)) (lf 1153043564894748832) (lf 1144008872278605868)) (node (node (lf 83418980840614172431630340) (lf 1044959918052671508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224218816401005428890) (lf 7674674284960909033504) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16175177901) (lf 94566322176044)) (node (node (lf 6375612439) (lf 1044959920468590648) (lf 6375612439) (lf 6375612439)) (node (lf 97926681115943860034904068) (lf 8560226107782356140102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 210015244632126) (lf 1026919679140855860)) (node (node (lf 12416524453) (lf 8191048001141289992206) (lf 12416524453) (lf 12416524453)) (lf 52232641372183) (lf 3277117) (lf 1080990361923141708)))) (node (node (node (node (lf 1335431) (lf 8322236494) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 8191147080333092323342) (lf 97318390292645) (lf 97318390292645)) (lf 66526426882133) (lf 3539287)) (node (node (lf 11611021453) (lf 139646433460344) (lf 11611021453) (lf 11611021453)) (node (lf 101717107957911) (lf 1153022669743390742) (lf 101717107957911) (lf 101717107957911)) (lf 9076870068535266394310) (lf 8926494804)) (node (node (lf 5972893717) (lf 1044959918455324698) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 1153022670817132582) (lf 8523341883) (lf 8523341883)) (lf 141303419363505) (lf 6040420398)) (node (node (lf 11476967587) (lf 140752723673156) (lf 11476967587) (lf 11476967587)) (lf 5436416069) (lf 3178761) (lf 100063611928630))) (node (node (node (lf 1613957) (lf 139646433181780) (lf 1613957) (lf 1613957)) (node (lf 61026184060967) (lf 8191291195521168441358) (lf 61026184060967) (lf 61026184060967)) (lf 69825364451407) (lf 3539303)) (node (node (lf 3288604689) (lf 140752723214348) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 7010483408616565243930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1080992019110461608) (lf 1144039658738401380)) (node (node (lf 12550627467) (lf 1022420480512458788) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044470) (lf 1153043562209460272) (lf 139650796044470) (lf 139650796044470)) (lf 2023635) (lf 1144039658134208558)) (node (node (lf 8412526040113556504708) (lf 7674485122781442850828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8560262142083443769540) (lf 3326229) (lf 102262903570490))) (node (node (node (lf 1253511) (lf 117655797973078) (lf 1253511) (lf 1253511)) (node (lf 131953275011240) (lf 1153018271562596372) (lf 131953275011240) (lf 131953275011240)) (lf 14966988961) (lf 3219847)) (node (node (lf 1812127763) (lf 140752723230734) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399003) (lf 1153035864151556122) (lf 34638710399003) (lf 34638710399003)) (lf 1859755) (lf 819749695819005996)) (node (node (lf 1548449) (lf 1022424879364341808) (lf 1548449) (lf 1548449)) (node (lf 13356277955) (lf 1153043562746331192) (lf 13356277955) (lf 13356277955)) (lf 17114783975) (lf 98964368621620)) (node (node (lf 7046766631) (lf 5903633721598635327502) (lf 7046766631) (lf 7046766631)) (lf 12396716465226405969936) (lf 3211569) (lf 6040485964))) (node (node (node (lf 9597722763) (lf 139646433427546) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 8191075027137100775446) (lf 33538661720085) (lf 33538661720085)) (lf 1859747) (lf 139647037456430)) (node (node (lf 810731505810817156) (lf 1022420479572934678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4094124077) (lf 8191201133424225517600) (lf 4094124077) (lf 4094124077)) (lf 7584211023) (lf 963864886311043116)) (node (node (lf 1812127759) (lf 1022431477239513148) (lf 1812127759) (lf 1812127759)) (node (lf 125357748953220) (lf 8560289163674697580624) (lf 125357748953220) (lf 125357748953220)) (lf 141304358953151) (lf 1035926878395613236)) (node (node (lf 15637881001) (lf 6936696425724523053070) (lf 15637881001) (lf 15637881001)) (lf 119311441748119) (lf 3522881) (lf 131949717749836)))) (node (node (node (node (lf 1597579) (lf 126452159529038) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 8191183109130111352846) (lf 130304007577741) (lf 130304007577741)) (lf 12691900403601495359512) (lf 3391835)) (node (node (lf 79174434898054) (lf 1022401787203895308) (lf 79174434898054) (lf 79174434898054)) (node (lf 101717107859607) (lf 8191210135125922136086) (lf 101717107859607) (lf 101717107859607)) (lf 1908841) (lf 1026938369496236039)) (node (node (lf 10268893333) (lf 1022418281220735008) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 1153043561538371622) (lf 516143) (lf 516143)) (lf 132507057660081) (lf 6040436782)) (node (node (lf 8338730055520019054755) (lf 1044959921408114758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7047094345) (lf 3293449) (lf 1026920778920919094))) (node (node (node (lf 581639) (lf 1144039658134208596) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169870) (lf 1153040261392826382) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6376054863) (lf 3441003)) (node (node (lf 10805715087) (lf 1022407284896333838) (lf 10805715087) (lf 10805715087)) (node (lf 3825639465) (lf 1153012774407028762) (lf 3825639465) (lf 3825639465)) (lf 1080992018976014504) (lf 1144040758250029158)) (node (node (lf 1319067) (lf 1022413883576811558) (lf 1319067) (lf 1319067)) (node (lf 4228358177) (lf 7969840217733447778360) (lf 4228358177) (lf 4228358177)) (lf 1859763) (lf 139646433427502)) (node (node (lf 88858040197222780681601030) (lf 7674566187574735667212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107553867) (lf 3408159) (lf 963872583160873018))) (node (node (node (lf 1253509) (lf 1026938370838528086) (lf 1253509) (lf 1253509)) (node (lf 12282405043) (lf 1153049057888632852) (lf 12282405043) (lf 12282405043)) (lf 1777825) (lf 3506557)) (node (node (lf 12013723795) (lf 1022407285298987028) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814563866) (lf 1153012774809681952) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 7584194661) (lf 837764094328520748)) (node (node (lf 1548429) (lf 1044959919931719728) (lf 1548429) (lf 1548429)) (node (lf 14161600707) (lf 1153030368875036732) (lf 14161600707) (lf 14161600707)) (lf 16577781943) (lf 98964368687156)) (node (node (lf 3825606697) (lf 7305586271203111387150) (lf 3825606697) (lf 3825606697)) (lf 14430134467) (lf 3522871) (lf 8322187340))) (node (node (node (lf 10403045515) (lf 9371981942711529554020) (lf 10403045515) (lf 10403045515)) (node (lf 101716973625493) (lf 8191102048734865047574) (lf 101716973625493) (lf 101716973625493)) (lf 1062977070778040516) (lf 98964972994612)) (node (node (lf 118209782161559) (lf 1022435872735952918) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 7674737335355692335136) (lf 4094074925) (lf 4094074925)) (lf 8523735119) (lf 1080958476891324460)) (node (node (lf 6375563279) (lf 140752723607612) (lf 6375563279) (lf 6375563279)) (lf 98530627489893313900199942) (lf 140204310257855) (lf 98964368982068)) (node (node (lf 11611234467) (lf 8191075022739054264334) (lf 11611234467) (lf 11611234467)) (lf 122609976631447) (lf 3260741) (lf 6040485966))))) (node (node (node (node (node (lf 155659) (lf 1035945568885194830) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 7305658328797149446158) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 3490127)) (node (node (lf 1155085) (lf 1144039658134405220) (lf 1155085) (lf 1155085)) (node (lf 846777897163456660) (lf 8191147084731138834454) (lf 846777897163456660) (lf 846777897163456660)) (lf 57731273252903) (lf 9060384846)) (node (node (lf 1253401) (lf 1022418280818081818) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8560289137286418513952) (lf 12685107381) (lf 12685107381)) (lf 17114718439) (lf 1080963973643681838)) (node (node (lf 6375858191) (lf 1044959920871243838) (lf 6375858191) (lf 6375858191)) (lf 1035945575462789254) (lf 9445881521099197104318) (lf 100063611830326))) (node (node (node (lf 106501) (lf 117653784674388) (lf 106501) (lf 106501)) (node (lf 8707709976289488486540) (lf 8191210130727875624974) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1558297154224209946) (lf 3318163)) (node (node (lf 1140973581) (lf 1022418279878557708) (lf 1140973581) (lf 1140973581)) (node (lf 135802505322647) (lf 1153035863883120662) (lf 135802505322647) (lf 135802505322647)) (lf 66528037642341) (lf 9060712538)) (node (node (lf 12416393365) (lf 1022435873407041568) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 1153024870511509552) (lf 69823216705583) (lf 69823216705583)) (lf 9445818464107210014928) (lf 8322187310)) (node (node (lf 99517413499043) (lf 1022439175700070488) (lf 99517413499043) (lf 99517413499043)) (lf 15638012103) (lf 3293453) (lf 1144014369366966326))) (node (node (node (lf 335879) (lf 131949449314388) (lf 335879) (lf 335879)) (node (lf 3288702993) (lf 7969669061156398088212) (lf 3288702993) (lf 3288702993)) (lf 1827033) (lf 3408241)) (node (node (lf 11879587985) (lf 1022421578547707918) (lf 11879587985) (lf 11879587985)) (node (lf 833265998702641304) (lf 1153018271965249562) (lf 833265998702641304) (lf 833265998702641304)) (lf 1941731) (lf 94563637510188)) (node (node (lf 1269901) (lf 1022431475763118118) (lf 1269901) (lf 1269901)) (node (lf 4094107681) (lf 1153029269094957112) (lf 4094107681) (lf 4094107681)) (lf 991317) (lf 819754094268170292)) (node (node (lf 8486322021408760414342) (lf 1153022669072302092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 52232238784527) (lf 3211559) (lf 1080966173472718906))) (node (node (node (lf 1384601) (lf 1080981566635507798) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 8191048005539336503318) (lf 12282388627) (lf 12282388627)) (lf 14564335777) (lf 3506559)) (node (node (lf 1220629) (lf 1022424877485293588) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 6936804522011184791584) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389500973) (lf 963864884029276204)) (node (node (lf 6375612443) (lf 1022424879901212728) (lf 6375612443) (lf 6375612443)) (node (lf 97926090784102505085681668) (lf 1153049060572987452) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 208915598770236) (lf 98964368736308)) (node (node (lf 12416524455) (lf 5903651735997144842254) (lf 12416524455) (lf 12416524455)) (lf 52232775721031) (lf 3506491) (lf 1035953265466703948)))) (node (node (node (node (lf 1138821) (lf 1144031961552699470) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 6789194530728616263694) (lf 33538124849165) (lf 33538124849165)) (lf 9076798002144061472918) (lf 3424599)) (node (node (lf 9887797121270329483268) (lf 1144040757646000230) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1396149973103861782) (lf 7305739397988488773654) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 131407277777063) (lf 125351037140999)) (node (node (lf 5972893719) (lf 1022431474957811738) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1153018272636338212) (lf 1564735) (lf 1564735)) (lf 13577312605488510795824) (lf 102262634922030)) (node (node (lf 1319057) (lf 1022435875822960708) (lf 1319057) (lf 1319057)) (lf 5436416071) (lf 3416479) (lf 100063880314934))) (node (node (node (lf 1155205) (lf 126450683035732) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 8191246159524894654478) (lf 26941189349391) (lf 26941189349391)) (lf 52232909938767) (lf 3424615)) (node (node (lf 2214731789) (lf 1022435872064864268) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1153049058022850582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108807751488355205353373736) (lf 125352379449351)) (node (node (lf 1269787) (lf 1022408385884373028) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1153030368069730352) (lf 8523341871) (lf 8523341871)) (lf 9445818464106941382832) (lf 131948912263214)) (node (node (lf 6641602578041397330052) (lf 140752723886174) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564335817) (lf 3227925) (lf 102262903521338))) (node (node (node (lf 598057) (lf 139646433427540) (lf 598057) (lf 598057)) (node (lf 132503030833321) (lf 7969714097152671875092) (lf 132503030833321) (lf 132503030833321)) (lf 14967054545) (lf 3252619)) (node (node (lf 1204243) (lf 1022435872199081998) (lf 1204243) (lf 1204243)) (node (lf 101717040758936) (lf 1153024869035114522) (lf 101717040758936) (lf 101717040758936)) (lf 1958091) (lf 6862999537914772619308)) (node (node (lf 1319061) (lf 1022418282294476848) (lf 1319061) (lf 1319061)) (node (lf 1441185969377509408) (lf 1153035866164822072) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 1024053) (lf 8412553066105004310580)) (node (node (lf 2751782949) (lf 6789068429939049660430) (lf 2751782949) (lf 2751782949)) (lf 62127843434573) (lf 3408175) (lf 6040436812))) (node (node (node (lf 1138699) (lf 126452159529050) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 6936696430122569564182) (lf 33538930286629) (lf 33538930286629)) (lf 1876195) (lf 1144008872412823596)) (node (node (lf 10182981059645284720644) (lf 140752723279892) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224227823600260169882) (lf 7969822190140798730272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15906676909) (lf 1144008871808499756)) (node (node (lf 4228128783) (lf 140752723574840) (lf 4228128783) (lf 4228128783)) (node (lf 109964384813188) (lf 1153035867104346182) (lf 109964384813188) (lf 109964384813188)) (lf 210015244501054) (lf 1026919679409291316)) (node (node (lf 15637749925) (lf 1153006176531857422) (lf 15637749925) (lf 15637749925)) (lf 1540282755513507910) (lf 3309885) (lf 126451891093580)))) (node (node (node (node (lf 1597575) (lf 139646433181774) (lf 1597575) (lf 1597575)) (node (lf 103915728511141) (lf 1153018271159943182) (lf 103915728511141) (lf 103915728511141)) (lf 66526426865737) (lf 3211609)) (node (node (lf 774698310208405636) (lf 1022395190134030348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015777091751) (lf 8191201127926667378710) (lf 105015777091751) (lf 105015777091751)) (lf 9076870068535266394278) (lf 9060712532)) (node (node (lf 3825475609) (lf 1022407286104293408) (lf 3825475609) (lf 3825475609)) (node (lf 4228309039) (lf 1153024869840420902) (lf 4228309039) (lf 4228309039)) (lf 132507191877809) (lf 8053686318)) (node (node (lf 12013838499) (lf 1022431477910601798) (lf 12013838499) (lf 12013838499)) (lf 5973286981) (lf 3211529) (lf 100063880364086))) (node (node (node (lf 122887) (lf 1035953265466703956) (lf 122887) (lf 122887)) (node (lf 61026184060943) (lf 8560226076996030562318) (lf 61026184060943) (lf 61026184060943)) (lf 6376087631) (lf 3260777)) (node (node (lf 5436088337) (lf 1022398488803180558) (lf 5436088337) (lf 5436088337)) (node (lf 3825655861) (lf 8191075029336124031002) (lf 3825655861) (lf 3825655861)) (lf 8855486620552901755048) (lf 1080990363466727526)) (node (node (lf 10805797013) (lf 1022424878559035428) (lf 10805797013) (lf 10805797013)) (node (lf 17047216314) (lf 1153049059767681072) (lf 17047216314) (lf 17047216314)) (lf 2023603) (lf 126452159529006)) (node (node (lf 8412526040113757855876) (lf 1152999579327774732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1663051) (lf 3162391) (lf 1144016568389894202))) (node (node (node (lf 1384583) (lf 117656066408534) (lf 1384583) (lf 1384583)) (node (lf 131953275011216) (lf 6936804515414115024916) (lf 131953275011216) (lf 131953275011216)) (lf 17248805025) (lf 3375485)) (node (node (lf 10134659219) (lf 140754333843470) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881812010) (lf 1153043560733065242) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 1663147) (lf 7896026213243641315372)) (node (node (lf 12684796045) (lf 1022425978875985968) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 1153049060304551992) (lf 13624713411) (lf 13624713411)) (lf 17114783959) (lf 98964100202548)) (node (node (lf 3288670245) (lf 6493929531958414721038) (lf 3288670245) (lf 3288670245)) (lf 16174948553) (lf 3309873) (lf 126450682986572))) (node (node (node (lf 10403029131) (lf 139646433460314) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 8560009908611962896406) (lf 101716973740197) (lf 101716973740197)) (lf 1876069) (lf 98961684070407)) (node (node (lf 1237015) (lf 1022424877619511318) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 1153024869437767712) (lf 8389107771) (lf 8389107771)) (lf 7584210991) (lf 1080958476085837868)) (node (node (lf 4228079639) (lf 1022435875286089788) (lf 4228079639) (lf 4228079639)) (node (lf 1630279) (lf 1153043564356943952) (lf 1630279) (lf 1630279)) (lf 141304358887615) (lf 1035926878664048692)) (node (node (lf 3154485291) (lf 7010483402019495477262) (lf 3154485291) (lf 3154485291)) (lf 122610110881943) (lf 3547567) (lf 8322482252)))) (node (node (node (node (lf 1335443) (lf 131949717749838) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 1153022669206519822) (lf 103915460010125) (lf 103915460010125)) (lf 12691900403601361141784) (lf 3440987)) (node (node (lf 79174434898054) (lf 1022405085738827788) (lf 79174434898054) (lf 79174434898054)) (node (lf 135802102669463) (lf 1153025968278323222) (lf 135802102669463) (lf 135802102669463)) (lf 62129454243941) (lf 1026938371845161046)) (node (node (lf 10805780631) (lf 1022420480244023328) (lf 10805780631) (lf 10805780631)) (node (lf 8523341871) (lf 7010591507102250238000) (lf 8523341871) (lf 8523341871)) (lf 141303419314385) (lf 8322138158)) (node (node (lf 55528894341157) (lf 1022435876628267088) (lf 55528894341157) (lf 55528894341157)) (lf 7047159881) (lf 3326217) (lf 9371972910223507357750))) (node (node (node (lf 1171591) (lf 1080990361923141716) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 8560289127390813863950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8523604055) (lf 3457387)) (node (node (lf 11879456911) (lf 1022408384407977998) (lf 11879456911) (lf 11879456911)) (node (lf 8120639541) (lf 6789194537325686030362) (lf 8120639541) (lf 8120639541)) (lf 909355) (lf 8926494840)) (node (node (lf 10403094669) (lf 1022418281623388198) (lf 10403094669) (lf 10403094669)) (node (lf 4228325425) (lf 8191201146618365050936) (lf 4228325425) (lf 4228325425)) (lf 1728691) (lf 139646433460270)) (node (node (lf 88859811120682653817520134) (lf 8191075021639542636556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 13624688778) (lf 3195173) (lf 102262903619642))) (node (node (node (lf 1384581) (lf 1026938371106963542) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 5903651740395191353366) (lf 12550840499) (lf 12550840499)) (lf 2105553) (lf 3359103)) (node (node (lf 14161207443) (lf 1022413882368851988) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559979) (lf 6789194540624220913696) (lf 105016045559979) (lf 105016045559979)) (lf 8389533805) (lf 837764097012875308)) (node (node (lf 846764701211852940) (lf 140752723509296) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 1153035866433257532) (lf 14161633475) (lf 14161633475)) (lf 16577650871) (lf 8486466143189543338036)) (node (node (lf 7046832169) (lf 7674521152677973508110) (lf 7046832169) (lf 7046832169)) (lf 14430134419) (lf 3277113) (lf 139646433132620))) (node (node (node (lf 11476787339) (lf 1080989263216902244) (lf 11476787339) (lf 11476787339)) (node (lf 846777897163571364) (lf 1153012774138593302) (lf 846777897163571364) (lf 846777897163571364)) (lf 1062977070778040484) (lf 1144014369970962486)) (node (node (lf 819738705199775878) (lf 1022439171270885398) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8389107765) (lf 8191246169420499304480) (lf 8389107765) (lf 8389107765)) (lf 8523735087) (lf 1144008871808827436)) (node (node (lf 6375858203) (lf 140754334220348) (lf 6375858203) (lf 6375858203)) (lf 98531217821732469624815622) (lf 140203773386943) (lf 1144013269855338548)) (node (node (lf 12550774955) (lf 8560009904213916385294) (lf 12550774955) (lf 12550774955)) (lf 118211661586583) (lf 3342661) (lf 8053751886))))))
set_option maxRecDepth 524288 in
private def p17871 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19560f984b68c9f008407f464b8812101c1ef80fe8c9307cc25d4643817e0282320c355070918fe031809c8c7b00f461d4637804e304a166c1ed0599027601f809c84cf099c60f45e78646179a315c041177503a601480e8834700ac0d141a1805606821b4c02d06d10d9e016836686d700b41b5408d804e0232044c0270111022e013808a811f009c04740fb807203ea076c02901d906fe01d81be837b00ec0de40ef805203ba1b6c02d06d9070601d81c081d700a4075437f807a0dfa1bec03d06f918a6330862a8bfb190c2fe45c38c86170a2d2c6430b49180632186368bf7193c2fd45af8c9e16ba2fbc64f0c0117762fb85dc8b9717dc2e546138c52184a31cc64b0c7d17fe32586488be317c42ff461b8be2186a313c6270c7117be31385ee8baf189c2eb45c98c4e17222e2c6270b8917e632a85f889871904261459f8c7a130a028c59f00a116762ce80508b2f165c02845958b2a014232dc32917d1187632d861d08552f060208bc097cf00fc5f342eb8aca0baa5e9c56317a52f7e2b18bde97bb158c5ee4bb383ca2eca61ec1e303852ee60188bb8976b01145da440f8082103a5dec4fd17792eae2b28baa974f078c5d3449183d212425cac1f51729071602181c4838f010c0e341cb8086072a1c2c04507090e260228388870701141c14381808a0e021c3c045070d2df60228b7c8b0b158c2c245838ac6160a2c3c5630b0d16062b185808b13158c2c44b7b8ac62dea0e4c043039106c601981b085df1594177419d88ea06721b0c47306c1028e01f80a2893711c424d410180820402082c0410209040e0208102814300fc050409f807e027a04bc02f012d03d601880f481ff010407f447f88de11fa240c46f090112662388498892f11c424b449588e212520d7c033035d06de01981b6836700cc0d941b5806606d21b7c03506dd0dce01a837286e300d41b84375806a0dd2173c56505cd0ba62b282e885db1594176448388de120a610c03318412dfe0218b7e9387083410489c295db02d405c8aec98770e3c5fe4c3982c6285a04ec09d00fe020426c46fd966e2ccc2b08b228d9b1bf412282490d991bf639c82430df930de39d8245112530d61c2847306ba1502619c54101ca30b2618c4d5040608042a08c2f87ba0f7c0124c2d89aa30b2605c115005a302a616c4d3010a2f1a615caf716820d2c5934c29804200641df435f86be0efc00c83e0984f01142044c2596aa0d2c5844c2383fe0c2409c8226983f307c00f80db038a0ad2610c057002a06ca60fc04100860ad2245c4fb0376122a60ecb1114b209cc5a04c1b877a108a60cc1fb05ad1816325860498170f8c6054c0f8486303a60bc4d10a59173633085cc982b073c4a54c0998120142609c0511812023a608c05b00be094a2f9c5e10be5303e0fb823a981b0c2411445998c9e16640284bfd87a62ff40284c0180a230040d04653824201b22dbc6530b6d166e2cd80509817302c07586170b5b19542d64c0b872e107a604c5a10b2d19461ec806c8bb319442ec4781862a0c6c3c046098c12168632a85a0980f0cdc1564c05819201b2601c095044d1d3e17f82f70e9d30062df85968b37166c07586430b612ffe20f8bb780a22edc30c4bfd8b32193c3054bfb84a201b22e0c64f0b812fe6096806c85b70b6c2f4842a85d70c2417545e78262179c16e45e98bd217dc3124bf78ac61554283858297eb187c1f9860f8ca2183a303c6290c0d2fce065806c97e317dc2f44bef8bb618c6325863097db090c11e4beb86262fa609882d8852703e4149448986f612225f3c0bf013d2f9624f850c896b12d45f1c1f105a12f865db80508a6b13cc29a456b89e615aa31fc63f09852f7e282858097bb155c2c0465986f62dca2c7c58f0cb12f6e1e7850e8cbf0eec32f4bd98776108a29ac5350ad52f5e5e8877c97ab13f42b84bd38a0a161a29ac6630b1e1874212440f81b6041212bc1f304a5095612b806304a91026207853508112f462a6875a96ff11c423a81c48c47188c5bf8b8c8b2316443114bcf886a0ef427e865f0ad52f3632d861c971315ac5c4861c979715045e4c08306be038c0124bc788e611d40124bbd887615aa32fc6630b1e187421145d3977a197a2c9c5930ba518be328862e978b0dec2464bc389861884325863e9783048c07f4bbf825a0b425dec6610cad174632585d09777028c050801900c204025dcc0d701e9070e02181c2976f190c2cd42af84ce150406f82ae976b0d541c14bb38086123c0e24bb18066078c0c981b2975f010c0f281c2975b0a6c1674bab84be0b9a5d4c031024e01b2248c491074e2e825d3c19303612e962b281ff09b12e860218ba09747010c0f3806c9743071c0118384973f01141d3806c973b2c2c2858b0297372b8c2bc8ae4973311c42b185550a812e5e09b813b05092e561d8851f097518ee261848b0c76196c31645bf8caa16fa5c9c1e30086064c0e34b91808607940e44b8f85b2179e2f385910c4610920c4c325013606225c6c32d0ae52e2e1d8806c8bc319842f04b898b1e198a5c3c25f050911f6237847c8beb164c2fa42dd82620b725c2c6630bc7196c2f142eb83fe0baa165c26506710b26165806705912e0e330865e9703139c180856696ff16443334b7d86b60e225bdc5590b1112d6030806704b512ce259806b0969) (ReplayFast.packedGroup 6 0x1dec1134d1d91b604544934837894620da68dc3c10166023a68cc1ed195533fe138811301d11fce2ff86208fdb11c43f68cff06ca1fcc3f7c49f0fdd1fb625384a10fda0d9441f476d88de11c43b4876d09461daa60ac0e5178d0e761ce8993072a268a0edc1db182a24e268bc2751945345629084b291d3046408888e89a2700cc01782289a2302bc65fc07301111dee2378475197d1dd63bd877491bb3444471826f11b934461388273126932ce1648cb3059d076e0ed81d5125d0e761ce8399131930060c88c009a1f342c2cb48ad815e02dc4564d0d8b32165c2d18ccf8b5a333a685c5ad01dd342605f82589a0f09f43474d05807600dc45f499b8a16266a681c0d318153406034806b05a1239647283e3130133fe2378471108e210641d849f10811dee24f877a99fb1dac250877299f711bc23881f5097201a4168468f88de11d43474cf992d2259c1e088a699ef11e44914ccd8bfa16ea654c9b1135615844b74c6188de11d40f781b2976f26541f189aa9743248c1f18926972711bc2398370933708cc2eb40d98062036246bc93911da09cc4b646af88de11c441e884b093e211234ec96d06962572347c1ed0365190648e891704e6236a249c92d12de0d2c4af44919336269c1f588fe880b07940e240d981b201dc5e343ff89e615b20cdc03903362792157cbb708310aa6277847c854716d430d8418853b158423c86ae833700f4519819b02460fe41d284208337066c500811f0076283401e8a3311ae235414e82a30926037c07f42a38076283401e8a3311ae23546308021003e03740e383ff00d60e1214ec19b1402047c01d8a0d007a28cc46b88d5054a0aa4151829d055e0ffc080419b8076283401e8a3311ae23540cd83ff09221014152829d14520d0450f4405807a28cc46a819b11ae00ec506849301be04141ffc3ff080a15020cdc03b141a1904151819b0d1e32a450f468f86962ebc50b464183ca079c50b834b143d124651e803b141a00f451988d711aa19045158ba1172612445028481148611e4347869d082a1aba5d0cba1054a0aa414e82af02012e860348067070a2e841ae82a919992ee608e8bb899eb126c62284948a3b02f45f445178a3a145c26c4cf386622dea298c1f502560b42297c531098a14ba0dcc1b905212b265648167167d33c6090810299df13bc1134c878aca321a676c1eb04a533ae13282e699d312c4281852699cf14145ee45f3875a0dd21a6c5f3069933962b1855919c709742a04ce184c603c4140447f89de11fa11cc2390379337e13981a081bf037c06e854084d309a410082ec8b2b009c059859499bb02bc013803901a2166a66dc3b30972120c25d8cd989d612e266bc45b08b214b22ebc59d0bae09322f8c3670b5317c42d44cd580d63292647c067191d334e2f885b499a30e4c2cc42b380d60962155c2b30a6e0aaa65cc11501a20fac07d40bb817632e2070c0e10a8116ce060809e8b4f065c0d9404d809a012c02781a10b8a16cc2d38ccf81d2001c0444ccd85461502665c47b06e1332606980ea998f10041c04cc58b8a16ca661c0750176027a660c53d0a660ac216bc56d170a0b5a65fc1eb036532f60f681b097fb0e6c05b8bfc8ea311ec1ba46d38ea20bd43694cbb85fa0bcc36f4cb980ea025a3dcc7b905ee219265bc12704f60b4265ac1d1038132ce0938284996326644a48487135132be14c8102995b018c03082d099570a64654c121059d329e03a809e994b01a4167464187421902651c1910341328610c81b0993f02fc12946cf86020bdc17f86ce993b047c0814c9b817a028264cc0e90b5a16e25c7c319171d325e13283311916160a64ac5a50b610b6617982d8991f018412c4b8f81f2323a1eac131171d023605983d50c120232649c4e50acd324606d8100991f0adc1474c89863204c46444c8d83fe0c241734b8f85ee0c4c5c745838ab20cc42c14c8b89a20bba644c2f7171d321e1328540865f1644333832e865b0cb42b7432f865215ba192c32f09fe15c216ec32503f60b7263dc33104ca156463d8582990b06b41424c83867231fa640c307175531fe1838c76898707ac12c44bf877a14041e64323864612fa1dcc09b077208fc2c984c298fb30c41764c6b8b0a161c29b8c6a98f71344177814905cd31e603a8024971b03e41bd83f28c47047407f44bf8c4a16445f8866705ba12fc5c645e78262179c21284bf0c4511fe0d6847e8ab7156c24b4bef8376122c5f7828c98ef097c1744c758136140411e4c738a86153442341b98372126a1f8c0f907e10f2e1de809b0a020f2a638c123020531be0fd85e698db079c0e44c6b89a20b9a5e5c5770aea2f2c5d24c6982560b3a633c305044d319612f828098c711041908bd48c5b0c243164c61823e03fa62fc5ad0b2d31760d684ef09051e2e3c5854d0f45316e0ff82e698b3097c2a04c578b22199c2b74c5580fe028a629c1ff175531462aa85070b01313e3338c4d864215ba625cb4d07d62a52624c09b1451311e1aa8380819b051c0664c4583d2070a621c3670be20142319c1f5096d18b60ff82ec8c270c1c1764607877a18b43198bcd0c0e184c21583cd02ea0fca1f7c3ef1883183c30f4c3f80fa028a612cc25166930ee2fc8366983f03ec2db8594982701f45f34be980fa027a5ddc0c101411986500816b13c9)) (q (ReplayFast.packedGroup 6 0x38c198809d0af215dc10e81330c7e323c07f8c131afa18c44eb846313b32bc4536818313e5275e2bc89cd943a2a4c0b889d88c7f0b8c0998309066215e44e6863f13ae118c50181431495280e073828093af275c4e7c13918d206ac11049cd8af20b24318863f142108763168d9104d60b2431889cd191e03fc10e84630efb2acc578817914d90876316826b1b22323c07a853d061209a40c5815f005e0254049821d1ada116c12c809f174a015c012835714ae280c3be82751492058c4e7477d8a8e1df2501cabb02c6280a4e6c63105922734508c46315bd273631882c9157d26fe5228a51030627324ddc9bf1366060c4dd40e3813a07fc5078309191a0bac69b826b01c60b243188c8f1826286c07f844b151a060c5a14a0f860a314a04ec6cd0139038e1648631163d027604e813304aa038c17082e30af20cc423181430c7e275c56f82810c61275e30c8da917d2275a31fca110c7e186407f8b2100c205c45f48a0e8c7f2a0431f8da917d128461a38b2502da05c45418a11142b03fc509c06117d127c621b83bd085513d627a8bda93d310dc5ec49d7973629ac0c189f08c7f369c0b6817113ad038e12a809d026a2b042258b3b16510276509857906622b0c2bb82550aca118c31f8a850c62038c12f8ab112362e6c176817d02f2132c4f88a6b013a02ec030815f01e203fa31fc3310aca0b2412f82ed099613544f48ab1173605f40bc89f10c7e29aa4f4c9e902c605840b38a870c7e28524f4cac502da05c453089e90c7f18fc6554da980c6018416740e3868e038a570c18f01392b0e183863104aa0b242318a85957e2b7a318c6310efa0adc3d24631857618c2509c2551586284c59481671581284e22b844315c2058c0b08a130c562a126d3cb21142a18640b48a8695032c840b68a8081c7038c5924abf957e059c590487f912621fc2508888967b129c4464b3b814605c45094b39877610a252bca57167a0f8c59d4ae996722c7c1a48ae89b4b07c4167450d89ee143269ac33905d12b062318ae085fb0bf45604b51893e2242314c6290c892d26091810095232d4454883ed169121d6251887c90d734d42a0482390ea208c217886a85571084091812d05552dee67584d116f5368e18c8da29b43151c6d04da3863a1c2a6d0c31d0e751d2600e83e08c630afc3a4448d8c621232146c3211b1508ee0dd828d0476367e2e885da9b3b12742864d9b943e30f44f2407f987e028c03f82ec9b33058c5124d97987a040c08e82809b2b03e42198aac80bb00cc02f803100ba0b3c1434cb3996609fa6c9c1a70339364612f862c9b1f160c2688d369b1b07fc6754d8b887215ba5f2c24517c919461eb86509b13127c2454837894e20da1dcc501077116a613285a898fb159463e4bfd82322ff2303c4370c0d30c62b28c30986b011461a408f872a023a6bbc3911aed32e61c88cb899bb042c66e4cdb83ea336a2f3c4390bcd107e1cf841e9aeb044c6ba4d71875235c2602c041180934ce0898d329b0b11bc6714d17839e345a66fc1d919bd0c8e21c83229af70eac2104d6d818636121b6c1ef06d9352e0f78d7a8c930ec43244d3f83da34fa68fc11d1a95328e0e78ca299d3131c68f448989f21222663c4eb19d132be1d18cc6994307ac6504c3d824232ba0cdc03703352ed60c98c3c87430e845da4ba780662e9a1a6c2f3048a0d3250ec16902da287269bc33119d5098e1318d6c85470454151434d86220d3469b43cb886e0f2a6c3cd5509292fe60f88bf89b0b07ac10c825a9b070ec429181f30979357e1d784208b5318b4129436d875a357a047c0b307820db42d4808e9b0311f40d8404f809e012404785a906d135fe0608be88ea30eb43a84d7d83e2323c1674d7b88f606ca6bcc4ed0a5535de1f3841c883f046c20f45fb805a17ec2cc800506cd35d613980ee9ae7005c1b74d71806a0314036801706e135be0628096971707cc5c546498a4619226b6c261004935ae01181b0980b047c6024c598aca31626b4c62d174a359e09a8133178d216623984710a7614cc203881787460e0a407c817101e10dc42c4817887a10cc40b4d6589ee08f251dca3b07d628ba586c4c50b112b060cf8b0c8c33048414c80fe87032f8430c841c804300841c040e382ce2b02070c0e301c1358e03880a70115107e2b0841e9ac301cc0598c091aa5333600c809e84570eb41b742218442132c1154cb987c60d4c65c8ccd06d5357e23d84b89abb0e8c1c04d5b825a0b3a6acc0bd013d0aa60d782a90365355e09683b308410df61d3838086a300841a8810107ca0df26aac35507420dba6a9c0b30782022a6a8c0730115353e0fa806c9a9b037c0804d4b81ae04026a4c5590b09351e0fa82d099a300f46684d45801e00440364d4384ee1502667c5a1199d35061ab83709a7f09dc0d94cc983ea12e231ec1d90056045c05b863c80f70444664407980f201ec26c4d3d87ee34e2665c3ad199534ee1528bae8b3700a42cd4d398246324269bc2f30622306269ac35906e534ce069827301d134c609183f7020134be01181b285470a8c0754d2d81b62f02695c1cf0322068a623c3a1188d2e2e0658b8a9a530fac4804d279a4e25441a589629a4f0d1c1a4894e9a4b01f45e34d1f89aa347a691c0410086330246ec8dd1266258c13a88e09a4302a44664d1f8452) (ReplayFast.packedGroup 6 0x24aa43ac835094e127c447483588de11c443a8884905b142c4af4803905a200c2178834981335a419b4c03844e052c600cd27123e24741a2891a97db11bc23a821717d707ac0d84bdb92de0d1c496484b97d6212c237888108e22f6c4454beb88de11c4259484b813a212a55fc923115624340578111157d2f7606d8d2497b70b6c25089b08d5f0274357496592ca254c1a5892097ab157c1988bc297970ec416b4bc5899613442944bc3888616125cdc0c701c52dde17b856684f709ec1634b6f94720f245b7489396ee2dcc1e28a40908f0dec21e8b728c7f141c2aa863e8c47015402c8420893707dc5f6441180820114208449787ce0fac556442381ae188a11fc2931b3e08fa18ac12119210b6e423854d1125062621b8189077a07ec09882db08560d24211862085f7058c51342d788e211bc25c41f983f20bec18a82d686fb126c24b835b06f92e260f781b0970b0a1414081ed18d12dee54d816914492da6105889e968713e45e247f3848a1fca59fc0770049109e62b8426967700cc01882828c7333840788cbd170d12f624d84bd092d18762c58bde8bcb00ec56445bd8c72179416e418982620ef40c4861d0b7920fe04d80f91b35182604d8609086e20fa59cc19504092ca617b87b6964b10dc43b4b21817e276258fc439087e209a586c1bb0e612a0e54187dc8e47197c19645d389e613fc39145718ba615c231cc1fb0c712c1e06881091931123624683f295eb13cc2b84af18566032c1ed484188662f6225ec3a703de12f228cc51909b120fe3108605097d20e641c8847094220fa41bc83710812bbe2b4809c8f8b128c24f88828f631f142a687b095db0e941c24aeb848a13d2574c4ed18052b9e063825a95c711045ea4adf8762353a56dca4102d22ab22c7c58f0acd06660cc81c2879b18141e64ac9839e3002561c343168903b608a80d301d92b062178c1a957f3024688465b8a8e2142194c3290cb529462378a50832f065c69f4abb8aca2f2a559c44317b92ac60348ab08ed7128c250876a956301841ed4a978b16110c67345e38bc6306227ac4e109e92a362a3882a9517151c2a4875c8ae7197c2b94a8581f2215a191c4390646109a32dc65b170a362a147c2bb051d2a0e1e7880081db317c0764a818172165a264c4c9099e14a210dc2150436136253bc1ff19dd29be15c828e94db07fc12943f1882a03d621983f08027004c07a4a4989da14a2281c503149103d602a80f494d707c45d4448d891a1842524c4eb1491295e0f481c894a311c425989b0949b0c9c27f81fb05ad292e27f8a02949312c42944639877a18e2510c4d1044d11f6275847c943b10545b44a1b89da089a50cc5570a8128562ee8614884717442114a13806600c414249f58cbe15ba146c9f50519284629b858893e7140c4f94a03887227fe5c48bd893eb198c5e6843917b127ce2588d8708f90cbe0988439065e10922b6c4ff0ad927c6512817115ed27a65b08b5b07c629624edc40b08120f741c149d983ca094a4ebc17d14490ace03282b2939f36a407142db877a04c4189843705b526fe0ff8d369377097407982c505011436122850c8a1f0914287434d857e0d323f9c4e10fe627a2287c4f70a1d260e01a803309051fce3f984f491cb014c012472f8abe30c2388c12117c5184e12f86128def23944c146398a0218e231fc043008a126a2aec55d0cad182621b8c1a8c0f1bdc121872e869f08f41a74423863a31d211ec16702c6108c260823c87a318241e841c5832607122f7c0d301d102762a6809c8bdb09941988c8b19e517ae1988b7a813b027420b45e9826227c216cc31302622ce42f482d88bc3140c6bc455d8bc22faa24cc55d093107f613081fc8913141c2aa8496850f1c7c122881e813b0274143447f86f6181c244428788fe162c2a388930e7613dc0fd87f709c221cc09882868b9f2c1c4ff818314ed07f60fe8d9288ff151c3e4435998ba11fc6c2822b86b208aa143c3bb050d0bae189831d0e210b2e17582cb0c59027604e858b082d15e604d8824882f151c44a430380ce018412942d38186025a143cbc31671087609f8228824b2b8c558817914d5041e63a89f1179a173a071c1f104a502761698da10b1a02740718241043a15e42ba83310aee04941828d91186e0aec09982871b5218645f48417139e090431f826d040e17bc18185eb0bda16bc2d28107137d18fe09f827d0441041e1368241040e051c11089bb035602c404482cf000e041c07445ef93ea29bc0c18af4882f0d244ec42879b2204cc182863f08c60c146c8826d040e0b4c57383030bde0a1c0a18a4c850f00a40738287176a116c22f8adb15de2bb401d81d1022a105c2ce486b81b61862092c241059218c4184812502660b8c31f886b026e2ee407a8a13139921ae18481ff0aca118c1648a4d123a116c0a38aef044e0f8c277886b15d518fe1a48b3f02da05c45458a1514310496184862d04d618fc4eb8bb901ea04943be49d78612118c4eb435786ae0efa4ebc15f15662bc404a809302fa027c4f9463f86922b222bbc7a3048a1c2a10ec09d043a027450780e304820b243188309191a0bac2258ae90a6e2c34611421d84ca3232071c09d01c615e42bb8331043a0b8c31f8d7d13ae050c184828093b3276454b817113b527660b68169144127364e689d893af))) (q (q (ReplayFast.packedGroup 6 0x11c4445888109420b6a341c58d0d051cf65d088da8dc326c44ca847912751a7664c892a8d0712e423789b1132a24ec23c88351101036617884d5098e0c0417b869d0d061b8406c82288d3b135429e84c705da04fc34e46ff98ba256a372c4d50a7a339a25cc47100be07d42378ca5097119be1d9836c8cdb133426385290a5a124c1d5c1f517950db60f982d685a311bc23a8bea855b0d244b8405f85a2308c02f88851361017e16882ad00be212c237847103ea12e41d583b306da34540ac85a910a10db60fa8bcb099a131c611852c85a30ab402f888510960db4237847105a207d467d84b9179632dc02c80d911de133426382f90a590b4629984cd0a76131c238847305a201ac0f8852b0a52027423284530706101c40189ac85a3049c26a853d196e0b444bd82f701b21a0c09f82ec81b300bc26a853d01b20bb4370809301e22f1a1d5c46f08e207d4472436d86da221417c89b086db0ab40ae836c85f311bc17c436d80be0ab442581f5099a14f423784c708ea33ec5e58285194214b417cc09d0e790ab602f84d508de131c2388475055a0be416183ab04fa06c413c82270cde0db4336466f8cde11d4237805f055a0be416183ab036209e4442897b0a961aca336c46f08e219b425c466f855a0eac44284710f961cfc18886e506da19ba372c337130d19be156847508de017c17c82c3075606c44258279098e135411382c50d86221c13e84710cdb2f2c68a83b30cdd0eae02f82ad05f20b0c442846f08e219b41d58cb70d6a12e45e583ad0dca1bfc3e587f905ea24064548971078225d2372c46f08e21b8449a88a912e225d41e086e504162544477cd1512f91b8617b83010dc11ad6459893912f6083c37f82f70dc10eae02f88850d6a116c23883ab19b626c21d5c46f08e20eac66489b08d6b235c35a48e5875a12e246bc46f08e60dca35ac46f0d6a0274611873d8a9620f235ac2ad05f2017c16188850cde2f2c4d8466f934a22d44ca85a90cdd19b615682f909aa131c18582288b532edc47742f980be2214425853309aa14f4263868f19f60be41128c7517c6048415ac33705690be618682f90d9e25ea156c05f110a212c156806509aa11bc2638471195a3324459866d0b52094463345a989aa16a4309466d80c611bc23a8207036224e4107830712f50ab6156805f110a212c336820701c61cf412186b48e7b133423784c708e211d44ae88a503ea30c45c484b9074e0eb41d98027015e24f4498838b0762255c4aa895b0076073c296895906a604642cb809d078230ea35ac73f0a861cf2336c4d5098e1ad40198c0d0cd91ad6156805f110a135429e86b50b520bbc309829919f6235a35ac46f11ca36446b386b50a961b0a472c30919d1235e4808161122919be1e087de8a63227c48d820b122d0ab6337820700be135429e88d705da04cc09a805b055a038c44f891f041a246a156c133026a016c103805f109614f45cd8531180e0ab45cb405b88ea11cc02d88e491af19bc103805f1096135429e830711ae04ec17782990a62016c02989048a63081c29848d780be0c1c44289068cdf017c442884b09aa14f446b8309060e19bc33685a905de0a64482890799f624aa482c5330a7614f429c814d186602f4298c0e30a62301a46bc8d70a7a135460c48d78a7a1354176805f110a131c49582ad0d3b08a42d4c66f0cda359a156c46f08e200cc6b380591991093e48289070696240a02fc05f049e30040ae869d0a7a017c12785a90506124c26a846f098e089446b8c03055a24c446f82730ee1235e04e86ee8b53056c60042ad86962da448b424f80be2214425824f055a24ac290892c855b16a41a3896d0a4225ba127c2ad0612212c12782ad8d3a348c299853d055a0c3459d8283028203c40ab8b2118590b860f28b7e855b017c442846f08e20ab446b825300ca12e417048d783e60b8648a892b02ce26c422589ac855b348c299853d05c2359c156805b13b1017e23884751812101402f45a992f614844be42f988de1bfc17c877e80bf3024063869d1a46221429984cd09a6135429e84c7055a017c2d4833704a6344c6b445a9818e04ec2d4833680bf135429e846f00be07cc19b8d6705da184c0a688d70ee31dc42a5877e9813118c42584cd098e11842964c03929e24cc10588a690eb07640ee893085f31f2c43a82f88d3b22144258c030ef6318434e4c038066348c29984cd09a614f423784c708ea300c0f581b116fe30241564c038a7a33dc140888509aa11bc26384751a4a300c5c44d2592da25741a2897a99ef2214425846f08ea2fb41858b890d3b1a74677c92b180f1334263852908d614aa5fdc03309aa131c11381ab018a01b2443c46f08ea00cc0f58bfb03610fe6238847307f20e12442c46f180e22142a18886980f152c443424f8a6614f41278b7f180d1f0e2378cef013a20f2359c46f0d6a1acc26684d30a7a131c17b8d690f8533be238809d108b2114250884e99cf359c176488788de11c4443889109422252670c47108ea10146604b219642301a64cccf7122d31d626a84c7044a093c5bf4b5196a2221a17cc2f9126921d6443819f0dfd212e425858d10e9317e04e884e98bb237c1f1895498a724ec4af820b116930de49d896f04e623ba618c1e916fd308e04e885090eb29442388874983304f4176488f8d3a) (ReplayFast.packedGroup 6 0x6c4650826d040e22ac6678cbf021224345ee88f6849b003c2df805b128a24dc0a988ab048f05544b88239841e345a118c98d037b02cc05b88ab02a6248a04cc38b0379003e007805b83ce2dfa007c05b128a003c47b81090cfe00a401d82310b2e029404c86ae80b7016c455802f128a003c47b81090cfe00a401d82310b2e039c29d853d0d6a255405a80ab1246232401f807502723052118c47108e60e2c0de83ab13260e4c060c3831315016e4a2800f11ee042433f803b0052016c03280a50b2e06f406080c90ddd06f623784710461016e4a2800f11ee042433f803b0052016c4aa80b10b2e0e2c2ea846f08e21aec4c8817902da2434491813b12e208341268509132a18cc235839c80b7003c35a88f6801f003c02d8954801f003c05280b1015619d2007c94503a206f44c0800f128a00ec014846f08e208e42cb838b0b7108e626a8115131e34b41998613059108c6664839c837b04840078945037a08c46d28954837b0c3c0078533099a131c02d8955037a26344ca81c1048e162411c80310a560c6c38342478686115c49141c188de11c4284850b0966264a0dec995128a016c4aa81d1007600a42388b951326091c0e08597016a06f20e0c111037b11ac491405b82423694007c9450076171c0148533099a11bc263847505120de402082990242003c2c48031132a08e44c9824703aa0704243898b05aa06f40c8893700661a3c0f681b104f2163402d8651074a2634295898f1942045445580b30b2d0b564c08533099a162418f80308383260423881c1037e08c4193819112aa1ec449b877b141e0b4211cc991130214cc4ca89450a7611bc2388b95199234544c683a7076625544c58407131e08c41f383c30e35003e0078111022a248c228898e801f0a644c082890b8e00a423784750d3219fc0078993048e1acc11c8191126e00cc34781ed036209e4507897105aa232405580a70d790b56020847108e62f7448682d50f62121c4c58401071108e611c86af81422322007c699053226040908041051200ec2e381f50d8624dc0c88239037a2324118809f12aa003c03a8d4511560e2c35785968d8707d42378475006601b45e5838b131a165c05980b90d7b22ac65089548cff07440ea89550cfe264a34cc121008211bc23880650d32073c0e881d5126e25544c988870c651a660528065007611bc23885970b73091c664899286f30a244a2803b0b8e16e401485330a7a14e423888f70212034407d83e50d6a25540e886bd13221aec03280a50d3230d42cb88c9131608cc1bc8cb48d771b0c35d86ef919205a449146998a6614f429c847100ca02940608c350d32165a361c6bb124605845f4890c8d7b0f94238847307d20fb44c78aed13151aee2288455131e26341cd8a808d6b1ad432188c88d6b05a40c189231322115c4ca46b3807607542cb46af8166029c4c688c9007e2e2a34cc98d071e262a123c38b048e0e4c1fcc3f913151a0e29e8bed05021dea33fc46f08e234544ca46759192329c455452982a225c225cc1531155128608880e8893f0d2c4aa4399841e328a17cc0a9016a23020f4c4a1093e0b6a02fc1e902c2058c45c403180620c6402f82f8866b23841a588de85f30cd43d3403180be00c43d3805f00620be219ac05f05f311bc2a5879e84f711c423a81e5038d07a64788175117500c6018873f08de152c39a419f88e211d40f481c6806311c423a805f039600c419a894303762244238805f08ea072c0188335128611bc0dd854b10f900c626a853d05f209ec1768bed073206ec238846f10fa14f426a82ed00620c1c31687790df60adc0cf8932873314f426a827b05da11c423a805f039600c4237893f056e0c1c3b8427b88e211d402f81cb04f6017c238867503761aec6b342f98062017c17c8399067225944a9851d0466231a1ccc05f09aa14f419c82ee85f311c423a805f039609ea163c2c7132d00c6018805f19aa2e4a163c9a3090e251a13dc3391285091e1cc839f131d036623884730705024645588af07c62262018c0310f86024401886830972017c26684c70a52369409385a908de11c4422883c81231a0c25c805f099a131c09680d9025a1334263809081b3369429440318d0612e402f84cd098e26c4018812d01233694232852a8063017c0488ca50061024634184b903e22574048897b069233ba048c4b903ce252c01d81f112ba07b449c81cd132626a41cb802d08de02440ad88ed07c620f4377819f048e082c07688b3028a2452048c4b9135226c44c984d5098e07c40f6822509720be40ab88ec806312e44c989a9072e00b4341805f08e211d40e3894b007600c4103809101b219fc163827b04da09e44768939022a0f8c5648699014a01b233fc4b908de049c47683e3107a152c42840d988e2017c23a81c70972252c04884d5098e25ec68980d9024e23b41f188510dca2ca206cc05b058d024602f84710ce9016e26384d51a26133403682511af22fec11140318972017c33f812704f60b1c4bd803108ea11bc0d8805b00da0364361405b8062014c37280f100b6024435a467f897226a44d8899311da0be61f182f910a119d633f86bd037619d2341c4b90d0616344d8468388ea11bc34181ed03621a3c13c803308e21f2c357880312fa0bdc359849f0d7a1b943d8480388de11c45a847cb88de)) (q (ReplayFast.packedGroup 6 0x962025c8cf11a611bc23888c30ac221e2024c0a9047208cc465800303420304469847508de328445e8479005e029423883af009222e412388bf090e1aa45fc8ce111860a2c3cc4049875e000c05482390466232c1a981a10182234c23a846f194222f423c802f0096029429984710082048c5fc806d1186079445f8487103201241ed844f0c3a180c468803108760dfa024c191009601242e485c50c4e06fc69582b90959091e021827b17f2338211cc07517ce0682119c47108e6205a060c3b10181068617c8cc3034108c6057807b192a3542104c38f17c107061c98be0837b034c2cd41b388de11c425384a30d51002e020800a834302d405788a4833f045c4b54151816e34820a2c9a91a522672073c4710eda039c0f484a70ee5044e0fa8ba881cf11c43ba876c81b3133423784c708e212cc1b6852c818311bc23885230ca9000e46b8002817f26c441689a48133124404c83e707d223e204cc99907da23f2007c11f1921000e00188e7029e248c0a1890d02ce003c4c840778a6614ec02080450819013601f8c788017035c5e340038016000a007c44b1329002e007896701ce07740ec89550d0624da001c04d001e259c089800311ee034403b88ab013203a4118800a8133003c4b3846f08ea09b41398271126e25c410f81b480ef000c47b80d1009a263400789670226039c266846f098e02cc00580e904da09cc49b8683176231844aa89451982264c295828b0a161e6c2a587a28017034401c898d001e259c089802908e211cc2d585b10b6e2f841c5839d071e262c1c283e501f60a24145819f1289000e026898d001e259c0898029008201dc05f85b1037a000c46480370b2e16fc04c893704e634cc074890d019e002c0d080c11156083c0a840c188ea11cc0178b3e813301344c681bd00ee003c4b381130006232405f85b101ce14f404c826d050203a406981491219026600780e70d06255401b8967022600a42378475176231840da89451326081c4cd4003809a26340de80bf0b6201dc020800f12ce044c014846f08ea03044aa8003126e00cc5ee890d01a603a41368271176231840da8971128a264c103821f0d6622ac2d08098800702fc2d880c112aa01344c681bd00ee01040078967022600a41398d3301d22434001800b17ba165c01785bf1156082c0d040c1801e259c0738683126e34cc609890c817f0134118804d131a01dc0078967022600a45f0803b128a02fc0358b7e817f00a4026898d00ee003c4b3811317c200f406c898a80ef0e2c1cd838f07f2263a026c00f01ce14f402682830d0625544b3834b017e248a026c00f12ce02fc491849f009a2434069800f12ce044c03b80e90b62170c0738683126e11c423a89950a4a101412a8945040e328a04cc0730162022203bc04d121a003c4b380770226039c014846f08e211d4239827304e224dc4b88683036631840da821f12aa01ac4c98207115602c465f85a319a20302026c04d027a248a026c04d01520702026c00f12ce044c014847108ea0d1c1a5899512e225542928bed028a101449b88ab128a09cc0c88255040e01342f2407788de11c40e681e103ba264c4aa8523076212da007c077001e248c04c895502920ab20a8c14912e104e6038808880b70894186400f80ee255404c805b001e168409d813912e222ac10680b1041102fe235899480ef026400785ad08de11d405f88ab005e01dc6508145126e25c413a81391246044407480cf01a22f1c02088f6817f016c00785a1046605444648071017e02220a8c23302a2026400785ad007e0b5403e82391246044466780e9040e033c6088bc6847314f40958b9717c508ce02d80cb0132029c5f488c882a30264136868f126e09d44b88151015e04ec491415180b6026400785a102a208260448071038335fc464415180b602fe10380be8133054404c8923001e2434069805b0b5a03a408a8467131d054604c892304da1a3c49b827502aa25c204cc90d013222ac02d800f0b423444103823912aa02fe0f880cb04b614944ca4099921a026405f895502a214a4069800f0b5a03a413682750d1e24da0a8c12b00b60314017800f0b7e0454084898f11ee0ebc5d18c05128a07b449b815112e2082468b40bf80b600bc069800f0b5a07c405f80e9022a04244c788f7075e301205fc47508de328449b82750a510266491890d1986093202dc02900b6251401d8231017e25540e88247124604440e082331192330c193824700b6251405f895503a200ec04c8029115608e455f4327817e255402d8945005200ec11881d1048e248c08881c1046630fc46441c1931a070404c85d70692081c11c89711156051405d890d049b058c4644247817e255400782310b4212e411c8cbf027a243211cc46f08ea081c1058cbd126d02fe00785bf00b6251411885a1017e232411c88ab00e209344918089040e0b441238936849b02fc464816f13021ad40b188f710d6243211cc0bf119208e40a2890d02a2058c491423988ea11bc6508937001e16b44b88275028e054c486892301a6128205fc00f046216b401f82d5126e09344918111017e00bc03a8bc7019e05744b8827501d102fe014805b128a003c2df823105aa24dc0e7809900760934455823912e202fc1038149157d02fe05f80e285ab00fc0f8800f0b4211bc23a80330d1e) (q (ReplayFast.packedGroup 6 0x163c56646df8dbe2c4a389c53d0a7612e2383c5090d7919f62bf84d88483090433e46618d8e17940b0866104c6142c55746fb94aa29742858a5a8df3058c51446ef8faa1f343e983f90fad1b2e61c85e48cf719ec36589ef02d229a2372c6c70dca1792374c2451ac91b960b18a388dbf00ec2d389c5165a2c8c56381d30b1d1b2e0b1816113c9098e1318ac68d8f2e7457246038c061b1c4f140e58a7a14ec07246c782da28fa35fc06b0d7d1b0e0328061084112ee1d984bb0d7f019c21046bd8566323c21046af8d5e05b40b08ac48453131c26a8228838f0a940e344c5898a2882253c4a709461f9a35dc3a5070d0bf615b87868103020405142f38d9e0bcc3e082fd0dbd1ad6284876b094e1da2354cb0113f60f2457e469d8f8a2cf443d4037807a00ec01b8a068b4f00a4016802713710aa615485a70d5114c634e85310b9117c60018221114a25444ae85f11261039607284a08d6705c44e946af94c2059c543416b82c205ac0b68ad08d5b2a4c0b38a628d5311d42a04699807618da34acae5142e05a4544426395ca058454441a984c600940d4828488af115c5148afb02d22a7a349c0b3014e28e2340c0291a1d04e64e58139147119fe68d808900e228aa04bcd45012d19f65728b27068e2c8a056c67d0cfe02cc05689b28cff26f405389fa8cfb02bc05b80a9136919ee55c8a0102ea29e233aca3902d22a9a1b3c3a906cd19ce0c6818f00d90d065918ae506822caa335c1791669195612482450d950d9e06283668483090432a466195aa2c0c0b08aa68cab30ac1a4834515e517ee08885fa8ca712ec31f806c8ca3006404b463981a203ea31ac20d075918ce55781691485184610681388c0705c40b48aaa8bf704540848a728bb7042c08c8a4686cf35146b741c196160d245b341bd807a070203dc8eb02ce2362002c11100f606f42d880050bfa0d9a2c7c3951ac10b4e10c82d28a4b2c540e88b228a03334c1b544c184ca14920a8c0a502a205840b389e0814b13040a880a48983279c52f8183156d003660583e3000e00342c7449191260f1c1e18a3287df07640ee8b0e80030e5400042ad855a270c248423f837610f41bd823e879b0fbc560437984921b1a149c12b01920de211fc09b0a020a4c11f85db09820f321d6c0291a19086e23d8d6b199508160c98bb3075a11ec5d38d41043505460b18150803f007c00c82048be3083c23c85c88bcb2b1c56a850b15b1178e533816913d915762ae8b76890b2a9c64e8b028387028c050801b00c6070a05ec485037631b45068c3f0146028455e801900c202f407f8add02c229fa2ebc3311a910a465a180f9052218d22eacaad187a2d522e4c6f90a8e1ba22e3c1ef03ea0a0a258c4b108f9171613c81ae8b7307c40f682208b57009c0588be08b1f354c1e085f089df10e4212425d84ba09fa10ec1eb04fd078e3de88690e5a0d343b141c583c6071203cc079012d06b61828d9103fe097c64284ef035a08722b0c2ff05ee1d2a019cd1704ea170c2d88008801700cc005452980661b92292c0330e5d13c6019865084c700cc13144dd80662e2a26dc03318f9133e0198c2e897f00cc55d44b9806630ca25bc033185912b60198bc8894300cc5e3449f80662e7a012c033004901b6019806c892327241058b108107020c1df44818ac62862148c5dd052111fe50a829088d700cc1d78bf288af19840c0816f14f1082601e8208889f00ac2f2440d803e18e21e8c4dd07a10df6267837c87f313e423f4009821200221f6c0d319fd09ee12f827a87b7155c5e1423d82ca08f21e8c4f117c9022e27589f280bb1fb4001400981a203a2000c3c10bf6168c045800100120172104c0b704110ae61e082b887570d943a6439d873a2bec584818714010e761ce8b6b02de29021cec17302e228a21c5caf706822d021c2c3f3097e1814308438395460f14552437f808a00fc58089fd078a2bfa026c19100990de60198ade86d70d4c1c6836a86870afc077433f8a860c9e2a688308627150c16ac54f17a10ae60578d5084f70c1413f424d849a2bec19f8af2849b0d2c561423980660104329405d805a0f041ca8c42806b131426882288067093415c805d006619ac2a18312806700cc189854305a900ce0198311064d00ce0198035090613ac12183130602139c11c868109ee09ec2c78646864f0c9c0198035090613ac6398312864f090c189830109ee09ec2f18646847308e415c43138d7e151c34a42f98376283215cc2b90cf60ae42a1867c8573153c15c42d58a961ab215cc5490d7d0ab659389c5041e2c3a13dc033006a260c24084db1b39093633985430a9a1a4a123c2f714990176185805c84730c1c02e41bf8072307a0d0c4df0acd05460be817514e902964fe817913a9017602e825d1425017e6b183c507a1013666f8cc51a65012e19083130e2500be02581590096051c02580490a7614f4072802f009a017c481404d82a6012a017c02f08ea11cc026404b8092012c230845f1259012e02580a70166012449288fb119a11344d080a502f22fa4487404b9136012444f804b027a2272025c0a502ea028444b4049809202bc0548897177622b2024c04902a20294653404988ea06842388405015208e402482331196000c0d080c111a611d42378ca1117a11e405288bf090e012c0f888d50a4a) (ReplayFast.packedGroup 6 0x11d404a80bb0da2075c3678b890d160a0204ac52909aa131c0498095044612840728c010a6613340f68cab0b1233343b246d1923e24240b188c4817f1c1c29483950a7a11bc23a80bf19420a143b0853d08de11d4650828508e2081c04980e50e2223745ed84050da102fe0018363099a11bc26384710a5a12cc05f8742810b0b8400183630b52021233bc4cd08de131c238852d0ed612cc33b477380060d8c2d487fa8ee3247c462817112f11dbe001836308de11c4480847912f610ee21d87e88e7b1cf4368476580961d92368c91f00921b423a1c7430b521db6237847110711d0e238846f099a131c29684b303822572269c003133e000445740858006269445a87430001002e26984d50016190c042476b899a11bc26384710a5a12cc05f8ca905b51d7604c868486cb000c237875d0eaa0d943b7420b8a7a0a04674800306c62544471893511522404105896288f3000c49a847912f51da63b481e103aa24fa3b4c96d03a6252a3b2c921118e058c48547618d9e25f234fc69f125919de34585c989aa131c112800306c611bc2e440ed924e236c48187010cee03b23abc9250e9b1c0400042a981720e540018363049e0d2c470896b19f20f8c002427980060d8c299853b0a7211bc0f6827905511a7e4af834912f91a3e3a689128d17000c1b184c708ea07b46c040b98092249405c891a85e70c84179405b89aa131c347805a8d0b000c23786850d160d9434f474d8006269c68188ea80bf000c1b1890112ea22a4462805f12e51d2e26a853d05da2ee436786d3923e24240b088f48d9f1b3c65d86d28e8724ec0e7894c8e7b247c08c89768def24ec227894c8da324d4227894085e7000c1b189850dee2c7a077c5ad00060d8c667809101dd075e29e828509aa11bc26382230d9e1b4c17a82f306921c020cfc6d110ea075c499411b8236067c493470988de11d4630830b17110e560018395072e267a383c8e91a391c0600183630e791bee419880110860fe441546e183de09fa08dc11b023224722d9c5b312511b4643a894e8d9700ec01c88f28d77086467645c98dc2314c2e442d780b2015c16b45198a0a1b42288c5110a31149636585248cfb1aec0b7816513dd0b962b282e50cf9020604084d88da314bc66c852c8d53157c15845e183aa06f2073ca51186e039a2e2c4cb182d072e62285e1039514fe205853f09b5043e2e2810e8cb71bec3a1875a8c731c0415f870885fb1c1c32d82fc8bf718e4354410f8bf61b440878a448393072c0e4801b00c6027a3a2c547109110761cd841c8e870aec3a147418e8a0aec3b0472f99fa0b6a383c65b0ead1bee15b82bf0f191bce15b82bf0f210a4615b82908ddb090c379431789460aec18b8bee8dd31ba43a382bb0ec9084612181f704211ba615f8765056e1e52287c5ff0a1d07960f281f309111b96546886889bb323c26e469d8d3a21fa188c1fb06221ba236fc54d06b7150c3d9408386b6020a148c1bb062e0a42359c38b16b105de0bb86b315f1061635e8ab5030a297a2d9c5b312251b462e285fb149d1b2e0e981dd1625029e19580a714011b1e29e82d1050906560ca8bea82ef1acc0bb45b382c223fa00ec5b3003a3572359c6b302d6299c0b98a648d7b05e40bf8a708d772ae4500817b15f50a8606e82a102091ace0b2816115390dd65138a9d02d22be21b9c37506e601ac6974177956e05dc53a436187520e8c1b0419983ce066217ac6ed05ea1ed203cc0c500f1082e139820b0da1036626684c701b2149a357c12d17c50ece1d983af0a5d198600188b1125223ac48989a104630f04118465b85760afc3a045e38cb62252026c8a7113a2264450804d11450bee17d816f0bc50bee17d8ad08c730f1c1e189f88bc705944f6417d82fa27da1c7c38f0bc605dc0bd89e48bc727bc0c08a68871f28a454f817515a502960a880a50bc605b4359424b84961bec56d40018166000202fc38f00bd173e63685ce83cb079412c4151825e0542206c3070819176e08486388b8b04442ed421b83de086a25fc1ed0b890b8e17184be81db00a4076405f8166017a25dcb2b158e05fc59a4341866e0e72025c31d009509361268340894f2a8c555848714f910ee25384ba8863208c21d84350862202a21dc813087621522f2c24504921b222e7cbb50396098413f450b8a162ae453c81791611142e357816102ce2ab225dc7ef0fd500de383844708b600dc094845d18a2142425d8d5f0286347c33040378a121af4284845b088e314401b86bb0b9e12ec69c8cc308b21b1c2f286e50d96142c39746bb806e1aec0a385cf08b6111c32186de8df705c40b689e48d77173c01b845908b6111c6288509028e12ec330449189222dbc4494603868a2d5a2e7c153006d169e30185ce849729e45848183140100de3838459006e18ac125458f82920902125c45b088e314428484bb08b6117401b86c317d2198201bc45d08b6111c62885090d76163c0918d3918e235ec6a482990b4e0a9401b84bb0d8e1bec088824b0dc9163e22d844718a2142425d845b08ba163a39ac0b101662cc22c3c5850b0e14dc645472f82ce058c51f46df814a0544357ca6902da2b5a092c6af024919d628482588c672dec57b458f8d8e18cc34a850b0b1d0cae05480af136d08fe195823e8b1f19d4581424b8dbe092c1a589c7168e))))) (q (q (q (ReplayFast.packedGroup 6 0x103c22b40bb8fc61e0c3e887190fe20a443aa40b986320a3a056c4f30ae20682053c4390a69024e04983cb0e5902663e487a518de1cea04ac09d109101760bb805d030a05ac53240938fc60f3c406409182e60612046c08d011e05fc0b9818713cd023e04682fb156e05ec4fe408d811a023c0be8ab4811f059c0b889ea811b0bec57c4087861e19f2042c6f30e8101ee5d781ca80ef10b42fd407180c60792037c2a11b2d017e29184dc80bb059c35e405b810e029a028c5431515013610a81948093197c2b54031851202f2017c3e5107d00b62178384801b04441a1400b885e0f32002c43d1719000e0018045008214cc29d80050822188c3ae400580060b5c022804100b211bc22584470892036403b80050d0a05140d9805d0d61001603b82d7008a010423784710d421aac35b81e90289000e006800b000a00b406580c1099a117c29984490b021164230800307ae29ac42c8ca9005d000e001846f08e211d449689ab12fa26c4024839702322f6c34e8d07080a0bfc18086f6801b056c005c00508be002c22c844910b2133429985810a520034018400b805a001422f80c1099a002c22c844910b208cc1eb80cb0a6616042308149009a32a4218868e809b13342998581006207c411c80990ee611042d9402d800a00b422f846102b61a7a017c431135d00b6002845f08c219b4005c45908be016a002c00b099a001422d800308de131c238802d0cde149c4d889a5116a01741e0843a805b002c266800508b611742638cd70d3e124c238846f0129002e0ac800508b61334263815d001611bc23a8ca10a7a0a1433785270d5e039a005c00508b6057422e869e800b1334263800508c611340aa814f02a606340c785290016016c29381f3099a14cc2c080310a76127c203800d866e0bca005c4d5098e089c33b4005801a00140a1815b01260e54001802d005e046c02f820705c21da40058925113e246405983c10d31002e049800502b6050c006802f00be0e54028800b0896013202fc53d05a209fc3a5405188ea11cc1038ce9045203c40f58025096e01bc00183631a120d1c284896919f20234453404d9212059c4bc402f9a0e049c0f88be3045203c464f84b6805b11bc2388d15005a002e0058bdb0da500b61b680651a0e08a4071400d800a056c04984d5098e089c0a1874b001a00b46838c00805b131c266852b09aa089c001836308de17c429883490edd003626a84c7044e14cc266853b0a7a11bc238847509662e24296827f089633241d384071a3e1b4c09283491252240c0bc88f0800b024c002852900a2000c1b1853d001a0a043418ce90d9e23744bb890111c60f8c3a9400d81260014294815f00a21c1c1ca8003009a017c225802d0b1601c41038ce9005e09b41708c13124a249c44f88db0e0224ac0568d05001a0eb4254808e80e3000c299853b0a7a14e423886c705a21c4468082c90d9e11e42058c35051225dc4718973197223d2017cc13066e012c4c28171118d00b63838395000600b429984cd0a7611c423a84730b1a16244358c13080a00bc20586cb0ee20e2404c87b9058e32c403d80710d8e12d2038c20719d209b4038407b8c2e165c20e84a50b4d017e26684c70a4e016e00183630b5202fc528404d83e20e542378471093a34541b68cfb009a11b466a83a704da081c60980ad00be016c221808480e303bc03d889900e222da042c00306c611c44d288b50b520f04377405b8e0e14cc238847508e60cdc222826707ca0094037807b0c2e016c4938701083101ee2d080ef0112226202dc33d1311014626a84c7044e14f4237847500a20a040da86cf0415014626a84c7044e1334026852b0d16075c3b7404d8a7a11bc23a8b89050a33ea002c00517da05243838093000611bc238847500b6112c68a8085009a162c01884050ed201ec02880ec80f7000c237803b129624fc497829d129101460248707072a000c01680510b2e01ec30d85a1012202e41f1899f0572244205cc707072a1984269843f083102460018363115e0244459841f114d01365f6847108de345423a858d0ad21014026820704a901363b48707000601341188756810b11c423780050126052402d8d1508962fb4383800305c2076c042858b006202e405d80e501db24943a6889e81cb0c844c28167121502ee0f885330a7614f429c8cab193e12e205cc2e10a6614f4316830b0e220ad4164408583e214cc266853b0a7a14e42c685891956342425c405b97da1c1c04240058292024c26684c70176112c02d80e501720e54384819f000a14f4141864101d9001612780b9072a000c1b1833505521bfc4ac88a50782001202dc0bb00b6000c1b184cd08de131c23a84bf04460c1c112852b0a6216342b48231813a000c05f89a311da22cc1188914817f11bc23880be844b11bc23884b31992162c0328cd5014214cc29c871305321d92111c4cd098e0c3467d82c90a5633cc2c6405b899a135429e84c70c5a0c2c1128c6100b60396295858d0ad211bc238888f013a02fe41b876c8177133423784c708e214b43b58095896609e42e44093872a05740ac8147012a14f4237847519420a14294809301761b3c36840938a7a11bc23a8ca1050a14a40018471040e024c072871111ba0d94202873d0ac21d3c17b83aa812b05740ac8147017e112c294853d08de) (ReplayFast.packedGroup 6 0x142a03dc3b30a3101be03788530f761ca40c4880880df10cc21e881080bb05dc048805c8047203c05f8439101d002e0248093152e162c002802300060124049858b152e002c22483d7070e01bc419882b1002210c217865880df01bc37281a90a8e1fdc3d2882117b2310408d406f90ae205421e808a8017000c00280490126162c54b846d085a002c419878f1056200442180f901ce2b02005c42d00f6022c199830704be01fc03785cf012a002c3c9880d10ca1cb404d82f8801710b420a800b0f12207438f80f9037629ea005c4151836002c30f837b0c1e0fc43d040959042038c304873a81171e5c42b8a85102a21bc27c837b161a123203dc0950dca02b41758a1d0131000e00280490126162c54b8003004731442248bf70046097c199402397ee2e6419985550116141403d80228007001402480930b162a5c001844907ae18741c385370a9a0564053812f017603c20acc82f104e211c3fe40bb860e01fc05d824a8007001402480930b162a5c236842d0a9a03b40ac830704be01fc04a80bb0afa05f41af800309da13ac011415981e204be2a1878c81e3322436f40ed8a8620c205dc42319e20a0205cc4ed02b1008e12f8307081a0f8401180b90a5e17145c4861302862e1a05cc30317d6369413f4003800619ea04ac307141e31fc64081430b8a273c63240058092024c2c58a970626001462884490172331c5fb8c51085a025418780bb01da154442f40ed81da15143ce40ed81f20fc43068615179a17745ec8a6f0ea902ee2a88882812b154443640058b162a5c16480bb08920254002865b014e2d52002c1a9000902ee2c58a9708da10b405c8095000b00143c987890f4203c4385400581762f6430f860f0aa61d643b180050eed02563cb88570ece20544378b8f142a0012049c0930bc6024c04a88330fba1e3c1dd831b03b610e40768c83025e109a076c093012a02e6028884c812b024c04a8797051a1e0a04ac093017203b421c831b012a320c0978c57084903b618d843913ea079205cc093015b151c4394095812a1e044fa40958bce1eaa049c0ef067e15342a1878d0fb610e439140498092024c04a887110661f9457780ad18f61efc40a8731013606d418885930c9a13d2056c833015a1e5c542885710e6105415d8aa919e22d4a04ac33f012701242b480ed012602e404a8c7b0f8e207c0c487388173024c05c8569013a024c63d81c303d31eac3e881890e31070e04980b90a8e070a05cc7dd077602e40f4844b042a1ed4098842883d331ec3da85e9100102e63128bf103d2112c10a80b883d318945f88c7b01731ed416e8726812715a404987f510921e2c05c8867012a02b205cc43317b2187c30783f105b5024e05c85690126027405640938172024c2a387f6812702e4049870b0fe61e22049c1a917b2188430f86050c1e070c1f88092838720843f9873a835310cc21b880c8127024c40640b98fba1e3c42680b91056110c056845f0fba1e3c15d831909c20eec39384f7048a0c5c42181a9093a143432386450c9a2f342e685f5069e10a20d4c7270912070c4008a83086e026c51a40b9886603e45ec861f0bb202e2076cc73009207a42b4809d09be06a4076835a835301240f4820b0aae150c111830704be05f42a584db07be0f7441d8143026a06a2111c54f0eb508562f581490bd9082e2b4809d040a150c414820b08660852105c829108216442a583130cba20ec5c081ad0dd507a60248c7303d231ec105844307b611b42a68bbb15e2092c14c8c25086e150c3ff420b8a9a082a0f4c0ad03d1082e10a8433041508561ea835a83d315340f482058a861f6a0f4c1e90a861ffc1e782048417150c414420589be21042a186210a1e1c920f4c7fb0fe61c82056c4430aae31442368ab10c960e8c40b864f13b5029e21984370ff5012602480a710e21f9443b832107fe19942ff881515d61cc2053c33f0093163402480ad014e081419081e9065e1f1a0f4c43904162f62053c1e90a9a029c3ec4205865e1eaa0edc7b50f1e04c419140a78f5204c405340ad815a1fe42a687de815b178c02484e50a9a03b43db4049840a076c1328049015a1fd438c843909e6091419286650cc617445e684ef025e08f4316825515c902b6056854d0fb102b621c85350a9a04bc31686e306420c04056404983d210e4024420b8b22199c57a40498092292c39c41e9887215342e989fe83b70814105843903b61e0c3ee832d03d2198c6418bcd025e13ba0edc54d03b61f64641812f014d082e1028439040a012432f832d0f150816102854d082d0816077885083d315340f2c5530ea9076e3ee854f0ea5075e32a8606839709141bc41b58e6209144384099813210cc43441b397d2092a05fc441017d000e00182e48343000c2884081800602020cfc00315c101e60018078832b000c6714187800635320c2c003040905fe001848082fb000c62c40e1800603820bdc0031a8505c6001851681bf000c06f416b8006321a0aec00319c9056e00182e282b3000c5d2414580061362092c0030a81046e07c83f306f622342a3884281e30dec30440ef8a86153442740ed85ee1572073c37b17e9039626584d10a4d038e446837b10d103663a282da81330264439407b800613b45d2837d00f6008c00d83be8183150c2a68c930fb502fe21f8804817b)) (q (ReplayFast.packedGroup 6 0x1145198a2b071a01044f28109136e00242d885b50b4a17f430d80a708ce28f41f583e3083615141b54013841e00ca008ca2b0082279408480d1000e28040228a3308ee00441f1845d1479004628080ea800f01145198043141a005402b818b002200ac50281af1842081c23b805b136e0cac00989d1012a28ac1a9807303aa013c52183c11472001c03a4073808a28cc515838d040e01044f2810b033618dc66e83c107c601d451c405b802200ac5028057002a06bc10c8349003500ae008804113ca042c0228a330086283402a80570056073c02d8a2b00fa004c4e8803300e6081c2d88367041228e203ec043141a004402089e5136e083c01980a280b7010c50681cf005601044f2810b008a28cc0cd838d00b626dc195820f0b2e00cc2d089d11a22050c4f7405b80b62744008801280b7010c506804113ca0154029805700b20222008c043141a01044f2805500a6015c02c805b13a201f419580b50036004450280898066081c04b401180220b4a03ec26d0082279402d89d1001216c42fe85a50b5a00a408582f1004e287c0228a330086283402a8053002e015c02c819b0bc2290c0448a0504ee023c2cb8ccb14560d4c04f8477190a0dac1b4807d1472025c1e089b6813f010c50681d10036005402b81b11942081c4db8d83014d023e0228a33002e0e3405d408984da01044f2805b13a200242d885c30052042c0228a330086283402a80570336073c0c88399034608245f089b708ee28e41c68d711455016e136804113ca042c0138a1f008a28cc0218a0d002e016413e8a050112016c4db820f01aa113a02dc0410316016a044c18b00820cac02dc13f0cf5009e021804113ca023c05b80bf004e02244e84027818626dc01380451466005c02c80db1402016c04f80d5871a0dbc515409f816e010c0208a0d13ca043404f80d5068e27bc0a08a2481b726dc05b80430082023c50681d313ca04340cd813713de05e406a8a4101f616dc22a8451147228f41cd85948187052c0ab80c3140102fe00a805704da02fc50281af01b6087c10c8a25068a006a06dc05704da005405f8a05035e02dc0218041011e28340e989e5021a0114519819b136e009c06d89d10bb609c42dd8a25042e006c05885ab037a0e345218d4b1455036e136801281870d1c51240bf808209cc13789d1144a05340a0867a8177332c51540b7808227940228a3307d628f41f286228147004c4e84089960e176a003c3b1039a0e4400381d1039e287c00d8a05019608e44f283eb01120f8c3a88a2a81130ec4065823913ca0344151400787222804088805b004e066c0e985970b7e001c1f18a2b0ea228141398d2b08ee17ca003c19b00b6280408880270b2e17e42d08be10b6235d42cd8681140a001c13681ef0112081c10d81b7145611dc1b5409f83a60a2c0df407d87c601d622c8a3c80e709d4004403b90d6090200dc0751512006c5728461089a117409e8153029e05545988b3516662b1c4e28a55164e1cd40398115097601f42d885b50b4a186c65f8d53055a2cb468c8d55165e354401d86fd1aed01f62f783ed04ea2c8c68c8b0e80eb01d403e8ac7089a19aa03ec51d142e11340c18b3480eb006c572403b87821d44596401b8036062c34a8c3f04c5006e00d8b3502ce05cc5638b2b01b61864061401b817e006c1fe840300762b1c020818b12c21124024800b0a5e052407e81951a8e090201dc0bf00361004597840307fa0f94051896102ca2cac30c8b2300ea00ec52a8423032a2ee201dc163142e2ccc05d803b17762cc203acb23039a14940f083ef0326071c1528b37091e33d201dc0b700520e4401e8209070216c415f85ee8037006c5988bbb0146040409080748037028c080806100362cac0b2816f158e2fa450b401b817e2ccc1cd80b7014604040908b231a3e2954014806100ce041405d82a51626149401d859917c2168c2d8801b00eb285c0b180de8037295405d809f003601d403e89c5158e32fc69985ef040e2c3c13681ae8147036c05140bf817e34f469880a3958e00640b180a3142d02fe05f8b3502ce037e56380c38316163a05fc0bf165630f443583f7158e059c59a40bf82ca05cc5638d3d166902ee4b08119022e042c0888b3316462a2452a84231a3e0a7c14a83f50249029e34981390d2619fa011c023152102861c189e0813309ac099862c812b01646b9409381861aea047ca0d05162792046c0df1781022e0208c2681031f8c2a187e080f33154040406f89460fe2025c5150289008e1f583e91695000e001802318f601e40248447006e01bc02540798006008c63d85590c3a10b42a1832707aa1b7a025c6c300f1008e0258049088e1b0c0118079961201fc69c8b4915ae33340b18a4080971114025846d1776008c0018341011601e46c6824b01ee2c242ea834716c901e6001804b08da2eec1a0808b04ca01e41258c91062a0c0c12040798aca0bb405284cb09a2347c03c815e811715945dd802306120524052808f05be0a64612830302e230a4080404b8006111c22c804b0d8602840458265011a34e4125408d8c5a024a045c6bf0d860c2412980230119012e36184470046028419b808b009634e41ba4093814a347c5a4865102bd0246361807e811b14bc6ab8c2481170cdc02e808d199a2d22001c003088e1b0c638807f8366) (ReplayFast.packedGroup 6 0x2d8c5118183153102b6301801a80ff07fc05484c5008e26fc29b82ed0aae103c2ba80ad1b5201fa056c0a9098a011c2ba8240815313140138580808f284462d403b803e11b2013c58b00f9007e2258447014a112422680490076009c2828a970b06007c01481e90a0a160c02387c10a8a1f22023c04709c602a42de8545104102a62a2873a808f1ccc0c4881a803f14142c184eb198e149c296849d0df6007c2a38bd710e61fdc16c87c8803f13ac2ac856302ba0d64115835f0906068459c801f0e91009e01d80270bc500ee013844b089a111c02480ef152e000a013c027011615340138029815a022a013c42d004e00a418f803b007b2f3c3e8403b89fe15ca014c28d0e31009e2168023989e15342c88bd9011900862f28026803b03dc011400588c6001200cc1350049003e07f810307be03740bf4001801e04f40078001187e18ca007c00115362b3c007816115ed00360068137001f2b3c0008a9b02ea003a006caf700022a6c0a18161159d00060068af700022d944f8817302ce2d6456786430075003e64d8a24801b053c52c845d16c211845af839b00022d9400683e5027a2b3c06982a313d2054c6aa89c916ba02cc1e1800f0b46182c65f80a107a5003e0008b6508c22d7c22e8b61073635545ae83c3007a0454014811f0bee16bc2cc83510bde02ec1b7826d1a01003608f8101001e2b3c0008b65003235644eb4001889a02bc57b80c3017e2d740578af701522d0408b802116c202dc0678c47003a330c68f8b5b13d22d7c4e4800d008e0002067c0bf16ba00845b080b715ee02bc054819b1a3e0032010c0bf16ba0e9405780211a6102fe57b80cf1a7a2b3c05f8b4102c634c4512801917ce0d2c00d40bf819e34f45678af7015e02fa067c0af1a3e2d841c88af7007a02bc054800d01870c5456780bf82ca30f45ac400d94b22d8400689e9017602fa050c207014102ee5a081d9017502fe5b08a59001a27a45a0802915ee04645f0859d0bbe16c4313838b16b20a8414080bf018630741b9875108ee2d9c05a84ae818703a416080cf0512041205fc2bf082a000c3b1400d95ee00a45a0834b164e046405f8be117fe16c400640bf9682074c0ec8b171622064c69d86b2815f2bdc05483e507ee10045b08b5d023200f41c880bf14b200a40578b4101860d2c59380d1055e106430b82bd1a1503465a08a59005200f45b08af713d20124224850902be2d7c6098a25078a2ff431e80bb81762c42061caf7198628940a38163159d02be57b80af01a22b3c4358b5902de030a068c0af15ee330c6cc40af95ee02fc0af886b187e2d640b78a24815302bc05489c90187330c51240bf823a035c1fe897f01fe02545dc40b7873602dc6578b5e81772d044bf81d303ba078458b8b27030a2d9a05bc391072e2d741aa8b5a816b142402440a786722eaa052c44d088e002a051c70d0a8e1c3a050c5090492022204fc29704b9027635a8bd6808b09940b582b10326011204bc2c30356097204ac55f0329023e28481cb0111023610287dc805f0aec01740778b8a01dc5e2408b81da20ca044c255003501f6231845b0091001e122801a800b001c0024049800e0122005c0070015000e003800280ef001c1494075800e14fa02fc00700bd01ce003867280e3001c235406d800e044a02cc0070981015e00384f080ab001c2674053800e056a022c007095900960038024807f01b4003c045000e014c230803e80832de424b8b72807f00fc02080a4808b0114029c449000d011609e8007007e010422f824a800f022400380450d81001e2a180070ce1010e5a783c51699001e021803f0136001a022c5430a8e1a5a021c44b00e215a431f8043013a1a42021c03f008a01c4046805500a6015c2c580590ca6023c021807500fa28bc0b4846306fd010e02a805300ae01c42c580590ca60234047818300e2023421e803f008a01c4046805500a6015c2c580590ca6010c1e18a31011e01cc045846902da01da039c6a109461a8a021c045008600fc0398a09090e28b2047c045008600fc02084a7011e0f241e189de811f011401f804115420f1c4ee408d8ad202743434071811a0224038808f08b6022a047cbcf0d4901c60468089008a00fc020842f014201c421a83bd008a00fc0208bbd0cc62f34215815102ea11a451d408d8d4e153434640898d121534343407d808600fc2438a0b078a2c6a03ac045007e2dc451f83c516e901ce022803f16da0f2451b4071813a1a6a02dc4fd03f1013e2208b2480671df4356816d02c22b2a015c2bb056e2f5a013c6ed0e51005e0388258802b362431483d0800b116c002401395f61be45694011811a0fec63840078022001c5128041029219ea008c00702aa2892003c0071402054c0038a01029e26dc0138a1f008a28cc0218a0d0082279402a801513a2004c5028011002e352c5218487059a126433c82ff0d71005e00b805906e2274402089e504da00242d88601008628340098a05004e287c13b8109000e280417880451466015c0cd8477190a11ec52181d5090e0e4c2d584ab003614245734011808227940218a0d136e004c5028007140201145198053002a015c515838d06a600441368009005616c4103820d0bfa06c400d847706d2096c1e084b108fa192451c4011808227940218a0d002628140088c208057))) (q (q (ReplayFast.packedGroup 6 0x14dc0468081191a093464e801b00ce00ac039824300e9020601d838e80fb14dc04685590aae0b24678807d007631fa03ec02708ad01e609d8c6a80cf2d1450f81811529017e0098c9d071d009618380248063323404340158ac6155c2aa855900ce009c042857d013a15ec00a84ed017201e45be80310e5a1c6c248807d06120bfc00487028063155c2ac8027010a15f42b1857b0aaa019c04e801509da01e405c8b7d0062024c1db805f0101024e5068b19163a024c1e487850576060c58a8cf114fd017e053849100be02b40578864815b026c51984871485029e40381bb0f09020601385590aaa155c00d8a49010212740538235045a02b43c981bb10c902b6272859f0c5e02b424580af8a86218a056c5430f21029e5068b19163a08bc11b83c9101a201c272863a8063295c5c884c8802b155c2aa855900ce009c04e80a7002a00c42a1879280630aec055880910c2026c0dd803081570c5c2a2886510b6153c0d6875e814f155c39685430e5500564348791002a0b5204ec6d70dea0aec36b86f10d9206ec373809b006300c458a81c9143d021601380670ab2155c29b809d011a02143648c490dcd021601385590aae283c16480851689027618e83190e09024e395809b1015023662a8c3f05dd019e2ac855700ce02141838027011a15642aa85570f2621946d1872d03ee06ec04084e907722032033c2070ab215542ab80670f2621943968027048606ec00d83031722369458a40678ab215542ab85430f22218c3958319048607dc033407d8a6e0c240498c5a804301f401040938aea000200ac6f510c61cac16d81ad002a2172046c3010001022e3d580898a9a0232043c6cd0111019e27d823a80c3330c32184c4801f018401384430bae003a030c02715662a5c0aa800102a601dc262806700c21534366407784aa031c01a405d8c5630fc02e40758db6153436a406b8a1201c436c806b0d8901ce015863880430954010404b8096089a029ca0f00a63642038c50900f901b612a81d7003501ae12a8006804710e4011404f809e205421c882480cb1134032400f8aae11740c68155027a003c03a40698a8e022a033c027003501962238048806b130c01a40218042006a030c2f505ee0c0436e405984c207f40d3827f03ce32ca02bc7670e6221cc1a687be809b1d64410871f069a1eba01dc307026e00ea00ec01d15222a4c1f38a8e8077097c5c2403987ea0252012c039004a0ecc12f80090b8a0bb429781430502171c6ad8087187e0332012c02504be027401c814305da29b43618a9700b234d201cc0090075009612f8285004a024c0af402584be0a14140809d001200945078bab0606094c0268065198e0b3c0e28059055600ea012c25f050221ac609801f0495002612f807100ce0024065806105da050c14083d700d50026033845f004a01c412f8009178a2eac1768143048230f4136810f0002006c0a3834903822c145298a791382077c1cf8039016218d2004c45f00ce090402b802507622eec034827d001101ae043800a8013090412f826d0002006c1a4833b14a6280457d8c3d14f200242d885a500d627040628147010e34d2035c0ab0c2101a622f806704820ec412f828507b201b2033c45f04be0f5c039809d00ce0bb45e280770dc1015e2c5804500ae01c42ac800a80af01142ac825f170a04dc07982ed04d201841748d91099601dc5e280690dc201ca022c01f0c39009654b806b04be009417680450aca025404f8057034a029a04fc565012a097c1768bab013e0674053c13500a901ae053802580b20ce4012406980d60ec41d48d81175a09fa012cc770406080402a84d7008a097c099802506c201a40648067007d01a602c80710015019e09b8b9703da0a02030c25f019602745364045808a016403880af0256002a022c06700c201a412f856517560bb405980ad0672021c2af809f18ca01140e2813f02e2286c2818ba6815b097c0348061016602b405340b384be0bb45d5886b023a3192033c06100d201c412f85130a3e146c0578127010e0a14053812100ce07fc10081991b02156c1d08453081102be0798c6480e3097c0388281025a0a140f6805680e304a402b825f025201c40578465178a07d437040af82520ebc0578a97084102be12f82ed175604dc031812900e20ebc19c808708ca0902056c0870d5101c6038809d83e20872043c2c3058a00fa009c087002501fe09d82ee808f15e439f400d82a6003200cc2fd086e1ba2006c04703fe286c006853705da01fc2c6813d0481003603f8047044207fc50d84c514ee02bc00c809d176212f4259858d015a003204ecd91028602ba00cc1ff1436131453b82210aca127404e84bd092a2ec40c98d9102fa03841ae8018813b02bc0ff8a1b14ee02cc04e81431b2102ce02381ff143629dc054869c815f07fc50d8a770442131403f8c65176212f42598047015e16340568000815f088453b84c503fe286c03f8c65176212f4023869d013a02a617f858d000101fe0ff8a770442065c176813d14ee07fc50d80470b7208840cb82e705da21ac2c6807f0aca01245df81a702f604d402a809080ff0a6c6ad8c690015011e0ff8a1b098a29dc4df8047015214dc2ab85750aaa0bb4207807f015e16e463440af8a3a04dc63284b3015e1a7400082ff013b027439740af815a) (ReplayFast.packedGroup 5 0xc43fb887309e6280a023c549005d00c6005802f112a00c4038873f057e091400d805518262f8c0238a1e805f00bc0328754805f0c24038802e80cb002c3bf84f314061d9a01cc039002100d6001800b009100c603880308017142400540318a1200c2012c0250069007600e803480c71424043404b809600d2030c50900c90026004803480bf14240544045808a00d200bc509002d017650d803480ab1424647404997be00d2021c52100690106276803480330c1400c403598e60362019c24b187e142a018c2cb010d00160028000805f0054000402d86620032015c54d0a861baa010c6690add005600a833e803307fc2b28095013e069c02a4015804603bc00a8018803b0944574401985ee1b7a00ac00b00060112009c54d0f650036013800d003e2f4a006c02707b60194006845d00ba0e72006c027001a0f6c03280491a9204f402f400d99360122005c0270016003419882651b1e325c646808d0276095422b8315049900360328013001600dc00180270b02012464e818f002a0c24006815300690056050806b00423654036400b8016004c0138bd51566110c0078019002a1534047401398e6002e013800b06620994018400b8006009c00580a50b09002e009800b002600640138c9b003a0b6c3c5881f10ce00bc39c401d804e000c009801d0b02115464d818f003232740c5802b002e006c14382450e5a15dc12280f90e320f3c242402b810e00b400d81b5050e00cc015806f048a1cda019c72d10d202ac3c9402d810e35f41598259070e07ac13d863116a6287c625804310190076013857f010e0c24006815300ed0066007800a80270c3c001802700262acc221800f010e005604c8309178201841254013882600dc16d878b103e219c39c887101f2026c03382bb01ea00b4283861506ee17740dc40038aae15542ac8015004e004c18780190016104c01b801d05b61e2c0018739111221c407c81bb057611fc07a401d802615642ab80270afa00640058c710aaa009400182c90c6200cc4e68c131afe2fa4031807a803301cc00985590aae32742be8027002a155403a83d708ce0e1c0208019060e002200cc2c90032007203ac13d031e01cc01385370c5a01e42e2825701c901ce09e80130ab2155c64e857d0af6009c00a85370ac601cc07c807508662b5c0ba8a41033e132c03cc15505d901d63cb806d1b22153c3a34073955a10cc316806c80cf1e2c39c881f047e2222015c7a5111a1cec11f88208027156429b808d004e155c01580bd002500ae01580270a6e019c22a80c7191a095412981f301ca01fc173406780f2161a015c5590aae009c03e824d193a)) (q (ReplayFast.packedGroup 4 0x842c985cb09ce13fc12181f70a9e0844607849b0426358c2d1854b0b8234aa001c0030116001c00a8329048e1c52004c43908821f3a003c03d0fc9001600c80170012002c00680270666018c002818f001e025c0098675000e028a002c009002200140044017803200240138063061600140078009002300dc05a400f8012002c02b804d0022009c007818f03c6004c03780a30f62091400b801a80330064004401380220064009801d0a8e0624393401d8a8e200200cc543002100160088563004e00340078443016a00cc0028050802701a4008c00b0022004c19f84df003215343ff40198a9a16f4392401190e60034410873b00161f240fd830f026209140834009804e002401a802d0149002600f802700120ccc00640098ab20122002c1230072004415381868007000c6c8830903fe00140058d37008200ec02c80530049001600181ff06122eac19c80031b22051c2b280031b2204d400c83091376324404b81ff000a00bc020801d00120174012803f0086012c041835708b60ed2017c07100c2024405a4005800604f46c84003800a00bc0018044800b00c418481ff00a2011c0028ceb061e005401180c10cae2e0c5718812800b014402383090009011e5eb8553109900c618985e2800b0054002402f8612002c017805f008e) (q (ReplayFast.packedGroup 2 0x26004800680170c4c003c003001600a4003801113e90016002800f005100461908006801f00140038439189a198c5e68bd9000500160028023067d00162a18004801b016c38e4005800a317a005c005009d002600280ee800f00142f140038112000c00287f8800700241908003000e00ac2a18717002a) (ReplayFast.packedGroup 1 0x1c00a800309ca001400580090642008c0008567060e0c2c32b802b1706318c2b6800d0f59))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17871 : (runProg 6 (evenMask 217) (s17871,get4 s17871 0) p17871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h58 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s17871 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z6945 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2233,Z3645⟩,⟨⟨(R u65 Z214 65),Z5859,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1337 u122 122),Z7227,(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R Z2610 u122 122),Z4406⟩,⟨⟨(R Z541 u79 79),Z6226,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1515 32),Z7476,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u53 Z2822 53),(R Z5193 u87 87)⟩,⟨⟨(R u15 Z722 15),Z6570,(R u15 Z722 15),(R u15 Z722 15)⟩,(R Z1813 u103 103),Z3258,(R Z5429 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,Z6998,Z1123,Z1123⟩,(R (R Z2292 u106 106) u124 124),Z3738⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z5974,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1379,Z7272,Z1379,Z1379⟩,Z2668,Z4608⟩,⟨⟨(R u68 Z580 68),Z6314,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z7640,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,Z2903,(R (R Z5268 u87 87) u106 106)⟩,⟨⟨Z885,Z6662,Z885,Z885⟩,(R u68 Z1848 68),Z3373,(R Z5501 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5780 u106 106) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1182,(R Z7035 u64 64),Z1182,Z1182⟩,(R u15 Z2421 15),Z3809⟩,⟨⟨(R u68 Z367 68),Z6054,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1418,Z7333,Z1418,Z1418⟩,(R u53 Z2735 53),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R u78 Z684 78),Z6410,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1612 32),(R Z7696 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R (R u121 Z2945 121) u122 122),(R Z5316 u103 103)⟩,⟨⟨Z942,(R Z6792 u64 64),Z942,Z942⟩,Z1937,Z3491,(R Z5575 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5807,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),Z7176,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 (R u110 Z2495 110) 112),Z3881⟩,⟨⟨(R u65 Z430 65),Z6126,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,Z7425,Z1476,Z1476⟩,(R u53 Z2756 53),Z5114⟩,⟨⟨(R u15 Z706 15),(R Z6492 u64 64),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,(R Z7762 u64 64),Z1706,Z1706⟩,Z3072,(R Z5387 u124 124)⟩,⟨⟨(R u4 Z990 4),Z6914,(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2131 u106 106) u109 109),Z3589,(R (R Z5677 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5721 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,Z6965,Z1087,Z1087⟩,Z2237,Z3690⟩,⟨⟨(R Z249 u14 14),(R Z5864 u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1341,(R Z7237 u64 64),Z1341,Z1341⟩,(R (R Z2634 u49 49) u59 59),(R (R Z4548 u103 103) u126 126)⟩,⟨⟨(R u4 Z548 4),Z6254,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u78 Z1534 78),(R Z7487 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2859,(R (R Z5219 u87 87) u124 124)⟩,⟨⟨(R u15 Z729 15),(R Z6598 u64 64),(R u15 Z729 15),(R u15 Z729 15)⟩,(R Z1817 u103 103),Z3263,(R (R Z5462 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5758 u106 106) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1127,(R Z7008 u64 64),Z1127,Z1127⟩,(R (R (R Z2320 u41 41) u46 46) u61 61),Z3763⟩,⟨⟨(R u4 Z339 4),Z5990,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1387,(R Z7286 u64 64),Z1387,Z1387⟩,Z2681,Z4676⟩,⟨⟨(R u68 Z587 68),Z6338,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u15 Z1569 15),Z7657,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2907,(R Z5281 u87 87)⟩,⟨⟨Z899,Z6682,Z899,Z899⟩,(R u68 Z1857 68),Z3380,(R (R Z5522 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5784 u106 106) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1197 32),Z7057,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u112 (R u110 Z2482 110) 112),Z3829⟩,⟨⟨(R u68 Z378 68),Z6070,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z7343,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R u117 Z2740 117),(R Z5064 u87 87)⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6430,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1620 32),Z7713,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u58 (R u57 Z2950 57) 58),(R Z5325 u126 126)⟩,⟨⟨(R Z968 u87 87),(R Z6847 u64 64),(R Z968 u87 87),(R Z968 u87 87)⟩,Z1995,Z3505,(R (R Z5584 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5814 u124 124) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R Z7187 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2499 112),Z3886⟩,⟨⟨(R Z461 u14 14),Z6150,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1496,Z7435,Z1496,Z1496⟩,(R u53 Z2763 53),(R Z5151 u106 106)⟩,⟨⟨(R u15 Z710 15),Z6510,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1735,(R Z7790 u64 64),Z1735,Z1735⟩,Z3211,Z5403⟩,⟨⟨(R u68 Z1006 68),Z6920,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2196,Z3596,(R Z5694 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5728 u103 103) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z6972,Z1098,Z1098⟩,Z2241,Z3721⟩,⟨⟨(R u78 Z256 78),(R Z5868 u126 126),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1366 u59 59),Z7243,(R Z1366 u59 59),(R Z1366 u59 59)⟩,Z2649,(R Z4572 u106 106)⟩,⟨⟨(R u4 Z557 4),Z6274,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1555 32),(R Z7530 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2892,(R (R Z5233 u87 87) u126 126)⟩,⟨⟨(R u1 Z814 1),Z6618,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u4 Z1827 4),Z3337,(R Z5478 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z7020,Z1134,Z1134⟩,Z2413,Z3789⟩,⟨⟨(R u4 Z346 4),Z6018,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1391,Z7295,Z1391,Z1391⟩,Z2693,(R Z4684 u124 124)⟩,⟨⟨(R u15 Z615 15),Z6354,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1592,(R Z7677 u64 64),Z1592,Z1592⟩,Z2911,(R (R (R Z5290 u87 87) u109 109) u126 126)⟩,⟨⟨Z913,(R Z6710 u64 64),Z913,Z913⟩,(R u68 Z1863 68),Z3417,(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5788 u106 106) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1224,Z7079,Z1224,Z1224⟩,(R u112 Z2487 112),Z3861⟩,⟨⟨(R u1 Z389 1),Z6090,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7367,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u117 Z2745 117),(R Z5076 u102 102)⟩,⟨⟨(R u78 Z692 78),Z6454,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,Z7724,Z1659,Z1659⟩,(R u58 (R u57 Z2954 57) 58),(R Z5338 u126 126)⟩,⟨⟨(R u4 Z976 4),(R Z6900 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2052 u48 48),Z3540,(R (R (R Z5661 u102 102) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5833 u109 109) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,Z7193,Z1300,Z1300⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4244 u87 87) u124 124)⟩,⟨⟨(R u78 Z472 78),Z6174,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,Z7441,Z1500,Z1500⟩,(R u53 Z2807 53),Z5160⟩,⟨⟨(R u15 Z714 15),Z6538,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1762 u106 106),Z7830,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z3235 u61 61) u64 64),Z5407⟩,⟨⟨(R u68 Z1013 68),Z6934,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R (R Z2212 u41 41) u59 59),Z3613,(R (R Z5700 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5738 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z6982,Z1114,Z1114⟩,(R Z2264 u48 48),Z3729⟩,⟨⟨(R u15 Z289 15),Z5958,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1373,Z7255,Z1373,Z1373⟩,Z2663,(R Z4586 u106 106)⟩,⟨⟨(R u4 Z564 4),Z6298,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R Z7617 u64 64),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,Z2898,(R (R (R Z5256 u87 87) u102 102) u126 126)⟩,⟨⟨(R u65 Z849 65),Z6634,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1834 4),Z3353,Z5494⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5775 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z7026 u64 64),Z1146,Z1146⟩,(R u15 Z2417 15),Z3799⟩,⟨⟨(R u4 Z353 4),Z6034,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1398,(R Z7306 u64 64),Z1398,Z1398⟩,(R Z2716 u124 124),(R Z4704 u126 126)⟩,⟨⟨(R u78 Z680 78),Z6394,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z7688,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u121 Z2939 121),(R (R Z5308 u87 87) u126 126)⟩,⟨⟨Z917,Z6740,Z917,Z917⟩,(R u53 Z1874 53),Z3424,Z5554⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5795 u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z7136 u64 64),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u112 (R u110 Z2491 110) 112),Z3874⟩,⟨⟨(R u65 Z418 65),Z6106,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z7397 u64 64),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u117 Z2752 117),Z5098⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6470,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1694 65),(R Z7740 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z3038 121),(R (R Z5371 u103 103) u126 126)⟩,⟨⟨(R u4 Z984 4),Z6906,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u112 Z2076 112),Z3575,(R (R Z5668 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5854 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1325,(R Z7201 u64 64),Z1325,Z1325⟩,Z2576,Z4296⟩,⟨⟨(R u15 Z512 15),Z6206,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1505,Z7458,Z1505,Z1505⟩,(R u53 Z2818 53),(R Z5180 u124 124)⟩,⟨⟨(R u15 Z718 15),Z6558,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1773,(R Z7847 u64 64),Z1773,Z1773⟩,Z3247,Z5411⟩,⟨⟨(R u53 Z1032 53),Z6939,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2224,Z3633,(R (R Z5707 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5716 u103 103) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),Z6948,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2234,Z3649⟩,⟨⟨(R u65 Z219 65),(R (R Z5860 u124 124) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1338 u122 122),Z7228,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R Z2611 u122 122),Z4420⟩,⟨⟨(R Z544 u79 79),Z6234,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1525 u14 14),(R Z7478 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u117 Z2833 117),(R Z5199 u87 87)⟩,⟨⟨(R u15 Z723 15),Z6582,(R u15 Z723 15),(R u15 Z723 15)⟩,(R Z1814 u103 103),Z3259,(R (R Z5452 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5751 u103 103) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,Z6999,Z1124,Z1124⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z3739⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z5978,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1381,Z7275,Z1381,Z1381⟩,Z2671,(R Z4612 u124 124)⟩,⟨⟨(R u68 Z581 68),Z6318,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1565 15),(R Z7642 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2904,(R (R Z5273 u87 87) u106 106)⟩,⟨⟨Z888,Z6666,Z888,Z888⟩,(R u68 Z1851 68),Z3375,(R Z5504 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5781 u106 106) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1184 32),(R Z7036 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u112 Z2433 112),Z3823⟩,⟨⟨(R u68 Z372 68),Z6058,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1422,Z7334,Z1422,Z1422⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R Z4732 u126 126)⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z6414,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1614 32),Z7702,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u58 (R u57 Z2947 57) 58),(R Z5317 u106 106)⟩,⟨⟨(R Z964 u87 87),(R Z6805 u64 64),(R Z964 u87 87),(R Z964 u87 87)⟩,Z1982,Z3493,Z5576⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5808 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),Z7177,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u112 (R u110 Z2496 110) 112),Z3882⟩,⟨⟨(R u65 Z431 65),Z6130,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,Z7431,Z1485,Z1485⟩,(R u53 Z2759 53),(R (R Z5128 u102 102) u106 106)⟩,⟨⟨(R u15 Z707 15),Z6494,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,Z7766,Z1712,Z1712⟩,(R u121 (R u117 Z3142 117) 121),(R Z5388 u126 126)⟩,⟨⟨(R u68 Z999 68),Z6915,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2151,Z3591,(R (R Z5678 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5722 u103 103) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z6968,Z1088,Z1088⟩,Z2238,Z3691⟩,⟨⟨(R Z250 u14 14),Z5865,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z7238,Z1349,Z1349⟩,(R (R Z2635 u49 49) u59 59),(R Z4556 u106 106)⟩,⟨⟨(R u4 Z551 4),Z6258,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u78 Z1543 78),(R Z7488 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2878,(R (R Z5220 u87 87) u126 126)⟩,⟨⟨Z758,Z6602,Z758,Z758⟩,Z1818,(R u112 Z3298 112),(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5759 u106 106) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1128,(R Z7015 u64 64),Z1128,Z1128⟩,(R (R Z2321 u41 41) u61 61),Z3784⟩,⟨⟨(R u4 Z340 4),Z5998,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1388,Z7290,Z1388,Z1388⟩,Z2689,Z4680⟩,⟨⟨(R u68 Z589 68),Z6342,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u15 Z1570 15),(R Z7659 u64 64),(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2908,(R (R Z5282 u87 87) u124 124)⟩,⟨⟨Z901,(R Z6686 u64 64),Z901,Z901⟩,(R u68 Z1859 68),Z3412,(R (R Z5530 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5785 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1200 32),Z7070,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u112 (R u110 Z2483 110) 112),Z3830⟩,⟨⟨(R u68 Z379 68),Z6074,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z7350,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,(R u117 Z2741 117),(R (R Z5065 u87 87) u109 109)⟩,⟨⟨(R u78 Z689 78),Z6442,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1623 32),Z7715,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u58 (R u57 Z2951 57) 58),(R Z5328 u102 102)⟩,⟨⟨(R Z969 u87 87),(R Z6873 u64 64),(R Z969 u87 87),(R Z969 u87 87)⟩,Z2001,Z3534,(R Z5586 u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5815 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z7190,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u112 Z2500 112),(R Z4178 u124 124)⟩,⟨⟨(R Z462 u14 14),Z6158,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1497,Z7436,Z1497,Z1497⟩,(R u117 Z2780 117),(R (R Z5154 u106 106) u124 124)⟩,⟨⟨(R u15 Z711 15),Z6514,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1736,(R Z7795 u64 64),Z1736,Z1736⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),Z5404⟩,⟨⟨(R u68 Z1008 68),Z6923,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2198,Z3601,(R (R Z5695 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5729 u103 103) u109 109) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z6973,Z1100,Z1100⟩,Z2242,Z3722⟩,⟨⟨(R u78 Z262 78),(R (R Z5869 u124 124) u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R (R Z1367 u25 25) u59 59),Z7245,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,Z2659,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u4 Z560 4),Z6282,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z7577 u64 64),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z2893,(R Z5234 u87 87)⟩,⟨⟨(R u65 Z840 65),Z6622,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u4 Z1828 4),Z3339,(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,(R Z7021 u64 64),Z1135,Z1135⟩,(R u15 Z2414 15),Z3791⟩,⟨⟨(R u4 Z347 4),Z6022,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1392,Z7296,Z1392,Z1392⟩,(R Z2713 u124 124),Z4690⟩,⟨⟨(R u78 Z631 78),Z6358,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z7681 u64 64),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R u121 Z2936 121),(R (R Z5301 u87 87) u126 126)⟩,⟨⟨Z914,Z6716,Z914,Z914⟩,(R u68 Z1864 68),Z3418,(R (R Z5548 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5792 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z7081 u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R u112 Z2488 112),Z3866⟩,⟨⟨(R u1 Z392 1),Z6094,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z7369 u64 64),Z1447,Z1447⟩,(R u117 Z2747 117),(R Z5086 u126 126)⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6458,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u1 Z1663 1),(R Z7726 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u58 (R u57 Z2956 57) 58),(R (R Z5353 u102 102) u106 106)⟩,⟨⟨(R u4 Z978 4),Z6901,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2055 u48 48),Z3543,(R (R Z5663 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5835 u109 109) u124 124) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,Z7197,Z1302,Z1302⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u78 Z478 78),Z6182,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1501 32),(R Z7443 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u53 Z2808 53),Z5161⟩,⟨⟨(R u15 Z715 15),Z6542,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z7831 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R (R Z3237 u59 59) u61 61),Z5408⟩,⟨⟨(R u68 Z1015 68),Z6935,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R Z2215 u41 41) u59 59),Z3614,(R (R Z5702 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5741 u103 103) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z6983,Z1115,Z1115⟩,Z2266,Z3732⟩,⟨⟨(R u15 Z301 15),Z5962,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1374,(R Z7256 u64 64),Z1374,Z1374⟩,Z2665,(R Z4588 u106 106)⟩,⟨⟨(R u4 Z566 4),Z6302,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1560 32),Z7620,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2899,(R (R Z5259 u87 87) u103 103)⟩,⟨⟨(R u65 Z851 65),Z6642,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u4 Z1836 4),Z3355,Z5495⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5776 u106 106) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,Z7028,Z1151,Z1151⟩,Z2418,Z3803⟩,⟨⟨(R u68 Z361 68),Z6042,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1401 32),Z7309,(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2717 u124 124),Z4706⟩,⟨⟨(R u78 Z681 78),(R Z6398 u64 64),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1608 32),Z7689,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u121 Z2942 121),(R (R (R Z5310 u87 87) u124 124) u126 126)⟩,⟨⟨Z935,Z6749,Z935,Z935⟩,(R u53 Z1879 53),Z3427,Z5555⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5802,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1234 u96 96),(R Z7162 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u112 (R u110 Z2492 110) 112),Z3875⟩,⟨⟨(R u65 Z424 65),Z6110,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u61 61),Z7412,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2753,(R Z5100 u126 126)⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z6474,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1698 65),(R Z7747 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3039 121),(R (R Z5379 u106 106) u124 124)⟩,⟨⟨(R u4 Z986 4),Z6907,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2079 u102 102) u103 103),Z3577,(R (R (R Z5669 u102 102) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5855 u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1326,Z7222,Z1326,Z1326⟩,Z2602,(R Z4302 u124 124)⟩,⟨⟨Z517,Z6210,Z517,Z517⟩,⟨Z1509,(R Z7460 u64 64),Z1509,Z1509⟩,(R u53 Z2819 53),Z5186⟩,⟨⟨(R u15 Z719 15),Z6562,(R u15 Z719 15),(R u15 Z719 15)⟩,Z1782,Z3255,(R Z5412 u124 124)⟩,⟨⟨(R u53 Z1038 53),Z6940,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2225,Z3635,(R (R Z5708 u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5717 u103 103) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1070 u87 87),(R Z6958 u64 64),(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2235,Z3684⟩,⟨⟨Z225,(R Z5861 u124 124),Z225,Z225⟩,⟨(R Z1339 u122 122),Z7229,(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2613,(R Z4480 u102 102)⟩,⟨⟨(R Z545 u79 79),Z6246,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1531,(R Z7482 u64 64),Z1531,Z1531⟩,(R u117 Z2834 117),(R Z5213 u87 87)⟩,⟨⟨(R u15 Z724 15),Z6590,(R u15 Z724 15),(R u15 Z724 15)⟩,Z1815,Z3260,(R Z5455 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5752 u103 103) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z7000 u64 64),Z1125,Z1125⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3741⟩,⟨⟨Z334,Z5982,Z334,Z334⟩,⟨Z1384,Z7280,Z1384,Z1384⟩,Z2675,Z4620⟩,⟨⟨(R u68 Z583 68),Z6326,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1567 15),Z7649,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2905,(R (R (R Z5274 u87 87) u106 106) u124 124)⟩,⟨⟨Z892,(R Z6670 u64 64),Z892,Z892⟩,(R u68 Z1853 68),Z3376,(R (R Z5506 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5782 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1191 32),Z7038,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R (R (R Z2453 u79 79) u103 103) u109 109),Z3826⟩,⟨⟨(R u68 Z373 68),Z6062,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1423,Z7340,Z1423,Z1423⟩,(R u117 Z2737 117),(R Z5058 u87 87)⟩,⟨⟨(R u78 Z686 78),Z6418,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1617 32),(R Z7704 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u58 (R u57 Z2948 57) 58),Z5318⟩,⟨⟨(R Z966 u87 87),(R Z6828 u64 64),(R Z966 u87 87),(R Z966 u87 87)⟩,Z1984,Z3495,(R Z5579 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5809 u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),Z7179,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u112 Z2497 112),Z3884⟩,⟨⟨Z436,Z6134,Z436,Z436⟩,⟨Z1487,(R Z7433 u64 64),Z1487,Z1487⟩,(R u53 Z2761 53),(R Z5137 u102 102)⟩,⟨⟨(R u15 Z708 15),Z6498,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1729,(R Z7767 u64 64),Z1729,Z1729⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z5394 u109 109) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z6916 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2189,Z3594,(R (R (R Z5685 u102 102) u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5723 u103 103) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1090,(R Z6970 u64 64),Z1090,Z1090⟩,Z2239,Z3718⟩,⟨⟨Z251,(R (R Z5866 u124 124) u126 126),Z251,Z251⟩,⟨(R (R Z1363 u25 25) u59 59),Z7239,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,(R (R Z2639 u49 49) u59 59),(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u4 Z554 4),Z6262,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1548 u96 96) u126 126),Z7502,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,(R Z2881 u64 64),(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6606,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,(R u4 Z1822 4),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R Z5470 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5760 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,Z7016,Z1130,Z1130⟩,Z2401,Z3786⟩,⟨⟨(R u4 Z341 4),Z6006,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1389,(R Z7291 u64 64),Z1389,Z1389⟩,Z2690,(R Z4682 u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z6346 u64 64),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1572 15),(R Z7666 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2909,(R (R Z5283 u87 87) u126 126)⟩,⟨⟨Z908,Z6702,Z908,Z908⟩,(R u68 Z1860 68),Z3413,(R (R Z5534 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1205,Z7071,Z1205,Z1205⟩,(R u112 (R u110 Z2484 110) 112),Z3832⟩,⟨⟨Z384,Z6078,Z384,Z384⟩,⟨(R Z1444 u124 124),(R Z7352 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R u117 Z2742 117),(R (R Z5071 u87 87) u126 126)⟩,⟨⟨(R u78 Z690 78),(R Z6446 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7717 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u58 (R u57 Z2952 57) 58),(R Z5330 u106 106)⟩,⟨⟨Z970,Z6886,Z970,Z970⟩,Z2003,Z3536,(R (R (R Z5653 u102 102) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5826 u109 109) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,Z7191,Z1288,Z1288⟩,(R u112 Z2505 112),Z4186⟩,⟨⟨Z464,Z6162,Z464,Z464⟩,⟨Z1498,Z7438,Z1498,Z1498⟩,(R u117 Z2783 117),(R (R Z5155 u106 106) u126 126)⟩,⟨⟨(R u15 Z712 15),Z6526,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1738,Z7821,Z1738,Z1738⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z5405 u124 124)⟩,⟨⟨(R u68 Z1010 68),Z6929,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2207,Z3602,(R Z5698 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5730 u103 103) u109 109) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,Z6979,Z1103,Z1103⟩,Z2245,Z3724⟩,⟨⟨(R u78 Z268 78),(R (R Z5872 u124 124) u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1370,(R Z7247 u64 64),Z1370,Z1370⟩,Z2660,(R (R Z4582 u106 106) u126 126)⟩,⟨⟨(R u4 Z561 4),Z6286,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),(R Z7587 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2894,(R (R (R Z5250 u87 87) u102 102) u109 109)⟩,⟨⟨(R u65 Z843 65),(R Z6626 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u4 Z1831 4),Z3351,(R (R Z5485 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5767 u106 106) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1136,Z7024,Z1136,Z1136⟩,Z2415,Z3792⟩,⟨⟨(R u4 Z351 4),(R Z6026 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1393,Z7298,Z1393,Z1393⟩,(R Z2714 u124 124),Z4692⟩,⟨⟨(R u78 Z633 78),Z6362,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z7686 u64 64),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u121 Z2937 121),(R Z5302 u87 87)⟩,⟨⟨Z915,Z6725,Z915,Z915⟩,Z1865,Z3420,(R (R Z5549 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5793 u109 109) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z7117 u64 64),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u112 Z2489 112),Z3868⟩,⟨⟨(R u1 Z398 1),(R Z6098 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1450,(R Z7387 u64 64),Z1450,Z1450⟩,(R u117 Z2748 117),(R Z5092 u106 106)⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6462,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u65 Z1689 65),(R Z7731 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z3036 121),(R (R Z5361 u102 102) u126 126)⟩,⟨⟨(R u4 Z980 4),Z6902,(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2056 u48 48),Z3546,(R (R (R Z5664 u102 102) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5836 u109 109) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z7199,Z1305,Z1305⟩,(R u121 (R u117 Z2551 117) 121),(R Z4252 u87 87)⟩,⟨⟨(R Z490 u106 106),Z6194,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1502 32),Z7450,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u53 Z2809 53),(R Z5162 u124 124)⟩,⟨⟨(R u15 Z716 15),Z6546,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1764 u102 102) u106 106),Z7840,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z3244,(R Z5409 u124 124)⟩,⟨⟨(R u68 Z1016 68),Z6936,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2219,Z3619,(R (R Z5703 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5745 u103 103) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z6989,Z1118,Z1118⟩,(R Z2267 u48 48),Z3735⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5966,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1375,Z7262,Z1375,Z1375⟩,Z2666,Z4599⟩,⟨⟨(R u68 Z574 68),Z6306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z7631 u64 64),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,Z2901,(R (R (R Z5260 u87 87) u103 103) u109 109)⟩,⟨⟨Z859,Z6646,Z859,Z859⟩,(R u4 Z1837 4),Z3357,(R Z5497 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5778 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R Z7030 u64 64),Z1153,Z1153⟩,(R u15 Z2419 15),Z3805⟩,⟨⟨(R u68 Z365 68),Z6046,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1405 32),(R Z7331 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R Z2718 u124 124),Z4708⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z6402,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1609 32),Z7692,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u121 Z2943 121),(R (R Z5311 u87 87) u124 124)⟩,⟨⟨Z938,Z6787,Z938,Z938⟩,(R u53 Z1885 53),Z3462,(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5804 u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1265 121),(R Z7172 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u112 (R u110 Z2493 110) 112),Z3878⟩,⟨⟨(R u65 Z427 65),Z6114,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z7422 u64 64),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,(R u53 Z2754 53),(R Z5105 u106 106)⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6486,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u65 Z1700 65),(R Z7753 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3040 121),(R (R Z5380 u106 106) u126 126)⟩,⟨⟨(R u4 Z987 4),Z6910,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 Z2123 121),Z3579,(R (R (R Z5670 u102 102) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5856,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1328,Z7224,Z1328,Z1328⟩,(R Z2607 u122 122),(R Z4306 u126 126)⟩,⟨⟨Z529,Z6214,Z529,Z529⟩,⟨(R u32 Z1511 32),Z7468,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u53 Z2820 53),(R Z5188 u126 126)⟩,⟨⟨(R u15 Z720 15),(R Z6566 u64 64),(R u15 Z720 15),(R u15 Z720 15)⟩,Z1787,Z3256,(R (R Z5415 u124 124) u126 126)⟩,⟨⟨(R u117 Z1056 117),Z6943,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2228,Z3637,(R (R (R Z5709 u103 103) u106 106) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5720 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z6964,Z1076,Z1076⟩,Z2236,Z3686⟩,⟨⟨Z228,(R Z5862 u126 126),Z228,Z228⟩,⟨(R Z1340 u122 122),Z7235,(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2623,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨Z546,Z6250,Z546,Z546⟩,⟨(R u78 Z1532 78),Z7486,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2843 117),(R Z5218 u87 87)⟩,⟨⟨(R u15 Z725 15),Z6594,(R u15 Z725 15),(R u15 Z725 15)⟩,(R Z1816 u103 103),Z3261,(R (R Z5461 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5753 u106 106) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1126,Z7006,Z1126,Z1126⟩,(R (R Z2319 u46 46) u61 61),Z3756⟩,⟨⟨(R u4 Z335 4),Z5986,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1386,(R Z7282 u64 64),Z1386,Z1386⟩,Z2677,(R (R Z4644 u109 109) u126 126)⟩,⟨⟨(R u68 Z586 68),Z6330,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z7651 u64 64),Z1568,Z1568⟩,Z2906,(R (R (R Z5275 u87 87) u106 106) u126 126)⟩,⟨⟨Z895,Z6678,Z895,Z895⟩,(R u68 Z1854 68),Z3378,(R Z5508 u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5783 u106 106) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u32 Z1196 32),Z7048,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u112 (R u110 Z2481 110) 112),Z3827⟩,⟨⟨(R u68 Z377 68),Z6066,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1441 u96 96),(R Z7342 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R u117 Z2738 117),(R (R Z5063 u87 87) u106 106)⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z6426,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1618 32),(R Z7711 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u58 (R u57 Z2949 57) 58),(R Z5319 u109 109)⟩,⟨⟨Z967,(R Z6838 u64 64),Z967,Z967⟩,Z1986,Z3500,(R Z5582 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5812 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),Z7185,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u112 Z2498 112),Z3885⟩,⟨⟨Z440,Z6138,Z440,Z440⟩,⟨Z1495,Z7434,Z1495,Z1495⟩,(R u53 Z2762 53),(R Z5139 u103 103)⟩,⟨⟨(R u15 Z709 15),Z6502,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1734,(R Z7768 u64 64),Z1734,Z1734⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z5395 u109 109) u126 126)⟩,⟨⟨(R u68 Z1004 68),Z6917,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2194,Z3595,(R Z5693 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5724 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z6971,Z1093,Z1093⟩,Z2240,Z3719⟩,⟨⟨(R Z254 u14 14),(R Z5867 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R Z1364 u25 25) u59 59),Z7241,(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,Z2646,(R Z4567 u106 106)⟩,⟨⟨(R u4 Z555 4),Z6270,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R Z7511 u64 64),Z1553,Z1553⟩,(R Z2883 u64 64),(R (R Z5232 u87 87) u124 124)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6610,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,(R u4 Z1825 4),Z3331,(R (R Z5471 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5763 u106 106) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,Z7019,Z1132,Z1132⟩,Z2412,Z3787⟩,⟨⟨(R u4 Z345 4),Z6010,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1390,(R Z7292 u64 64),Z1390,Z1390⟩,Z2692,(R Z4683 u124 124)⟩,⟨⟨Z599,Z6350,Z599,Z599⟩,⟨(R u15 Z1573 15),(R Z7672 u64 64),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2910,(R (R Z5288 u87 87) u109 109)⟩,⟨⟨Z911,(R Z6706 u64 64),Z911,Z911⟩,(R u68 Z1862 68),Z3415,(R (R Z5540 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5787 u106 106) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1221,Z7077,Z1221,Z1221⟩,(R u112 Z2485 112),Z3854⟩,⟨⟨Z387,Z6082,Z387,Z387⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7361 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,(R u117 Z2744 117),Z5074⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z6450,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z7722 u64 64),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,(R u58 (R u57 Z2953 57) 58),Z5334⟩,⟨⟨(R u4 Z973 4),Z6890,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2033,Z3538,(R (R (R Z5655 u102 102) u103 103) u109 109)⟩⟩,⟨⟨⟨Z175,(R (R Z5830 u109 109) u126 126),Z175,Z175⟩,⟨Z1299,Z7192,Z1299,Z1299⟩,(R u121 (R u117 Z2538 117) 121),Z4188⟩,⟨⟨(R Z466 u14 14),(R Z6166 u64 64),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1499,Z7439,Z1499,Z1499⟩,(R u117 Z2786 117),(R Z5156 u106 106)⟩,⟨⟨(R u15 Z713 15),(R Z6530 u64 64),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7822 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z5406 u126 126)⟩,⟨⟨(R u68 Z1012 68),(R Z6931 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2210 u41 41) u59 59),Z3603,(R (R Z5699 u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5731 u103 103) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R Z6981 u64 64),Z1113,Z1113⟩,Z2256,Z3726⟩,⟨⟨(R Z277 u102 102),Z5954,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1372,Z7254,Z1372,Z1372⟩,Z2661,(R (R Z4584 u106 106) u126 126)⟩,⟨⟨(R u4 Z563 4),Z6294,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1558 32),(R Z7596 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2895,(R (R (R Z5255 u87 87) u102 102) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6630,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1833 4),Z3352,(R (R Z5486 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5774 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1139,Z7025,Z1139,Z1139⟩,(R u15 Z2416 15),Z3797⟩,⟨⟨(R u4 Z352 4),Z6030,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1395 32),Z7304,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2715,Z4696⟩,⟨⟨(R u78 Z679 78),Z6370,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z7687 u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u121 Z2938 121),(R (R Z5305 u87 87) u126 126)⟩,⟨⟨Z916,(R Z6730 u64 64),Z916,Z916⟩,Z1871,Z3422,(R Z5550 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5794 u109 109) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z7118,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u112 Z2490 112),Z3873⟩,⟨⟨(R u65 Z415 65),(R Z6100 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u25 25) u61 61),(R Z7396 u64 64),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u117 Z2751 117),Z5093⟩,⟨⟨(R u78 Z695 78),Z6466,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z7732 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3037 121),(R (R Z5370 u103 103) u124 124)⟩,⟨⟨(R u4 Z982 4),Z6905,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u112 Z2073 112),Z3550,(R (R Z5667 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5837 u109 109) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1316,Z7200,Z1316,Z1316⟩,Z2560,(R Z4275 u106 106)⟩,⟨⟨Z493,Z6202,Z493,Z493⟩,⟨(R u32 Z1504 32),(R Z7452 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2810 53),(R Z5168 u109 109)⟩,⟨⟨(R u15 Z717 15),Z6550,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1765,(R Z7841 u64 64),Z1765,Z1765⟩,Z3246,(R Z5410 u126 126)⟩,⟨⟨(R u53 Z1027 53),Z6937,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2222,Z3620,(R (R (R Z5705 u102 102) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5748 u103 103) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z6991 u64 64),Z1119,Z1119⟩,(R Z2268 u48 48),Z3737⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5970,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1377,(R Z7264 u64 64),Z1377,Z1377⟩,Z2667,Z4600⟩,⟨⟨(R u68 Z577 68),Z6310,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1562 32),Z7634,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2902,(R (R (R Z5266 u87 87) u103 103) u126 126)⟩,⟨⟨Z882,Z6654,Z882,Z882⟩,(R u4 Z1838 4),Z3359,Z5498⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5779 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,Z7034,Z1155,Z1155⟩,(R u15 Z2420 15),Z3806⟩,⟨⟨(R u68 Z366 68),Z6050,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1407 32),Z7332,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u53 Z2729 53),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u78 Z683 78),Z6406,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1611 32),Z7694,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u121 Z2944 121),(R (R Z5312 u87 87) u126 126)⟩,⟨⟨Z941,Z6790,Z941,Z941⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3489,(R (R Z5564 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5805 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z7173,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u112 (R u110 Z2494 110) 112),Z3880⟩,⟨⟨(R u65 Z428 65),Z6122,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1475,Z7423,Z1475,Z1475⟩,(R u53 Z2755 53),(R Z5113 u126 126)⟩,⟨⟨(R u78 Z699 78),(R Z6490 u64 64),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),(R Z7758 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3041 121),Z5385⟩,⟨⟨(R u4 Z989 4),Z6911,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u121 Z2125 121),Z3585,(R (R Z5671 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5858 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1336 u122 122),(R Z7226 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2608 u122 122),Z4368⟩,⟨⟨(R Z540 u79 79),Z6222,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1513 32),Z7471,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u53 Z2821 53),(R Z5192 u126 126)⟩,⟨⟨(R u15 Z721 15),(R Z6568 u64 64),(R u15 Z721 15),(R u15 Z721 15)⟩,Z1789,Z3257,(R Z5417 u126 126)⟩,⟨⟨(R u117 Z1058 117),Z6944,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2230,Z3641,(R (R (R Z5714 u103 103) u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17871 ok17871)
