import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s26491 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227961) (lf 155655) (lf 155655)) (node (lf 105014032031895) (lf 927836086473326636) (lf 105014032031895) (lf 105014032031895)) (node (lf 4362575929) (lf 1022425977802244128) (lf 4362575929) (lf 4362575929)) (node (lf 5973352481) (lf 7010555466210603302938) (lf 5973352481) (lf 5973352481))) (node (node (lf 1812062219) (lf 3506539) (lf 1812062219) (lf 1812062219)) (node (lf 12416524455) (lf 1135023662652096566) (lf 12416524455) (lf 12416524455)) (node (lf 1794251) (lf 1022435875286089788) (lf 1794251) (lf 1794251)) (node (lf 1941675) (lf 972867685371740196) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 9060220982) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672361) (lf 1144052852273938496) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237843) (lf 6789077437138304417806) (lf 121510599237843) (lf 121510599237843)) (lf 1859795)) (node (node (lf 120409073901723) (lf 1144040758250029158) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716906541208) (lf 846754801915494414) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389369941) (lf 6789095455934860443670) (lf 8389369941) (lf 8389369941)) (lf 3293443))) (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (node (lf 10805829785) (lf 9298122878036193493036) (lf 10805829785) (lf 10805829785)) (node (lf 14161633475) (lf 1130506871569350692) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 6789140497428692369440) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 1400971) (lf 981886979388473402) (lf 1400971) (lf 1400971)) (node (lf 1062970471896088716) (lf 1022439174357893188) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389500973) (lf 8191201142220318539824) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230218758660702340) (lf 113258757996608) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 8412697198885266473044) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 6936696425724523053070) (lf 52232641372183) (lf 52232641372183)) (lf 15638143161)) (node (node (lf 14832378005) (lf 86865714003998) (lf 14832378005) (lf 14832378005)) (node (lf 9224227824150620029082) (lf 1130506870495608852) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604055) (lf 8117288050842128351254) (lf 8523604055) (lf 8523604055)) (lf 3326221))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 88255274414891845003001860) (lf 1135006070465888308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 124805710479398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 6936804522011184791584) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10671480971) (lf 954849991347306526) (lf 10671480971) (lf 10671480971)) (node (lf 95119232770189) (lf 9298185936127558189114) (lf 95119232770189) (lf 95119232770189)) (node (lf 999912930287337614) (lf 1022439175968505948) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114734831) (lf 891816085681651772) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797333) (lf 139647037456448) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 9298239994716249522262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 8191201123528620867598) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389566557)) (node (node (lf 18144022454287) (lf 7896134291938117009438) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107381) (lf 846759199962005526) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 6936804516513626652694) (lf 140202699612375) (lf 140202699612375)) (lf 3162395))) (node (node (node (lf 1384583) (lf 3539291) (lf 1384583) (lf 1384583)) (node (lf 15503532199) (lf 9372080995515052818484) (lf 15503532199) (lf 15503532199)) (node (lf 5973286981) (lf 1130512370469748792) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 999887084515360800) (lf 16175145161) (lf 16175145161))) (node (node (lf 10805715087) (lf 1144008872412823596) (lf 10805715087) (lf 10805715087)) (node (lf 12819243175) (lf 1144030862041055296) (lf 12819243175) (lf 12819243175)) (node (lf 14430134467) (lf 7969732107153134878732) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 8117540274411494113342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 1144030862041055237) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 138001326563388) (lf 34638441930775) (lf 34638441930775)) (node (lf 104576584816600607743361050) (lf 6493974571253223391252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 140204511707358)) (node (node (lf 52228882882575) (lf 9371981904228622581790) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216705591) (lf 1022424877887946778) (lf 69823216705591) (lf 69823216705591)) (node (lf 6376104017) (lf 990874387568263190) (lf 6376104017) (lf 6376104017)) (lf 3375405)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 122608365592731) (lf 1035922479140831276) (lf 122608365592731) (lf 122608365592731)) (node (lf 35737953509409) (lf 972865487086747680) (lf 35737953509409) (lf 35737953509409)) (node (lf 827491) (lf 8560081968405024210970) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 15637749925) (lf 1135026961187029046) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1130524465366270012) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 6936804525309719674918) (lf 1958059) (lf 1958059))) (node (node (lf 1220629) (lf 138547525812278) (lf 1220629) (lf 1220629)) (node (lf 11216124826914660876304) (lf 8855401038958056620110) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510599237781) (lf 7969669057857863204878) (lf 121510599237781) (lf 121510599237781)) (lf 8389566565)) (node (node (lf 10805797013) (lf 1144052852743716988) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550665754) (lf 124804099866638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 693636811356061718) (lf 16980353243) (lf 16980353243)) (lf 3383707))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 9298194935630231552044) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55531042054213) (lf 1022425978070679588) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 7969732118148251156512) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1187981) (lf 3539325) (lf 1187981) (lf 1187981)) (node (lf 33538124898341) (lf 1135009369000771642) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523106831) (lf 1022435875957178438) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 8117540266714912718896) (lf 16175177901) (lf 16175177901))) (node (node (lf 84022336846697872777953286) (lf 117656804573248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 9371927890719907987540) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 8117288046444081840142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 15571026104)) (node (node (lf 12684796045) (lf 8855274911780210950174) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 1022425976996937748) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 6936714444521079078934) (lf 8523603999) (lf 8523603999)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3490133) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 9371873829932193398836) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 846773493613166640) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 7010609512704666730528) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 1134993976576671774) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 9298239979323086733370) (lf 103915728511117) (lf 103915728511117)) (node (lf 7583965263) (lf 6051198665889813790732) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 1044938474622943292) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 1135020364721520718) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740181) (lf 9298194960918998990938) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 990869989521752078) (lf 5973401685) (lf 5973401685)) (lf 139104127525053)) (node (node (lf 34636831121431) (lf 8043735266125826129950) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685058221) (lf 1022424877619511318) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612319) (lf 846759198686937110) (lf 140202699612319) (lf 140202699612319)) (lf 3211553))) (node (node (node (lf 1384581) (lf 3424613) (lf 1384581) (lf 1384581)) (node (lf 2751782949) (lf 1135009369000722486) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 855787289937690684) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8191345248612301635616) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 927840488345157684) (lf 11879587985) (lf 11879587985)) (node (lf 16040468623) (lf 1035947767908483136) (lf 16040468623) (lf 16040468623)) (node (lf 8043744303020015894674) (lf 8191147079233580695564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506990739632) (lf 8191345269503022563398) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 50031738707979) (lf 1135024762902249558) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307581975) (lf 1022418279878557708) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 6789140490831622602772) (lf 122610245066955) (lf 122610245066955)) (lf 1040509)) (node (node (lf 86441664369572614550798350) (lf 810742495222071340) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 1022408385615937568) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 8191345243114743496726) (lf 778329) (lf 778329)) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 122608365592719) (lf 8043708252224643252268) (lf 122608365592719) (lf 122608365592719)) (node (lf 96716463925156082222497824) (lf 1130524463487221792) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876195) (lf 8191210137324945391642) (lf 1876195) (lf 1876195))) (node (node (lf 11476885643) (lf 3473779) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 1135033558256894006) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 1044959920737026108) (lf 13624713357) (lf 13624713357)) (node (lf 2056363) (lf 8560136018197622521894) (lf 2056363) (lf 2056363))) (node (node (lf 10182981044251920580612) (lf 927843786880041018) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879686289) (lf 9298140911126400680014) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217428) (lf 6493947546356924235790) (lf 990910679573217428) (lf 990910679573217428)) (lf 7852564533)) (node (node (lf 10403094669) (lf 774706001621647390) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559987) (lf 1044959917650018318) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353237) (lf 6493974572352735019030) (lf 16980353237) (lf 16980353237)) (lf 3260681))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 12013854883) (lf 1135006070465806388) (lf 12013854883) (lf 12013854883)) (node (lf 11953940565910645915652) (lf 1044959919126413348) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 65427989127239) (lf 8191102054232423186464) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350157) (lf 9371873833230728282170) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 124809065988176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072813) (lf 7010609525898806263864) (lf 2072813) (lf 2072813))) (node (node (lf 7895918115861830975622) (lf 125353386082368) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550824083) (lf 9298194957620464107604) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 6789194530728616263694) (lf 122610110881991) (lf 122610110881991)) (lf 1040507)) (node (node (lf 846764701211852940) (lf 954849988058808350) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064504365) (lf 1022438071625023508) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364451407) (lf 7305658333195195957270) (lf 69825364451407) (lf 69825364451407)) (lf 3227925))) (node (node (node (lf 335889) (lf 3473751) (lf 335889) (lf 335889)) (node (lf 8412490009117514285188) (lf 9371900851529957670964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 124806381568048) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282160193960348811304) (lf 8191201133424225517600) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5435957263) (lf 94566925991980) (lf 5435957263) (lf 5435957263)) (node (lf 6936768500368374268044) (lf 963883575726948416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 6789077436038792790028) (lf 5839167571) (lf 5839167571)) (node (lf 1958095) (lf 8560289152679581302844) (lf 1958095) (lf 1958095))) (node (node (lf 12416393367) (lf 1144027563506122759) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 9298194966416557129828) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384921) (lf 6789077440436839301140) (lf 14564384921) (lf 14564384921)) (lf 1139548160517701820)) (node (node (lf 52231030448159) (lf 8043744273325080887326) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564735) (lf 137998776270870) (lf 1564735) (lf 1564735)) (node (lf 140202699514015) (lf 8191210135125922136086) (lf 140202699514015) (lf 140202699514015)) (lf 3424547))) (node (node (node (lf 1646737) (lf 3359079) (lf 1646737) (lf 1646737)) (node (lf 3288670245) (lf 117653516058678) (lf 3288670245) (lf 3288670245)) (node (lf 14564270277) (lf 1022424880169648188) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 8117360116132747804708) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 1026919680147488820) (lf 1812111379) (lf 1812111379)) (node (lf 16040583311) (lf 1080989262411497536) (lf 16040583311) (lf 16040583311)) (node (lf 46734814781461) (lf 7969840193544191967244) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 1044956066809086032) (lf 974931) (lf 974931))) (node (node (lf 14698143899) (lf 1135026961925505114) (lf 14698143899) (lf 14698143899)) (node (lf 1515577) (lf 124803965648908) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 828743700665794580) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1024113)) (node (node (lf 122606352326811) (lf 94562295398444) (lf 122606352326811) (lf 122606352326811)) (node (lf 139650796044446) (lf 1130504672277626912) (lf 139650796044446) (lf 139650796044446)) (node (lf 778273) (lf 7010483408616565243930) (lf 778273) (lf 778273)) (lf 3375413)))) (node (node (node (node (lf 1335431) (lf 3309887) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104910) (lf 9371873825534146887724) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1044919782925271066) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550774955) (lf 1144052852273938486) (lf 12550774955) (lf 12550774955)) (node (lf 129757137682628) (lf 1022425980218163268) (lf 129757137682628) (lf 129757137682628)) (node (lf 8389533805) (lf 8117396151526836600880) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295408787) (lf 1135009369605242938) (lf 14295408787) (lf 14295408787)) (node (lf 132503030833321) (lf 9298194954321929224270) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 8117261024846317568014) (lf 1761367) (lf 1761367)) (lf 8523800631)) (node (node (lf 14832328845) (lf 810734798640676894) (lf 14832328845) (lf 14832328845)) (node (lf 105015911276715) (lf 1022407285298987028) (lf 105015911276715) (lf 105015911276715)) (node (lf 6376087631) (lf 7231844335302459260950) (lf 6376087631) (lf 6376087631)) (lf 3195149))) (node (node (node (lf 1613957) (lf 3342663) (lf 1613957) (lf 1613957)) (node (lf 29140078338083) (lf 9371783757939645825076) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369674949) (lf 1130506871703568422) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798886) (lf 792721500716531744) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593097067841052678) (lf 774706006386376734) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 90673421238057828838834188) (lf 9371900854828492554298) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439694991) (lf 138003608223824) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735143) (lf 8191345261806441168952) (lf 8523735143) (lf 8523735143))) (node (node (lf 1253401) (lf 138547525812288) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 8855419057754612645974) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 8560081961807954444302) (lf 122609976631447) (lf 122609976631447)) (lf 2089211)) (node (node (lf 990895282450497676) (lf 1035914782559436830) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 68723839311925) (lf 1130491477466808342) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232641437727) (lf 7969786155846221561878) (lf 52232641437727) (lf 52232641437727)) (lf 3162391))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1368103) (lf 9298194940028278063156) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1022420481854636088) (lf 5436416071) (lf 5436416071)) (node (lf 15638257865) (lf 8117423164328507850784) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 981879285692973100) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 981901273039798336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 7231844329804901122060) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 972881979022901310) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877013) (lf 1080980467727859796) (lf 14563877013) (lf 14563877013)) (node (lf 828761849185206420) (lf 9298240003512342544486) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 8523735103)) (node (node (lf 34636696870927) (lf 9371927861033094037534) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356211743) (lf 1022408385213284378) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144036915530023070) (lf 891795194960723990) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3309861))) (node (node (node (lf 7379454317793767374980) (lf 3211625) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 138546787123254) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 103360737443900) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 8117396144929766834212) (lf 1958125) (lf 1958125))) (node (node (lf 12013707411) (lf 1144013270325116980) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176731369614) (lf 1135033558256894016) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 64327135043605) (lf 6789068429939049660430) (lf 64327135043605) (lf 64327135043605)) (lf 111830139851395718072385586)) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 11511056563710617518104) (lf 1130485979371716622) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 1044916484390387732) (lf 1810525) (lf 1810525)) (lf 3162371)) (node (node (lf 105014166282383) (lf 7822257251347178405932) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592305) (lf 1022421579755667488) (lf 4362592305) (lf 4362592305)) (node (lf 761937) (lf 8117288053041151606810) (lf 761937) (lf 761937)) (lf 3408183))))) (node (node (node (node (node (lf 155659) (lf 3277113) (lf 155659) (lf 155659)) (node (lf 122606218076311) (lf 954857684640202796) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221944865) (lf 1130512368859136032) (lf 35738221944865) (lf 35738221944865)) (node (lf 729121) (lf 792718202181648410) (lf 729121) (lf 729121))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 15637749927) (lf 1144030862041055286) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 1130522266342981692) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 1044925280483409956) (lf 1958115) (lf 1958115))) (node (node (lf 12013756563) (lf 113258757996598) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 8486457150283939741774) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 6936651389728249266190) (lf 119311307530437) (lf 119311307530437)) (lf 1859763)) (node (node (lf 120409073868947) (lf 1135039056553410672) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1022420479036063758) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 6936669408524805292054) (lf 14832853205) (lf 14832853205)) (lf 3326211))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 9298140892434703007788) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 1022421580024102948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 6936714450018637217824) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 12550758563) (lf 1026922976333267002) (lf 12550758563) (lf 12550758563)) (node (lf 129757137633420) (lf 1044959921273897028) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177957) (lf 8560136023695180660784) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 116557158711360) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 8486484175180238897236) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 7010483402019495477262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1900760)) (node (node (lf 12684894349) (lf 1134993975837900830) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150619963546) (lf 1022421578950361108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054815) (lf 8191075027137100775446) (lf 6376054815) (lf 6376054815)) (lf 3162383))) (node (node (node (lf 1171591) (lf 3375445) (lf 1171591) (lf 1171591)) (node (lf 88255274414894044227608580) (lf 1144013269854847028) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 137999850012710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 828750297735561248) (lf 1908841) (lf 1908841))) (node (node (lf 13892706443) (lf 954849991481524254) (lf 13892706443) (lf 13892706443)) (node (lf 103915728511141) (lf 9371972912422530613306) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071970524325265550) (lf 6493893502061884063756) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 972880879511273532) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 963883579015348302) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 9372081014206750490710) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878962077846) (lf 7969849201842958352398) (lf 999917878962077846) (lf 999917878962077846)) (lf 8389566525)) (node (node (lf 34636831121435) (lf 8043708244528061857822) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100906021045) (lf 1022420479572934678) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 828744800177422358) (lf 122610245099679) (lf 122610245099679)) (lf 3408159))) (node (node (node (lf 1646727) (lf 3318163) (lf 1646727) (lf 1646727)) (node (lf 15503515811) (lf 102258876825654) (lf 15503515811) (lf 15503515811)) (node (lf 7047028805) (lf 124806918438968) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 1044923081460154400) (lf 16175145129) (lf 16175145129))) (node (node (lf 11879456911) (lf 98965106638900) (lf 11879456911) (lf 11879456911)) (node (lf 11879637135) (lf 1080981565829988416) (lf 11879637135) (lf 11879637135)) (node (lf 14430134419) (lf 8191093036038052151308) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 8191327250706466537534) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50029859659795) (lf 1144030862511161428) (lf 50029859659795) (lf 50029859659795)) (node (lf 65425170178103) (lf 1022398488668962828) (lf 65425170178103) (lf 65425170178103)) (node (lf 104576584825607806998102042) (lf 6789122476433113088020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 140204511707326)) (node (node (lf 52231030431767) (lf 9298239963929923944478) (lf 52231030431767) (lf 52231030431767)) (node (lf 69823216705567) (lf 1022425977399590938) (lf 69823216705567) (lf 69823216705567)) (node (lf 778333) (lf 999881586957221910) (lf 778333) (lf 778333)) (lf 3440941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 1080958476085624876) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362543153) (lf 1022435873407041568) (lf 4362543153) (lf 4362543153)) (node (lf 843875) (lf 828746999200677914) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 12416589993) (lf 1144034160575987766) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 999902478013808700) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 828753596270444582) (lf 1859787) (lf 1859787))) (node (node (lf 46732801122323) (lf 139647037456438) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124835161333628944) (lf 9298122896727891165262) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311307415701) (lf 8117243010447808053262) (lf 119311307415701) (lf 119311307415701)) (lf 8389566549)) (node (node (lf 10805797005) (lf 1144052852273938439) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124558541550600218) (lf 137998239399950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 8117261029244364079126) (lf 1810651) (lf 1810651)) (lf 3178761))) (node (node (node (lf 106501) (lf 3293509) (lf 106501) (lf 106501)) (node (lf 11208532131) (lf 9298239971626505338924) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 124805576261668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1062977070778040516) (lf 8191093047033168429088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 1144016568389730362) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232238784527) (lf 1130522267014070342) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484325) (lf 8191327243009885143088) (lf 16980484325) (lf 16980484325))) (node (node (lf 84023517438318590189256710) (lf 119855693643840) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 8855464092651374805076) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 8191075022739054264334) (lf 122610110882003) (lf 122610110882003)) (lf 15571026104)) (node (node (lf 14832279693) (lf 9297996769550045495326) (lf 14832279693) (lf 14832279693)) (node (lf 35738222026805) (lf 124804502519828) (lf 35738222026805) (lf 35738222026805)) (node (lf 52232909938767) (lf 8191093041535610290198) (lf 52232909938767) (lf 52232909938767)) (lf 3326223))) (node (node (node (lf 204807) (lf 3359063) (lf 204807) (lf 204807)) (node (lf 99517413531813) (lf 8043735278220454035508) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 1022420481317765168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 846764696245076000) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1140973581) (lf 1144001175697211422) (lf 1140973581) (lf 1140973581)) (node (lf 130304007577741) (lf 9372026955618059157562) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965257) (lf 666609716033650700) (lf 7583965257) (lf 7583965257)) (node (lf 1958119) (lf 8117540273311982485564) (lf 1958119) (lf 1958119))) (node (node (lf 5973155865) (lf 1135020364855738446) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 9298239996915272777818) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385241) (lf 1044913185855504398) (lf 5973385241) (lf 5973385241)) (lf 139105000063196)) (node (node (lf 52229017165847) (lf 8855392005370522796062) (lf 52229017165847) (lf 52229017165847)) (node (lf 16980091061) (lf 1022425977131155478) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 8191201127926667378710) (lf 140202699579599) (lf 140202699579599)) (lf 3244321))) (node (node (node (lf 1646725) (lf 3457381) (lf 1646725) (lf 1646725)) (node (lf 3288670247) (lf 1144016568389681206) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022421581634715708) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 6789149506826970382372) (lf 892971) (lf 892971))) (node (node (lf 792721505079378060) (lf 954862086109429812) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12819194023) (lf 1080983764853276736) (lf 12819194023) (lf 12819194023)) (node (lf 1744981) (lf 8560081960708442816524) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 990910671452045392) (lf 974965) (lf 974965))) (node (node (lf 10404224882845061103626) (lf 1144031962157006934) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93696104730989123407855654) (lf 846753702403866636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066907) (lf 738671708118220820) (lf 122610245066907) (lf 122610245066907)) (lf 8523849793)) (node (node (lf 88521357615255) (lf 7600869300864496861228) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 1130494776672829472) (lf 17114325179) (lf 17114325179)) (node (lf 6376071201) (lf 6493974574551758274586) (lf 6376071201) (lf 6376071201)) (lf 3244337)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 7010483411371519295630) (lf 8412643133699505373228) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 1130525562998865952) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 972862187813601306) (lf 1892579) (lf 1892579))) (node (node (lf 13624369291) (lf 3506547) (lf 13624369291) (lf 13624369291)) (node (lf 3959791659) (lf 1144040757645852726) (lf 3959791659) (lf 3959791659)) (node (lf 15906611397) (lf 1022424880303865918) (lf 15906611397) (lf 15906611397)) (node (lf 1663147) (lf 999890383050244134) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645083369476) (lf 954865384510095418) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174686381) (lf 9371927887421373104206) (lf 16174686381) (lf 16174686381)) (node (lf 972894631594852500) (lf 6936669404126758780942) (lf 972894631594852500) (lf 972894631594852500)) (lf 7852433461)) (node (node (lf 12684845205) (lf 8855211861385427648542) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559979) (lf 1022401787740766228) (lf 105016045559979) (lf 105016045559979)) (node (lf 2072797) (lf 6789122477532624715798) (lf 2072797) (lf 2072797)) (lf 3293449))) (node (node (node (lf 1155205) (lf 3227975) (lf 1155205) (lf 1155205)) (node (lf 12013887651) (lf 837768491032854580) (lf 12013887651) (lf 12013887651)) (node (lf 14295802051) (lf 1022418281623388198) (lf 14295802051) (lf 14295802051)) (node (lf 65427989127207) (lf 6789194540624220913696) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 9961376916589078724614) (lf 3506559) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 33538124849165) (lf 8043735281518988918842) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 138003205521488) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484269) (lf 8191201146618365050936) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 126452763508800) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 837768498751226002) (lf 9298239993616737894484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881943) (lf 792711605111881742) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 990879889287708812) (lf 963857187447767070) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 68723570860085) (lf 1044959918052671508) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 6789194535126662774806) (lf 52232909873183) (lf 52232909873183)) (lf 3277077))) (node (node (node (lf 598033) (lf 3490135) (lf 598033) (lf 598033)) (node (lf 8412526037914533249156) (lf 9298122882434240004148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1022435874480783408) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 8560136014899087638560) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731789) (lf 94567060209708) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486564) (lf 1080977167783411776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 7305586270103599759372) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7305793463174249873470) (lf 1974385) (lf 1974385))) (node (node (lf 14563877015) (lf 1144027564110495822) (lf 14563877015) (lf 14563877015)) (node (lf 103915996881045) (lf 9298240002412830916708) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 7305586274501646270484) (lf 14564368585) (lf 14564368585)) (lf 1139548160517701820)) (node (node (lf 17044242358287) (lf 9298122870339612098590) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356244535) (lf 972859989528608790) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144036915530088654) (lf 7305793441184017317910) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178789))) (node (node (node (lf 1384601) (lf 3424615) (lf 1384601) (lf 1384601)) (node (lf 3825541157) (lf 119852807749686) (lf 3825541157) (lf 3825541157)) (node (lf 15638012101) (lf 891816086956720188) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 8191147092427720228900) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 855780697633505422) (lf 1135032458745249856) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51133264076821) (lf 999876089399083020) (lf 51133264076821) (lf 51133264076821)) (node (lf 974899) (lf 1044957166320730192) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1144034161046044762) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558581) (lf 137998105182220) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029609626) (lf 846758099175309332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8389533761)) (node (node (lf 88521357582479) (lf 1135001672419295276) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356228145) (lf 846764697520144416) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241853521) (lf 7231844337501482516506) (lf 6241853521) (lf 6241853521)) (lf 3424565)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 8043735273822407524396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14161584323) (lf 1022418281489170468) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8191327230915257237530) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11611234443) (lf 927843783054721082) (lf 11611234443) (lf 11611234443)) (node (lf 120959836651660) (lf 124807723745348) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584194605) (lf 8191183127821809025072) (lf 7584194605) (lf 7584194605))) (node (node (lf 12147957909) (lf 1135009369739460666) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833297) (lf 9298239990318203011150) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 8191048001141289992206) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 14832607387) (lf 9297969747952281223198) (lf 14832607387) (lf 14832607387)) (node (lf 105015911276699) (lf 1022418280415428628) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604059) (lf 7305631311597431685142) (lf 8523604059) (lf 8523604059)) (lf 3244301))) (node (node (node (lf 122887) (lf 3440975) (lf 122887) (lf 122887)) (node (lf 55528357437477) (lf 981883680853590068) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670170696942895236) (lf 1022421580158320678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108608413863) (lf 8117360113933724549152) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731956875) (lf 86870344515614) (lf 9731956875) (lf 9731956875)) (node (lf 97318390292645) (lf 9298122885732774887482) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 127558583386192) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 855787288662622268) (lf 7449927759) (lf 7449927759))) (node (node (lf 1677910037) (lf 139646432968709) (lf 1677910037) (lf 1677910037)) (node (lf 31339638464533) (lf 9298140915524447191126) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 828740402130911246) (lf 122609976533143) (lf 122609976533143)) (lf 2056411)) (node (node (lf 990895282853150860) (lf 1080950779504230430) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 68723839311917) (lf 1022407285433204758) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418591) (lf 8117360108436166410262) (lf 69825364418591) (lf 69825364418591)) (lf 3211543))) (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 10846928731713944436742) (lf 9371981916323250487348) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973286983) (lf 1130506872911527992) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 8191210140623480274976) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436088337) (lf 1135001673023848492) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 1035944469373550656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 720652911562194956) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 990896377800818750) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416458905) (lf 1135023663256404052) (lf 12416458905) (lf 12416458905)) (node (lf 846776247694688404) (lf 9372026979807314968678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 104576584825608357357961290) (lf 6493947549655459119124) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8523604031)) (node (node (lf 52228882915343) (lf 9298185920734395400222) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823350956087) (lf 1022418280818081818) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915261587614) (lf 8117459187627968741398) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3162407))) (node (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 139646432968758) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 124807186874428) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 7010609514903689986084) (lf 1941731) (lf 1941731))) (node (node (lf 14161191059) (lf 1144013270459334708) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731336846) (lf 1144040757645852736) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 102762974726248130400632900) (lf 5682272792713718054926) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056419)) (node (node (lf 14698373275) (lf 1135033558861054054) (lf 14698373275) (lf 14698373275)) (node (lf 11511056563710483300376) (lf 1130491476929937422) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6241869909) (lf 8191327227616722354196) (lf 6241869909) (lf 6241869909)) (lf 3195139)) (node (node (lf 122606352326799) (lf 8043618180232095678508) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592289) (lf 1130507970812559392) (lf 4362592289) (lf 4362592289)) (node (lf 6241787937) (lf 8191075029336124031002) (lf 6241787937) (lf 6241787937)) (lf 3424567))))) (node (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 105014032031887) (lf 981879282807078956) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575921) (lf 124805307826208) (lf 4362575921) (lf 4362575921)) (node (lf 663585) (lf 8117360110635189665818) (lf 663585) (lf 663585))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 11879653541) (lf 1135024762163740726) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 990895278759051324) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 8117540260117842952228) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 116557158711350) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 9298113889528636407886) (lf 62125695672337) (lf 62125695672337)) (node (lf 117112149942421) (lf 7010438366023221690382) (lf 117112149942421) (lf 117112149942421)) (lf 1728691)) (node (node (lf 120409073868939) (lf 1144046255673950320) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064487963) (lf 1130506870092955662) (lf 33539064487963) (lf 33539064487963)) (node (lf 139103053766869) (lf 7010456384819777716246) (lf 139103053766869) (lf 139103053766869)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 88521290481808) (lf 8855464070661142249516) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 1130507971080994852) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 7010501426313609642016) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11610988683) (lf 3473789) (lf 11610988683) (lf 11610988683)) (node (lf 12550758539) (lf 1035930175722225722) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 124807857963078) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 990888681219424304) (lf 16980517101) (lf 16980517101))) (node (node (lf 30238650327059) (lf 116557292929088) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187619) (lf 8855419056655101018196) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 720654011073822734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1900728)) (node (node (lf 14832377997) (lf 1144001175226859550) (lf 14832377997) (lf 14832377997)) (node (lf 9224218816401005428890) (lf 1130507970007253012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604047) (lf 8560009908611962896406) (lf 8523604047) (lf 8523604047)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 8486430114392524308532) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 1044959919260631078) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 8117396142730743578656) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13892837519) (lf 963857190602063902) (lf 13892837519) (lf 13892837519)) (node (lf 97318390243469) (lf 8855473085556978401338) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998050958) (lf 6789041407241773760524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974511) (lf 990895278289190972) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 1026933973798649934) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447603) (lf 9298185953719744233562) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 8191210130727875624974) (lf 999917328870719638) (lf 999917328870719638)) (lf 8389369917)) (node (node (lf 52229017165851) (lf 9298086841542593069086) (lf 52229017165851) (lf 52229017165851)) (node (lf 12685107373) (lf 1130506870629826582) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 8191183113528157863958) (lf 140202699612367) (lf 140202699612367)) (lf 3490079))) (node (node (node (lf 1187973) (lf 3514795) (lf 1187973) (lf 1187973)) (node (lf 1035920284480454790) (lf 954865381221548086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 138001057972280) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 8117540257918819696672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 837768495663366196) (lf 10805715085) (lf 10805715085)) (node (lf 12819243151) (lf 1135024762163740736) (lf 12819243151) (lf 12819243151)) (node (lf 14698569923) (lf 792710505600253964) (lf 14698569923) (lf 14698569923)) (node (lf 132507124990128) (lf 8191345265104976052286) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029859659787) (lf 1144030862041055239) (lf 50029859659787) (lf 50029859659787)) (node (lf 31339772698647) (lf 1022405085738827788) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350227) (lf 720657309608706068) (lf 122610379350227) (lf 122610379350227)) (lf 140204511576254)) (node (node (lf 52231030431759) (lf 9372080983420424912926) (lf 52231030431759) (lf 52231030431759)) (node (lf 69823216672799) (lf 137999044706330) (lf 69823216672799) (lf 69823216672799)) (node (lf 6376103969) (lf 1044917583902015510) (lf 6376103969) (lf 6376103969)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 122606218043535) (lf 1135001672419377196) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543137) (lf 1130522264463933472) (lf 4362543137) (lf 4362543137)) (node (lf 811075) (lf 8191183115727181119514) (lf 811075) (lf 811075))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 15637815465) (lf 1080989262411497526) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1130525564877914172) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 7010609516003201613862) (lf 1859755) (lf 1859755))) (node (node (lf 46732801155093) (lf 102263507386426) (lf 46732801155093) (lf 46732801155093)) (node (lf 91882494649641645356941328) (lf 9371909873022863589454) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510330671253) (lf 8191029986742780477454) (lf 121510330671253) (lf 121510330671253)) (lf 8389566517)) (node (node (lf 12684894363) (lf 1144052852877934716) (lf 12684894363) (lf 12684894363)) (node (lf 94905178115550791936065562) (lf 1022438071222370318) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353243) (lf 8191048005539336503318) (lf 16980353243) (lf 16980353243)) (lf 3211529))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 11476967587) (lf 9372026947921477763116) (lf 11476967587) (lf 11476967587)) (node (lf 11953940559313576148996) (lf 137999715794980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070778040484) (lf 6494001599448057430048) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1417357) (lf 3408255) (lf 1417357) (lf 1417357)) (node (lf 33538393350181) (lf 8412643141396086767674) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232104534087) (lf 1022439174492110918) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941733) (lf 8560280138883256778800) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546404981246148614) (lf 119855827861568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 9298185950421209350228) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 8117306060842591354894) (lf 119311441748167) (lf 119311441748167)) (lf 2056315)) (node (node (lf 14832607381) (lf 9371783745845017919518) (lf 14832607381) (lf 14832607381)) (node (lf 35738222026797) (lf 137998642053140) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451415) (lf 6494001593950499291158) (lf 69825364451415) (lf 69825364451415)) (lf 3178773))) (node (node (node (lf 204805) (lf 3408215) (lf 204805) (lf 204805)) (node (lf 125906229502117) (lf 8412670159695316156468) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1022421580829409328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 7969840204539308245024) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731791) (lf 1144001175831429150) (lf 2214731791) (lf 2214731791)) (node (lf 103915460010125) (lf 9372080998813587701818) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 5903633720499123699724) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718415) (lf 8191327249606954909756) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893333) (lf 1144027563506122757) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 9372026973210245202010) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 5903633724897170210836) (lf 14564384981) (lf 14564384981)) (lf 139105000063164)) (node (node (lf 34636831121423) (lf 9298113863140357341214) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091053) (lf 1130512368188047382) (lf 16980091053) (lf 16980091053)) (node (lf 122609976598687) (lf 7231979443291280621590) (lf 122609976598687) (lf 122609976598687)) (lf 3277089))) (node (node (node (lf 1253521) (lf 3506533) (lf 1253521) (lf 1253521)) (node (lf 3825541159) (lf 113254932676662) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 1130507972691607612) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 6936723459416915230756) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 981883683739484212) (lf 1204243) (lf 1204243)) (node (lf 12819193999) (lf 1135026961187029056) (lf 12819193999) (lf 12819193999)) (node (lf 48933972369477) (lf 828739302619283468) (lf 48933972369477) (lf 48933972369477)) (node (lf 958547) (lf 999917870841004112) (lf 958547) (lf 958547))) (node (node (lf 10671579275) (lf 1026940570734198874) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 1022420478901846028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245001371) (lf 792714903646765076) (lf 122610245001371) (lf 122610245001371)) (lf 1040497)) (node (node (lf 88521357615247) (lf 9297969755648862617644) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866527) (lf 1022413883174158368) (lf 140200551866527) (lf 140200551866527)) (node (lf 778321) (lf 6789122479731647971354) (lf 778321) (lf 778321)) (lf 3260721)))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 8191075032088930599054) (lf 8486430109994477797420) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4765294659) (lf 1044959918857977888) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 990876586591518746) (lf 1859779) (lf 1859779))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417387) (lf 1135039055815114806) (lf 1417387) (lf 1417387)) (node (lf 14832672909) (lf 138001460625470) (lf 14832672909) (lf 14832672909)) (node (lf 9224444023323630321834) (lf 8191345251910836518950) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182981059645284720644) (lf 1026922978548154426) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16174686377) (lf 9298185947122674466894) (lf 16174686377) (lf 16174686377)) (node (lf 990909030104334484) (lf 7010456380421731205134) (lf 990909030104334484) (lf 990909030104334484)) (lf 8523800679)) (node (node (lf 14832328853) (lf 9297933719155262193694) (lf 14832328853) (lf 14832328853)) (node (lf 105016045559963) (lf 1022405086275698708) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 6936696430122569564182) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 1220741) (lf 3260743) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 7600896326860307644468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 846767996055027750) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 6936768493214165762080) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370651179753903570950) (lf 3539327) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 8855392020763685584954) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439695047) (lf 124809334456400) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941677) (lf 999900278654894136) (lf 1941677) (lf 1941677))) (node (node (lf 963857191877664902) (lf 131950455947328) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1482805) (lf 9372026969911710318676) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 8117360104038119899150) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 990895282853200020) (lf 981871586225684510) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 68723570860077) (lf 1022401787874983958) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451359) (lf 7010555464011580047382) (lf 69825364451359) (lf 69825364451359)) (lf 3293461))) (node (node (node (lf 335897) (lf 3539287) (lf 335897) (lf 335897)) (node (lf 8412526040113556504708) (lf 9298140896832749518900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1044959919931719728) (lf 1646665) (lf 1646665)) (node (lf 15638257893) (lf 855771895499833376) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 927836090298646572) (lf 3288473613) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 1135020364117164096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 6493974566855176880140) (lf 6107619411) (lf 6107619411)) (node (lf 7584161873) (lf 7969876249829001691198) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805780629) (lf 981901275925528660) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163571364) (lf 9372026978707803340900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564368537) (lf 675621313334919188) (lf 14564368537) (lf 14564368537)) (lf 2089087)) (node (node (lf 34636696870935) (lf 9371909846634584522782) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356244511) (lf 1044959918186889238) (lf 35738356244511) (lf 35738356244511)) (node (lf 1004422578034032798) (lf 882787995705966614) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3195173))) (node (node (node (lf 1646745) (lf 3457383) (lf 1646745) (lf 1646745)) (node (lf 7046766629) (lf 125351036977206) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1022425979681292348) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 6936804524210208047140) (lf 614443) (lf 614443))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731369638) (lf 1144039658134208576) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48933972254741) (lf 1044912086343876620) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 8191345279398627213400) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 1135032459349426276) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813353) (lf 1022435872064864268) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224362949183415074970) (lf 8191201126827155750932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1024065)) (node (node (lf 105014166282391) (lf 837764092986343468) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362592313) (lf 1022420480244023328) (lf 4362592313) (lf 4362592313)) (node (lf 761945) (lf 720660608143589402) (lf 761945) (lf 761945)) (lf 3473717)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 4362346527) (lf 9298113870836938735660) (lf 4362346527) (lf 4362346527)) (node (lf 13624729795) (lf 846766896543399972) (lf 13624729795) (lf 13624729795)) (node (lf 64328208785445) (lf 8191345245313766752282) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1206988890464952324) (lf 3375485) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1400995) (lf 954865381221597242) (lf 1400995) (lf 1400995)) (node (lf 129755929673868) (lf 1022435875822960708) (lf 129755929673868) (lf 129755929673868)) (node (lf 8389501029) (lf 846773492338098224) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295441557) (lf 1144016568860000314) (lf 14295441557) (lf 14295441557)) (node (lf 1080961228892078224) (lf 9372026966613175435342) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775720983) (lf 6493974567954688507918) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647)) (node (node (lf 10805747853) (lf 9371756724247253647390) (lf 10805747853) (lf 10805747853)) (node (lf 105015911211163) (lf 846758100450377748) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087583) (lf 720658409120333846) (lf 6376087583) (lf 6376087583)) (lf 3260685))) (node (node (node (lf 188423) (lf 3457359) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 1035926877187342388) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999238) (lf 8191147090228696973344) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113810124972175) (lf 86870344597534) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511147) (lf 9298140900131284402234) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 138004279394384) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 8117423179721670639676) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 139646903238720) (lf 2214797335) (lf 2214797335)) (node (lf 33538661720085) (lf 9371927891819419615318) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917878962176198) (lf 8191183109130111352846) (lf 999917878962176198) (lf 999917878962176198)) (lf 2056379)) (node (node (lf 1302559) (lf 1134993975837982750) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1022408384944848918) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 8191147084731138834454) (lf 69825364353055) (lf 69825364353055)) (lf 3227927))) (node (node (node (lf 1187975) (lf 3473755) (lf 1187975) (lf 1187975)) (node (lf 10847144904496058220550) (lf 9298239976024551850036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 1022421581366280248) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 972865486348484640) (lf 16175145189) (lf 16175145189))) (node (node (lf 5436219409) (lf 1135001673158066220) (lf 5436219409) (lf 5436219409)) (node (lf 12819243179) (lf 1080980466318344256) (lf 12819243179) (lf 12819243179)) (node (lf 14295916691) (lf 8191075021639542636556) (lf 14295916691) (lf 14295916691)) (node (lf 111225344864161882050265136) (lf 999903577189777470) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563942553) (lf 1135023662652096519) (lf 14563942553) (lf 14563942553)) (node (lf 846777897163456660) (lf 9372081023002843512934) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 104576584825608357357961242) (lf 7305604288900155785236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457101795695841518534718)) (node (node (lf 52231030431771) (lf 9371972897029367824414) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823350956063) (lf 846761398985261082) (lf 69823350956063) (lf 69823350956063)) (node (lf 9371950412022486253726) (lf 8191246163922941165590) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3211559))) (node (node (node (lf 1006739467) (lf 3359083) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 1135020364117164086) (lf 11342766245) (lf 11342766245)) (node (lf 1695947) (lf 138001326407740) (lf 1695947) (lf 1695947)) (node (lf 2056429) (lf 7969840206738331500580) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 102263507337270) (lf 10403111059) (lf 10403111059)) (node (lf 1071961176328683662) (lf 1135039055815114816) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632852) (lf 5903633721598635327502) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056403)) (node (node (lf 102815008776339) (lf 1135033558995271782) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 1130494775464869902) (lf 12416622761) (lf 12416622761)) (node (lf 8389369947) (lf 5903651740395191353366) (lf 8389369947) (lf 8389369947)) (lf 3227907)) (node (node (lf 122608365609119) (lf 9297996777246626889772) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222010417) (lf 1022424878290599968) (lf 35738222010417) (lf 35738222010417)) (node (lf 761889) (lf 738675006653104154) (lf 761889) (lf 761889)) (lf 3506487))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 122606218076303) (lf 1026915279751872556) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362575905) (lf 137999447359520) (lf 4362575905) (lf 4362575905)) (node (lf 1859683) (lf 8191147086930162090010) (lf 1859683) (lf 1859683))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 12416524453) (lf 1144031961552699446) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 1022438074309378108) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 8191345250811324891172) (lf 1958091) (lf 1958091))) (node (node (lf 7748434236364146507923) (lf 138547391594550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132547092496) (lf 8043744299713359953998) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510599237829) (lf 675618014800035854) (lf 121510599237829) (lf 121510599237829)) (lf 137454121795762)) (node (node (lf 8043618172539877081226) (lf 1144046255808168048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665770) (lf 1022424877082640398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853205) (lf 7305604289999667413014) (lf 14832853205) (lf 14832853205)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 9298185928430976794668) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 1022424878559035428) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 738678305187987488) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11611021453) (lf 3506557) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 1080966172667019322) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 138001997496390) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974509) (lf 999895880608383024) (lf 1974509) (lf 1974509))) (node (node (lf 47832447049751) (lf 117656670355520) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 9298140914424935563348) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 7969714093854136991758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1769656)) (node (node (lf 14832607393) (lf 837756396404949022) (lf 14832607393) (lf 14832607393)) (node (lf 9224227823600260169882) (lf 1022424877485293588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6375989279) (lf 6789140491931134230550) (lf 6375989279) (lf 6375989279)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 9298086853637220974644) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1022418282294476848) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498697) (lf 8191183119025716002848) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600770206283894702214) (lf 1134993976442454046) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304007577765) (lf 9298194943326812946490) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998018190) (lf 5903624713299868942348) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718439) (lf 999902477678149692) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 1035941173053407310) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740197) (lf 9371972930014716657754) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 972855590743834638) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 18144022421519) (lf 9371873817837565493278) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091067) (lf 1022421579084578838) (lf 16980091067) (lf 16980091067)) (node (lf 122610245034143) (lf 7010609507207108591638) (lf 122610245034143) (lf 122610245034143)) (lf 3178785))) (node (node (node (lf 1253509) (lf 3375461) (lf 1253509) (lf 1253509)) (node (lf 1384489) (lf 981886979388424246) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1044959920468590648) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 8191327234213792120864) (lf 893027) (lf 893027))) (node (node (lf 11879456909) (lf 98964972503092) (lf 11879456909) (lf 11879456909)) (node (lf 16040583345) (lf 1144031961552699456) (lf 16040583345) (lf 16040583345)) (node (lf 14698569875) (lf 7969786150348663422988) (lf 14698569875) (lf 14698569875)) (node (lf 132507124957360) (lf 8191345268403510935620) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 50031738740763) (lf 1135024762768031830) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 1022407284762116108) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 8191075026037589147668) (lf 122610379350171) (lf 122610379350171)) (lf 1148555359906676926)) (node (node (lf 86441664369572614550798358) (lf 6862999537914772619308) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11732696719620923899934) (lf 1022407286104293408) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6376071249) (lf 8191327228716233981974) (lf 6376071249) (lf 6376071249)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 122608365592727) (lf 1144008871808335916) (lf 122608365592727) (lf 122608365592727)) (node (lf 4362477601) (lf 1022438072430329888) (lf 4362477601) (lf 4362477601)) (node (lf 811043) (lf 8191201130125690634266) (lf 811043) (lf 811043))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 15637881001) (lf 1135032458745249846) (lf 15637881001) (lf 15637881001)) (node (lf 14832722117) (lf 1044938474623098940) (lf 14832722117) (lf 14832722117)) (node (lf 2056395) (lf 8191201136722760400934) (lf 2056395) (lf 2056395))) (node (node (lf 10182836929063844724740) (lf 102263641604154) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 8855419053356566134862) (lf 11879686313) (lf 11879686313)) (node (lf 990910679573217476) (lf 5903651735997144842254) (lf 990910679573217476) (lf 990910679573217476)) (lf 7852564565)) (node (node (lf 14832378011) (lf 6862963501421172195358) (lf 14832378011) (lf 14832378011)) (node (lf 94905178124557991190806554) (lf 1022439170734014478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810645) (lf 6051252714582900473878) (lf 1810645) (lf 1810645)) (lf 3227913))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 12013838499) (lf 9372080991117006307372) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 1022438072698765348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1062975421309026468) (lf 747685504442744864) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 9298086856935755857978) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1044959921408114758) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 8560289146082511536176) (lf 15906676909) (lf 15906676909))) (node (node (lf 711652314142883974) (lf 125353251864640) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 9371972926716181774420) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 8191093037137563779086) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 14832607373) (lf 927828389891932190) (lf 14832607373) (lf 14832607373)) (node (lf 68723839311931) (lf 1022435872601735188) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909938719) (lf 6936723451720333836310) (lf 52232909938719) (lf 52232909938719)) (lf 3195157))) (node (node (node (lf 204817) (lf 3424599) (lf 204817) (lf 204817)) (node (lf 6641602578041397330052) (lf 9298113875234985246772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1022424879364341808) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 8117414157129253093408) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288473615) (lf 837764097616855084) (lf 3288473615) (lf 3288473615)) (node (lf 130303739076749) (lf 954876376337989696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 6493929530858903093260) (lf 1728595) (lf 1728595)) (node (lf 2089199) (lf 8191345264005464424508) (lf 2089199) (lf 2089199))) (node (node (lf 10805780631) (lf 1144027563976278094) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447589) (lf 9372081016405773746266) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 6493929535256949604372) (lf 14564384969) (lf 14564384969)) (lf 139104999932092)) (node (node (lf 52229017165839) (lf 9371900839435329765406) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135011022429913260) (lf 124804636737558) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699579551) (lf 7969849206241004863510) (lf 140202699579551) (lf 140202699579551)) (lf 3359011))) (node (node (node (lf 1384593) (lf 3539301) (lf 1384593) (lf 1384593)) (node (lf 7046766631) (lf 116553870213174) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 882808887701962812) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 7969786163542802956324) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 981883683873701940) (lf 1543675923) (lf 1543675923)) (node (lf 12819161231) (lf 1144034160575987776) (lf 12819161231) (lf 12819161231)) (node (lf 51132995624981) (lf 846753701128798220) (lf 51132995624981) (lf 51132995624981)) (node (lf 958515) (lf 999920069864292432) (lf 958515) (lf 958515))) (node (node (lf 12550660251) (lf 1135026961791287386) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 1022424876948422668) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 8560081965106489327636) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1040449)) (node (node (lf 105014166282395) (lf 9371756731943835041836) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 1022418281220735008) (lf 17114325151) (lf 17114325151)) (node (lf 6376005665) (lf 6936696432321592819738) (lf 6376005665) (lf 6376005665)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104918) (lf 9298086849239174463532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 999883785980477466) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 1144046255204073526) (lf 11611234467) (lf 11611234467)) (node (lf 15906414733) (lf 1044959920871243838) (lf 15906414733) (lf 15906414733)) (node (lf 7584194661) (lf 6936804530807277813808) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147925139) (lf 1080966174210916410) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 9371972923417646891086) (lf 16174686353) (lf 16174686353)) (node (lf 990910679573102740) (lf 693632413309550606) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523800663)) (node (node (lf 12684845197) (lf 9371720695450234617886) (lf 12684845197) (lf 12684845197)) (node (lf 103916399648939) (lf 1130491477332590612) (lf 103916399648939) (lf 103916399648939)) (node (lf 6376087639) (lf 7010483406417541988374) (lf 6376087639) (lf 6376087639)) (lf 3178765))) (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 9297996781644673400884) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 1022420480646676518) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798918) (lf 7305703374689027883040) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961593089371192508422) (lf 138547391594503) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 90673421238059478307651596) (lf 9298113878533520130106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 124809468690512) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8191327247407931654200) (lf 7584211023) (lf 7584211023))) (node (node (lf 963857191810515078) (lf 138547391594560) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286629) (lf 9372081013107238862932) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 8191147080333092323342) (lf 122609976631495) (lf 122609976631495)) (lf 2072827)) (node (node (lf 990895282853200012) (lf 1026907583170478110) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 35738221977645) (lf 1022405086409916438) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364418639) (lf 792716003158392854) (lf 69825364418639) (lf 69825364418639)) (lf 3326229))) (node (node (node (lf 598041) (lf 3359067) (lf 598041) (lf 598041)) (node (lf 8412526040113757855876) (lf 9371972909123995729972) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4899528773) (lf 846777891659677752) (lf 4899528773) (lf 4899528773)) (node (lf 16175145191) (lf 7969849211738563002400) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957261) (lf 954857687928700972) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 1144027563506122816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 6789122472035066576908) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 8191246185913173721150) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416393365) (lf 981901276059746388) (lf 12416393365) (lf 12416393365)) (node (lf 846777897163571348) (lf 9372081021903331885156) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 977398781112287384) (lf 7969669061156398088212) (lf 977398781112287384) (lf 977398781112287384)) (lf 8523800687)) (node (node (lf 52228882915351) (lf 9298140884738121613342) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823350956091) (lf 1022405086678351898) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144036915530088606) (lf 7969876227838769135638) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227941))) (node (node (node (lf 1646761) (lf 3178857) (lf 1646761) (lf 1646761)) (node (lf 3825606697) (lf 131948912050230) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1130512370738184252) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7305739405685070168100) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403094675) (lf 1135006071204577332) (lf 10403094675) (lf 10403094675)) (node (lf 1071953479747289230) (lf 1080990361923141696) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 51132995510293) (lf 8191327223218675843084) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 8560289170271767347292) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 1135032459483644004) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813337) (lf 1022439170599796748) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 999880487445594132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 925761)) (node (node (lf 122606352326807) (lf 7600896322462261133356) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356162593) (lf 1130506871300915232) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241853473) (lf 7969714100451206758426) (lf 6241853473) (lf 6241853473)) (lf 3522869)))) (node (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 10625612834976808763408) (lf 9371900847131911159852) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 1022420480512458788) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 6493992592248802672672) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9731940491) (lf 3391869) (lf 9731940491) (lf 9731940491)) (node (lf 1532075) (lf 963872580610555962) (lf 1532075) (lf 1532075)) (node (lf 129757137682572) (lf 1022438074846249028) (lf 129757137682572) (lf 129757137682572)) (node (lf 7315693613) (lf 7969840213335401267248) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295670933) (lf 1144016568994218042) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 9372081009808703979598) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 6789122473134578204686) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575)) (node (node (lf 12684894357) (lf 837756396002263070) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 1022420479438716948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376054863) (lf 7969714098252183502870) (lf 6376054863) (lf 6376054863)) (lf 3293453))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 1080962874132135988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 1130512369261789222) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999206) (lf 8560081971703559094304) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13892722831) (lf 86870478815262) (lf 13892722831) (lf 13892722831)) (node (lf 103915460059301) (lf 9371927876426256826426) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998051014) (lf 1022439175700070488) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 8191210156016643063868) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410071) (lf 139646432968711) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 9298185951520720978006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917878962176150) (lf 846754800640425998) (lf 999917878962176150) (lf 999917878962176150)) (lf 2072701)) (node (node (lf 18144022454295) (lf 1144001175226941470) (lf 18144022454295) (lf 18144022454295)) (node (lf 11658900736126696718380) (lf 1022418280549646358) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 122610245099727) (lf 8560081966206000955414) (lf 122610245099727) (lf 122610245099727)) (lf 3277079))) (node (node (node (lf 1253511) (lf 3490139) (lf 1253511) (lf 1253511)) (node (lf 10847144912192706764806) (lf 9372026952319524274228) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416069) (lf 1022424879901212728) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 990879885126402080) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956877) (lf 1144008872278605868) (lf 9731956877) (lf 9731956877)) (node (lf 11879669903) (lf 1135023662652096576) (lf 11879669903) (lf 11879669903)) (node (lf 14698602707) (lf 8560009903114404757516) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990184) (lf 1044939574134571070) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14564139161) (lf 1135023663390621780) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 9372081028500401651824) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584825608357357895706) (lf 693635711844433940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140203773386943)) (node (node (lf 34636696838159) (lf 9298194927933650157598) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638576148511) (lf 1022420479841370138) (lf 34638576148511) (lf 34638576148511)) (node (lf 6376104025) (lf 972859988790345750) (lf 6376104025) (lf 6376104025)) (lf 3309863))) (node (node (node (lf 1812045835) (lf 3457387) (lf 1812045835) (lf 1812045835)) (node (lf 11879653543) (lf 1144027563506122806) (lf 11879653543) (lf 11879653543)) (node (lf 1663171) (lf 972880880249536572) (lf 1663171) (lf 1663171)) (node (lf 1941707) (lf 8117414159328276348964) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 8926003254) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 1144046255204073536) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 6493929531958414721038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2056371)) (node (node (lf 102815008776331) (lf 1144040758115811430) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416622745) (lf 1130504671069667342) (lf 12416622745) (lf 12416622745)) (node (lf 68725718605909) (lf 6493947550754970746902) (lf 68725718605909) (lf 68725718605909)) (lf 3260675)) (node (node (lf 87421577519247) (lf 9371783753541599313964) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222010401) (lf 1130511269347491872) (lf 35738222010401) (lf 35738222010401)) (node (lf 729169) (lf 6789194537325686030362) (lf 729169) (lf 729169)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p26491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4403c8f4107a20b94022897d0a82130c35c87150b6e30b44b44fe98e72263439e8acd0c320c5c1898b0100f228bc1bf83ad079e095c5308bad847a308215bd0030cc63fe439c8bad131a0adc2aa9012856f400c3318bad1ff21ce44c690111fd2195c2a382ff1fce0c5c03c8551056e2c02425c71b0a463dec31b42b78e722d745a1871b0e76175c2e98b4f166e134c2ca898d0e7a2b343478685018a130c21e844f082e148c24e884b012e02b44558a2f0fc20a4c1d6869f056d3fa639c873b169e1a3c34290150b32165c58f8b43097e13142a880e31e8130b63ae8fe912952c2e44d87988b6f16542db85ad0b6225a4585807901c613122dbc59512e22cec03c85b701c613145884bada006198c7fc873b0d1e1a1439e8c2d157a25c45d685950b4a16845888b3b098a15447b6c0e300f130b680186570e7a166c342868f0e5a3f9c30486431fda2eb45ffc76f15512eb68018ff90cc640445d6900d20092eb67fc8fe70c32400c3319011202a0b8433190110e42195c39d87390dfe1cf48069005202e175c2e990090976083c2278025082e404c09c8159062609441ac83cf175a1dbc3028b9797e22dec5dc8beb172e2ffc136803b01a20d94016845f1ed92eb637f835718fa31945e88c43185a2eb419e83651461405e2a89012a02b32e43028c12a0270c5c03c501182ba403e0748078a01b0f5c805c3e114f1402639d87390d1e1a1425f84c301c601e42a89007818a175a802cc950c0a2fea7f6c59b0086012448d897d09861ae438a890912960f8423c875d116222b444488a110ea21647de89690a9a3fb44af50038d0a1b7a800c98d0ede24e27ffc76f126d3ff63b4893c9fcf1a147f38ffb8cba1b7a7fcc6851fef198436f4ff58a9a174a7f9c6ff0d1e1a1439e805d01c60c6c26183cf089e0d6401282509fcf3f9c39c8ff18ed21dd457a48418f1e225442046918d221a147a780791fdf010c17e47d7912a1f5a79fc7391e7d3fb6269857b0ab53fae7c78fc49fd322c47e78fbc9fcf1ce45ab876f15e53f960af80788ea71cdc2c887529fc70e2c7ec85629fc3137c20f844a9fbf107c20b850e9e0f0f147834fdd86620cbc7c4487d8e721b3c43e4fdb8e660c9c0b38f170aba3f66408882310c13f5e39c86c70ec50dbe38f836e8b0b1cec2c24fd58e6e16443a54fd381d20892427c897109d3f4641188109f9f222443a4f778cee3ddc4064f758e6a0f847ba4fcd8e6a0c9c1ef83869f97112431e4fc99e4a22727e3c73507a63dd27e2c4d50b2e156a7e1c73502ce16742af4fc181c6031a7dfc68b0e0215d21b7c12706dd3ef621f86369f7710cc0134fb98d4a1d327dbc47d09313ed623980789f1b120426c85830ae93bfe39e8efd074a3bfc19783311f191f0644c87c09f671f343c8c79100b13bf639e869305460a9477e4801912a2002402c86310093ec626a85248f131e243f04faf8d4e1b7a7d6c87f0ced3eae36087609f171cf4382832f06623e2c2bb489f8e7a15c438283a68f0b1e1444f4fa9853e1a527d3c0c509893e9621c84989f273e4c4274fa18d6a3e827d1c299078a3e8605682d690af22ac42b41858e7a0a940c283a48e9f16443a74f9f878e1cf435885930ea13e7607e81369f3715242924f998b26127a7cbc4db09ba009a7cac73d07da1d9a7c9c897115d12162448485004d21f61f5876290bf1e2443e86768f0f1e1c42f4f91815a0b627c7c8a110b13e362468f8b8916009a7c4c48308fe009a791cf2310b13df67be88ae9f0f185430b80269f0b137c2e185769f071cf40b783a69f03031414f83e905f13dfe05784c29efb225c4394f7b90ea22244284f798cee21747bbc88910fd3dd619383869ee7134429145858b0a1d2a757c6db0daa3aba7b8c857115622727b7c6cb04c93db61bc805910061e4644187909ed7105c2264f69806e09f411582529ecf1ebc7b2c89b0f913d8e26f857081f7034c10f40f981f603e43834f6186520e7a7afc7050a793d7629587069e8b18ec2378f449eb708ac1284f5984fe09f41694f559eaa3d5c227841709313d5e23584989eab12d420e4f538e7a0a6434a4f5182be11d47a74f45808e3d127a7c047050201e27a6c6cf07e13d2e2b686949e930a5435a8f4789021a527a2c265004a113a7a1c5370e0d3d06024846f00f1398e36b86db1cc50b26164831c9e7f1cf41f84f3d8e721c1a79dc35b07013ce60c4818d06b53cde0ce81a306b51f5644d87d48023011c0084f3384fa3cca79ac15b04493cce023822b04c90046132801100f120be44c882e9e631cbc797855f0712215c3778789113a1d1a797c72f100e203c3c48787113a217c2ae855f0dda19a43a34f2d8e621c641f2875c8ccf199c3a3889d0f12201c44583870ce61be2333c6670cd61be41c38f2b911e225c4054f2980da155a793c4d10a92148a792c8ab100d3c8e3c288ac9df73bec2bb4f098c121c4434f8f089e431cdc35983cd0e992d6e5ad876f15ed3c7e308862a9e3b1cec24085749e371cdc3a74f1988e21c8a78bc167071d3c5609381e69e2710d40134f118e76137c2df84870add3c3e30884390c5d3c364568f0b91422022784c23d0c453c1e14c83a29e0b1ccc269857f0ab53c0e399816707153c0608f83569dff15d438283a49dfb15d477dc4e509ce009a20ec41d08a53be603680730639) (q (ReplayFast.packedGroup 6 0x1cd41498b910d723dda5c8c293075a3f1a5bec3c1123122de019803706260a5416a47af856a1e8e43488970fc51dae34486e48c8f39542ff8e5684773cac37c4029807218ac4ba8035006600dc3b587030d1a00a449b823b06b60b6447a88db076e08f460f423b8d1600cc01c81a7094100a63b587250c2625ec01c862b12ea22dc0338035006600a401b8069047630c45f38b671732192432380d3028201643c6889b0f5e24dc5dc8115066a0e0211dc76b0d061b84309897b0e0200e43158975116e019c032803500d201ac189893711b608ec0088b9116fa1e8c30d8c151772256c5e6c58f0a292ee6391806700d60adc275876f0aae262410e8873118d1e8e3098035006600a402d8013007201ac5b78bfd174e328c61e807d0282191c31a805919321e2c2268899094a1e8c05b4b919772186c60a8b9107f60b9464b4bb997fa2e1c1fd8b9785ca324a5c5cfe900b12dfe16f82e5074d2df60198039019a032c66c861b19bd2dce36087628f331d8c3cc4a6d8d7e18fa439c5cf1f551dae01c862b12ea019c032800f00b601a415b8fff13123eac36087230e4a1654370876307a224dc1f788c7044a08744838381025e1dac09389670b8215347ae896f12b60ca4269857b12323f6c189829311b52076792881c8ed700dc01c8da51b32186c6c7462b8c2218aa342c873112e20ea315c65d0c550ade15b86850ed61ce43ccc76f13111dae3ba86848e5b22244354685856e24dc39c8ffc856f3fe480186630d0a1b947f382b70ed62dec3968c070f32195c30c8b730eea2df43938a6d00f20c6c60387390e7a17e43b485ed18222b5c5558a0f18260ed42e68bf7035a3fca536cbf10dfe04e40a981590aaa2ee41898b7f06b209447ad802517d610ec1b28b97018a29b25bec72116f92dfe39e900b079e2fda5b9c72d0f32400c3318fe7056e1dac3ba8ff90d0a1b945bd8b7296f30f945314b73980e1cec39c868f0d0a1da42f685ff15ae304c60685d716f214c47bf472d8f323f9c80182b70ed61a1437286630c123fe439d87390d1e2dcc5bf840d0c0a1cb40de87690be22b5c65c85d70aa214c403c80e309851cb620687390e5a1da44df472d881a151c32b86430e761ce4396868f0d0a1da42fe85f115f62bbc56b8cb90b9a2b9c38d84d51716130c21e884b0a4619b47f5884c97171ce4108820d192a2f441b08a7a970b1ae431b4b738c0a2dca3c7c8950f1e0162420c84100b12dfe390860518c9250e43488971145242e0a880788f3312947fc90030cc61a143728fe7056e1dac5bd86570f3211444858c07128614c42f88cb892872dec4a14b738c0632ca485cff92006198c15b86850dca3f9c3b58799094a195c228860516e6242a5bdd01110e21c9a5b9c6fd0b2a12ac5bc87270a7e21c40a88b7296f340442a88b739eda2dea485c90b0e4e40442988c1292171c844388b7c8f333f9c80182b70ed61a1437286631ff2242c3cc872710e22dcc5bc8b7d8bfe30323dcc8990f712de6393860516e721c44a1ccb30c06301a3ccc6630e4240444a1855100f2032407380e316fe1e64254860516f51e66252873b0e72301c5b98b8b081a051c015807d095e32e42ec81bd0f31250e252873b0e72250c2e98c2d1971250e80884a50e761ce425386050ba6304a485cfe720060adc3b586850dca198c7fc8ca7121640443028c029217329c2ff8caa90e3056c807476b8d0a1b94384869d0cae190c30487390e5a1bf434780450086012426189430752242c3908541187e3df435d876b0e363ef443888ab10ce227430f8747084a25ae2bc8498911b228444686f88ed725ac3b5892892171a3c02186850092130c022873912162df45e88b79179a12a45c24b7d8d1e010c342804909862df461fc739170b254c3b5892096fb2e14023804316fe0d9462184a916f92dfe63284a916fd2e16024804718c20d9461f49438d1e010c34280490986011c0228943190631f462d8b85187231dc5e28365120712a44814c8399061ce439e900c92871ce439e87211286320c806c91f0ed6243a641c3af076a0c4c46949438dfa011402485410d1e010c34284c318fa320c5c28c77178a12a428f8942a01740244fa83b313d140261da83bd1465401644d87ae9fdb27bc1d989fe9fd32c2c3c64f7d8ed22602485c76912153d96077812a985b1ce46168c6d8b2e16642cd8b0c985b1cec39c8c25960e2fee59e859f16252c1e2d085a5160d2eb602c878f112a1fac18542b78d0a0adc3724ba582a604ba1bcc30b06f220043f547998136087c7b287989577010c02382f6955f2a641e98b0094b31c5438e8a9894a7225c3fd48b18e22202644b888f0df116de05682d4880f22643d142b7a006195c33186431fce3fe415b87271fd216dc1bf815b02ae0544189873d0d22186412b840710111a46348900b15511a461eb83db14d1101e39e83cf080e0b9434848098e7a0f3c5148af9158e202452c46918c121cb437e868f0d0a1cf44b48a170d2222c2203cbfb184a2e946368407067a29024b4c7150d7215044b4853e942f1c5435c84c5098625a62ca843d0eba3df431b48b18e7a0f3c55d8ae514a62884404c3ab17591a4638a86b90b421d7445888ad1112228443a88091f7a2abc56a8a1714fa0a4c1d68f748b6f198c32b87271fd2190c304873b0e5a1bf43478685062e) (ReplayFast.packedGroup 6 0xe2437b8731071619d4379866f0eba22b445088590ac50e1e39a8386871f1cd41c743898e6a0e221c6c73507191d1e39787468ebb1cc43ae455f8e66157a2b1c7330ac5156e399855a8abb1ccc2ae45618e661582310c6090c41188e3048622981b010c6064b858d522e125d2c04517492dce39c8b729c4b010c7e04a6d8c2629b243fc6a710fd37e635a8fa2856f1cdc15b4dcd80923f826d4c73d1e0d369639b8fb89b331ce47d54d8f808e3dba3a7c7370e9d34a60248f6a99bf1b447c04cd9808a3e72666c73b1f0932e639d8f6299671cf47b04cab84fa3d6a653c2831e8909960238264889f012422744538092114a226c0490899112e024844a88a30124228441d809210723b2c7390ec91d8e39c87628ec31ce43b047678e721d9a128c03704a115ce39d85728ae31cec2b843a78e7a0e9a2bbc73b0aed15be39d856e8aeb1cec2ba42358c2e08d2211c615084519063098640826301140984133808a04ca09bc045026d04d60228134818f010c0634121806a0482097c045025d18b6308862c8c7f184c31f463d8c2618f2127c037049d095e01b825684a700dc1294255806e095221dc03908750e7e39e839e87431cf41d043a38e7a0e8a1d2c73d074918be308862e8ea31cdc3a8474d8e6e1d323a5c7370e95301e3978c06992b1cec7c64019806e0062315c6a30c5522de35488b699071cec7df4c7d876a059c7978f028ef31de4005408f811e1a5263bc059021e40143c64c65889e185420f870698c31c1c0838c2c98871a3415282a30e0e138627084e3004d30fe61f8e4b0bfe393261fc6050c063b0a616c68d0d1602547c34c13982639042058e34982710342078e9698230dcc155823d1cee18d47354c0d811e031a603c7330e6a2af2601c6110c5a1c94143893697ef19743914bf18d3e08f415a4beb8d86184c32b8fca96a318243058b509773103471d4baf8aaa1c9a5c2c31b10fd2df6205840f1c8d25ee77b8e870c363b9a4bac54d0e4d25260a981510e4d24de391872502be0e02499c6c308fa1312497c4d90e0d23d657c843f15c90066030801904a5239e6a28edd09523b5a468cdf91b42074c694488f8aa61c8a43fc6c30dc920863618ff6900f34742058d1e8f131e24403481d8c12219c3f88621067e18e632184ed86e21c9202dc7090d3a182439788670fe22274311834309ee1d1a009c6131041004600982b7002213b447388ff0c72243402d8b731ff9016e19388b711a20ed414980390c5624bc384869d0e5e0f441c38807101622ac44b889d111e1d1c2bc80390c5624bc38486090e5e00d402d89330e3a1be426785150b02248a02dc61310fd004645b8013007218ac15b833509da24bc46883bd047a20741e78ffd006e307c0338065001e016c034806b16e621fc47f838107de004409788f4903b13b440e887d127923d673a8da906ca39b246dc7f50fcb22243f2487f8d8a195c31f82e10c8d21d623c8f0490d7103c625483d806a00dc5cf8c1f06763162410c65714d920763b480128f331dd449e46478cae1afc370461d911220f2278c0350066003c00681bb0362159c0c344ed8eea004a014c52d0e0d004e00987010e0600a432b897b0c8600e43158975006a00dc49b88b711b6241c38e82ab11ea0d6c1ac87210a26256c5be870f0d3e182439a8b91064e201c40588ab112e219c447861f0df213c42768bae855708f430e4013807218ac4ba88b711b61a7c36280130052195c0338065006600dc034806b056e24dc3cc881d11ea0aac48380110c8e246414983d317220eb473d88071156069c3f082b505fe0bd434984a0903b24dc46d86430c3a241a3ccc937116e236c36280390c5625d415b823d11ea0aac3cc4647853e0ca43238f60855700a432b897b007218ac4ba88b711b61a7c3628609056e18e415586e48ff70ccc3834647831a0e9a009c0390c5625d445b88db0d3e00a43218037056e24dc00989070c3a23d43238beb12320a4c1d683d31722389440388ab081e1f8415a46478d8a1b9401c862b12ea00a432188b711b624dc00989070c3a23d434f865712f6182415b82ab0c7300d401b832907820d6a30ec69f0c121c441db832106e61884256c33f06cf21ac44487f480271b1437280290cae25ec01c862b12ea22dc46d823d11ea241c38e89370d3e1b143218609006a00dc15b801306b20ca41b389190e6a0a4c5c8880d10222224411887510fe22d4155876313121ae43ae8b850cee165421e8477095a12fc4a442ab916e236c49b890712322e44406888910fe0a4c39a86c505ba1a5423b86770d7611f44a4401380ce01ac483869f12f6190c3048035001e016c009803906e21c841b382ab0e1e18744ad851309ae259c22781330c722ee44638127043a366231cced51da6147c6e6436787a20f6c3b189888557241c11e88f50d3e18243fd864705fe241c033800f00b60b745dc8695118e04bc23b82ab12320a4c1d68fcd103a1042155c71d006a00cc01b832910fa0d6c38389890752133c39886b90822208440f8889112e21d443f888f0c7219dc37c82ab06ce33323fdc71d0d3e182410e88c717721d8c4c487310d722fac48c83271722203440588111112225c41188750ff6223c45a8b8506da1be43ae843d0a42048c267854112cd2fae14f83c11ec12ee616e83e907de1a5448c898908ee))) (q (q (ReplayFast.packedGroup 6 0x47c837c35706b641b61438250a0d70c841b9833ea0d303a479a4fb580723ed2833ca41141a0ec45545065946e0eb44f65063876e0eac4fe5061818a0fc2591c5810afa2c8a761cecd1d8617bc726505f810202d2805c107004d24be235892e93cf089c11f4883858a0942378d00b11060ebc1dc89e6864b1bc42c6832520bb1dbc3b48afc864b1bc42c6887d20b508e619282390685416e80f8afea0b3099417b505789a213f25a6c14f02691bc6378887d169a2baa82ac10f200a1eea829c1d31a4541461909020969b1dbc5a64f058e163c12827c79d0f65411e19183ab07111bc62c986f0956b03f409846f1a08e15e455a904f20a22b240b383d51f86157433a866d08f21bc437b84d5071e2c6c5a08fd10b9622d43ae8b5ea0a3411c827887d0ede2d7a55ad0470ede163c55a502f824e0db255ad047156a407e3ba8b5e956b411c43e8ab502ce2d4e3ba8ac8956b411c2bc8a7707b22d4c599902f15692d4e8238a7707b221847e8885d0e5a216c399857909a6413c5648b91203e0c9c44986cf14560e241488763015a1ad41d483ab108a0b5c52e8237049a0b845a9870f0c424084321863f16b1413e3ba9046a05f0ebc81750478b262bf4823876915fd413636484490c79412e11e87110c41412633a838ea08f164c43e8aa702ce15e4824855d0b1e411a824ca7715fa21f4553857907be0c9c0b39015076628fc1d488951416217442d88610e5a3f4444382910cd61b3c3b1858f15fa1ccc56e870b09a61ad4056884520420b5c11b824d15ee0b84578863f0c861882823c4d315b9411614a82d6a0870a5417c5041852a1a5281fc0d3013940f60b3838ca07708f419f503989a6157281bc24d06b540d61e083291f8940ce1b8872687430f041d050318652310c6594801824e08740f347eb8fd620041bd502f864e4052816c6710ab5408e38686a1204540ae35e8f2ca05309341ae4529824e10fc2945027829a04ba812c24d0c59408e1de8746a043182c38e880887430ca41d0449389261a5280fc6690cd60f7c1938167071e3f647e1501d85260ed47e64fb39f66087a1b7c32706dd406e305871d1ef93e467c885249f37049c38f84d11f35406634982d69f63049c38f8fb0a02f0c9c1c450159e5e0e22809c1530269403e23e85d4a01b19e43b150098d9e1d8a801c11f0a21143e219850e9ffb0ca41ab4f65878a3d927fcc14f025d3fce356843a9fd712047dd4fe985260c8c1c64fe78d660f343a84fe3875a0a4c1c54fe18da21a527edc39507e13f2e240858b0ae93f1e19487069f8b0a7c1d24841908213327e0c15b00f13efe32a8e969f7b1b1c3b04fbb8d6a02b424f4fb98e2620227c9cf930a493eb632187229f571e1c2ae4eff82f63bfa7d2c6cb0c793e8e20b844a9f3b047c1958fbb0a293e3632c8f8d0e453e4642986f89f1b1b1c23684750c793e1626b850e9f031aac3a54f7f8b1a3c6a7bec7870df13dde23a87269edf03f47b6c151025d3dae14786649ecb0a641d24f6387820e927b0c3c71e353d6e14583809eab1e343ef825a9e8b148c427885a90230a7c1cf46f387c620443794a7794ee3cae73b8a949e2f135c21c858f0a1d3c1e7b887469e0b1a843a34efb8d5a3e9277bc6b10e953b9e0458e249dab022c0634ed38a8e1caa2c1c58309b215ba53bc77514ed21b63678760909321244364e978d5a10e478f45898d6216243a54e878d623f5273dc5931e3539de3588e758b261d2a736c28504ad39ae14686649c83134c71ac4790ab531f627d884710b50c363c687ef06192dfe26f856e942f1a743a349698d9a1d8241dc83b109e148a260c687098124be20b844e91571e1c2ad48a18c861c9240ec7111039226e398896891331cc450b48978e6a3f8a333c72f0ccd22561498c7c9097182c425489387be3f6a448c73b1df5222e38d8fbc911301247aa48878e6a3c5a441c3bb2011220639d892e90f71cf45bf4873807a3d92438c73910e521a6145887090cb1ccc7e248458d6a3e42164c0e705910e2e39a838a8c3f182430f410f805a043a31bc60b0c6d09060178240847f00bc11f4431806210c2216c031085910ae018842a885f00c421740998056026204dc02b01350276015809c825b00f4096412b807a04aa094c03d025102ce01d80b2816f00ec05b40b5807602d205cc03b0171097601f825c84b700fc12d4115805a0452121c02f0485097e01f825e822700b40894111805a0442221c041088511160208444888301042204835914221123cac8ab0f291e4e45587928eff220c3bf479d91061e723f6c8830fd91ea644187a89067220c41a477d912a1df2414c89510511ef644a87bc8f6322543d84823912a20ca3ffc8230ffd1fde41187f690a72194429484990ca21223e2c8650f89218e4448fac90b322244434229912e08a23f9c8970fe5211e44b8846905b225c434481b903620b241cc81b1071209e431887a9033218c40c481790c6205a3f7c8630fdd1f7e43187de8fb3218c3ec477b91361dea3edc89b104d1de644c87788fa322643ed46f991261be23e7c8910df11e5644586f88cef220433b42298fa208a23c9c7cf045101663ca80588f1b1e4c02c478b8f1a01623c1c78b00b1002e3c1800a8eff1dfc00547818f02002a3bec77d00151dee3bd800a9023204441188b50eb91bce2da83e302ce) (ReplayFast.packedGroup 6 0xade33e82b69a5311ac6944cab806e32aa8f4c6d1018a0bf28f3c29307c20e1a049c1030126061a69ec1c7039634f28e1c32d238547967c48fdd02e60e92822c3132089478e111822100f143a6126884521d20a6c14b8027065a045c1ad51e18902162c2b951df9fb20e327f2c28b1fc9477614282c50639476e142824e8a371b4483a44a78a36129c22051d99e3e09428ebc07700e21b1418e51d58cfe13128e9c6d1098547463148252a39f1ecc3ce809aa39b19e434482d2a397195431651c98126024434a45058a0a1c1a8e3c29d004d47161768694a3870cac01351c1814a009a8dfc6c308fa1a9c34a4fc78e7a3f1a8dec6cf07de1d8a242c32b065a12127a9cf651ea646ee0bb81731f0d0bee353847d05d224ca179c2fb0d120bca7f9cff3093d126e24d849f0d5a43c28dcc6150c2210ea8dbc0e11da946d626f85c10add46ce2e18b7ea36307bc0fe8572a2f7117c20a84a722f5422e09d908aa35f2c2c8c851ad8f1e1e9c059507f889641fc22751a980fa46a2787c6ad1e1d46ae1418724a353032c04d42c185821a528c7c4a7231d469e2318790a34b089c12d51a388da01e28b5c08122d520160ec916a85b720e402c42d1900a0dea082c2d10d020b6a081c105020546860ae9162a33f11148b0842ea33b11cc21d519b88de113a8ccc15f23293d9e0878f67043d465e0fd8224a32b11c42ab519383ee04d28c8c07f0135463e22c8440a31b161c8c5c4d90ae946260ae80e10449461e0ae8224a30b0a041c04ab583d62ad28c1c1f1044946060de8224a2ff197435186e0a2fb11b4225517b8a4211028bcc2891e8145de07a8132a2eb13642b848cd919a232c03c516f8f620452843c00f002e01e21a3c3470e0d10ae101916e80132c2c84340038012000c215809aa2e701b4037834507014576080915ca2e304841a48706a0ff1b2431f4089828241fa043c08701121a528b7c53322c945b607787b1021e0cd419950ed8956073c05a508d88e6423213ec27d21d945ae25480b4a2d3074c059507d805a41f28b3c07d0131446e354911aa2cb054c55a51638066039403c51618fb620c225ec5cb12d112de25b84bd0d290ba616f82e90d29457e078833b021d45760a985330261456e0128021087601d4090515981fa2e928abc4bb08953ca60388f28a2ab12ec76a451389ae15342895153810202ca8a8d1511896102462c515187fe100c623514f81163e1a8a6c0c10129452e1ef89be973744cc60d8c59067a2e6a7accf5904c9452619c8143021d451e09d80ef025145168978ca308be32ea8a1c33d13cd45063d98110a27f00dc01982d8a27b034c89dc07f013144e6308861720e544de06e80cf171144d60fd82fca26744cc5cf8337173144ce19c833b183d44c6018802f184d44be23384631935421e8029086a25b0d44881478d8db21e32885c46d22151efe3df812aa257101c059512988b21e2a881c6110c2e440a893cf250fe1449630d8bfca24702f4262510fa212443a890c6750ac1447e30886170512094a88bd11717f944762cb84d50ab9446e18d86e4a233184430a8e870875445e3028c9aa22b181465d51138c0a30aa888c6110c2a141c21d510f980a17fc605510d8c22184c7b58e6b2201442e30986150a62113a884c6030c0a32c287dc03521f52ece6188bb30676319a883c6110c26018c0308664a20b32ec36d8c54a2070a1c1295101a2022fbc2058beca20310342078c46a1ff0c4c37050fd851e0e0287dc0f7010a3e1a87cc6110c2601d40398664a1ef21847e88388a1eb05e40ba8026a1e708c4199508382a6420a878c417087543be1408264a1db08ac12750eb865e0a8c1cf50e98d5a10d431750e78d6a0b62872c0e709393e2e35380e5093d086e0228043043522463828f8a854b1a4c15182a51121438e0938de8a1c312042b750df8d7e195c36f50dd8412176286dc513092a144286cc64305551ba61e1874c8dcf1ba433c86e69117182c44550d78e0a15942b58efd074d43560938da29f1715dc2468f8aa1a7112429e50d181aa0c1c04c8b0b0fd1433e18182b4a19b187425846eb82460db2292c6ef0dd61bb4529884f06da14941b885470e4d212e21f884aa1970a4c1c350c988721ab431783530a29431e196811706ad43163568498a1870b6c16b82450536009a860c4d90b0e400a85fc4390a2942f60bd90bb89be3f2a812c6af204940c639e9030a17304045d250b7a16e286c2be8a1ca16f15ec2c08a22a16b198c0088078a1670cec11f50b182a242be0998101820203fc38350ad88fa1b4482050ab88821eae41c87aaa15300840f98ff8a14f19e4343849ca14b190433244a3894619fc24d50a3865e0a8c1d24805900a1ed2850c02b01ae1e0a83ed07d0f151f4e3408693093d131e0ad80e11f69130626084c68f1b1e343f783088f43423c3e9442b8856206c3d05093a126044284fc46f08a142762408582a1371b3c84cc3ef0ecd425e33c8687093d42562c78510a0831ad4820509390361eda848c5030e0d1f3e7e787cea11f1f4412e508d8c5210ea081c1030e0d422e0778110a11308bc1295087821e42160018098a10714d40995081845a094283fc0f1022141f680281108fb31f643da507780fa41da83dcb0b0f4941e603e80b6a0ef02d43d28b0b013541d604180df018d41ce1428252a0e3)) (q (ReplayFast.packedGroup 6 0x3d1e39d8f46900b020440240cf819e45a27f5c58b1fd54b5e3539254a0971a7c82544c78086131a256c69f209608f425652d58d4e1b827f3c5911fcd4b4e269857f22414b4626f90e0a54b1a8495252cf876228ba7d9c7611e9a1d92265c4cb1f6549161ef838e8d571aac9224d439cae071c6a14101820204ba966c857248544861ef9120a597166c5a55029823e40a2824cf0b1f1e4122964c7b1211544d60fe9134a1ff1aa436290fea58f1b1437052c58d86130a961c58722e941268248562a5831a1c2504f2388e214522d8d2b30b623c8a95fc4250a294ae695c8a40a57b34a42a04b3b8b762cea95dcfd1116a203c3c384d50b5a1d743368562a5730f2450652b78d260bda3d0c2270f4209027eac6a51fa94ad61e58a3e9f5f1b0c7d752b38d7a16c43ae52b1852a0bda957c6cb0c7d0b1e15d82c70d294ab607b91faa557028c241849ea5531ab47c48027086a126293dd27b1f29487e193838ea2430c9c39981670dd2487c89052a78d521b827e4cfc9070d4a961da901d1f933f243a3529d8b5e4a728aac29722a94a8e3f9833ea543105c8e9502d91462274404885720594a7e08081368dd70dc43755121a2420e3a94ec3df064e1cd426981670dd2158c94dc6750ce208ec44346e987be0c9c0b3921a87870f0c65986810dd119de34f8676a5331e8c5f84367847a412c1b38342a52f43c424c512786460a4c11e838d224e0d0a7bfc3c71efd4a561e58750a5273c94433528f8d8a1cec353925a9e07059c2bf8f03101e3f443c388a9251d4a463b187650d9a1752947c7470cd213a2870c58b21c13c7e3518f1ea51b1aa416a528b886a108a944c179091a15da943cf2520794a160da81bb010a061a940d1bd250149ee343927aa50717046cc5281a4d23d347ca48558d4a1d2a3ffc36d0ffe215293fc58d236949f62b7819b0aed49ee26f85c10aed46d68da86871f2949e601b803506b5405e0a6901685e7031417952778b623902339c7351e1619ca93ac0c5126549ce39d86c51e913c8e7918e34a4e341041e74fa98d8a3ea28f5c6c523d549be2378542a4db0bec43f526b8e721b3c7d452698b821d92933c7390d9e3d22932c5c512d1498e358912a9f2b17043b046738ce622322e7c5cf1f2949862e4925f82e2478292ec3d50715496e240858b238f3f2c64184e509ce471c34a52118d4e484292ccfd92071495e19483c11021495623e849ca4a70c4c928c2951f41225e23c816707aa16cc44b524f88fa3eea926c3c906520a647a98845048a47923efc0ef02761f7a698c1c71a61492e14a884490230fac40852438af6490a924c6c70c79491e36790998b9e4262922c039006e18ba921c5991c81410e05381ba9ebf0a548218f5f20ea08ac16a52418902127a91fc17b2069218e30586bb08f2218a91ec6fd0e0246fa91dc68b0e0d199e193870b0ccd310e1948c431ec51bd68e187068ce719cc37a83868ccf13443335239806600d40d952378afe40e2274c57f09d13d8e1948f62a05f1c7c81743a387d20e8a91ac23720d5199e38f8666a467011c0248640a4631a4c16a52198b66390282ac4d324311f7e82a812889ff00b401884fe8f031f7c3c050479fb2411a3fdc023004a1fea8e3c2a1238d21264248622a45f1cd41938b910e3e08ea916c52310a6203a915c3c9015a1f4c7d052298c161aec431522789be1c1a912c6750715488e33a838ca44310ec251521f901615843388808a43b1b1c31f521b8e6a216c43088091fa219cc1c7521988f2158290bc67f0d260b6290ad075036d484e14e82630469484623e849ea41f008c0c3520d8206061a905c9ab075a26527a3c6a71e8d38ee71d8d35038e36ea904ce3d1bd6075c6c85207848a0b6269ecd211b2a07847284d1f9a3e372c0e78d029a3f072c0e38d409a0334047238d9303c2347a680cd3d1b8a073c6804ded9bda391c0eb8d92a40b134c2d984790ac5480e0e78cfe854b0a9444883a48923124424b8694a4031e5443351ff8cf21a1c24c51fd88e210ea789c6ad1e3e3c4c31651fb82b2048244fc28d063913a62698560884310842744573913e1a4c2b94f5f85ea389417e4ba59ebe2e942a251f98e66134c4464f1384923c4a7d3c6d11f4d47de14f83e9074d47d635486e494cb29941eb83d31505299655c83db14c9405e07a81308c430c9c0b384d50476405a0c2c69d0e1218820c1c329030a060c26f8f871f8d47ce8f890f50ae215cc273848d004d47c6272848b0add47be8518f6504a11e261d5869723da1e2486551ed847a0a4c86751eb852a1aa434a50e788de112a839c6b521ce41cc16b50cb86460ec4865516d827645b285ac661216945c630987069137182c44d48998c162262049c68f0125055e0ab9170a163184c8584c438e7a310a632c04918c943a61e490e8900b03444025169810245a2379c5b50de5479e19391e6894f116c253515f8286457a8b5c0d122d543b606890eca2cf03448b3514384d2450a8eec141022141de0659076898f0a3c26350b384e642ca82ec76d20b90c962ca83248453183c11447938c1e1e4a8e8c0e723b9455614491d0a2570f2c3a649e784d2279a83cc20722a9222e35d888aa057032c83c4883850a220a2dec5bd205521ce09d887285930a2c16447e7819e0c2c89587e6a1e311ac878511188e244427d1c46b1f45) (ReplayFast.packedGroup 6 0x82c8a8888318594ea68138c54a74f184c4bf8981075a4c7c552537186e6446611e8c1a9e3307e48804c5597860d9461b48a18a7a22825aac07500ee0e0229ecc5516aa44645aa853d1e3131066528cbb0c6a31029a7c20905f9315662a8c14a3ab118c2348c9ca24b184c30b90eea0b7113464c501f82fa47da5aacb5518ab14f433d86830dbd2d5630b861116aa0a1c1288f21182b416c8ea937096ab407c5aa8c15051614f433d877518aa2d7a80fcb550eee305262ad12b126d3056145853d15fe24dc33d877122562c025aac53d0c22184c5aa8af515f62bfc322910496ab14f460a840f0c221ddc5aa817f203e19ec60cc74d034e1d2a60ac61118aa30649a7417fa24a30520bec17d02fd4e6e08b80c11f0d05fe0bf8f86a7231a34381867b074a06449cd536196aa4d8452f531f8d1a1c0c9c84cbf87a624725fdc209074915de341867b062e1b9229ec7210c26185c14782650d061a3465f82f505fa038c29e8f35221d14f6341868d05fa1c0438191e9263e443c89a81ed0aee14f45fd508782a2421c7b653a583f23cd265fccbf0e420a3c33d910f271a056c07493a5070132fe39086130c2e0a3c13286830d161c04346870326da443c79a91351f4e4e9c0f7857717f72fec65b85ff197d4e9e390910f0e0207f40fa853ea74b44ac85a894125271dd44c651d58eea4752629d04b2526432a5f3cc5317cd4e8e46f88e126953e66345867b1f314e86308861726c53fb67f683bd076a28e28e0c941006a1a3438186170c2a43ec1d28aab076a283c08b91c0a73f00cc346870321f60e949ce80a1022e3e1a7a9c6830d161c0c33d8a3911f63d4c4f7539d875e0eec4ff4c53881e180c6294bed916e237a5f3cb6517da0abc5f3539b85b2238446f91baa7331c0434687030cf6185c30a82d5035202840cb900aa72f290c49e86830d161c0c33d9169077a2aac7a98a0ea72b1c0c1e7819f06b14e4e5178acd075a2c029c8d1bb07494e3e0378073044933060a7935e984733042f88c0e96d3311c60d82af16d12e8e6118c5d06762e8a9c6c6830cf61b929c5c60518f54e26949861e8abf11e42af4c199832186c62753878c26185429a844e92d71a2c33d896aa70b46ec1d353838eea2502892d12517cd4e0633d874ca6ff08f451753358d1619ec99a50a588ea4292641c6170c2a320a9bec32307660cfa9bdc67b034606943a85379923a237c47c83ad06064d729bbc06b00c61c0438186fb0342063c6305375847a283a9b9c1a509314dc63b88b00a6df1c0438186fb03ea07bc630536d8c22184c9b5c07100de199298fc6130c2a4c7a641d0f519054da60c783a4a6cf11c48dc53658c22184c57a864515f545468a88bf517de0ff45f642c38c22185c1619363850a09429b0c23d14594d7e0fa8224a6bb0c8c3888293047a2fc446d833ea6b71c9c23a8e6aa29f03f48a753598c22184c1418c4c9eef11d43324c4d9eee19925fccc5d189a10245fc4eeba6b218143018eeaa6b339942ff8e5ea6af0c5c963527995c21dcc59a5031a4f240c29aac141043d4d4e3b48aeca6a31da456f534f8eee2d528eac77716bd472e33c91d48d5f1abc8e5534d8a9a1c8a9a5c6610cc601e29a4c4df26754d1e361804900864d1623e84c2a687164c7c04917922e246c3ba890e922f4d0448b8777121d4d062c98854a67f1b1c919533d8cae18f28bcc03722f14cee02280490a894aee3ba8aa6924b26ec3ba89e29247248c4928078a04f03d481351a38092468a912c47d082e130a1bcc27706f13cc69128f3086df0f7c1b7523b9b22102c6c9466f838235122b7c4d90b0e15ba1c7c5ad09aa4aec824838f115a19bc3ae45858d4a161237ac73b0d16123437a45778e7648ec2bb53398e2a1d7299bc56b0ec13ee62698fb88abf16cc2af533581461282999c8a526631cb482546778c121cd41498676a5a31704968532f85120942151c32f05460e9a996c085004d4cae8519070a44f1cec9135329806e00d41ac532782de3d8a5fdcc6d17f54c9669381df1b3d4c8e23e84be8def059c81e86f70ab9158e26a81670ac54c861da8a0ea63f11bc22650458d52411298ec499035e12728dbc1ed236d2c4e2d38b12a52f1a9c23e80c5252e474a98dc2b901aa0ad298cc2730309415e2a49056a36712042c591b2a62f16cc98ac8750afe3c1a94ec71f25394c4e038807504494c4638c875ca61f15ec81c530d82e23f2a7bac6a9239a1b9211dc731064e08ec7ba530b89a215247c8c735064e049c38f8f90a6130c9c81053078d8a3d1a562c6a71f512a965628aa4a60b19743734ac58b262b143a553038d823fea788c58b1e214c06236844e8adf121c2e2856e9ff71a8c7fd52ff8a9a1752906d1c924194bf6074831ca5f7413c84552f9803604c297bc08b030d4bd62e48d98958b1a9456252f38ba225a2563c17119292a96563877515494bc61198332a5df0c84389888ca5db135c2a6853e958b2b143bb8aa4a00f12fc80384c2a5d701f405952e987f6181476e52e788e200e402180e31fc94b96073831c87470a7c0b783a2a5c71a9c8fb87031fba3ea2970c11f06b54a8e81183bd047a4a8c45152df95f6413457352dd8782047c7fe4fe1853e3f8296dc4d50b5638d23a7c3cb0e9d4b66077907ca2d30ecc1d78a428f4309a43d04fa98e7a3ea27a4c73b1e91)))) (q (q (ReplayFast.packedGroup 6 0x14f4381835926520d4c00c83d10d061a3417a82fd00862f5443d81171f0e03041e1914b15550f0e1ec83d3135905f61a9801907a214f4341868d0e06184430b8f2102fa23ec1e983c3265225043928121265e0bd417e8359113e038c2bb43c38c2e3c84308825500320d4c0be88fb07a620f20becf2106a600641e8853d0e06184430b83c304aa247c1ec817d174613bc4ce491f8c2e3c84308801907a20f0c12a8353107b14f43f387250c8620f247dc01911f60fd455548fb86a600641e8853d0d061a3455583d907f60fe44d68bef188e207417e8c3303e60da45df48e193fe1844561853d0c2e095488c8a3882fb1a34381801907a20e9c1a9853d07b223ec9b888e1132e237c0be48fb8c2225e427789dc907b306c618835f0242305a2bbc7250e4e05649a5435391f60d4c54c4019803215dc47d8a988aef00641a9c77514f5006641e835311f600644a0896b107a23ec4a0835300320b0c29e87030cf62ed439287270aee0c4c85a891f079d20f61a98019058623ec29e87030cf62ed441e87250aee0c4c1e7835902364a4c85a483d86a623ec5da853d0e4a1984146867b002220742778775131a27945bd821d107a2fba4b5cbb50cf6004427785770a7a1c94330828d0e4e1a2c38087030df61844309861516f642d44a48baf02b215448ce896b233646ec43d8c6123a606bc2ed8c22976b14f44bfc6110c264d6c392481d8c26185c13f826489df2ed402386830d1a0fa47f78bb486a714f4341868d11422f0c40e83f106a62da44bf43538d061a341a98b6905ed0d4e00c881d0e0614f42778ba314860d4c4508bc307e21a343418abb273520762778019103a0f04521481d8eea20725dac703203d2e8e99488f886a714f4381835306b12da60908bb486a71a343418abb0e021c0c30986170c2a0d4a40ec8fb09de29844c4868d0d062aec00c87010e06184c30b8615078220741a9cf3306a60bdc17a83f10182082c102900a903b006447d84ef14c20f041e48b0113121a343418abb0a7a1c0c1ac93950352064c08b8bf9185a3e1c06083f089df23ec00c853d0c22185c19a8ba309de2d5c5808acd078a09549b88a2e89df2ed45d180190c862f0c346868302420bdc19a911f0c861c343978321075214f430386110c261c9c5ed83e9078a2da457d8af5141e1f9c38e869d209612b41b38c17103a20b41b2879511462eec3a38153026a13bc2a68ae096d314f43938335223e0dcc88081a301c205743b98b69274628b25edc53d07e23c645554bd5806a185c30a808b01ee009a5e1c6830d1a0bd40908c96977b059c2ce857d20292e8e1c183350d1a1a0c55d88fb003214f433d8613079e2f545e1837315f624f45de82d5273206a45d98ba302420fc410582f6977b1a0c34686110c26185c30a8f33223e094c17b82f5188a01dc83083f106ca11341058bbc97ab190c47d86830cf61b8460a4bc38d1a1a0c55d853d0cf6317463383f1223e048416a82f70066082c9cc4b8385263f224c0cf25103925fe78c82f6923f05641ac489fa6da227a47dc67b1ce920f63939101221a2fa418b934b06ca054c5db41218c26185c1418264803325fc00c812118d51f9e521937515e9048629e8c5902421f9c47d883d263d23ee29e88fb18b2048447c931e91f71c0c34683a518b20484309932906aa0d5c0be8f3327511f9e29e8c5902421c0c47d8bc3123e1f9c9948357204e03d40de81f504163e1c5fa8b8300f6051c3a9c0cd0ea602ca3f3c7e711f62f0c521891f8a7a31641f881f5081a2fd247dc53d18b2184c30b8365186e46ac13247e78a7a316409086130c2e0dcc1ba8377123e30dc13282ef05c23ccc03982831706312c60f8b9b192223ec5e187e717be43ec5b682af00fa43423f3c08103a64d943f348fb81ea23ea48fc53d18b20ddc1b983350c22185c1b28bc3123e23ec039814d04a644ca48fc3350a7a3164308861701ea44cc88f8253192201dc31a8c75270e1ca247dc12f037a08040fa820b17be2fd45c180cd22a61d4e20387c7043d0486022804718a9006629e86110cf626045ea801700be006447d8b9b02421d4c4c683bd07664e4448f4bd593022f525eccfed159a4b3c5304bd597aa3c845ec893d1486283c1d8931f15552f665ec88f913de0eb498f8a3897b30edc1d588df263e27fa5eacbc717aa262453083ab263e2b325eac3b907760ebc47c8f52978f4e5c58049818a7a1a3438186110cf6184c30b835506ae26045da932f1e422c048e082d7208a4d6a5decbbd17aa18d45e54bb58a7a1c9252dcbd9176a0d945ed49818c2614f438183551e661a0c34686110c2e260403180610086094417b83131cd61c924c0c53d0e060d5c3468981074a296c1d7939d273e41143b98aca94b71c0c3468981074a184c29e83551e661a0c52d8acd1e424e848a882f705ea07e41f84a5b930214f4381835706aa19ec1d68a5b1e421d449d081a122a1296e29e87032652431c7c3861306aa3ccc1ab868b0d1a19ec51780a1185a0b5c8a682e5204e317461d8365178d260629e870326520d5c07b8f870c260d54799808b0d061a348dd816d07e20bf24bfc68d0c2626044bf938116ba2bec52d83af274e0ee45528f5323763d8a52dc61315f625fc4c0853d0e06184430b8c5918d60dcc52d835506ae3ccc61b83651786409c07a820103ea) (q (ReplayFast.packedGroup 6 0x2f84042809da3522dba003c00902120b0c627803b18be050c01686110c2e447c12a8ca3054e1e32000cc9b0c6a0d4c3d9820b008a002462f8143005a184430b809d189e00046138037229e2f84078810f066a0ce47b4911f04aa31c461e8ca3054e0b344ee8b6f161605f2000c3530f6602746278c9b0c6a082c022800918be050c016833b22be043c5f08001000e453c3c580330faa2dbc157823e813b01140048c5f028604241618c270676457c0878be101da02748a746358012317c06e80d101b6313c5c38bfd120618d21a9c25b06a518d61718c3c86a7326c105800918be050c0168791008232641a9846d08de1ca21a9c02d1936082c0048c5f02861e4401d8b87008232643098615089a4e1c25d8c9d0bce3282105c45508ca116444f8c9c82fb01fc06a809881f717f464f409d80ce07fc0974009a22e0024627820b04b6326c58586830cf602745b7937b034606946388c9f0dca101436d874515f9027604e86110c2e0a9c157906d184d00260048b8701f62dbc1058b0b235103ee0048b87224a30f412d803f0c6a00b430886171106309c13480fb032e2f8404081a317fa05040e091ac81f7185c3088883184e082c8028c71067a1a2c33d8499033206945f08bfd010703c40be40098416096c80280430012309c1a98bfd028203ec01980831f0e03b43288c71067a043a328c68b0cf606bc24c40fb805a449461e820b04b6002461382690c6a00fc1a98bfd02821e3c3e58b0b16de03ec153903e81f7309c13480e305160b9418e8c93123e2dcc00c83e507b603ea004c0430516082c58586110c2e00dc881825111060cd41538b6f001244ec09d8be1229e2f221a9c20b0faa449461e8c2706a62dbc3288c710566450a328cb6f0416096c585818d23222f8212dcc9b01ae036c5b7835317f9082e8928c3d04162f2409d899d005a00fc31a878b0212096c5b78c9b0e06184430b80dd01b6313c5fe828b1106068c0ad8f3a84b730f41058bc90276267401f802d0df6096c0ad8bfd01a6194237dc0c90ca31e2c31ac75b1935096e61e820b179204ec4ce80ef007e00b412d8c4f01aa1e2c22a87bb0e061bec3098635025614646328c9908b2326a31ac0d50fd223ec65081d703962f845fe818d18e20ac4202830684b7082c5e487a504b62e1c06589ff25d5096e5cb8c3d04162f2409d899d007e1f74016836904b6089c61389ad12d61e2a105c651192621e4627820b16de2384465420b8f4a19446498879189e082c22a806b11420a2c0a88381008a30f401f87dd021200b438186110c2e220c6138f3b044e09a4164825d2696328c31a8c9908da327464d814515861e2a470c7a50ca2324c43c8c4f041611540a88c3d007e00b406592eb037a04d42a78c9d028a2da2105c8a105160544022908700f206f40fa820b00662ff45c38b6f11c24baa450c6130c2a01c407180e7170e326c5b7902b094a12a482d48798ca2324c0a88c3d007e00b4341868d0c26185417f826b05ee082c450887900e202fc070844d17fa326c64c8141225121e60a8865119261a3434182ff05ee082c4508c3d04d600fc3f4802d17462ff40a088790f152e8e0a8865119261a3434182ff05ee082c11248a1819203641128bfc90f30bfc0a880450c22184c22a88a119460a3c7b58721210e01e436981f5006e00cc1848be706151d6e23291450e423272328c6510d061a341e882f48ca30f4434186510ec60062328c75b19420a2c0a88c3d007e21e4016838119362b0c3288c9d028a11945b4c99d0f15194664d910b0e42326465191450c6a09bc36a865095871c0c308861701b6035c5fe8b6f11063cda4cec26f133a328a47dc1bd11f608945c381c717f923ee0de822517fa03640df878b17c2326c83c88fa93ff06f40e3906917f9277601f826f0f15267664d8721133926b630b8611050e0944341861308aa44bc6518f6b2236326c8bc88fa920703a4481836506be2f246608c9292070dc44818724932f05743944903851a240c03a806700be2dea481c6830d1626b44cb80430092326c5c384c3120632624d6c475193626762ff8c9c932f03a4308867b0c2639ac60c90b492d7035c64d491f807e309c89882271ea923ee22c8c9891c30334465c2e5170d228622a91d508ba227e9c38c9885871c0c1618357227120f60778c768a7b1a2c33d819d0342127a1a9c68b0cf64dca0bec141021d045e309861704ca3ccc892881d04ce309c62f8c4f055e1024183401996d200641e8817d0b6e0d4c3468703022e24f44df83df270a2aaa08bc01907a21a0c346817d05fa16dc08b83530a7a1c0c1ec83c3119626741d38373229e2efc1b48c328b6f1a0c34687e682fb045c00c83d10d061a342db817d0fcf010c02382fc8b6f1a0c34686131e6644e417a417d82fa045c4708bc706a6006434686110cf6184c30b85b706be20f460f8c371eb21f9a41ec1171486227c00c83d102fa14f4341868d0cf60f3c41e82f505aa04840d488a1176516de0be88e1022e2f1c44f853d18b20f3c2db831312fd16de346867b0b6d238600c8353113e23ec1e8811702fa14f4341868d0c260f4c51c8acd07720dcc62c88e1107a0bd417c8c471e660fdc9cc81f317dd23ee65f893c913f00641e8868d0e063e0a08bc01907a21a0c3468613022e3ccc17a93a1107b0c4c5da411796d2) (ReplayFast.packedGroup 6 0x1e420fcd109001105ae8d7878a81f703c483e40f7851e3ed200cc71106cd002600480010032301488791110bf2303a05bc6d52209006600080b7003219ec888868b093e03940ae93670d06184c2a680fb01ed0066888815d26ce1a0c345867b0c26006424f854d01ca03ee49784c3232e12fa05bc0010e4611cc34587010cf646e484a858f016d03de33d91110d16127c39280f702ba039423880391e9e1a0c34692e701f5006633d91110d16127c23886830d1a18443098721003239ac9ac80f701f741d40fc82f481ef2e242fc8b8c80334d9c33d91110d16127c072815d00721a0c12d934b0ec24274022804300322e3a05bc19d093d002600080b701f6000400486150c2246749b387228013000429e8701212a184c2528d29001203dc01c868b0cf6444424f818b0e021c0c252868b0aea05ac083867b0c2e185495580270586011c341868d22690b0e25292fe84b71c0433d868b2222127c0c5857501ca05747fa822503fa2dca0b5c1f702d509560fe876281f7184c2528d29180212a460240b7800202dc07d8c010c2243c4309892f1a5202bc341868b180a1314885853b18162edc12a84950be6303a12ac4eb0d1619ec5b2849f235214343cd92c9172908fe2a6851081f702bc00086830d161c0430886130c2a03ec8ce823f1a5214f412d423f800203ec057868b0d06130c308868d0e06185c186853d1f7608fc5d4932f0316068c9bd8c291e6e31d41d282cc81f714f412a80af0d061a2c380868d0e06184430982c3098632bc5d480fb034a062c05681a326f615d45f18c75074a0ce417c8b19154a0ed450a4339962a284c1da8aac85f300b423380d10076191432484cd108220fc09d8145080e2f2c654905f037a076c0b58cac81f702bc1618caf04aa119c3458683015e130c06880fa85871a0c34587010c22184c69490f104b71314885909484ab02bc341868b0e0218443098ca51a5224bc87884c509d6442c29d8bcf0a7a2eac86d908b16e21ecc3ce91a8816f000412d8c050a7a02dc65d845d087a1a0c057868d04aa0b0c40e82fc858702bc341868d05f109565d5868b0d0602bc26187030c260ce41708c4104aa318c1618c2b06b20cec52242558c26251c0748bab007221a42388cb10a8a2c0c279825506a515163808511034a0d4e9b78f34867300b465d803b015e1a0c33d86e318a244dc13c83530a8a32c40a2878f0f3616dc19c907d179e03b40fa8f6c8b6f13cc65a849523522dc22a2c15b0d1619ec888936709d6127c19c80e526be2f3a1a9ccbb18c61b5c2058ad2867b053c07e81eb025d0ce609d92d8816f10f405b80cb015e0ce205bc43d015e02dc03e8338816f02bc21e80b70f4a2c2c04d83398d061a2c2618b71092a1a2c34687030c22185c7dd818b26f6068c0ce932f074a0d6c63d8bab059a30aa12dc0010bf2096c6079111221d0c3630886150b1e467212dc5f904b6000213ac3b50e8d096e345843d0d0602bc261845901a2095407dc703015e08fc0c7868d034e0e942c581a12222184430b86150b1e3e648dc919d00e201d403b937701f6094412d8b9316c62e7c5cc9077056628440b389f681f71a347d08fd3037a07dc83b80fa84b700b401d86110c2e094412d8bdf16da32046488c1f0102026c0a282751715096e381835b0d1a0e9412d833d16ce460483b42558d161a3438186110c2e062c0d2937b034606741d28c8717623eec83786110c2e095461782cd867a096e51a8a47076a27aa11fc68b0cf6127a0b5c5330ba903ee5ba8b710bce2dda00cc0190e02184c694854518da2c1a07bccb7095232b201bc14f1569002625584af1949001e83d8098800300045d38007193a00240d0860317f900260008ba7001203d407b8007047e1c0402280490a81001e0b58bfd01ee00dc2998bc9000e03ea0b5c0f7006e14cc5e4800700022e9c345867b02d508fe01a93351f0d05365918b310af62d2207bc001174e03dc80b80099792082c003c001174e06540d08be117fa002400340f780022e9c07b8117829a45da07bcbc901ee045c5f040f7806e00045d3803501ee05b410485b71f0d045e0008ba70d1619ec08b81a102d70674250411797fa06f407d8007827a03cc0008ba7035a06ac6388b6f00fe034c003913d0f361e7c3cb8b0b0fae1fbc3e087c902d6087c1d583ff022e317c61e912d13ce309a004c001174e06fc0e38be100122e1a105c68b024319ec24c409d8cf61d2a01bc68b0cf600dc2508ca1006e327c0008ba7033a17945fe4037994200045d381a10be22ff2004c04317a9001e15382b30562309c9d08c4e800300040048c5f021209dc1398c4f0586309a000c00918be050c0008bc901de00dc5b7809d021e096c003409d8012317c3088617066a0cec19c8c2718e20b3412a403780022f24077803d1936002462f8143021200b4308861701ae001c08783350676309c161911f04aa313c6519145054e1b64205830c800f03bc01e8c9b0012317c0a1802d0c2618543d687b30f721e4422a914508b232642278519025a0d940908c3c8003326c0048c5f028600b4022820b06a61ecc31a8001170e00ec3c58b0b000e309c19d915f021e2f84076809d0c2e1854019932c800f326c31a802d0416002462f814300022e1c01d878b16160d4c3d980450c2e185401b8007066a043c07680f1004e))) (q (q (ReplayFast.packedGroup 6 0x1f7417b491583de245479a8724922b003448a934b06fe24660ae8726922b07bc489c05f0449243613582771d15242e38092bf0001241e3848a16920b1c0437e929e9207168c985425b8082096a47fc7331f7123f6194903091f71c145d248f98e164c5a476c70d25452396385931491c31c2c96940198d3e006246fc73d1fc111be149846e91b30ec49ae48d78e1a4df213ac6a104e90f0e1ed83c2919f03849d248cb8b5e3ec245dc3b11175043e09d810e891303c48a440c38912030a134c2692349231e06592ea8c431cd431048c5803a3d7a460c733205922f63858f0291771c4489347bf8d36433a049c68b012514860068475051a4042087c0ef021d096e06d825a800b078409d80ef0a4200143df48b7916e482c4de48b7916e0ebc1dd898e916f269c1da8990916322c44df85a715ad22c62d485a5135d0296006843909ba3e5c7c480a5094122861498a0b0ed23c8457e489f8382342a449c47d23a521e643c857d0af6257a43cc9570b0225c211fc4d7047d20fe33c867f098520ce02e8061106620fc4c688550e961acc18e80470086210633c868105ed20fe9c188338ed21db43b7893910aa24d2413c0490086011467e84a91b3520760e681c91a191fd62fe85f91cc11fbe7d7887f08fa1b0c30a86130002466c21284bf0986082c1728b730b16175a29fc00d1f5e21fc14686c308fa24cc25f926d01c63d043808551129214fa3f4c6a708fa126421280011f511f763628f330cae43fc7fd8caa86a7089c1a947d98a66404a3d4c6a721bd05f6158817c888316942cc89d882d7038c063847d05d104ae015816a816b06fc09540058f5220cc05a800508811f560ae855701f214ac0ab46858c6e1a1425847cb801a1c8c393828f1f810fd6016802b198d000e5978323000612b4570400387620a4c597823d0d3e190c0018ae107ea1fd43f282b523da0bfc59a86a5258d0fd65708b2f0e2241ac541400387620a4c1918b2f047a1c4434f8965166e1f2c9be834307ea09ec0a1838d101a1cb43f28f0926360ae423180028f971a7c32183b1052608f43fa87e5056a0bfc36b86e716690fd634f8b3712ca0ec41498323047a1c444b0937d068609ec0a180f102221ecc1fa880d0e5a1f94784931b234d0fd686583f515c11f061d88293064608f4388869f114a228c44e872d0fca1fcc7928f09056a4c6c9be8343071a118c13b814301f512b638883b1052611bc25683f318a51eee35a829b014a0b523ccc15102011e361008f6e81870a84061809484a7041416b822d04a51e2600680791fca0a34392475b8d46197431646fb801a011448546f781a212a405c46d986c2451a35fc70b0afe3c1c27446ab8d261272292c5251015194619d8e1e8c93432c11e89808007000c83e463b8e2240ea2a2c4791ef2490a27cc3cd1b4913c635f933c84770c8401940678cae24da006ce770019019681189431e11003600687691ffd00e632b8722806b1c6411d401185260eb41c3400d8022003401a8e87131100d6008800d0f3100ce30488b0801f0ac4739400da37a003445e87751d0e231a006c0350072163c0de806700ca00cc007800d044a06cc43e818709b214521c7cfc30cea1bda097c1db03a6368a035cd2b03ae33f2034cdf120a6365a008c06700ca003c006806900d6004436791bd025e248c460838f12aa21f43b18905030e244c1e8832709e2256445b88d7075a089491c8bbd0b26256a278c12f00d6019c03480650eee248a24ac5a321a90e3e035806700d201940978923237a1b3c112886d1f2a12542ab85450eea256a097d1bd00ce01941c78225025e21f4436890d092a1dd43244495806a00cc278817b036104be1c1806700ca46f4367838f044a01ac4368f950ec613c42ab83d1075212542a28067001e04bc27c88c7117623142c0866689f31dd427c454580ce01a41e583810e4d13e648384f912cd0e3e8de86cf00ce0194007800d10fa21b43b181870b2a0f4411284f124720ea42bc838f117a24ac47f890d09a60c9c0b38634871f1dd48de887d10da019c032822509e20ea4367876307a2003c006818700d219242a2896f0d560e3c1e5896d11b223b449b864318a5151691c85790e72151431d464980d2246447e86ab071e0f2c48a88cf126e4364472454589a616540338035007201ac10e81671be62f5c31a8545063e3d742ab463b8b26231a31ad0f70ab91256033800f0266243447f892709f222f2008c63500220e3c46f84950b263d8448e449587061aac4bc88f9054e4d044c2893d092a0fd43c4463592c6004447c89890c6a25cc01980390b16128a31ac63b0d420ef43898033007215fc3a3889d10ae490c4a792d70c6918ee5f68635930a1dcc49e45b78d6a0b52008d263127a26243b989850d4e004227cc127006a00e42d1854917a6355c6eb84f9261515166fb84f51ab114f62bd88928a1b10fc7b944f38e1613363508b82800f01f4065800725d512564bc898526f224f2237d04b07624a621c7c3cd052a1acc89f42fd808e010c349868705f90d9e141846f0c7619921a9d0b306731f648af430d83b2454a090c68b0002109409042f9800210940fcc68b0cf61272029c15b132d01460298051104e193a004c719064e0e3a000c001001207e488882f90c0a32d217cc5fd00110b3606980890587413c8c8425b88b2) (ReplayFast.packedGroup 6 0x1b6c67a4a95823e069454a91a120052f8636d8d7885a3050c168811497bf1a9c7db4bdb925643125ebc2b717ab1ce439b8c150e6e41725e9c76913792c4e2ce8b12979f27a45a744418882271a5e5c2711cf124160fa8f3f107514e629c89049793054c4ce45bb89a21c5c2dd48fb866223ea3aec4d30eb92f1e6908def03a636525e1cd851be2071c68a4bbf977e07640e181d519f92efe03481c1037e3412097c06b025e06fc0e28d0c80d72efc097806a977f343c6be81e11bf5246679a891904492eee8c592fe976f4bec04c4bb5828641f2002c4af0009095612a87609767108c4b14b8b8af62e2a5d8c70f23f110ce219802690971aec4254baf8a8e17d47754bab89aa3d1496d400982ce00225d4c57f246e3dc4782400581960012127c22d049d2e9e34586830985201625488050f56110a5d2c15d0aad2e8e1ea8fc302ce411a097c1c1025d2e7e6888deb038e35fa446c6d1200d14a6268871f0a510996305871b0a92134421f888d109a3dca118c23104c9048e09188d1037e071c68c4b998286051c6a640fb9b6e37646ea8d5501b2010422b80fa972f3c348f34b958ba62d9c76e4b939c2618146fb4b8f81c601e25c6c6030c0a3a02379c7150de5239e3aa84a50b4a17644734b8b8b3a059c92c903c9713011c14180788c930c8c1d88648970f0a4c90f4a578e1e1c4c52b400f801e0ab41598ce8801f003c6714b838c0a180c7764b7b864e0a4c4434b7796ee1b6c36b8e1896ef380c36a8e08967b0abc67849d58dae3a9a001ca51143e000c55c49d193a216a42d1859d167927464e889d90b2e27524e8c5a10b3627425bac54f16e349bc3914b6f8d0219e43f34b6d96da3b1c2f88e4a96db17b43028e5096d319146294b0d8b4e168c58649c19382271c2cf89d4938316a42d285a113812d9e6368c24938716942cd85a913851fbe6c681c71a3501de03b80730aad14fe29f87ef24d9289e245848d004d28961958250940f281c3bb8775144a4d045134b6582c2462a5b1c48b0de92d6e0368380895b0c8c2564b318c8a412a597cccf038e330a591cb731fae31343924b1985120a3c1ac4b078eea2d3a561c62b15e927a63ba8aee80670c8c01946538ca63c7a050c9e9152a249c0b680a103712a56791851093d326b48218078866f0ab41fe833713d12a16157913c8837106c21d4a3d8d4a1b0436f489b8c221c1a3aec3870b363eaa3abc27b26311d260ac850b23291cc629981f7202d14760fe8fd2895703cc28e80b4817312ac05c466d8e3215344ba84d7269a0dc4321836d0246226a2d8c719070e1e1c2cd87310af6134c2ad866d0ce21d7497788ac870f1da42d8905d0ede1db43b485b1070e203c3a58f1b0d66282c3a490cb25691d261e38aa68b631d242d8876f155216c41c388b30eae1c64959876f0fd22b523abc76f14f11d262d888b30b361d243ae876f0e3229e23a4c7490eae1dbc00982590cae16c43fe8a79064e13b41b547498b62166c4598b030ede2be22d8c855070f16c45428749147a437c3b785b1070e166c4598b030b222b6a51ec5b1070e28f2542c5b1070e369451ec5910eda1e063b78adc8cb3196444745b1870e1db42d88781147a1da454a865715024d345424a958ed22a5251ec7810b6215e42cd88b30eda1c5c26a875d0cda1da4432885b109e228454a47818b6215e42cd88b30e321d74959866d0f021354432885b109e4174450c4f10cae10f439185470a451e063b4876f20ba2b945f58ad48b63166c4598b030ede1da457c43878b621da41c3859b11662c0c353876f21be2b0a2d8c769070e39ec3b7876d15f90e1e459876f0b620e1c3b68aa70b362c0c3b68755160e2d6a1c3c5b10ede1db4407905d070e0c8c95a45b18ede1da42cd88b31606203c2d888a116321d241e683cb0f0228f48658a088f03195c3238781126d2c6635390df15f122863b4859317fd0e1e1d488a1070d16c63b488b30e7a166c3b68b030eaa0a7c5838b5b0d4e16c48df847d162b0004212931c8b632c1c2cd8b03078e134c2bc8b190b621c645484b078f520f1c82e4b038d724ce2561cda515f12ad62bf84790d7e415433591de955b2b5c536c775163d1e06146827f14d909a601f878104d1291623e90e501c624bc2614a13850e0e022ddc5bb024e3e4c5094a35a56e474a50bc71d11c1285607c91fa90eb1cbc2698f7d10e9284e2dd8f2c942300bc01887110c4513fe26984fe91b70d0c46d82b893ff08b424847df86ca1f7a41dc15103ea04022bbc71b087e1aec2d5847909aa20ec258400d801a15da277c00d09dd27de00691ba93d7003464149e7801a4d2a37ac00d0de926b600691e2933b00348d14997801a3bfa4c7c00d25c5262600692a8854b00341524985801a471a4c0c00d251d25e6006925a92e70034621496f801a49324b6c00d1e2525ae00691f2830700340c14967801a4792242c00d0909259600690e892c700348e14961801a3f924adc00d21e9256600690d692ab00348614891801a2242270c00d09c1253e0068f9c929300346304947801a2dea4a1c00d202121a60068868927b00347ee4933801a3bf2495c00d1f11249e0068f96924700347c3491f801a3d3a48ec00d1ea1009e006802680f3003403c49158d8a245407480e100de1b9c37286570d02247479c832b20b1247636286e50d02)) (q (ReplayFast.packedGroup 6 0x36e42fa8dba81332a9454d888b153d01ee08f823f01060dfc39090030e0a1bf428b90c10e9e242c19a86d304920f041a78745014e21b48de80f70baa026403d840481331d14367876307a221b42ca91bd0e421b4c16481b302c21dc43bb8eeb175e02642fe8c0881330ea453c92b915ca2aa457689bd024e2e1c38f85250c41020e04183cb0e4e02640d1818d013e1d14053811f0e0a145411f886d237a1b3c1838919090a02fc0618be70985027e04180990e4e155423a83cb023e242c3698b1906b24bf43a280a70e7201e438380e109b6137404f4099823e02f458c8705051a020c1e587270e8a155423a86d30d9e026205ec11f0da61c9c05e808307961d1405383bf0e0a1454195831f08ea19947de85950d8e155403c8b230a8e0ea496e823f237a02641e887450d8e029c07382e1036619040b0843d082e256c3b8825108320e24405884f0eee29e457288cb15d910663bb8aa887fb13547c843bf88ea19943638fbd0e724b7408f823f12161c1c440835909b613749978cab003a190460a915725e6027c0c391d1036509464eb89ab13a6268c1c484d50e3e48b205ec65501060f2c96e811f12161b4c21c85150dfa1c1426d84dd09b20d643138745237a1b3c799920d0366474405383fc8107047c1ae8f010e0a0cac28a8629265d005636982ff010600541478721017a163c115c3c9023e400c28b870509b6137423990370cca02b47d086b50d1248cc4aa40bd8b1e0054041872106fe047c05e8517098e0a3c17f86d3023e145c239900309ba1c1421c86650d96101c8b187d305ee32ac1318f391256025449340bd8b1e047c12883bf078200540418721023e145c3c8822b09ae137438086fd21820dfc14782ff237a1b3c43685d5083206cc05e920d183e20fa20cc083002a08ac390811f0a2e0efc1a786d300f50efe00a80830e42047c28b822b0e021c1437e86d3049109461e480ad037501ee2398439092e01ec7b5424988e6047c0dd835b0c523dac83886cb13fd08ae00a80830e42021e08f909480f71c149098086802b1d3c041811f00f61bf4382870109b613741ac8f0116320f2400a82ff019e246402e80e10e8a027e36783bf05ee0ff484040158e4e155403d87051e020f24041811f16320d64281850109b2137423a92dd0e9e0bfc3698251002a06cc04f80df80f2029e3bb8c1a802b061c00e801517b64cba04fc05d013e037c493822d049208ac17b86cb26d5021e38086fd0d96101c4938087239206ca03dc72712ea047c03d80a7034e1454485818d03461d3c3a28739237a21b4383891900ba038418380c3090a4a844b143079776175420c86f4826319f4347849e814f163c3c886cf00f61b4c08f80830e4e15543a78307026211d417f8099865a047c053809903660a8404582f701d62e22202c0bf01d50c1e39c874484a31d3c067413188ea2c648b8889b0cc902668648099129d033e8de8744814f4324067809980c2101c332407b8f221b4c0418727023e0d7423a828900f619943148bcc80f73c043678761237a25d486387270aaa04cc041811f06ba0a241958475066a13ac32a840704a201e415380c9014e01ec07086db060e102c13b81310132050c6b943079ae233b469d8bb71b85026613b8131060e04fc6aa407b8192431c96e874f05fe047c19a84eb037606c42c38187183e01ec04c8405182502663f587b510262fe4868809900aa45bc3cd48139aa2358c0e38cf88fd71dc44de47b584ee04c409f8b98860f09dc0a183068f231d3c3a2c6d31801101e365923287fb189c124808f004d0efe65586551e65023e150808f05ed0c1e1fe81318fd60c1a067c32d0e0a028c4a7408385fe047c275872510262ddc04186d7066a2f8c5f080d501e2044c3d9879d227605f41578c23069e1b6c76440838dae020c0d181a510260bfc5bb8725023e0cd42758be101e2044c3d687b30f6a101c40b81310db600b47788ec91bca1d14202813b077e0c1406741318db60cd4275811f17c2204c17f8b7701e2044c3da88170106068c0d28ef11d921d1420283bf060a04c2186c04908d601e2067c03d02b60c0415687911d06115414391630086033c6a54131808a020c0d18ec9066a13ac08f8d791026386407881130f5a101c65e8cbb0e4a056c1568e83050e20ec54a8edf09ba135c186813103e6352a409c083023e063c0c6818b0dae0cd42758be317c21b6c06a8ec91de21d1420282b1077e204c40a87b10f3a421408940838e4a0bfc08f83351cc6302c5bb8083184a06c2041cc0b0e4a047c36b8e6317c2020c0d78c2e8107398c17f8b77066a020c80287c9220a03645fe9355037a1b6c06c8335197a1e645f64c0b823e13ac61886d71cc60cd45f18c0b033630ba605cbe11cc6050408a87b5102e2ff436d8c0b1d9130c673181990dae30be36d85fd1de130b668b8c2b838e3622614c2311e660d6a613c28706b530961a786d717c62f8404187b30f3a2a14611c6db1d0502f6024846b1f4601e4075808b017a061a5f6c1411c323b246f280f108062fb260fc20725ed306e3b8893898330df403c4c17846a249a60acfa30896107e20f851498171dc415883be9803417460a4bb780fa2eda5fec405081e394a5fcccd7198a33440e38cd719a205040778f6697df03f40994bed837e3d9a5f4c53b026d2f9e20b896297c7) (ReplayFast.packedGroup 6 0xff25dbc58f08fa06e47dd8bb703f1205635a88150a0f141c24e4c09981206d2605c6b505ad30260d980ad079d0b5635a829705a919e633c92c084d31dc45544227844e09a24aac955181207046154c099a2e06fc6834bfd84da3a425fcc12b077d2fbe87982f6846743cc199823305ed2fb65f686db1c2a37840e98d4897db34d46dd81d31c092f8e0738788825703dc5bb81bf0256140e36d8502825703dc12286d702552f8683a8bcd84b60efa242c4850dae2f8a5e1c6d71bc92e7e7eb82ef0c81247e25c82e88187030c36b8be086cf03ec2fe80f684570d9c17b40fb845603ea486c3cb1429096e5cf890d04b50b3607b8e390e42102c721425b97862f3461641138e7212e4089422b8db6096a095c91f16ed00fe01f8249037e08ac1668dad1b6609b40954be78e0e1c941a2893697b71b4c30986111eee02da486c6db173d189e794918684b71b5475640fb9d4a1b5c778403781be092401b86db121a03ec6af8e0b0c4e37f207dc1bf01f500de10f825b006d2f360e081bf0db6341a5e1c6db12a92e7e5cf8bc3038206fc67f4bc39a3a074c6c84bbf90fa0f3a5ddc0e30f110d4e1a98cda976f0e441e749559b3a34940e98df4923f06fc6f248d1881a37fa44fc0eb16f2247c392412392aa048c44f88d0816f441405b86d718a103de73180f683f3205c280850703f21c1a5d9c70b25492ebe2c0857b13ad2e9e2c0857b15d92e6623e8efa86a70d4c5c7c2af1c4d1aae34086aa89274d9c2494b89a6ce082a5c3c4a3003e120c7f94b83834a429a54ac9eb0ada2a520d5c20b035607e204ac48301292de65c482ef01d52cbe799823106b11c06380835696470a743e64a25925610cc3ce48179216205a380ca2506b9041e3818701020d2c2e031805f0aad0b061ab835d0e060b0254ac1790ad62ecc3834a85950a159c2e4918703612a160dd81b913ff05748c1499f808200f46cd49558246362a4a3c15317dd1bd637a81cb037e381a491c28d014123d68858ba684a319fc80c40df84a2037a44dc46d08a1205e84884a2902b1ad424f47eb8786267c1eb89a48fcf0f8c5bc47cd8d9e0bda167cdc11d620da474442c1859e0b023e4c67f24611a6634c869715e51e76013892708451e4647a8ad48997132c6b246519ac2194471944cb9c860cec713435386a63592124c2490fd500de3ce87e70f921f3458590050f22205401b8ccb150a35aa166c45908be374a12dc2510fce087c3e684cb04b609dc1388da684b709443f3825b1b0e354c1668cd28997094410f87c9200a00f484584cb102b09dc1388d6881bf037c6a6813f1ac51fee3fd81c3037e36d23fdce01039235fa124c0d904911fae12480dd01aa336a3f3c02d005e00ac66447df803e483a03dcdf51cc2075c6ce406980f601a23dac4dd09b24a123cec13d028e370a083c1071245185630a87fa8f2302248458d888e9f1d3c0df81c51bc50d4e7178e431bea0d4c7134765839e33ea3a7ce170396362201fc03d007d01a60348bbf1a1e077c6be46f59afe07146de468f837e07240e58e108cfb37140e28d8084a30504128462984e209dc710462784e60cec168462186761f7a292c7390e0e49ac9788694807f010401f8db0898f011c13f8078880f135489043079ac2356c0df8d4e848b38e470181bf1b6d08ae66a81bf199d08162f88b8283db022c102818683d701f487640df8286050409d8d92817f2cbc66a40a180862e3a00ac58f0029027e8de86cf241901ee5df8bc3039a072467d40379abe096c6ae4015817e00dc1e4811f002a400c0568705013e0d6c780815b2456091408f83c903723f4c15d81ef0142425c3f34015817e057403d80370792047c00a84070186037c0dc848503d608940709159060d07ae00a807b080e037c242811f006e0f240dc80c3017e07b40f5830681bf037c1154407817e057401b83c91fce047c7e980ad037207c484d8744806f01ec39180bf006e0384021815d01be154c03c41139e9a471201bc0bf023e101c08981b9098e08fc01b44c7823e005403d80bf080e1b4c06f92fd090a030c183c4c7066a13ac29283071b6d14968d4879b0f62422c281c6d51b7d044e05f86d301be4bf4203818d00f60054242807b002a047c19a84eb16ee030c07881130f661e748d484c79a661b5469c448599d61b546724407a4c602fc06f80e500f61c8c0ae8225014e154c4d642498492034c06d8ce48493335406b8e3881bf01ec06f40bf80f602fc06fc37d0e4902fe03d811f121609240dd81b307960f0405f808b0e8a1ce43928103068a220460f8187040a1d9205fc11f049206ec1e083cb036602fc03d85550aa6101c07580de880f4d3448587450e7221b436791bd0e4a1d8c1a282e11102487404985d518ca130a1dfc7770fd50c1e065807d239e043a164c1c7039634da128c147027a3542124c0bf04571d3c115815f014e154c0548078845701ec39240f79c721b5471f40c39ade1b546b640bf80f61c8a05ec9a707c226fa04fc11f184e3c02041cd1d1b22078471e407b823e1b4c03d83c9015a06ec041872108ea40a41ae82890cca101c290922a81070f2408f80ad0376400c28b870508e610e458c8f011ed608ac203894680f7047c11f80150da6020c147837f0e421d3c801851709ba11cc099807b25fa029c4d687710eee29e457287eb024e))))) (q (q (q (ReplayFast.packedGroup 6 0x197c021840500f104ae302894e81ef00a40d380f7025614cc2f88650825700a40cd80f7005206b401480c3025606bc124412b8456146409588730f721f1c09e821e8a071ddc3b689be8457140c115421f8eee087a05ac0f3016925e626f8f1c92df336c5c78e3892cf2f5c85c474f82261b6c3a7494f97a206fc5f2412b81ee2ddc09581c50a66194249bcd1f1a791f9e1ee87e68ebb15ec3ae412f82c204ba004c3e10011218e3998862921b16a458648f587be2dea44fc6c32245224e35290de8173034405c44ab829212aa05ac13d01691fd62f187f48f6b23d43da483f88fe4a2a40bc6c326452056382894e8d0b1aec342438f8b3a0e3a3e4c73b13091bfe39d89788a5b1ad44b7451b8d26259a260cd311b6504c671082af19ad02765d789c90afa2732014c54d1712027443680290a9a1ce42958814813b1534014809d0e8900a6098819709821f2409881a31dee1bfc37e87050a5e14b45f0847d0052146c25f46ff9dee13043e48131034615442a6854f2676205c77b8b8920ea20fc1df825b015201e437f8100907f03ec41f80f6898304c40cb87c9026214cc77b81a3098212f45f046ff8e7a1bfc58c8c08888311044e18b128883270c2204131826249048da889e8263425c77b81310a661d843a241318f9204c40c68ef7231215341df889317d9227e358874482631f242a68b89212e153c5c381311dee06cc0818187072a227a485d1b50e89227e3b1874491271ddc3b88ba715bd223e7ec8fe2907f17943284817897a1d1204ec09d0e6e243240ac707069628523e9c2130a6608623e4d24709833bdc3a24029898200a43dac68b0d06131237ac57b169d1b5635a87c9094116962cc85a515dd0b0e06b82c28ca33abc4ea8ef28c531dc43b689e48b8b175c2ed8487231509ce3148e1f04e638ca2c4c147027a3712188cd6101e237aa187c311061e01e2292c17b0bad1476142849a8997289c8c5449b8e02095a248c9a71322266462989b6869b1bc4833433389a618d2164c15f0aad020e04182c9240636f204ccfcf0131064636d8d6082271bd4904408590da044c0428191022602140ca82cb8e92128a160c1931e3508ce1a68289211108ae5e18db683db1b5436d8ea2812739dc1e7408583da0ccc08982c1032e46f404987390da611d42ab90f90206066403b8b0b010a1c8477c90090ebe08ac2b585c502f61c1c83a82330656262438042c1a37a07b408980930e721b4c23a83330aae43e4081872120121d7c0cb822b0ad617142b6817b0e0e41d416090f325620b2c292422b8e72040c115433383da044c0cc8739022607b48de9009032e1d7c0c580851216040c43e83328457021443e818683db024c08987390da611d4265855721f22e9403b91bd02c207b42b585670ada1c1c18f900907a21d7c1cd85892482126c35690a504b206ec1d483bf0eee09a41c4880b14a61dc453c836f15c907b604981130e721b4c23a84cb0aae43e408191bd0baa4a44366887d092248340f686810d6a20fc77c822a8997132c80491bd0126044c39c86d3002a14741318e87102a163c1e781ba8923184432a810303da124228ec39b072a06ec2808707220e27da265d009237a044c39c818f102e1f4c089839b0e72063c48581030aaa14743af9189002a2fba248c5d50fbe4834980883e86cf1dc446440938226024c0cc849100ee024c26586d3015a4b941b344918126044c0cc8113012602148de84cb0e72242c08190090ebe065c3288333830e1ed400a88810a2a0ccc14e84908ca31ce4392839b073a1c1c00a893700c20a1c1408c16868b0d141e740938ca23ca44478a850ca23ca403b90090ebe46f408987390baa21f4049488f8ca2044c447856b0ace01dc585873913d62f9a447d00902260e543288f2900ee1d7c8de87390baa024e392809302be267426182e503da02dc08146518996044c44786510ace06ea328c88f201246f426581130baa06ec280865111ea0b9405b46518e72040c383839b0ca1223e3928555201246f426581130e720e540cd80151216040c32885c5110245cc8798f5b06663b5459146518aaa223c3af85d503da024c3ef84c320fe0b8444f44cb8226132c79489fe8997044c00a89ff00de24da20cc6510db6132a1fecadf0afa2b62131c481201d044e8de83fd1e5201dc3699187202639dc20c80ad063a044c3908bf882270ff479480770da61064056831d01461b3c8de8b0b0e72044c2e28fcb12f241d427284e70d021ab439280270f9a11d4131866482270ff403b8f290da61064056831d17b639dc3678763237a404c43e91870226175220cc3fd1cee1b3c3b191bd20263ca48c380770832162c2ea8b510e42057c4ce889305ca2fe25a8d1bd07fa3ca48c384190b16175473b86cf0ec6404c43e80770da62d445ed8113979a12ec17781130d5a42945fc4b518e7225fc18e90ad24ce17524f6ce77077d1066251874903650e661cc833287fb46f44f680a91232325494883d1015a00542c785d50d9a3a1c2ca854717322edc25d82e505de21f432083cf20260efc09587210ee210645a883fd16d20eb46094b6995f22bcc5b48a40976f32548de85d513da02a448c85550aa611f43668e870986404c0248789179927b600a858f192a46f42ea8e870e724a445db850b09450ff650389f313da27f45118a210e22) (q (ReplayFast.packedGroup 6 0x39dc324474f87a2402237acb7d1d36103471e464983021534014874f0c921bd436d474f860e0602324c1810c921bd636082e68c9319240c0802907521bce3798775075200a439c89e315922d2c2ce83d50af60ccc18f8f5d10d91bce55389bb174e2bf457581670b3a1c2c269855d0f0e229c3a386cf0cd61d8c1e888bc8db72ccc35cc77515b9043e5b1810e8c93491c0c046298a9a108e59b83758eea2b82075c3a901d642ec298816109e22be458188ad1e160e2c1489306869f19fc34386e483030d2c0c086a70902162c85d8197093d096e4df8b010b021c2c9398b011556283c9528a7a830306041a585510a9a153c1a7825b0dea0d3c1e3854f0a9a15441a58181069e096c1ba875e88331da44eb43758a9e15342a8834b03020d3c12d83750ede1da432492430f0e22cc2de8a7886eb1dbc5e9425b8c520ea41e38bcf0a8e0dd412d842286eb11341f1859d0a8e2c041ba870b11ca106434e842515850f8e4df877513c90d3e0c0834b0a9a0d3c3a786db07c61a9432383a90ede26c454e8adb0d721bca1f1c76f0d4a191c4da8aa115d216a41f18b03115a3c2c1e583cd1476432c502474f869606041a793410e9e1d7e3b793528e9f1dbc3a7864990fe19223a7d2430f0e0e1c3b4876f0b4b26f4247c3e315510d3e1a5854d069e2b843ba9341166d0d3e1a5934103020d2c1a785a486eb21fc56b434f87520d3c2028b0709a61dd44f2889705261b148fa8a2e869f0ea44df8aab16022bbc12283c902ce290c1918ab483030d3c39e837509be170c0c0934911221c1a1bac34f091e0dd437ac3c70db7153432fc76f26a10dd61a783c7069e123c1ba876f19be1922328c76f0c931da456a462f8c5e4d4a1bac34b069e123c1ba876f174e4d4c1e0862fa4ee216c3b48a7915f2290438c860b064223fa247c34f0a9a123c314cae10eea0f1c59b448f869e0f1c247834b0b4b21fc556448f869e0f1c24744938cba300a247c34f06960ea41e282450aa215342a7854704b7096c37343758d4e191a122cb0115de16941228a0e869f0d2c9a08375069e1dbc2a68775166d0d3e8d9834e81531a9c32e89e7015204b21a7c34f0ede0dd222cc3d3151511362c086f4869f0d3c1a58375084721fc536434f86960dd41d485510a9a153c2a3834f079e43fc12dc65d04b50d3e1d484230eb619741a7872488471b9c12dd2930d4e279c05486e5025a429c2bc8425094a108c5ab8b470e16096a211c70f160e10662698c7d248510163ba8acc86eb0d2c9a08375069615348d993510ed22bb434883870f0e21fc9218ad486eb0d2c9a091b30a9a0d2c1d4837487eb134c38585810e6a0ea41e48a0f1e0a228c44e885724862b5c5f58a7b26122bea1bacaef16022b8443f8ad70b4a239434e93051fe10d9e1ed85b086a71dd4575434b9cee3002188c69d11c90c1e8da819b24f50b9e35386e4859b1a7450342c3914a1f0499842838d3e192212dc58109a613ec421884710ae228c9218907162d091635088e4848715ec5a5421f8afa2c92014c02903671a2c33d8b14835f3034174412d825a127a0d6d1a920f6231a014ce77005104be0218bba825711f498e40298a9a00a200fc04301c638947738923098e007c18792af089a0f3c47d887a805304bc485812b025e00a20c8c15d1fa500a601480a70e8a153c2a8886d10fa0c3c39c8fd3079e2f8c7ae8b870696258c3ef81b2825f06bc0d6819b0052029c3a2854f0aa21ce443686cf061e14ac29985310ec62efc17282dd012a25244b1847f0926108a096c47f244104ae9238744821f137c93e40f78bda397a075c4df090249f2067c2dd05ce1a5201bc1db1a4500a60148037222202ee345867b263900de01481a7006d023622c8804806f00dc0148593019d01ee20a8457088901ae0b3875c807f04bc03587ef03961d9201bc967007e03dc3698475006e1994014858b0b26066c0d785510176096c03d80430a6201e404684050bb102360468664817700a40d783670c5201e47de86c701d614c45cf408d8d8e2e7a01bc551006e2f5c08040378052164c0cd8bcd01ee0a0c14480290b26066c0d781ad0e420efc01b8419011a1b6c0c88d9119aa37ac161810e811b0d4c12240378052164c1df819b025600a40cd80f70b2601bc1df807b0a6215e40d682890506162c0d7803f0e4215341d48f5d063e1d1425e80c7003e023443e86cf05ea47f41e8860500f61654122840f006e09a43b8865080f71d3c03d403f92ce00a42c9819b035e03dc32f855108ea00fc075825b06ce01e201fc029035e09240d680f70e42037c2c58593033615342bc851900860efc10f803f07ea01ec2ca852b0a62176479e883f133e02ec1228307062236446f58cd51c6638dc8c884590f361ec43de878f021e0dd409640bb8492186439086db19b60b346fa8e4323221f1c13b879b0832389c4b787d7048501ee08986db00f500fe10f80f70e421ab401481ad035e164c23a85510cbe010c03c83bf01be162c0cd854d0af21d3c2ca852b0a62176479e883f0e7202ec3fd824505da1d7c34a848f0c5e2de43e3803f11a102ee2c585d90b2a010c2c981af0d5a15e420787c70c5e123c05d87390086258c43e86cf24e11f1e18f86ad07524234853849d0ec624f41e882690ee22b7c328caed0667059c199421f81ee00a40d784750aa2) (ReplayFast.packedGroup 6 0x17541f685d2929314ec09a46f18002109433d8617050e47621a6c34d0de2418c832486b90d62fd2144c2891eed24f63688a3492171b044854913869e4b1225cc4b90d86242e17486e491ff200c3f6830a91f7249c28848d18e763d2a464c5d912f2176a2f4c5e91725231e6c181c71a25230e3539240918300a404248bda5ae11f4497806a8f971b0436185d885af04148aa82d683db07b476486d71d39150e2a1804916e21f2a289d34d0cae135c289854d25790e7e45e874c86bf2fec1cf42cf86be0b3c6e383651d1922f600f87268ed71a043b5487b8d86472c372436184f62ff21afc2cf06c20d7c6d7454189ae1502421cec310f6210a45cc5510a9e01e2459c2811b1d223e14b84e090f717ac2f38e4a90f301bc5ad42538d6a094a439c23d0d3e0ae22f9c5d30be5143638d850c86d70c9c1b548439d8e1804728483f88f24b6c5d5885d0bfe43323efc89b0fbd20ce56b843f15f5202626a859711810fee1fd8e3c900b43f439147fb8e361c7c54947ef8e3e08ea3efcfdf08a5196e3488aae84c3098432d863e8b9f173c39343db95420f6c53343d787ae0f8453947af9eae1142357c7731555093612686ae814b1ad405244ef89de0fa456282fd131d143e34f823d1f5e21fc32182ff0f5e412a26dc4db0a1d19ce26886728d0b10fc34247cf89a21f3a339c7130ce51f4e38f832710111f1e362831323e91b6e2058bb88a0f3e2c35385068d0f19fc34386de8be72d9c767441fa60224bc20f44098be61b6c72d43ff87fe3acc2048ea084871e046f881e31af9087e10f858104851f0608e811f07011e264ac85748937126c1a382568ec713243c446f380ba244a10fc21f166513ce2798ade840b08143e041d58ec619bc0ea8d0c82fb3a9c70b8ec719e635dc0be8eb48bd3180c3794205840a17a23e0c2051cce17b472e47bd8512126a3d8c22d26c51e26567854915a112262448e1a8ec7076433744899d5633dc6bd8ecd1d6e05f6244904f02f9025615080948be71b6c2f9466f9a8a38440e98dd088071d8c99243ff88060ffc74d41c38f12070c33747899c22073468d46db8db61a3c6c681d11b091b8e34086890dc517a62ff85e91cc11e060eb81dd1b2d1d962ff8d9c8de717fc6fa46db838606fc6e8465f838206fc681451d9a8a37440e38e5a858b0b1428e42ad855a39f459e8e9e8be737ec0ea8da2886734bc6d581c71c55093e13e824f23d10c1e35a82511f42128414d82970865096e183825a8bcb179432f42b389b21442158c6f30db617cc2fb8e54855b0ab467382b31cdd0ab615882ad19c11d8e0e481cd1a1117962f285eb0bbe39622f2cee10bca395a3afc70b0e121c3452642cd8d420b32379c6db1db217ec72b46db9dc23b6c3008e588ce70c8c1d5867280671cd4019465f9cb63b8c2fb8ee48ca328741d68ab689e7280c1da8a9c8847108c279462f9eae3732314c29d260d173e1bf8c188abb157477545c593ce1c8a279c4f30bd217c473245a5852e009a2b8c4d90b8a15c22aec5f90bfa17d472e44238bc6108a279cef50c0639a2226ca3b077a2812211c5f50bfa399a1fec3b7145d0fd63c38386872f1dbc5a743458e1e281a183c5f50bfa393212dcecb0c06393a054c6610151091669581df1b4501ae361806b10fd03de2f880f6843709dc5e54181974e0ff2069c0d901a633a2097c4750dcd043e23884a2817732d43028c0e803f153c2a6801f237202ea075d2e91cb501ae17484c2803f007c1e3806a803f01ac85e80eb00d61cf400f8b731b320e447ae401f80d603ac00f810f0a561cf48df83970e0d043e075801f00d6060439e82fa803f0604075801f0aa2153c18a8317106601e200fc18100d60f042a78551021e176400f80eb033617640c8873d062a0c5c03c90b9007e23243b488cc821f03ac035810f0d82173a087c06b0aa2060407583c11eb605bc09780e904b6043c2e6821b13ce1c92087c0eb00d60f141e0818102de096c15191db0a9e154409780e9098e004c2a68f5b068a14c4183875b00260f041e283a9021e108c3ba8244868b05bc2a7855101d2086c3c4412f80d605bc0c085510a9e096c09787d2860f0f0432f86510ede2e9c317425b87d201aa122c24515ad043e5ae8a99145e2c045308c1116ad03ae03583c700d621f4600406b9cee03ac0c0831300d603ac5b981810aa236642ca86c121320f447ca87390a9a153c1d48f5d063e0c5418b8079122e21e4087825b12be230c5de895684b7096c199877512e1096e46484f31171043e49c88bf177a24b2075ce7700d60c1c075806b0a9a00a41d486f30db503ae923806b9cee0d2c087825b0ede1da40358691137a2aa42d480ea80d715343b4806b0ede2b7a035cbff0ede2bb44de85a500d5096e087834b030215442a6854f07ea18a412d8313244e0d143ba898d0b1602a439243f58626108c1d483f50eea11345668b4f145e279426981670b3a0f54447855c87eb26fc4a08aef16022aac2ce831902ce2ea4507431b862a0c5c03c410f8a9e15440c0834b021e0c6c3b7834b0a9e15440c0810f0636153c2a8876912720fd2087c5c326920c64087431b8a9a108c1a581810aa2153c18d85510a9e1dd44c683f5862e1e2218dc94115de2c0455583f5079e0c6618c831b00f119263c08b34821f137c08783ce8303192443e81808c93))) (q (q (ReplayFast.packedGroup 6 0x13e602387692706011e0238e772001011e3608ffb008e39dc4bb4047895a39dc023887d1235011e73b8909009213c44be8939008e1f1c16e88dd05261a7c5c8880d10c61ec44b840478d82011c02188d0895b4d1c4bf89530d823fec4a2898d12961a9489588f309f228f447489111242235432184ac931b4d1c3ba892092ff4d044bf49898ede26324c2c9390ed225024bfc769129525be36288d0904f01144138d9c92cf1ab4920476182f64b0a364c5991c6919f60db92ad037512fe6f6867d039606fc706439fa09a1b2432b87210ec212fc33f839f180124be40b892f0b1e2f7a447c47d111d257e4b184c2911f1ad4266429b8d6a133414d888e90131c7c2be880892b33fac1a649578d8219ea2e3c5c724bd23ae2c385c911d50f6e1ed8acd07562c024a7c3db14c1123e24781b4900b161c5b245098b1e493a08ec509023a201439348f79136427c39140258d4e366439c85d504c6009403546a38d4e2dcc39c88f689271a8c24943998d520e6239bce77148d04d639b859317be185c29f90f10269101e0b384d5064e0f7c20387430c6924a61d49253116d247e0da81b901ca0892047c08f018d245e48b89bb07a626a248bc3d907be2a9a422d00d0e951f3e2a680848f4717040424095814602520abc0f502ae04ca379c1bd024e0fc494089288a5f07f43794419803e3ca21e2c35104f905de855905e82af14bc0ab412d825a0f140bb90eb1fce0f143e7429988322762096c3c51bf205dc851816f0d6a02b414c8845048e1e8c0968593122d04b60dd812d00ea3f4a48bc3c502ee43ac3e7c3eb24a630023d1c3c521460a644228247015a06548ad84a282ef05dc19881731ec905de1e2851b1bf21ad439e8177019e36a20bbc0ad078a0a64839851b0d6a05dc013843509391d4e38787ce87ef1e8c78440bd817a0f941ef8aaa825303cc1b48128839b07341fb87528c4b189484e843a9217242c3028e471b460d94718490b9bc63ad41b28e92889f18146cf44078e3e101a1ccc3130d821b92012d0df0d8220845b98d990e7212d42278c65099a008c0128398920b0ef431d48c9a3c2162c46448f790fe11f406742f389be2d8c666424f849e09f414282f291e70f1c6d2438f8afa0e3a478c4d70985222e149832307622e2a3e7c60b0e361f3c44548ef843a37ea475c17122e9217e35b885e8b4b0a6c2d248e395420ed450248dfa6422aaa468c76b05ed16ee36184c488131af42dd42198e161c2459541c582de08620e1c4090386071245ec43f0175220e06786e491030eec4fd43dba2d22aac1dc8a3887af0f5c1ed487587823ff2435c1670e160c8c1d987470d7e227433a928690772e5c5814815824e29e2342c71b0d09000600088d08ff7000448544b9800212e23eac0011179126e000849a8f6b000494f4629800218a23d8c001260d01ae000806a819f000406747af8002247a3ccc001215d027e000809e8f130004482408f8002023a3c0c001107505ae000816a8e9b000446f470780022b12163c001058d1c0e00087d48de3000491341018002040234ac00124191a4e0008fa88d1f0004939468d80023d22345c00124cd1a0e00090ac8cf700047a3461b800247aa282c0010a09185e00091be85f7000417d461380023f1a174c00105d11846000915c8207000408144b7800212da1a3c001068d055e00081568c0f000482045e3800242e22dcc001212116b6000888081f3000407c457380023d0a294c0011eb9133600086948987000438340b7816e3dec445441d95be49dc56a4415882a111209ac0010d861a04349841c803704dc09a801b00da031a20ec4b90985090e121841c891f405c034441d968616bc5a743a593a616b44eb438587ba123a0d7c00101c606ba130c3d91e29090e2da8b3a83b30f741f28a78838b102413082430d1e36120e1c1d1048500de01b81c303ba07440f28d0e838700dc0e18dfb03b234aa01bc385038a00dc6f841c5838a073c68a43858386396a17cc0010f310aee20e87ae83ab05840ea42898f1215ca083c58f020d09860e28780844f0c9c92240f78bc603da105c5a31f3506ce38b87fa83571b2c130417f85761ec2090c73b1529041e1968814817716ac5d540b78b7214a200bc02f044d00361da84cc80030004212820b001a069417c400d82fe02dc0d987030c22185c006828906a90036006910f002e041c8fd85090175041e05b913902fe443c00681b3000210941058001084a1a2c33d849d0c262e6c47988e30e3a1844478874d11ee1c2402187b511d2011c022868d0e06181c2c7858b033223ac47783a514b6166443a81ab122d003609080b702fe1c944bf81b30cf61d348878001084a1a2c872849d001a42d40a9810683570e140d541078146066408341aba7162fd20bfc17f000210940d5417f816e184430b81b30e0605fc1ad828991060be20bfc0b7221e057c7ad40b78002109410581b3221e1c0c05b817f06aa1a0c308867b0c261b94144872482ff02dc17c910f0e4205fc05686f082ff06cc00084250e0606ac1ad40b7836602dc8a88001084a1a0c33d86e50e4a447c0d5867b0e9a2e6c5208771147d02de30d9103221e1c8405b938d0c2205fc578461b8d1a19ec0d9910305a61d3417c870303320e941a6886a817702ec2fe85f9180905fe000842502fe444c30d911487db) (ReplayFast.packedGroup 6 0x8f415a8a7f20d62b5a15ac0b3000606b405782290c32295c34e857f038a23e411e869d0e8e228c3f982b5134a41ac4df42b5919a190c8fb831f09da23b2114c61914ae1a742bf81c50e8e227442b9243143107161dc83bd141d02be0d680b316be2c7c54c800309a608a45ae812d145e490c0d586cb0d6e11e4399885d10b61cb430e87ef20962d0c321863d087a111c26484b1096616542d980af13ca0fa439f81c484532a6419084d30c32295c304873314b219143ca8867209604b451741ad8e7a02cc00184d30c32295c30487330d0606b45af8a2f15320c841148b5d1662296490042298e7a1a0c51782290c860aac58042298da2134c3048733209a18f45a1843d0e3e4bbc42685971e4d06b639986190006295c26980b3035a15fc81188a3114a1cb4114889d10ae1fcc3f288cd0c860ef411e82b506022a4c53d904d0f7e2a1c33a886486031fcc3f7906b25bd0ad654b906b15fd08a65989051152d06b639e868302d31dc451640b394be1ddc5214029856a00a4521405b8e6611e442f402980520ad457f4029856a18cc1c180030c32295c0148bd900b61dc4517405b8af60c8c26986090e66222c02d8f250f2a432c05987e30fca1fcc452863b1e0a0d8c54c40b380b63c9486584d30c120c8c3998795052608f434b8873263611ec3cf881907ce0d8c4768b0080b70a4c11e86970646219c3f087f100b62844825931b0686262c325864d021a08a2014c0b300060ad42bd863307061864507823d08de2364014864306e23b4a059c003056a15ec2c98697064618cc269861914ae0c7442b8f252486283c49d893f15ae08f41d8829306020c1444590cb071a26fc1e88169018a093c69681ad0166236c1fb87a7021a13ec214878e863b219c50786d720950ad600186330eee0ad2014c5930c921ac43a88419079e164c18e8649005201da324cea91cda3a1218ec257063a39c215ac2b507e739dc5af42b58706186452b869d0afe3fb43a388a50fca1dcc52f8a2d26c20c8c14988ed001a0fcc15a46238afe188c82a8323149118ce7908c008c47488c35f433f8afe21aa001c619067e188c55c861900062944388869d24f22b8405683b3052a0c4c9468237150641ac3f988a30afa1d1a277c16f09dd188e528812d1506192459b8a1f064215f4476837315c115863bf9140867f234459b425f84f60c8c3c587830ef61f4412f879284530a4c1d88323047a1a7c26987110f1e1e0c3cd87d10ac2042c23d82b90fc61f8441687f300663c9419f838d219605a41b1825f0c4608a4213877884bf18cc12f447b88f6026a2b0c29307620c8c11e869f0e2222ec46d8169013511ee1d8807f08f615821fbc23d0d3e1c4446d82b909ea0fda2b1c5af0ac521962bd886491a319247908002919b4ccc811456189a60a4c19188bb071a2034407872d0f0e3c2427b8560917f109478444dd89ba0cc42614649917e21f44798648917f1db43bb887d15c11d3623e874c8d4746f45648b730d821ce435386a3157a120444146a39592366435185590baa4c0c56086c10d4e1b945348aa906260c5418b89fd10d21c8c32186610556173c51b46a38d462b22455c4df2512010a134c2690eee2d4a134c269154d21262e780750b89047608f811c8123024464a4297852e481a27dc70f109213ea07cc0f9020606c2286c8ab070d100610e84011c8d11260a78fd2879b213c28643cb89e2195c01c87250a6201dc794837f13390a0e14188cd164d0a0e56c88d115b2234c559844913920f5446a83cd14360f2c52582830eee2c849818b24879b0f3446a4449889222fa46acad911aa36943bb8b2491ab1dd459348d395b221f4468c76f165123363ba8ad8917f2c943bb8ad888930fbc5b9439f88920e7a069c0d31c7a035466e48b98396181a021c04312bd0a6e021829a825b010c09642f380860bca2d2c0430b49173e02185ce9123010c47d4869808622e2144c0430511171602185c4860f010c183431b80860c6a054c04301510c660218318861f010c18744cb8086132a42ac04317c5048602181208f3b010c3ce482780862892052c04301491f2602191a08a43010c29047658086279a3a5c04316c51cfe02189ac8dff010c4cb42a580860a92379c0430f911ace02189808d4b010c37f4681808625ca296c0430a591996021896c8c07010c4b541838086060a28dc0430a35163602189648a5f010c4b144f980862582270c04312b512b602188fc889f010c448442180863ed21e9c04309c1041e02181068703010c4a142fd808621a20efc0431265072e021892a814f010c49340278086009a03cc04300f1018e353867b08421332030c0610c061d92030c44f1bbd017e0ef8d8c80bb072c69140498d821332023c85503363692022cac70bb64272021c043008a011c3bb876d1281011e4c3876f126901160218045014e4cfc02f806100c6011c89593430702199439240478d9e017403086810d660c7455d4045926a1dd473b8982808712b402384f905fa010c1e9893880872dcc352805f00ba0124021804500c2018c6d2874b0b1a069c0cd821300d2239c46643d396e6262217ec2fd16de1a4c73b893912360f4c48444f9808e2dcc39f87751309011e27c8d99095a011c29786c11ff61dd4498870907d61f1c1f7890f11a6240445f92a50bfa15f441386f31259)) (q (ReplayFast.packedGroup 6 0x322a026c02f169a3fe407f8b6109c6130a017c02f18fe31e40268c8b03ee0512026cc79005e179c63f402f809a00bc5ee404d837a31e4306842b01fa251c0ff8c8b210614645c08c73231e1eac37b402f811a2fcc63c802f01020132017c08d17e631e4017804d97020834026402f98f200bc62480070bde0734645820f18d102360de8c790c1e1834305833d03ea07dc0f98bdd18d2322c5c0808d0076020463980b921061e9407680f50ef600b45ce40db8be2322a02bc0810ef100be02b8bf318f200bc3008c7e805f015c5f980e318ae31e45b0815308e200bc647828d124610845c080e716d61e6430685190a6614d46458c7303d61eac8c7402f82a6036c003860f0c1a09ec233802f183a0a1403c80a101ce2e045b5803b0056428403e813d0ef203b4099402f84f600bc09e8947022e2f745ce833902c5015e0718c570c1618240a48c7f08e214841c08141191e0d841428c35183a015c08b8b9d06761e8202bc02f0c16182402b813d00a220da0a4c0e9029e038c62b8c790c1e182c0a484c700f230d4133828d191e055c8478876829311940a7860d0c1611cc2358c8f18e6055c43b882f088a129c28c91931915038e63c8b610c1a182c0a8828b01c61bec186847118e605245f9833d0f022f7463482f9011a07cc5c0414982d231fa071cc7901d2038c5f98b8102ee052463f417782a22d84306860b0bde322c3ec842b0a66083c5ee813318d202340118c7321624c020b4c60118f10596230814a82c7183c304833b0481055e305860904f611a4327414b8c1a182427a842e829331e407481458c022fca0a0c27f070104f629a8c730082001c02b845d05b504e606d8c788137181463c40578c1a182c28c853518e61174222405584d609bc6248521191d013e3068609086101362f78c8a800f001c5f9813d178205045ce80f5028e315c0a48c7f00ae04e45b0860d0c16182408b815721061464275850b18e6467c6374007800e0cf45e0813b03122e72003c04f00ae18345ee800718ae052c0a1813f18fe2e745e08731204e045c64581bd03e6146429a8b8118e6012e2578176800f2f740038b9d02762f040a28c7f01e2013402580550272183c306809b10ee1f443bc80811702058c0b28c3481371c84647805700aa182c304864e800f013c026804b0272183c306819d16d601fc0b48007178203cc3bc87970135001e0ce8b6b204e06f40f98b811eb6284c6248c1d055e001a0b4c04f00aa05a43eb879b038905a63078609066a0d440b441c5833a46445b541ad833a2daa0b4c24118390596307860b04b9058e0708281215224744ce90ef116618f209acbd3137d02f61e180bc821719bc059c0b303b6075c68240b39a2a07846c240ab861e0a5435a8c0b05a602ac1258078808f184c1f840339f0a34a42a0402989ce009a001c619005200cc02381350c3200a4019804700ca11f4001857b0d4e02cc2ca881721e23edc96b931d034a0ad45b640b387c60ad426980b302ce40e43c388a70452241c1918b0107aa18d2059cacd0eea2aaa023c0290066011c032c6a708fa1a4a023c619005200cc9a082b508fa01942e6889f008e21a443f828d1f5d019630c8029000615ec019934108fa156444690f125ae02b41148097056a186452b80651602283c555869d0e8e0a4c45287e510e501962028775145e0a4c28740478d8611f435384c5102e2f5c25b90f10d563edc98e81a5108500ce0149341008e000c014857b0c32295c019806514922c7c811869d0e8e28641d9812d1561019600180290af6011c019861914ae019434e87470166042c09682b4821707144f740b3a0460eec5214065800600a42bd84d30c32295c3998a610d92216c43087f31fa2019454c823b09de29841908a2f17b22b3431d836321950196530812d015a0ad4580810d246a2a62019c4d3113a215c01986c9163d00ce269889d10ae019445187f3006602cc50c80ad021608dc086c313052a4a32085c12d1562235c53f837315ad02ce966889c8067134c44e885700ca0ef401940658d922922019c89d10ae490c34e861914ae228c42384ff113a3c9442b87f3114a1f942698a4912a208f446680650852109c059810d021613bc55880330526432c31188d710e64c6c1b1807f04bd04363f98343064229fa059c10d0a9613f2023c0030af6134c30c8a570ab211040238e77016629244a889c7129a2c7c0b3816502c61a74558812d14320ef4811823d119a019445288a3113a10a421387e50fe6215c2ad867510e62fc498d809b04f21e6c3c7877d021a08e2059ce77000615ec2ac844101663902023c029000605a40238559088240e4059c85b0f0e229c3f985590882186452b8229038a241c05989e5163e11e45d18acd025a06b48358a98838b0ad409681c507fa2c020e2d023038908a65308775148505a62ac85d9088200a40018e1d0b2608a40968169056b0f6c4a742298ab211042ec8e1d0b2605a41d48bd92146146c38341c58772283a0d6d37f14c105a62ac84410bb2387481c8787114e383c48380b3034e23bc4f240b396020c4456b40af8e661512014ce77005202bc56686af159502be09680af035a02cc00181c502d205842bf869d077a408c35f88a50cea11e43f28bf1163a0c0c56b41c5800602bc2bf869d035a02cc30c8a57038a1d1c45187f30452) (ReplayFast.packedGroup 6 0x15dc4df8fbd137100c64d889b30a9226d409c8065135e17540188d99112626fc07389b8827339dc09e89b3027227b44dd89a7136226f42c08b7307a224a433389a0827b27b44dd81390d82269c4d8813d137a12f47ca8d99260626bc4da8595136e1a7449488e4827b1a9c93f8b73136a12f41e889af248621847e885931e424a544c890cb133104e64df81338ed239dc4de4129897a26ba08bc6b7015d04461e88490816702cc0f181e503ba33ea07fcde91d2a0d9475c404b8d4e012a07ec6a70939012639c804881eb03d45878597161103d62cf8599167103ce12183a513c903c605e87eb134100060ba817b25e20002076cd431b9d038e18c92a681bb0fe41fd40db87c220ea06cc293076a16740b38f2f071e0e343c386ef114e09d206bc75b22fe08b416391da813b120477d4031894a14642ea8d9901b6027406b80d9006213c421e82990a9202ec38b80f081b7146425285d51b32167c06d84d501c603b44f2857d01ba4b6c018885b09e2213c21e852301e31c7c4d240ed81c6036c26a84790a3212942ea8d990b3e1c5c35e80e7006213c421e8523017621442fc90cc81cf1c5c2bb85f91179038e28c84a50baa36642cf80e3006210fc353858f057617d477440e38a8e00e206ec57d0d7610fc38d807a81b7146425285d51b320a6206cc71b087e027406b854901760a6206bc9cd0ed2273a066c64121ce18fa065c327001902e60df85ff1a4d02d639a87d281431cec455409f8706196a02ac0ad00a9026e37e829a811b11cc31240898e7a1372040c52d025901fe1cf90d280f7166441f405990fa027a02bc0e50a0d01562c7830680a3022c0b5404f8e021974392404d809a17f42fc8e4a809b393c3028ec4809711c48ff8ff680832d5c0018b4e80771a9c24c403193be1da44f0402f88da14c45d2402b8d5a10e42c78fb680170a141c04007800e026c5f9400798f2002c5e0803d0c1e18340208bdd01e6001c5b5802b01ae01fc3bc87972321001e003819d1739001e01d8c7f034a32140058bc100822f740798c79007a001c307860d005a00c427581110ac21eb40408b81009600bc8c44031806231bc01d8c7f034a321423887c90082182c24b8ba512f21d440d5814c809717846454041831e31e42fc8c84807717fc63c403198f200c4306860908be10b2018c04b00762fcc09c80311036010463f800b178200f40038059009a0144624404d80162f0401e8007103600c402c8267008231fc0278b9d02b21f6c63c804d1702028423a8c8f13ba0152026c04118fe013c5ce815910521e6c412882f0062015c639804d01ce46a45b540578c1a182c046404f8062206c01d8bf3009e010463f88250f7220bc0058bc1007a001c307860d0c1603bc3bc807b00b2015c0288b81189201f45b580e70112315c27c8c7908da31cc046c4a9088502260058bc104da1b6461a82e118d101ee01d813917e5015e0058bc1009e00f4003805900a2312402b82e518d1015e0058bc1228e0da402ac2e31869014613b827918ae1c84647404f80162f0401e8007038e07245c08c6905ca312406c805904d60bbc61a404180762fcc40d87b700162f040208b9d01de13d48ee40418062209440d803b17e601045ee803b17e606542fb8c8480831ee40058bc1007a001c307860d016a06fc07984ab0a32147c3bc8c8b18e6020403f8b8116d612ec83a821118d204a461a82e3194e312464780d904f2016201dc825006201040278c7f09ea00ec5ce404f809620a43cd881b104a00c40058bc1007a001c307860d18f2013c06480e901c2039402c8c4917022dac02a827704e2459c03e8c3518ae30741538779078a03bc5ce404f98f205740258825105e00c40058bc1009a31cc8bd8c8b005e461a026c81b1056002c5e0803d000e182c304846d133a099c02c80d101ba2e04624892300a2323a025c45f18f1010640d87b700162f04020908b1739010641280310077002c5e0803d0c1e18340ce818916d62f7403f80f30ef100be0058bc1007a183c30681f103f62f745c080f300ad002e02680891916002c5ce80f5005e31cc8418c7f0bbe0684642402f809a002c5ce902703e62e0408b8519037a0224645833d17ba00bc637860d08ae012c06581ac8017013419e8bdd005e31bc018860f0c1a03c402081bd03e62e0401d80810ef21dec41287a502ca31fc02784eb00162e942368c7922d631ca005c02f18de1834018804d067a2f74078804103e62e0401d860f01021de4412816518fe002c41c860b0a3214d403d8c728083013419e8bdd01e200bc63780070c162d3428c8041106201ec639853518fe13d484981648083013419e8bdd01e200bc63780310c1e18343ed816518fe14d40278c7309ee0104642877b00fe06945b54089809a053c0178c6f0c1607dc4a49027169a1f646398b9d0a3231fc22d841522c2052a026c02f18de00c4307860d17e601340de808d173a0224645820d04062e045ee803b019a0204078877b0f4a454a046c04d037a2fcc0178c6f0c16045c28c8089191614cc10682030a7631fc5c08bdd18e61184066841510461e9c8a940898be22fca026cbf3204e2e740178c6f0c16013463f84610bd613d40a58c8b104a206c41787b7011247745ee80ed19b22fa428c841518e501363ec80da805f31e4017804d17e618042f78c7f0fb2)))) (q (q (ReplayFast.packedGroup 6 0x4a0c1c7854906721a3c13a83810f522e446cc9265063a202c2ca83cd070500a614e82a10051072630380ad0d6a120c23f829703910e0e1c18775006110be5e3865f118d04463fa8110885b161c2b8442b8e7236645b986a704c60302012c54d0049026e27181cb01350d0e2c0857d050505ae0b5823e818f4be406340b58c1202d203ac07500da15442e7427b847a20b43f9904b1e1218ec1a1827b08c62ed2213c80f0f8a1e1c405884f119644742fb84268853134c2ce853c884f049c2d181e6882f0cb4195852f082e209a210cc9502f305e4083441d8782035220ac5a321c5101e0e584a0880b02f41f88e4887fb27a415d40f596ce02146cc80f483bb077418743fb813e0c22165c6ff07d107860d0819d059503662be80d880bb078402e407988ea057c03c43f9858e0c9c79543af91c60ebc44040cb94ee272c18889a9132606b438580ca80871c1c1f840298e7600a402143f78ad21d2a079ce7701e5019673b8064808339dc02043f59cee2492134ce7704d10fb673b86a287d339dc4ac41d99cee07621c2ce7707090f9e73b841c813f39dc04f421f9cee087a1a6ce770699060673b818087c739dc3c843e19cee2e9a1edce770d310f5e73b874487ab39dc45b43d39cee4e4a0a6ce7702990f3e73b92ca878f39dc85b43c59cee41721e1ce77180d0efe73b8690877739dc57943b99cee2d5a1d8ce7712b90e9673b8a0c873f39dc54843979cee29e21c9ce7715110e3e73b89d2870739dc4e243819cee268a1b4ce7713ad0d8e73b8b4886c339dc52e435f9cee2cda1adce7713990d4673b8af8867b39dc53e433b9cee2a6219cce7713550c7673b89de863339dc55443179cee2b52188ce7713c50c3e73b8b42861b39dc57243099cee2b32183ce7716b90c1673b8b40860739dc58d43019cee2c02171ce77163d0b6e73b8afc85a739dc51742c79cee2b22160ce7716210aee73b8b4e856b39dc5a542af9cee2bb214dce7716b10a6673b8a30851b39dc530428b9cee266a144ce7714a90a1673b8a4084ff39dc51142799cee288213ace77132909c673b8a2884db39dc515426b9cee2d12133ce7713b5099673b8b3e84bf39dc540425d9cee2cb2125ce771665090e73b8ade848339dc527423b9cee287211cce77156d08b673b8b048453077c1518289074e122c2468331004d084639d84e50c2903be0da815b123d005e077801683fb07f479a403382aa00ca107ce77027a16042bd8ba71cee42dc1d68abc840f1c7c05d42039cee27cc3ba89f0827b39dc09e41ff8bf217fc76541fb8d8a1d9418d86e083ef39dc46f9392827b04f427941f5840e4d3a0f9c1710d4907ae0d081890ae9077673b89e5024e2a620edce770eea0e5a0ebce770eea1dbc4f241d595ce29c41f08a9e839b0fd492141c987a6010a053c29d014d037606e80ea838f0a1484441c58d9a223a0dfc17b017906b648b8a7681e320cc57340bd817a03c43f38a6b07aa29ea098c40b02620c220d5c8ff06f502d6268870f0169060e24386d10de505de070891882eb17642208ee482db0f5c55f845915dd05ae4ba934d051e1f020b4c5a31001052610e814882cb167c132416382e24632057c60b0d7602ba0abc23d0d3e1c44406880b0fca1fcc5f8931b0c760d0c0a18378829716742d48aee8007000c57a40c18d8a220a04ac16d0182025203dc71b00f617d42bb409d8b0e027209dc5af0e3e1cbc20387410275052619383d909aa16bc0b390490f860982011c023023210ea0a2cebf03de39420a0c0ad0b6d04f632883af077627e209dc32707be135494d856309aa1ba2085d215091d017e0ea810b00be346a09cd0c70cc904d677a85ff1ddd04ce3cd919081cf29d40738775151d039e07393411519039e3bb8a74805b04ec01640d581aa1b1417340d581aa046c07383170ec9044677786051cd10356194881106523f14194835b01aa32cc3448ffb02fd0356194839d05ca0354099811106be15742b387cb0e7a0ca42b98183268a4372088c0d506520d5c3c6837f022104ce06a832906ae1e3439e815f0a5204465ba831a81ab035419483570e42039e343870681ab0e74194820506be1492032c81515c9012606a830a807b0dfc08d8ffc8073174c1f68b72806705642ae402d807a00b441e4031826626fc07380651376012401880258e721c9c17c8039004a163c25e8032804b36642ea86a70d82009401c887f148a2122073c03101ce01947ea89ba81cf01944dd8049006226f43b4854d137e36642ea80310a9a01944dd82b70aaa154c07388550d4e1ea43ea40e780ca21fc4dd4081863247d2032c03100ca1f3c2814065877e3c840188591002a1db44df8f1b0e4621141e38f810c860442024c03109b2012403280e7137604d43e785110582039c0404135992a00c2073c031192a012401880e7025305e42d686c10d4e041c00040e79b320122032c5870061012603280310b0a04d2018c13900623dfc09a8031090204e409e89bd0ee226ec35380490b1605ec0ef4081877e26ea018c1390062039c09489b10272039c4da857b24861e1c453813d137a1dc44dd86c124ae26648118081132104f67cf813881cf26fc3b48f9f1379019628189ba806326c409c80311376140c03289af08fa1b341df873d0d6239ec9488393099901964d98549136a1294264876d0baa) (q (ReplayFast.packedGroup 6 0x18a047c1af011d06b639c87fa80d71a9c03541218ace048203fc5cd00fd0226105824b039206b41a580890b5a08441cd900884230cbc2658325089d07260e4822b006108060bd842c835b03ec95d80ab01f61ae410080fb035a1dd457141ad835a092c21085ac835b03ec0d68775147d06b611583f50696092c53b82110e3e080439d822b0f6a049c0d683730b461b3c2b7858715a6087c3fc884d06de0964066845315ee10fc29385f51bb5087e07d8f0b203a1a3410f41ad81f60d2c1258a77064e08ac0d6836d0ff23c2c80e868b043d08ae05580fb0d7208ac12542018496082c1a585c10ec20d2c2e0820b25da17049348fb3040249ea126c58702d5092e1a980fa845723ac1a5420b81561ae407d40ab815607e61fa91bd069507263ba80fa81570d2c80483eb01f61dd40fc8133069640241e885810e162a9c9408a7715d60c9c95281c911c22ef410f8a3f0e3a0ea403a8af71f1a02aa0fcc0fb0b021c2c3ba834b20120f441058aeb04de2a9c53b8903254a199c304860b043e0fa4578824d03f1082e1a580fb0eea168c26881bd0b021c2c397822b04d229dc105871f109a3e3c41a87850d9244742ad905715a605843348671021225a43a392ef064a0ea451f80ef10e908ae07d870b253a29da10fc0fb0eea282a0fed075085d07260b3833f07660c8c3358669071a3f6427440a59e1e091c05290be81f70f141f980fb0e720a7c18881fd07a209bc163826304c20ad436782db07f20c0c125821f04560ccc14983a9075609b40e48360860703ec151c58f02d50a7e07d924706950a6e75f819b031a007c2f2426f86960fac0fe426384c20ad41318311079e16641f992f30605098e13082b501f616cc2da826307e50986130834a84c712f41814261a5a203ee1a580fb237a0c4207dc1bd078a0fcc43e80fa829336842fa8d9e81f70c1418882c714ee03ec93282b502920b6a07dc311060a168c1638a7707be0fe439c826110da03ec2ea426186220c142d18a770e3e0b1c1ef87390d8e3ef42ea82db043a0984125820b109a3c2c3398b9106c209b41fb860684c31b1c32c82630c8209641b787fd0f8a0984240880484c7161c2258c15023e084207dc311060629dc1828127053610fc07d824b0b0e1ed447b8ddb0bf2376207dc43f0a9202dc31c80fa827304e4380425582b2267210cc32906a906660cc925483f30d443b88af680f710fc03d414b83f207dc0a590090601052e0a581fda0120d2a0a5c1f703f22dcc05e829f16e60adc3e38a0f02960a8c1d3833103961c1a0a5ca7b006205840bd83fd02962ea42be8ae10b1e1c1c0b587b504c6105457341f983ee00c43b483e5072d07de0fb876f2012075c1ec8775067507de80481f90ede07da0fcc4ef069507de3ba83fa83db17fc24441e18f521142001c00307f9067e3b78775008105e614283a5047a0eea088c3b905a608f414640f7806205c415740d18f5e06ba065c0f7022103260028724818724344e040598eea07da016c76906e9001639080050dce1a9c07484f91fee11c4016400586964024061805903fa330406480cb000a372c2f68dc88197016466081fd0e422dd417e86e7019500b65c191fe800b05e41a587210dce01640fe84f908da0b8422a88cf0d0e16ec0ae822503c203240618f5b066a00146a08ec71da235d474780d104de00b2002cb67236206942f68d3f19de3b040028d7282f301640fe886c819301640fe80c9019721b41a540c980b2069c0d187210dce043c27c40598e4203a407286e717aa01648b98419033e07e202cc0e90e421b9c1a5887d0192030c074872103da1b9c1a5822317aa03940378071119e05740bc8f2910f23ecc29585310e060d1c924810518521f34420829100b218b448f8579019629dc1348fcd1fa222a41158219059a1d1a115c377049505e606480c301d21c840f68223119e0f442a3854d03c21b9c1a5806f06e221e453b8fb30b2a17541fa826902660c9c07d843d249230a449e413395c61dd418240fb824e1c7c3ff8526819303a439086e70696088c0388879247e3ecc9408ba507ee46340bc85ac8187030c390834b056e1a1c35380c08187030c0fe815d21360892061c22301ca03a4038825507521c8437383390e72495c7d980c3031e040c06480fb058e0b6c1d6925104d903ee3d18015170e061a064cfb30e721b9c3ba80c901f61e8c00a818081931dd401885950752151c53b8aa706d240940828af1068e182438484cf0a563e4457140c384aa233c03880e901ca01bc3c487210672495c7a68fb30e721b9c06483a902ba0d6c261834706560cb41a48105123e0f542c78557005e04f42e08fa518520bdc14880c306ee1dd41b48aa68187030c1158b77090a45b4099437794ee0b1c21482b486d31dd41da8a0a86b7057429581e10c4e140448f433981d21b9c1a5425590f205747ad815d044a0ea419c834d14263dd48e6825506950ce60ae822507520e8a18ec0e901c221ea145c6db1c8a103c74c427586ee2eb2133c6550e4504a609489ed062104a62158d990b960e0c43e833902520da4981826704ea0a2c1c08327004a1ccc1ad83cb09a6490c387901b063909d66cc85cb070604a41b4802506b6490c42d87f310fa0ce401883ab06464c0c133838106e618ec1cc8274825321f41c7909d025232521c7c03106b6) (ReplayFast.packedGroup 6 0x80a034c77700c309b42e885cb085501261da83990405008e2c784db015a02940a087bb0daa0b542d2843700462242013c167084e089a000c001004e09b40c58567087500a601487008003018413680270ace15b400080490e7201b4034832f012501b60138049000209b42b3806100d20fa412d406988a61c8c03680a880c305ec013c02700021c9a013c48108aa084413685c900c206b40134061a0d210c2026c25f0eea29ba013c26d0b9200c400080270b16013202ec06112aa17a40e980b8804f09b42e485391f95005e02e80dc800308ac163845500020b741b04001809208ac7ca807708ae3ca48c3826d0e72184403c837502b2499422b835b058e08ac39c83eb0d160fcc997800109860d6499b806880030b1c22a82dd05d60a841f9868b07d60bb414882110e0a3f2c18f835b265e098c1158f9524ca07e4228864308ae00c416383d104da1ce40b081030ace00040138335009e048420983a9032e1094124801700fa0244166870b0b021d1c7e48099114902461cb8351061a02dc18b407d84c6190c018835b051601f410e858124760fb4093873501ce0e7c3a9833c80fb00c42c0835b07da09e4132925d0e1e1a7c9c4406980620fa404981fd0361013609185fd024617d40a48d2703a637da024c26d192a15b40248739065d012602480690b0e01f4165804c80fb012464a817b012501a613685c90b8201a42c382b303220352034c06903260124165858700fa0132034c8eb006204642c3856f00fa01241158739231a4b0c265867f0b82405c1658069012210bc0d485ad072208bc086809280d300c4114810b00d2024c06888c4812319fc068834e80fb05540c488eb231a3f4c1a7404989b21d2c8c6811f0092136428a856704d9012626c87390122130a00bc0df002e01f402480bf0bfa38ea05fc27703550126139837b05a2200c6638d610fda012203ec0df102604543d987ed00fa09cc1858e3280fb13042fe821b0615005e06f8017102604543d987ed00fa103c260407d84e604c47194017881a48ec403840b017e38b46b08e1f00fa0d9400b4091882e024422a4029874e0f9421a802880bf00c40a1817700bd03b679a872680bb074402e40b3880603b202ec05d1a0a073c6cb405f8166017a082c03113a2175c06ec1050a3903561a7812f230e015c5d2408b8bb63b5404582ef08863ca47ed80dd01aa0e6c12b85b9046a1e7206ec08b0b06061a040c13f0b12391a007c1bd1daa01b40388ee720ea030c2ed83d704c20c941e881bd01ba020421882f51956052c0078a0f0ed20e92082c81d048903e60de85db0186147202ac0a5015a1f3c02a81df020a094c143872880ab01542c787cf09b61ce409680ad0d6a1b3c07c81b905661a540f781f10ecd03e60568739014a163c35a81190b4a0b640e38505094501562c787cf09b61ce409680a5015a1ad40dd81b701f201542d282d920e63da40e3801d0b5a14140c3867903ea426a052c58f015a1ad40528f0f0872046412384068287070c10b8030827f051c09f81431b46409c6b341d180ba07440f28cfc832b064c0c48e23032a17f473f42c387ae0fbc01841df8d6a02b42c782d704a21282094c4eb058500c6094803083af05ec39d858b1192077c19641298eea00c409481d688b70e5c121830d253a0c6222cc289055e0dcc1c942cb8752161c165408989de022218ec31d01110096012808883c30784044442b8856022201dc03b0111010e0218088883b107404441fb83f6022201cc0390111115e97a808888ab255c04440fd81fa0222025c04b0111035606a808881c7038c04440818102022206bc0d70111013e027808888a721240444399873202221e5c3cb01110436086808880c7018c044444f925e0222223c913011103060608088888b25bc04444438f8e02220d6c1ad011110fe25c80888877230c04442e785ce0222218c76b01111056289808880af015c04443fb8d0e02221fcd27501110fde962808887eb1b8c04443f38c5202221f2c7b101110d3e1a7808880d701ac04443df8b8a02221eac49301110c6e18d8088815302a4044412f825e02221e7cbdf01110f3636992fc878b3fec04443b3a60a02221d6c81701110eae4508088874f194c04443a38fba02221c7c7a901110e363f4808887171d6c0444383922a0222033c06701110e069ab808886ef1b4c1e243758eca02221b7c4f101110db694b808886d33ebc0444361a5aa02221add30301110d56359808886a714fc044434ba5ae02221a4d21101110cfe9298088867348f404443318cf60222197c61b01110cb630b808885f70bec0444325a2fe022218acf8b01110c4e7fb808886232fac0444305970a0222181cbf701110b6e3158088858f2dcc04442b78c8e022215ac82101110a7e43880888027004c044428f90fe0222137c2b7011109b66cc808884d3197404442638cae0222130c6c50111092e361808884571b04044421f8d520222108c6a70111082e331808883f3198404441e3862602220e4c315011104ee372808882671b7c04440fb8dce0222002c0050e4502ae3b88396811303ec05586b9069621f413482a303f203ec0448a77027604ca0d7c167035d05a61ec816880f71aec03d406b88fa01aa02ec1e300b900f61e0803c838b1ce40e24079851e01e20d7cf2f071619ac79840638dfa))) (q (q (ReplayFast.packedGroup 6 0x5402582c8806700540458081067e0fc41e8821100fa0d340478085006605740da820907f22d9c2f98145191a060406783fe811f022c00a8081067e01f41a6847d08fe174c5b3917d0be63acc1b78343029a0f1c22c857b06be08e406d825e81171bfc007400b802a01f4045808f013611f404e834d015a094490b810f001619f204ecb670ba617cc04e8ebe8137005403e808f01160844042803302ba06ec056834d013602f4130809d191217cc26680d706d902760b681810af6299204dcebd0bfa3922047c08b002a12041f48085006605740da8171017a101475e85fb1d75022e00a808381020b1a03ed0c700ee020c1ab835d0656072c042815d037602b4051807d027102162ab84710075020e108811b0e9202a41fd849881030054030801504da00041f785d480cf0054131801300ce0a043924071802a00ac01b832907820e0c995406383da05f202dc1a726d1015e00780ed006d00fe130813a806f00dc102800f80b6003a01cc44d055d003e00a800f0e7a0d4c01bc87d0bad003e00a805b006e15540078fd3044a0d3c02b400f8056016c01b8015007203d40078063202600c401f82e520ea044c07d80d30e42020425f86f5002a0bbc485837880c70054136873d02e60e7403182e5236e3b54177834f01f60ecc0378013213e022a031c39d072a005480985530aaa00c4031841d126e01c4041826105ee0e8c8c28433066e3402038c0150635018e00a8062801f005401b803900b6404c2aa8031001e005c031cfd301a9003e02d9013002a00e4136805f01ea00c48db800f172a181472d403780b600c400a8063058e1774794862700e245940a980c7006d018e02d901300b6005401c86271e521cf403c8173073a0e6c00a873d04c2018c2614079806200fc10882f105de023a038c1431daa041202dc015011101561fe857d060100ae00a844280470a2412092050e6d006e1a29020802b1ddc00a401989a6166c2bd850c802b1dc400a876d0601005639c887d063200541218019010a006c011802b050a1c4c191868300a9008e00c92470109006e03c887d06320e9414980150036090c01182ae803321f418c8019074a0a4c00d82af00b600c400a8243004710a41cb401980b600c400c8023050a0054121801b055e21f42c683bb0e1e116a02dc1bd00f1006600c801500360604011828504860abc43e831902ce167481c88611fa200ac1d288f5015500ae39c80ad0d6a0f2414b86cf249622e404d8347218d008e39c80230d0600ac011887d06320c8c00a82430e26491c02ac01b055e0c5c2cc86b7099211e400a82432486217430e84b1087a21847e88859030221f405684d3063200c40b382950e9e0ccc443921b075219ac60582ff0dba190c318924906a100ae01187390d060c5c186887d06320c8c00a82430e26006c15787352486059442d835104ce0eec05a80aa80470054121833500360abc43e8319074a024c1a6869b0526001c445803125e6045c18b4019a48e00c200ac87d063200542c787cf050a0c8c01180d11e2e08fc1dd810900560e941a6801880571f3c43e80231e2e0eec06883db002a0a14388858f1f0a109430f886f0fee08fc0848319064601541d490330681008e00a830d0056015405c887d00360abc3e78015061a00ac05283db07760a1426a858f09b60c6439a83170d6e11e42d580bf09921a141a886c7019a3da401182ff0dba22143f783968057006c157802b062e16ac02d402b90fa0c641d28293002a0d3414283230f9e163c00d82af25e600ac01883bb02ce40f445d880d02121cb445f851680b7005443e834d0126001c18c83a505261a6c142801b055e0c5c05f84c908f2016c342886706a2412c7df83ba8037162c8da80850036005404e85ad192a0acc1658723046606547f581788037162c8da8099010a4984018807124ca019400d40d18c86005439c887d0b1e3a5c1dd864506a208fc47886c70c7e046487940bf8c86005428c8377060202142c78e97077619141a884db24921ca45aa844a817323040e282bf057a008a006c57d016e0d6c1c58aab1486283c13e870d06461a8414980d92046004c0068031114a2bec1e88863049e2b5a05bc34d04c2156405b826d058e46f42ca83d1006206bc5318a33154627d419088cd11da0184108864306e217541b083810e56072443440b7955624fc5218a0f15ea000c0949022803700c46ef8cd9169a006c7098e5d0382351a04cc30d0a92090a012c025072d02461f582c6811b1dd414683b705a501f613487bc80f30b0c8044071a5a201f403c856500020214038855d0aca17240d184d90946259c989841a80e3000403e80790aca15ac2e4808510fa15740ff84d90e0a0fa4046811b033a0894251896700e2106a046c0ef06ad01f603c85c900020214932887d0e763fac2c58fcb011a06340c5818912ce02449c781ff069a005424d877700f902469c783cc811b162c00080850ab901f62648763055a280203cd0e1000202142c591e109ca1c8c03c818b084501e6240849f011a128a036d32f07e901a61ee83d9067501361e084ac804b1ddc16380250eea0fac1f640258eea01a4000826d0baa0cf4000806d004a00041c984790062059c1ad80e704da16541e5804d073e15ec81c86bb0f0e19dc221820280db00041c98031004a0a641cc804d1116) (ReplayFast.packedGroup 6 0x29ea032c0010ba5018e00085d680c300042ec405f80022aaa02dc00115cd015e0008ad680ab00041af405180020cea027c001061d0136000830880970004183403f80020c0201cc00105c5009600082d2803b000415d401780020a32007c0011485002e005858f007200fc0028017001600547948077071e098400782e7002a098410880330af209bc17280cf03c60fec1e2837502a6056410a819b009e0072007c001000a00fc01c8b67001e0054005838f1136151c2bc802503ee03aa012c001004a05b40ea81b30042000456b80f10175009600080251dad00fe00a854f0aa200ee1088261063604ea01cd25f002d00863b483be800b005c00a8004803b00040cf80030ed20f8c03940178002002c00e8017034e063c02f8039007603a4010805707e100ee0058017031e007402f803b271e005407d843104c600ac02d8231088900ee00080170016069c0d0818f034a007402f80390882462417288cf00c500e600082a507e1005e005858b002d00ae00083f0802f0074018801504de0844015801700be014401f402b8016163c102801d002a09bc0158b6d0336106403c402b80020814005844100761c8400a82690b1e00c42bc840107e200041e88015005600dc040803900060e1c3c3876907cd00ee00a821104c204ca00ec01504de00740a78100803b081400a826f0bc5002e06580010096002c00e801501f60d3c5bf8441007615340ae80a88097000400580c3003a012600a834f0076005418a9186807704d42fc85f51dd9008607484490322150a00ec001001600c400e85a70b5222c43ba82e2803b002c01d8603003a0084712804b026e0154024804c80ab0004018820100aa0fc405e80f88097000465c81bf00950136000802d006204dc02685810ed237a4573812714f50136000830d062e0c041cb8099081101260008603004200c410e876f0eea0cec034804b026e01240ee830f092a17d40c88de6809700048f88cb9014205ec1f483f1053500ee0058031007605ac025804d043a0154734404d800200540b5804b005a00c4030876900ca05d405e804d07aa000a032c001002a0fc41308081078a000a030c001055e0c5c18081d90399015683481910e4d00ee000801504de002c03087b5006200ec2fc80550ede076c3ba830f05c60e3c03d830680ab000400a80550ed20e3c03283e30fbe377201dc001002a09bc00587b5006200ec0248de91f461f7c03282db0026098c7f883a312f50186000800b005a018421e804b009201cc3b48ae707fa2b5c53d8549040d01ce0008099061a0abc18b83010e2e02ea024c001009200c2025c001005a012c0c04061800200b401d83e1009715ec0ed403b800200c401d8049843a1dbc3ba8e6903ba11246f4400b8002005492f804900c2012c04280730442057c0a981590aa22d9c1c781e1001e002c04186f503c6024c597802d0ede076c3ba857b01fe0cea042c015009202a407d801500c2012c18d40838002497c5b38049030200ea030c4230092005411080a90e5603ec00a821105fa0c4c1fd8fbb23ad012600a80490846088411183de80930054108804b0aaa0054065822303f50016110822306ea001201dc001002a0dbc774802581e21da41f14005800a1c92006c001002a00941de86a10e1a06f43ba876915ae00340eb83fd00aa29ec47c90230642202401682a315cd0036000893b127e005413083bd0d420a9c19a8aab001a0c8c14983fd119205847f4880d10161cb43f287f3078a2bd411e904b1e122fc4482875702ae4c6c2318274804b00ac011c0010eea1da4507401b843e092c18282b506ea038a008c095020d000600080150b1e05ac041400180c246f401d8025002a024400a8001078600c401d873906b60b1c02483ed07a20c9c00d82af04d609fc16080110d3e0a4c406821100460d8c91484770181008e00982e1056d006e01d801507da0c9c136859506b600041e181670046083c1a6813d20720f2c269842910b60a4c00d82708047059c1938015058e0f44136859500920d6c01d800107122034405880f0f0e1f1498782430476097411683b1043a1a7c149855f03ce07a444b8863024a02c4376814d04f60f2c0114061802a0e6201dc03b00930054030403b802a00041a1835b04da0b1c2ca83d101060a7c018887d07320b343ba803b00920a0c5508a05176629ca024c1af153623e454e403b802a00041a182c707a2020c14f803100760d6c43e83990eea09b41e585950e720ebc09e8743010a22540248a171411021626982cd0e5e2a6c5518a63154a27d490c86090e3a02bc42e87870df20aa4396831f030a14a47d6403b8eea00541ad875f10fa00041a1801501060a7c018835b00021d541cc80b7007628149528a72810310741c18680807700540008775154100be00a824b078a11f47d3801500ee3ca4040847d051e084400781bd0066021401784bb21e2095401d80fd0256066416280ad06ba084c1a682e1019e2e845e28c2118b6188461c4085802a11f4041888c810311f45e483ad041a0fda03ec083051e020404285d700f9021623e80150422092c39d858b05d20f3c91291fc8103092c1e2407d97ae0bea019c721002a466416480fb07f6084407e8313015a475a016c02d04861dbc1af400b811601f4005807d01160054108808107e209840f9803280fb)) (q (ReplayFast.packedGroup 6 0x54003800300120014005807b049a0004385858100621dd43b4923f00be01cc95284430045002e00a80070eea00243b48057000a165400185c300b6002c000854909a2020c00b836f0c86212c03b400b958e000a004c003002a092c108858b06620a3c1e782df053a489427081828007000c00482a300c9002600a80030546084423e858f071e113c44480808007002c00387690012019400a82610005002e00a8009000e092c3b4800b00070f1403480028017005400387690076004c017807c80131dd4003c015003a002c2a380070022084400c800900ca0da415a820b0e7e15742c7802080330054108800506d20ad4105873f0409002600e82a30b9a007400d8009000e0064016401d802a09bc0058547000e009c1b4835300d609a403182a3003a43c400f40218ede0262005c01504de0084003800b06a6009a010c0070016009c03180210a620054137806a8043005400580070052009c1258009004201bc18283a5078a05e412b8e81171a17e47148e8501d203940d382ac80430054005802b0042009413782f88057005400580070042009c018826f005612d425d8043016500ae00a806a804b002c0038063004e25d400e402181da002e005802100360024003801100520abc14283970b3616c4190824309ae01fc1a88b03006622ba005c00b011d008600a801b0012001c032802d003205ac4ba934d023a43f40a884148033000400883870af600643c3847907ce1cdc1b3833c8017005400380110a32019423e80210ede020421e80250486163c1c6800a804b0054003851900ca0da432180110b421c5c7b988510eb23f3c1c7863706a10086003851900ca11f400885a10e2e00a4157838709aa214c291843d0101006e00a80890015002600a8009083a00443b78021002a004400382af0b36002420e8319070e1e1c00d8065062e1af492183972622090c38c8327115e047c4ba8a530dd6105200dc0150022001c157859b0012107418c8025049600ac188807506a2006c1e283970c161c5458183a507760c9c06d88af115a2ec409e803394a619b2015c01504960abc008838710a6166c186871709aa0eac1a8836908fa190c0628898804b0054004841d000e00440188027070a09bc3b782af0632059c3ae8243023e163c1a9823f00c50026004802500a600547e980fa804f01840024025802a0024111822101920f7a004c0150012088c11083748013001c0048025004e046c0ad887500550026018800700520abc012801100660e841cb8319001201a41864033802a063c0c5834880531dbc0084027802a08947e9831d01c2111c0318537008d009600a800500ca018403a822306e9001e008876f000d005e39180330e49001e00382850e76005c26c84210985005e0038285247e1564008802502e203dc1c28017000a01a403d4017802a12042c582110e76092c1478f1100fa033c00b82b0804b00541aa4007804a0a9c19a802707d20c6404980070052090c3898397052600448f380351fa2133c26888b5261a438418680310b7e16f418b4029804e0c6419a83e9004a00442c3816b061a16841cb80db00ce0d42013c01502f60d52012cfeb0749007e00a83cf034a0d2a00ec0150b9a00c4108826f00d60c0c2ae843f0a7643c40cc805c802f0054108858b2482062c35240138e4e0054137837f02b60844341874d0126016461f4011802a004413083c48023004c00880171fd6010200bc0110b1e14240b5804500c9004e00883c9002a0cfa008c017004a01e43048051007e00f41b8801f003a023402784d5005201340058293245e1c3c02a811f004e00c4009801106b1004e00a80790c120144012808d009e00fc00f801d09aa005c01e837100520134917870f00aa2e442c7880d0fca0a4c02c869f046e32ac15c8013012e012c1a48863007100a600a83c1043200dc0b79327214605fc036401f802a00f41b8803f002e009403c80510e760124018923f0056013402c8b911016203c3e2807109be1bc43a5821d0e4e007c2f18091059e4e3c0f58029046101c60188051009e02d402a809d02c205a2024c03f002e009403c805102e20bcc027923f009a2e4440580b5192a015201ec03f002e01e4012860900a20234027807100aa1c3c268922f009a48fc00a804d011200de01e8037206a022c7e9818f00c60122038c08d002e01e4012869f010a013419492dd07820df4970907123de43ac0b7817b00e1021600a8051009e1c7c01f8b91064e0a4c042880d1016294c817836b00620964009804b010e005426c801d10c600e404a80a70671021e025811f0136007443180390b1e021c23e841f0101026e3a58162811b005c034c075007700541308211062600ea00bc015004a01e4028801701361c4401f82ab011a0dcc83586430fe21fcc792881f04c22e44026808900620874034841105fe0d82032c0650009020e00a85c7261a12042c582110c5d016602c8082811f0c343b7804e805b023c157400b877e02140264005800a002c1024001800200b2022c00100890236000808c80d3000403440038002000a02cc00100b10276000842c8137000408840438002010a048c0010809023e00081da81170004079404180020102023c001008d0216000809e810700041e940818002223203dc0010bb501e600083b880ef000457d40738002) (ReplayFast.packedGroup 0 0x700121da43ba800b00620004006800e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26491 : (runProg 6 (evenMask 217) (s26491,get4 s26491 0) p26491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h102 h104 h112 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26491 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z743,(R Z5116 u96 96),Z743,Z743⟩,⟨(R u64 Z1619 64),Z6322,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2472 48),Z7334,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3808,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),(R Z5471 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6550,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2741 117),(R Z7552 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4320 u91 91) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1195,(R Z5652 u96 96),Z1195,Z1195⟩,⟨Z2163,Z6906,Z2163,Z2163⟩,(R u121 Z2942 121)⟩,⟨⟨Z641,Z4708,Z641,Z641⟩,⟨(R (R Z1441 u91 91) u96 96),Z6061,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2360 48),Z7177,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z785 78),Z5163,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1703 65),Z6364,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z7400,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z262 78),Z3875,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5513 u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u102 Z1975 102),Z6618,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u53 Z2762 53),Z7649,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z490,(R Z4428 u96 96),Z490,Z490⟩,⟨(R u57 Z1239 57),Z5762,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6936,Z2207,Z2207⟩,(R u124 Z3098 124)⟩,⟨⟨(R u78 Z691 78),(R (R Z4953 u91 91) u96 96),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1496,Z6132,Z1496,Z1496⟩,⟨(R u48 Z2407 48),Z7198,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z888,(R Z5350 u96 96),Z888,Z888⟩,⟨Z1787,(R Z6426 u104 104),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z7434,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u87 Z321 87),Z4082,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1108,Z5575,Z1108,Z1108⟩,⟨(R Z2025 u104 104),Z6690,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2834 117),(R Z7748 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4468 u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,Z5812,Z1311,Z1311⟩,⟨(R Z2239 u123 123),Z6998,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u64 Z3170 64)⟩,⟨⟨Z707,Z5003,Z707,Z707⟩,⟨(R u78 Z1532 78),Z6193,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2439,Z7238,Z2439,Z2439⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3741,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z950 87),Z5417,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1833 4),Z6508,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),(R Z7476 u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z365 68),Z4188,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1160 87),(R Z5616 u96 96),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2123 121),Z6801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),Z7787,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,Z4585,Z599,Z599⟩,⟨Z1347,Z5914,Z1347,Z1347⟩,⟨Z2320,Z7070,Z2320,Z2320⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z723,Z5050,Z723,Z723⟩,⟨Z1566,Z6262,Z1566,Z1566⟩,⟨(R u48 Z2456 48),(R Z7279 u104 104),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z747,(R Z5122 u96 96),Z747,Z747⟩,⟨Z1623,Z6329,Z1623,Z1623⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7341,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3830,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1012 68),(R Z5486 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),Z6556,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z7578,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z440,(R Z4364 u91 91),Z440,Z440⟩,⟨(R Z1205 u23 23),Z5721,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2175,Z6912,Z2175,Z2175⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z679 78),Z4730,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1470,(R Z6078 u104 104),Z1470,Z1470⟩,⟨(R u102 Z2382 102),(R Z7182 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3341⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z833,Z5185,Z833,Z833⟩,⟨Z1726,Z6374,Z1726,Z1726⟩,⟨Z2602,Z7406,Z2602,Z2602⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3879,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1081,(R Z5519 u96 96),Z1081,Z1081⟩,⟨Z1984,Z6634,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z7678,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z514,(R Z4436 u96 96),Z514,Z514⟩,⟨(R u121 Z1268 121),Z5767,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6942,Z2215,Z2215⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u78 Z695 78),Z4975,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,Z6142,Z1500,Z1500⟩,⟨(R u48 Z2411 48),Z7205,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z899,Z5372,Z899,Z899⟩,⟨Z1808,Z6453,Z1808,Z1808⟩,⟨Z2670,Z7444,Z2670,Z2670⟩⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,⟨Z1116,Z5582,Z1116,Z1116⟩,⟨(R u48 Z2038 48),Z6734,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u117 Z2844 117),(R Z7757 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4546,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1317,Z5830,Z1317,Z1317⟩,⟨(R u48 Z2243 48),(R Z7023 u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3204⟩,⟨⟨Z711,Z5013,Z711,Z711⟩,⟨(R u78 Z1543 78),Z6202,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2443,(R Z7251 u104 104),Z2443,Z2443⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z5429 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6533,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z7483,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4272,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u87 Z1165 87),(R Z5627 u96 96),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2131,Z6826,Z2131,Z2131⟩,⟨(R (R Z2911 u104 104) u128 128),Z7827,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z619,Z4616,Z619,Z619⟩,⟨Z1358,Z5986,Z1358,Z1358⟩,⟨Z2332,Z7084,Z2332,Z2332⟩,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨Z729,(R Z5075 u96 96),Z729,Z729⟩,⟨(R u87 Z1593 87),Z6298,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7287,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z751,Z5140,Z751,Z751⟩,⟨Z1627,Z6336,Z1627,Z1627⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7367,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),Z3839,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1023,(R Z5501 u91 91),Z1023,Z1023⟩,⟨(R u102 Z1957 102),Z6562,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2750 117),Z7595,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4380,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1211 87),Z5730,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2185 u122 122),Z6920,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z683 78),(R Z4908 u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1474,Z6094,Z1474,Z1474⟩,⟨(R u78 Z2393 78),Z7190,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),(R Z5325 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1737 u38 38),Z6394,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2621,Z7420,Z2621,Z2621⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z1090,Z5541,Z1090,Z1090⟩,⟨Z1998,(R Z6654 u104 104),Z1998,Z1998⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7688,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z541,(R Z4448 u96 96),Z541,Z541⟩,⟨(R u121 Z1280 121),Z5781,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6971,Z2220,Z2220⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z699 78),(R Z4981 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1505,Z6154,Z1505,Z1505⟩,⟨Z2415,Z7220,Z2415,Z2415⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z913,Z5381,Z913,Z913⟩,⟨Z1816,(R Z6470 u104 104),Z1816,Z1816⟩,⟨(R Z2691 u60 60),Z7450,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4138 u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1123,(R Z5599 u96 96),Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z6753,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7766,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4551,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,Z5855,Z1328,Z1328⟩,⟨(R u124 Z2278 124),Z7042,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3208 u128 128)⟩,⟨⟨Z715,Z5021,Z715,Z715⟩,⟨Z1553,(R Z6212 u104 104),Z1553,Z1553⟩,⟨Z2447,Z7262,Z2447,Z2447⟩,Z3481⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R (R Z5434 u91 91) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1859 68),Z6538,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7508,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4292,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u87 Z1175 87),(R Z5639 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2145,Z6843,Z2145,Z2145⟩,⟨(R u57 Z2921 57),(R Z7838 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4644,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1394,(R Z6006 u104 104),Z1394,Z1394⟩,⟨Z2344,(R Z7122 u104 104),Z2344,Z2344⟩,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨Z735,(R (R Z5089 u91 91) u96 96),Z735,Z735⟩,⟨(R (R Z1602 u91 91) u96 96),Z6308,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7298,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3611,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z755,Z5147,Z755,Z755⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7386 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3866,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1058 117),(R Z5508 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6602,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u53 Z2755 53),Z7639,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4414,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1221,Z5745,Z1221,Z1221⟩,⟨Z2189,Z6928,Z2189,Z2189⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z687 78),(R Z4939 u96 96),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨(R u48 Z2403 48),Z7194,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z869,Z5339,Z869,Z869⟩,⟨(R u102 Z1755 102),Z6412,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2635,(R Z7428 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R Z306 u23 23),Z4052,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1101,Z5550,Z1101,Z1101⟩,⟨Z2018,(R Z6664 u104 104),Z2018,Z2018⟩,⟨(R u53 Z2817 53),Z7727,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z546,(R Z4464 u96 96),Z546,Z546⟩,⟨Z1300,Z5792,Z1300,Z1300⟩,⟨Z2228,Z6980,Z2228,Z2228⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z703 78),(R Z4986 u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1513,Z6176,Z1513,Z1513⟩,⟨Z2419,Z7233,Z2419,Z2419⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z917,Z5410,Z917,Z917⟩,⟨(R u4 Z1825 4),Z6494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2700 124),Z7457,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z351 4),Z4158,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1127,(R Z5609 u96 96),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z6785,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,(R Z7782 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z587 68),Z4574,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1338 u122 122),Z5864,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,(R u64 Z3220 64)⟩,⟨⟨Z719,Z5035,Z719,Z719⟩,⟨Z1559,Z6242,Z1559,Z1559⟩,⟨(R Z2451 u112 112),(R Z7272 u104 104),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3794,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R (R Z5441 u91 91) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z6545 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z7518,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4310,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1179 87),(R Z5645 u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2156,Z6890,Z2156,Z2156⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z634 78),Z4690,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1419 u60 60),Z6036,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2348,(R Z7161 u104 104),Z2348,Z2348⟩,Z3317⟩,⟨⟨Z739,Z5105,Z739,Z739⟩,⟨(R u64 Z1615 64),Z6314,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7303,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z744,(R Z5117 u96 96),Z744,Z744⟩,⟨Z1620,Z6324,Z1620,Z1620⟩,⟨(R u64 (R u48 Z2473 48) 64),(R Z7337 u104 104),(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1006 68),(R Z5472 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6552,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2742 117),(R Z7555 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4328 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,Z5712,Z1197,Z1197⟩,⟨Z2164,Z6907,Z2164,Z2164⟩,(R u121 Z2943 121)⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨(R u102 Z2379 102),Z7178,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),Z5170,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1706,Z6366,Z1706,Z1706⟩,⟨Z2585,Z7401,Z2585,Z2585⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3876,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u117 Z1067 117),(R Z5515 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6622,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u117 Z2780 117),Z7650,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,(R Z4430 u96 96),Z493,Z493⟩,⟨(R u57 Z1242 57),Z5763,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z692 78),(R Z4964 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1497,Z6134,Z1497,Z1497⟩,⟨(R u48 Z2408 48),Z7199,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z890,(R Z5351 u96 96),Z890,Z890⟩,⟨Z1788,(R Z6428 u104 104),Z1788,Z1788⟩,⟨Z2666,(R Z7438 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z323 87),Z4084,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1113,Z5576,Z1113,Z1113⟩,⟨(R Z2026 u104 104),Z6719,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2835 117),(R Z7754 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4520,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1313,Z5816,Z1313,Z1313⟩,⟨(R Z2240 u123 123),Z7004,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u64 Z3171 64)⟩,⟨⟨Z708,Z5004,Z708,Z708⟩,⟨Z1533,Z6194,Z1533,Z1533⟩,⟨Z2440,(R Z7242 u104 104),Z2440,Z2440⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3756,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z956 87),(R (R Z5418 u91 91) u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1834 4),(R Z6510 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),(R Z7477 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4256 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1161 87),(R Z5621 u96 96),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2125 121),Z6803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2908 u104 104),Z7788,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z612,Z4586,Z612,Z612⟩,⟨Z1348,Z5958,Z1348,Z1348⟩,⟨Z2321,Z7071,Z2321,Z2321⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z724,Z5052,Z724,Z724⟩,⟨Z1569,Z6266,Z1569,Z1569⟩,⟨(R u64 (R u48 Z2457 48) 64),(R Z7280 u104 104),(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z748,(R Z5123 u96 96),Z748,Z748⟩,⟨(R u64 Z1624 64),Z6330,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7347 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1013 68),(R Z5487 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z6557,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z7582 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z450,(R Z4368 u91 91),Z450,Z450⟩,⟨(R Z1207 u23 23),Z5723,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2177,Z6913,Z2177,Z2177⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z680 78),Z4731,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1471,(R Z6080 u104 104),Z1471,Z1471⟩,⟨(R u102 (R u78 Z2383 78) 102),Z7184,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),Z5188,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u38 38),(R Z6378 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2607 u122 122),Z7408,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u102 Z270 102),Z3881,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1082,(R Z5520 u96 96),Z1082,Z1082⟩,⟨Z1986,Z6636,Z1986,Z1986⟩,⟨(R u117 Z2784 117),Z7679,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z515,(R Z4438 u96 96),Z515,Z515⟩,⟨(R u121 Z1270 121),Z5775,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6943,Z2216,Z2216⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z696 78),Z4977,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1501,(R Z6146 u104 104),Z1501,Z1501⟩,⟨Z2412,Z7212,Z2412,Z2412⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3716,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z901,Z5374,Z901,Z901⟩,⟨Z1813,Z6454,Z1813,Z1813⟩,⟨Z2678,(R Z7447 u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u4 Z335 4),Z4118,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1118,Z5583,Z1118,Z1118⟩,⟨(R u48 Z2047 48),(R Z6742 u104 104),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7759,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4548,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,Z5833,Z1320,Z1320⟩,⟨(R u48 Z2255 48),(R Z7025 u104 104),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z712,Z5017,Z712,Z712⟩,⟨(R u78 Z1545 78),Z6206,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2444,Z7254,Z2444,Z2444⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3780,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R Z5430 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6534,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z7490,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z384 u104 104),Z4276,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u87 Z1166 87),(R Z5628 u96 96),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2136,Z6827,Z2136,Z2136⟩,⟨(R u57 Z2914 57),(R Z7833 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4620,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1363,Z5989,Z1363,Z1363⟩,⟨Z2334,(R Z7089 u104 104),Z2334,Z2334⟩,(R u64 Z3268 64)⟩,⟨⟨Z732,Z5077,Z732,Z732⟩,⟨(R u87 Z1594 87),Z6300,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u48 Z2461 48),Z7295,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z752,Z5142,Z752,Z752⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7383 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R Z5502 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1967 102),Z6570,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u117 Z2751 117),(R Z7620 u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4382,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1212 87),Z5731,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2186 u122 122),Z6922,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z684 78),Z4917,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1475,Z6106,Z1475,Z1475⟩,⟨(R u102 (R u78 Z2394 78) 102),Z7191,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),(R Z5327 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1743 102),Z6406,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2622,Z7423,Z2622,Z2622⟩⟩,⟨⟨(R Z302 u23 23),Z3885,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1093,Z5543,Z1093,Z1093⟩,⟨Z2000,(R Z6656 u104 104),Z2000,Z2000⟩,⟨(R u117 Z2788 117),Z7694,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4450 u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1282 u91 91),Z5784,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2222,(R Z6976 u104 104),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z700 78),(R Z4982 u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2416,Z7227,Z2416,Z2416⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z914,Z5388,Z914,Z914⟩,⟨Z1817,Z6474,Z1817,Z1817⟩,⟨Z2693,Z7451,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z345 4),(R Z4140 u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1124,(R Z5604 u96 96),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6757,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z7769,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z581 68),Z4552,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1331,Z5858,Z1331,Z1331⟩,⟨(R u124 Z2282 124),Z7046,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R Z3209 u122 122)⟩,⟨⟨Z716,Z5027,Z716,Z716⟩,⟨Z1554,Z6213,Z1554,Z1554⟩,⟨(R Z2448 u112 112),Z7265,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3787,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z5435 u91 91) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1860 68),Z6541,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7509,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4296,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1176 87),(R Z5641 u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2149,(R Z6871 u104 104),Z2149,Z2149⟩,⟨(R u57 Z2922 57),(R Z7840 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4646,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1395,(R Z6008 u104 104),Z1395,Z1395⟩,⟨Z2345,(R Z7131 u104 104),Z2345,Z2345⟩,(R u64 Z3279 64)⟩,⟨⟨Z736,(R Z5100 u91 91),Z736,Z736⟩,⟨Z1611,Z6309,Z1611,Z1611⟩,⟨(R u48 Z2465 48),Z7299,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z757,Z5149,Z757,Z757⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7389,Z2576,Z2576⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3868,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u117 Z1059 117),(R Z5510 u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6606 u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u53 Z2757 53),Z7640,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4416,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1224,Z5748,Z1224,Z1224⟩,⟨Z2194,Z6929,Z2194,Z2194⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z688 78),Z4950,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨(R u48 Z2404 48),Z7195,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3683,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z877,(R Z5344 u96 96),Z877,Z877⟩,⟨Z1762,Z6414,Z1762,Z1762⟩,⟨Z2649,Z7430,Z2649,Z2649⟩⟩,⟨⟨(R u87 Z310 87),(R Z4062 u91 91),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1103,Z5557,Z1103,Z1103⟩,⟨Z2021,(R Z6666 u104 104),Z2021,Z2021⟩,⟨(R u53 Z2818 53),(R Z7735 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4465 u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1302,Z5794,Z1302,Z1302⟩,⟨Z2233,(R Z6986 u104 104),Z2233,Z2233⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z704 78),(R Z4987 u96 96),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1515,Z6178,Z1515,Z1515⟩,⟨Z2420,Z7234,Z2420,Z2420⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3737,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z938 u23 23),Z5411,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1827 4),Z6496,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),Z7458,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z352 4),Z4182,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1128,(R Z5612 u96 96),Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z6787 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2879 64),(R Z7783 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4582,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1339 u122 122),Z5865,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2316,Z7056,Z2316,Z2316⟩,(R u64 Z3221 64)⟩,⟨⟨Z720,Z5045,Z720,Z720⟩,⟨Z1560,Z6250,Z1560,Z1560⟩,⟨(R Z2452 u112 112),Z7274,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3498⟩⟩,⟨⟨⟨Z175,Z3799,Z175,Z175⟩,⟨(R u4 Z990 4),(R (R Z5442 u91 91) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),(R Z6546 u104 104),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z7522,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4312,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1180 87),(R Z5646 u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2157,Z6901,Z2157,Z2157⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z635 78),Z4702,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1420 u60 60),Z6044,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u48 Z2349 48),Z7164,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3319⟩,⟨⟨Z740,Z5107,Z740,Z740⟩,⟨(R u64 Z1616 64),Z6316,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2469 48),Z7304,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z745,(R Z5119 u96 96),Z745,Z745⟩,⟨(R u64 Z1621 64),(R Z6326 u104 104),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7339,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1008 68),(R Z5479 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z6553,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z7557,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,Z5715,Z1198,Z1198⟩,⟨Z2171,Z6908,Z2171,Z2171⟩,(R u121 Z2944 121)⟩,⟨⟨Z645,Z4718,Z645,Z645⟩,⟨Z1453,Z6064,Z1453,Z1453⟩,⟨Z2380,Z7179,Z2380,Z2380⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5179,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨Z2598,Z7402,Z2598,Z2598⟩⟩,⟨⟨(R u102 Z264 102),Z3877,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u117 Z1069 117),(R Z5516 u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,(R Z6630 u104 104),Z1977,Z1977⟩,⟨(R u117 Z2781 117),(R Z7674 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z505,(R Z4432 u96 96),Z505,Z505⟩,⟨(R u57 Z1244 57),Z5764,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,(R Z6940 u104 104),Z2212,Z2212⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z693 78),(R Z4965 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1498,Z6136,Z1498,Z1498⟩,⟨(R u48 Z2409 48),Z7200,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3708,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z895,Z5368,Z895,Z895⟩,⟨Z1789,Z6442,Z1789,Z1789⟩,⟨Z2667,Z7440,Z2667,Z2667⟩⟩,⟨⟨(R u87 Z327 87),Z4086,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1114,Z5577,Z1114,Z1114⟩,⟨(R Z2027 u104 104),Z6720,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7755 u104 104),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4532,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1315,Z5826,Z1315,Z1315⟩,⟨(R Z2241 u123 123),Z7006,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u64 Z3174 64)⟩,⟨⟨Z709,Z5010,Z709,Z709⟩,⟨(R u78 Z1534 78),Z6196,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2441,Z7245,Z2441,Z2441⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z967 u91 91),(R Z5421 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),(R Z6512 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z7479,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),Z4258,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1163 87),(R Z5623 u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2126 121),(R Z6823 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7791,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z614,Z4587,Z614,Z614⟩,⟨Z1349,Z5970,Z1349,Z1349⟩,⟨Z2322,(R Z7076 u104 104),Z2322,Z2322⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z725,Z5056,Z725,Z725⟩,⟨Z1572,(R Z6272 u104 104),Z1572,Z1572⟩,⟨(R u48 Z2458 48),(R Z7281 u104 104),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z749,(R Z5125 u96 96),Z749,Z749⟩,⟨(R u64 Z1625 64),Z6332,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3835,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1015 68),(R Z5495 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z6560,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z7588,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z456,(R Z4370 u96 96),Z456,Z456⟩,⟨Z1208,Z5724,Z1208,Z1208⟩,⟨Z2180,Z6914,Z2180,Z2180⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z681 78),Z4732,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1472,Z6086,Z1472,Z1472⟩,⟨(R u78 Z2384 78),Z7185,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),Z5189,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u38 38),(R Z6380 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2608 u122 122),Z7411,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3882,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨Z1087,Z5536,Z1087,Z1087⟩,⟨Z1988,Z6642,Z1988,Z1988⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7683,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z517,(R Z4440 u96 96),Z517,Z517⟩,⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6955,Z2217,Z2217⟩,Z3105⟩,⟨⟨(R u78 Z697 78),Z4978,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1502,(R Z6148 u104 104),Z1502,Z1502⟩,⟨Z2413,Z7215,Z2413,Z2413⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3718,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z908,Z5376,Z908,Z908⟩,⟨Z1814,Z6458,Z1814,Z1814⟩,⟨Z2679,Z7448,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z339 4),Z4120,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1119,Z5586,Z1119,Z1119⟩,⟨(R Z2053 u38 38),Z6749,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2846 117),Z7760,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4549,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,Z5834,Z1322,Z1322⟩,⟨(R u124 Z2271 124),Z7038,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z713,Z5019,Z713,Z713⟩,⟨(R u78 Z1546 78),Z6208,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2445,Z7257,Z2445,Z2445⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3782,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R Z5432 u91 91) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z6536,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z7491,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z4282,Z387,Z387⟩,⟨(R u87 Z1169 87),(R Z5630 u96 96),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2138,(R Z6833 u104 104),Z2138,Z2138⟩,⟨(R u57 Z2917 57),(R Z7834 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4626,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1364,Z5990,Z1364,Z1364⟩,⟨Z2336,(R Z7112 u104 104),Z2336,Z2336⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨Z733,Z5086,Z733,Z733⟩,⟨Z1595,Z6302,Z1595,Z1595⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7296,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,Z5143,Z753,Z753⟩,⟨(R u1 Z1663 1),Z6342,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7384 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z225,Z3854,Z225,Z225⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5504 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u102 Z1968 102),(R Z6580 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u117 Z2752 117),Z7627,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4398,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1215 87),Z5741,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2187 u122 122),Z6923,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z685 78),Z4919,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1476,Z6110,Z1476,Z1476⟩,⟨Z2401,Z7192,Z2401,Z2401⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,Z5329,Z859,Z859⟩,⟨(R u102 Z1744 102),Z6409,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,Z7424,Z2623,Z2623⟩⟩,⟨⟨Z303,Z3886,Z303,Z303⟩,⟨Z1098,Z5547,Z1098,Z1098⟩,⟨Z2014,(R Z6658 u104 104),Z2014,Z2014⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z7720 u104 104),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4456 u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1288,Z5785,Z1288,Z1288⟩,⟨Z2224,Z6978,Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z701 78),(R Z4983 u96 96),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1509,Z6170,Z1509,Z1509⟩,⟨Z2417,Z7229,Z2417,Z2417⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3724,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z915,Z5395,Z915,Z915⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R u124 Z2694 124),(R Z7455 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4148,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1125,(R Z5606 u96 96),Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2876 64),Z7771,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4558,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1336 u122 122),Z5859,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 Z2284 124),(R Z7047 u104 104),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3211⟩,⟨⟨Z717,Z5028,Z717,Z717⟩,⟨Z1556,Z6226,Z1556,Z1556⟩,⟨(R Z2449 u112 112),(R Z7266 u104 104),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3789,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z986 4),(R (R Z5437 u91 91) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6542,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z7512,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1177 87),(R Z5642 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2151,(R Z6872 u104 104),Z2151,Z2151⟩,⟨(R u57 Z2927 57),Z7843,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4686,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1396,Z6010,Z1396,Z1396⟩,⟨Z2346,Z7134,Z2346,Z2346⟩,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨Z737,(R Z5102 u96 96),Z737,Z737⟩,⟨(R u64 Z1613 64),Z6310,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 (R u48 Z2466 48) 64),(R Z7301 u104 104),(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u48 Z768 48),Z5155,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1698 65),Z6361,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2580,Z7392,Z2580,Z2580⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3873,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5511 u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6610,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u53 Z2758 53),(R Z7646 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z479 78),Z4418,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1234 u96 96),Z5749,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z689 78),Z4951,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1487,Z6129,Z1487,Z1487⟩,⟨(R u48 Z2405 48),(R Z7196 u104 104),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,(R Z5347 u96 96),Z882,Z882⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨(R Z2660 u123 123),Z7431,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z316,(R Z4070 u96 96),Z316,Z316⟩,⟨Z1104,Z5564,Z1104,Z1104⟩,⟨Z2022,(R Z6668 u104 104),Z2022,Z2022⟩,⟨(R u53 Z2820 53),Z7737,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4466 u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1305,Z5795,Z1305,Z1305⟩,⟨(R Z2236 u123 123),Z6989,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z705,(R Z4989 u96 96),Z705,Z705⟩,⟨Z1518,Z6182,Z1518,Z1518⟩,⟨Z2421,Z7235,Z2421,Z2421⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3738,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z940 u23 23),Z5413,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1828 4),Z6498,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),(R Z7474 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u4 Z353 4),Z4184,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1157 87),(R Z5613 u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u121 Z2119 121),Z6790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2882,(R Z7784 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z590 68),Z4583,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1340 u122 122),Z5868,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2318,Z7061,Z2318,Z2318⟩,Z3237⟩,⟨⟨Z721,Z5046,Z721,Z721⟩,⟨Z1563,Z6253,Z1563,Z1563⟩,⟨Z2453,Z7275,Z2453,Z2453⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3801,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R Z5462 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6548 u104 104),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2739 117),Z7526,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4314 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1181 87),(R Z5648 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2159,Z6902,Z2159,Z2159⟩,(R u121 Z2940 121)⟩,⟨⟨Z637,Z4704,Z637,Z637⟩,⟨(R u124 Z1435 124),Z6052,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u48 Z2351 48),Z7173,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3321⟩,⟨⟨Z741,Z5113,Z741,Z741⟩,⟨Z1617,Z6318,Z1617,Z1617⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z7314 u104 104),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z746,(R Z5121 u96 96),Z746,Z746⟩,⟨(R u64 Z1622 64),(R Z6328 u104 104),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2507,Z7340,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z207 65),Z3829,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1010 68),(R Z5480 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),Z6554,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z7561,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z436,(R Z4362 u91 91),Z436,Z436⟩,⟨(R Z1203 u23 23),Z5717,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2173,(R Z6911 u104 104),Z2173,Z2173⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z651,Z4720,Z651,Z651⟩,⟨Z1469,Z6070,Z1469,Z1469⟩,⟨(R u78 Z2381 78),Z7181,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5181,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z6370,Z1720,Z1720⟩,⟨Z2599,(R Z7405 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u78 Z268 78),Z3878,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1076,(R Z5517 u96 96),Z1076,Z1076⟩,⟨Z1982,(R Z6632 u104 104),Z1982,Z1982⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z7675 u104 104),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z512,(R Z4434 u96 96),Z512,Z512⟩,⟨(R u57 Z1248 57),Z5766,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,Z6941,Z2214,Z2214⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u78 Z694 78),(R Z4966 u96 96),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1499,Z6138,Z1499,Z1499⟩,⟨(R u48 Z2410 48),Z7204,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3710,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z897,Z5371,Z897,Z897⟩,⟨Z1799,Z6450,Z1799,Z1799⟩,⟨Z2669,Z7441,Z2669,Z2669⟩⟩,⟨⟨Z329,Z4114,Z329,Z329⟩,⟨Z1115,Z5579,Z1115,Z1115⟩,⟨(R Z2028 u104 104),Z6733,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2843 117),(R Z7756 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4536,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1316,Z5827,Z1316,Z1316⟩,⟨Z2242,(R Z7022 u104 104),Z2242,Z2242⟩,Z3183⟩,⟨⟨Z710,Z5011,Z710,Z710⟩,⟨(R u78 Z1536 78),Z6198,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2442,Z7248,Z2442,Z2442⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z970,(R Z5423 u91 91),Z970,Z970⟩,⟨(R u4 Z1837 4),Z6526,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z7480,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4262 u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1164 87),(R Z5624 u96 96),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2128 121),Z6824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2910 u104 104) u128 128),Z7812,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z615,Z4614,Z615,Z615⟩,⟨Z1355,Z5974,Z1355,Z1355⟩,⟨Z2325,Z7079,Z2325,Z2325⟩,(R Z3263 u123 123)⟩,⟨⟨Z728,Z5074,Z728,Z728⟩,⟨(R Z1578 u23 23),Z6294,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u48 Z2459 48),Z7284,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,(R Z5126 u96 96),Z750,Z750⟩,⟨(R u64 Z1626 64),Z6334,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7359,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3837,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1016 68),(R Z5497 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1955 102),Z6561,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2749 117),Z7594,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4372 u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1209 87),Z5728,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2183 u122 122),Z6917,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u78 Z682 78),Z4907,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1473,Z6090,Z1473,Z1473⟩,⟨(R u102 (R u78 Z2392 78) 102),Z7188,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),Z5192,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z6386,Z1736,Z1736⟩,⟨(R Z2611 u122 122),(R Z7417 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1088,Z5540,Z1088,Z1088⟩,⟨Z1995,Z6646,Z1995,Z1995⟩,⟨(R u117 Z2786 117),Z7685,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4446 u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u121 Z1279 121),Z5778,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6956,Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z698 78),(R Z4980 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1504,Z6150,Z1504,Z1504⟩,⟨Z2414,Z7217,Z2414,Z2414⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z911,Z5380,Z911,Z911⟩,⟨Z1815,Z6462,Z1815,Z1815⟩,⟨(R Z2690 u60 60),Z7449,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z4134,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1121,(R Z5598 u96 96),Z1121,Z1121⟩,⟨Z2083,Z6752,Z2083,Z2083⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7763,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4550,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1325,Z5837,Z1325,Z1325⟩,⟨(R u124 Z2276 124),Z7041,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z714,Z5020,Z714,Z714⟩,⟨(R Z1548 u96 96),(R Z6210 u104 104),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2446,Z7260,Z2446,Z2446⟩,Z3477⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3783,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R (R Z5433 u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6537,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z7507,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4284,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u87 Z1172 87),(R Z5631 u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2143,(R Z6842 u104 104),Z2143,Z2143⟩,⟨(R u57 Z2918 57),(R Z7837 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4642,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1367,Z5998,Z1367,Z1367⟩,⟨Z2342,Z7116,Z2342,Z2342⟩,(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨Z734,Z5087,Z734,Z734⟩,⟨(R u87 Z1599 87),Z6306,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u48 Z2463 48),Z7297,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z754,Z5146,Z754,Z754⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7385 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z228,Z3861,Z228,Z228⟩,⟨(R u117 Z1056 117),(R Z5505 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1969 102),Z6594,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2754 53),Z7633,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4408,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u87 Z1218 87),Z5742,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2188 u122 122),(R Z6926 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z686 78),Z4920,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1478,Z6112,Z1478,Z1478⟩,⟨(R u48 Z2402 48),Z7193,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,Z5338,Z864,Z864⟩,⟨(R u102 Z1749 102),Z6410,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2634,Z7427,Z2634,Z2634⟩⟩,⟨⟨(R Z304 u23 23),Z3967,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1100,Z5549,Z1100,Z1100⟩,⟨Z2016,(R Z6662 u104 104),Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z7724,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4462 u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1299,Z5788,Z1299,Z1299⟩,⟨Z2226,Z6979,Z2226,Z2226⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z702 78),(R Z4985 u96 96),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1511,Z6174,Z1511,Z1511⟩,⟨Z2418,(R Z7232 u104 104),Z2418,Z2418⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z916,Z5407,Z916,Z916⟩,⟨(R u4 Z1822 4),Z6493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2697 124),Z7456,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4150,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1126,(R Z5607 u96 96),Z1126,Z1126⟩,⟨(R u121 Z2112 121),Z6782,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2877 64),Z7779,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4560,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1337 u122 122),Z5862,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2290 u112 112),Z7048,(R Z2290 u112 112),(R Z2290 u112 112)⟩,(R u64 Z3216 64)⟩,⟨⟨Z718,Z5034,Z718,Z718⟩,⟨Z1557,Z6234,Z1557,Z1557⟩,⟨(R Z2450 u112 112),Z7267,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3793,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z5439 u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,Z6544,Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z7515,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4308,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1178 87),(R Z5643 u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2154,Z6875,Z2154,Z2154⟩,⟨(R u57 Z2928 57),Z7849,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4688,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1397,Z6018,Z1397,Z1397⟩,⟨Z2347,(R Z7160 u104 104),Z2347,Z2347⟩,(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨Z738,Z5104,Z738,Z738⟩,⟨Z1614,Z6312,Z1614,Z1614⟩,⟨(R u48 Z2467 48),Z7302,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u14 14),Z5156,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),Z6362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z7399,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z256 78),Z3874,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5512 u96 96),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6614,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u53 Z2760 53),Z7647,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z485 78),Z4420,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1235,Z5752,Z1235,Z1235⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z690 78),(R Z4952 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1495,Z6130,Z1495,Z1495⟩,⟨(R u48 Z2406 48),Z7197,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R Z5348 u96 96),Z885,Z885⟩,⟨Z1782,Z6424,Z1782,Z1782⟩,⟨(R Z2661 u123 123),Z7432,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4072 u96 96),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1107,Z5565,Z1107,Z1107⟩,⟨(R Z2024 u104 104),Z6678,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2833 117),Z7738,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4467 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1310,Z5805,Z1310,Z1310⟩,⟨(R Z2238 u123 123),(R Z6995 u104 104),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3158⟩,⟨⟨Z706,(R Z4990 u96 96),Z706,Z706⟩,⟨(R Z1526 u14 14),Z6190,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2438,Z7236,Z2438,Z2438⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3739,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z942 u23 23),Z5414,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1831 4),Z6502,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),(R Z7475 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z361 68),Z4186,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1158 87),(R Z5615 u96 96),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2121 121),Z6791,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7785 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4584,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,Z5871,Z1346,Z1346⟩,⟨Z2319,(R Z7062 u104 104),Z2319,Z2319⟩,Z3257⟩,⟨⟨Z722,Z5049,Z722,Z722⟩,⟨Z1565,Z6254,Z1565,Z1565⟩,⟨(R u48 Z2455 48),(R Z7278 u104 104),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3806,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),(R Z5463 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6549,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2740 117),Z7527,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4318 u91 91) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5649 u96 96),Z1182,Z1182⟩,⟨Z2161,Z6905,Z2161,Z2161⟩,(R u121 Z2941 121)⟩,⟨⟨Z639,Z4706,Z639,Z639⟩,⟨(R u124 Z1436 124),Z6060,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2354,Z7176,Z2354,Z2354⟩,Z3323⟩,⟨⟨Z742,Z5114,Z742,Z742⟩,⟨Z1618,Z6320,Z1618,Z1618⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7332,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26491 ok26491)
