import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s27914 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 17047617582) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 8191291194421656813580) (lf 117111747322053) (lf 117111747322053)) (lf 1892579)) (node (node (lf 1812062219) (lf 3375481) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1144031965579231290) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 8117396136133673811988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941675)) (node (node (lf 7748434236364146507923) (lf 1026922978548154426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464596172608782356) (lf 1080990369707769956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995510293) (lf 7231979445490303877146) (lf 51132995510293) (lf 51132995510293)) (lf 16443547829)) (node (node (lf 14832328853) (lf 1144013272941756460) (lf 14832328853) (lf 14832328853)) (node (lf 11584834534455804051498) (lf 1044959919126413348) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1794139) (lf 990893079265771576) (lf 1794139) (lf 1794139)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1080981570393391156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 8559964868217642598414) (lf 127008023060679) (lf 127008023060679)) (lf 9003056068993060733092)) (node (node (lf 9887797121270128132100) (lf 810742499852582956) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 131955623985236) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845521) (lf 6789122477532624715798) (lf 16040845521) (lf 16040845521)) (lf 892973)) (node (node (lf 3691192343) (lf 17047224327) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 1022424877082640398) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 792721499374354464) (lf 121510330671253) (lf 121510330671253)) (lf 1144050110474928310)) (node (node (lf 2214780943) (lf 8043699245025388494892) (lf 2214780943) (lf 2214780943)) (node (lf 1564735) (lf 1044959919931719728) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 936853181466918972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309861))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 7822338321638029361206) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 738668408241160206) (lf 7047159881) (lf 7047159881)) (lf 9076870068535266394278)) (node (node (lf 5435957263) (lf 100064484048942) (lf 5435957263) (lf 5435957263)) (node (lf 132503030833321) (lf 1080980472492359756) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948557) (lf 8117360108436166410262) (lf 16174948557) (lf 16174948557)) (lf 132507192074417)) (node (node (lf 5972893719) (lf 139652339130454) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 1022408384944848918) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511405016791359471638) (lf 8191345248612301635616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140204310388927)) (node (node (lf 10551960982613844508686) (lf 1144040760732860460) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 106115691389089) (lf 120952923586620) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 8191291225207982391364) (lf 1826911) (lf 1826911)) (lf 3260721))) (node (node (node (lf 1384583) (lf 3260777) (lf 1384583) (lf 1384583)) (node (lf 3959791659) (lf 918839889582719034) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 5903633724897170210836) (lf 14698520779) (lf 14698520779)) (lf 1049465172316979368)) (node (node (lf 14027202705) (lf 139650057412660) (lf 14027202705) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 1080989269122383956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107586579) (lf 8191210135125922136086) (lf 6107586579) (lf 6107586579)) (lf 2023669)) (node (node (lf 14564139161) (lf 139653412872294) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 1022408385615937568) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076798002144061571270) (lf 7010591501604692099110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178761)) (node (node (lf 11476967587) (lf 117660629778478) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 990910671921840216) (lf 14161633475) (lf 14161633475)) (lf 14832836817) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3440973) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 8486340042399976734772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 666610814203101198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 59930430971941)) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 8486529196882861523002) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1044916484390223892) (lf 114912724033677) (lf 114912724033677)) (lf 1958059)) (node (node (lf 10182981044251920580612) (lf 139650460082234) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 16845135932) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200349672429617172) (lf 8191291202118238208026) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 974951)) (node (node (lf 14832377997) (lf 864793394579718188) (lf 14832377997) (lf 14832377997)) (node (lf 11584834533905444192282) (lf 124805710315558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625001034) (lf 8117423177522647384120) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178785))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1144039661758087220) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503909063) (lf 7010456380421731205134) (lf 15503909063) (lf 15503909063)) (lf 61029942616103)) (node (node (lf 13758472331) (lf 954857687928700972) (lf 13758472331) (lf 13758472331)) (node (lf 61026049777679) (lf 131955758202966) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 7674566193072293806102) (lf 14966907023) (lf 14966907023)) (lf 16175177901)) (node (node (lf 118207768879251) (lf 139651667558405) (lf 118207768879251) (lf 118207768879251)) (node (lf 65425170161703) (lf 1022405086275698708) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002018649834406036) (lf 828750296393383968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 860249)) (node (node (lf 6375612431) (lf 1080980470344876076) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1022435875017654328) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 999906875724562492) (lf 6241869909) (lf 6241869909)) (lf 3227943))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 8043735279319965663286) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 7231952417295469838350) (lf 15638012103) (lf 15638012103)) (lf 7047274597)) (node (node (lf 3288604689) (lf 116557158711342) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607913) (lf 1080981572004003916) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712273) (lf 7969822184643240591382) (lf 1712273) (lf 1712273)) (lf 132506789224625)) (node (node (lf 3825475609) (lf 139652607549530) (lf 3825475609) (lf 3825475609)) (node (lf 105015642742935) (lf 124804636573718) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 7969822192339821985828) (lf 119311441748119) (lf 119311441748119)) (lf 1148555360443547838)) (node (node (lf 12953329817) (lf 837769590141796398) (lf 12953329817) (lf 12953329817)) (node (lf 106115624272032) (lf 127558583386172) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114587355) (lf 8560289163674697580624) (lf 17114587355) (lf 17114587355)) (lf 3424565))) (node (node (node (lf 1384581) (lf 3457387) (lf 1384581) (lf 1384581)) (node (lf 3959775267) (lf 7822338323837052616762) (lf 3959775267) (lf 3959775267)) (node (lf 1663115) (lf 8191029990041315360788) (lf 1663115) (lf 1663115)) (lf 893003)) (node (node (lf 1812111379) (lf 105565331169334) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 139654084591700) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 6789122479731647971354) (lf 14295916691) (lf 14295916691)) (lf 2007219)) (node (node (lf 50031738707987) (lf 17047617671) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115288719529) (lf 124805307662368) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 855775192826740774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293449)) (node (node (lf 1351717) (lf 954875276826345518) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 1044959923018727518) (lf 55530505150531) (lf 55530505150531)) (lf 122060556402896) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 981890283963367476) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 5682272792713718054926) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13134568224772871192612)) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 139654084378682) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 8560280123490093989908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056363)) (node (node (lf 12147925139) (lf 117660630179926) (lf 12147925139) (lf 12147925139)) (node (lf 134702322458773) (lf 76972458213388) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785989) (lf 6789140497428692369440) (lf 121510330785989) (lf 121510330785989)) (lf 7986798647)) (node (node (lf 120957017735316) (lf 1080966176693501996) (lf 120957017735316) (lf 120957017735316)) (node (lf 1126004372998078618) (lf 1022431475763118118) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12765570287405265141786) (lf 8117450199120411656248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293473))) (node (node (node (lf 565253) (lf 3277145) (lf 565253) (lf 565253)) (node (lf 1035927981061849222) (lf 8486340043499488362550) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 6789122473134578204686) (lf 5436416071) (lf 5436416071)) (lf 108203214782563847118798918)) (node (node (lf 7527046280383705464964) (lf 1026915281966759980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 139652608032858) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065159822) (lf 6789140491931134230550) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1957999)) (node (node (lf 963853893275631750) (lf 1026937272199315540) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407757334) (lf 1022418280415428628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 936836688792485920) (lf 1761367) (lf 1761367)) (lf 1693418338057388088)) (node (node (lf 6375563287) (lf 8412697176895033917484) (lf 6375563287) (lf 6375563287)) (node (lf 140200551866551) (lf 107758783856700) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853197) (lf 1044956066809086012) (lf 14832853197) (lf 14832853197)) (lf 3440941))) (node (node (node (lf 335889) (lf 3539301) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 1144031965310795830) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 990869989521588238) (lf 14564335817) (lf 14564335817)) (lf 132506789404901)) (node (node (lf 10805715087) (lf 16107216942) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1144039663368699980) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 855766396733718550) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919390896)) (node (node (lf 10805780631) (lf 131956697260132) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 990874388038123542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 936838887815741476) (lf 135804250415303) (lf 135804250415303)) (lf 3195139)) (node (node (lf 1581217) (lf 105565598990382) (lf 1581217) (lf 1581217)) (node (lf 1597507) (lf 1022431477776384068) (lf 1597507) (lf 1597507)) (lf 14967070935) (lf 3473719))) (node (node (node (lf 1646737) (lf 3482023) (lf 1646737) (lf 1646737)) (node (lf 11611234443) (lf 1080976073237823546) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688581) (lf 720657308266528788) (lf 51132458688581) (lf 51132458688581)) (lf 811083)) (node (node (lf 10134659219) (lf 1026920779524898870) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 1080990368768245846) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 8117288053041151606810) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 12550627467) (lf 139649519829036) (lf 12550627467) (lf 12550627467)) (node (lf 7084382990303170461848) (lf 1022435873407041568) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691760790363645214744) (lf 8560289140584953397286) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244301)) (node (node (lf 55528894341157) (lf 139652204494894) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 738667308729532428) (lf 55531042086981) (lf 55531042086981)) (lf 122060287901856) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 1144026467618357300) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 7010438366023221690382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 128108474179749)) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 131955087114316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966989003) (lf 7010456384819777716246) (lf 14966989003) (lf 14966989003)) (lf 893029)) (node (node (lf 117110136316053) (lf 16107700357) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1022398488803180558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510599237781) (lf 7231871362397781671968) (lf 121510599237781) (lf 121510599237781)) (lf 17114783927)) (node (node (lf 2214813719) (lf 1026926279700283436) (lf 2214813719) (lf 2214813719)) (node (lf 4094124085) (lf 1022418282294476848) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 8191345261806441168952) (lf 122610245001371) (lf 122610245001371)) (lf 3178789))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 963875885588070454) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 7674566188674247294990) (lf 5973286981) (lf 5973286981)) (lf 131407277777063)) (node (node (lf 1187857) (lf 139649519812613) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 139653413339238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010118275088) (lf 8191102048734865047574) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1974511)) (node (node (lf 1253401) (lf 139652204494855) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 1022425976996937748) (lf 105015777091751) (lf 105015777091751)) (node (lf 65427317907527) (lf 1044923081459990560) (lf 65427317907527) (lf 65427317907527)) (lf 893021)) (node (node (lf 4228046863) (lf 8486529189186280128556) (lf 4228046863) (lf 4228046863)) (node (lf 139650863194298) (lf 114355853721660) (lf 139650863194298) (lf 139650863194298)) (node (lf 14832804045) (lf 8117540274411494113342) (lf 14832804045) (lf 14832804045)) (lf 3440943))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 1144039661892304950) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 8191210130727875624974) (lf 6107537483) (lf 6107537483)) (lf 132506789388457)) (node (node (lf 11879456909) (lf 105565196951604) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1080981572540874836) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1044917583901851670) (lf 5839167571) (lf 5839167571)) (lf 974899)) (node (node (lf 12416393365) (lf 139653278654564) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 1022424877887946778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1044925280483246116) (lf 118211661586583) (lf 118211661586583)) (lf 3416479)) (node (node (lf 2617548835) (lf 981886979388424238) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1044959921273897028) (lf 13624713411) (lf 13624713411)) (lf 14967087265) (lf 3277113))) (node (node (node (lf 7379454317793767374980) (lf 3473779) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1080980471284400186) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 8191075026037589147668) (lf 44535388872717) (lf 44535388872717)) (lf 1958125)) (node (node (lf 12013723795) (lf 131953610252342) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 1144039664308224090) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 8117396139432208695322) (lf 46734814781461) (lf 46734814781461)) (lf 1859763)) (node (node (lf 10805797013) (lf 8043591158634331406380) (lf 10805797013) (lf 10805797013)) (node (lf 864792845495894168) (lf 1022418281489170468) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564384921) (lf 990888681219260464) (lf 14564384921) (lf 14564384921)) (lf 3195157)) (node (node (lf 95119098552483) (lf 139652607197230) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907571876035) (lf 855760899175579660) (lf 125907571876035) (lf 125907571876035)) (lf 843875) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 1144014372990271540) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 8191345237617185357836) (lf 125908377247941) (lf 125908377247941)) (lf 1859779)) (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 8486484160886587736122) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 8560117993903508357140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958115)) (node (node (lf 1220629) (lf 131953878671418) (lf 1220629) (lf 1220629)) (node (lf 11363464594523139899412) (lf 1144040764490956900) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12544200349672429731908) (lf 7674701303260138422298) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 16443416757)) (node (node (lf 14832328845) (lf 8412535047308448284716) (lf 14832328845) (lf 14832328845)) (node (lf 11584834534455804051482) (lf 1022413883576811558) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52233044189267) (lf 999900278654730296) (lf 52233044189267) (lf 52233044189267)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 1144031965176578100) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430036163) (lf 5903651735997144842254) (lf 14430036163) (lf 14430036163)) (lf 9003074083391570215076)) (node (node (lf 9887797121270329483268) (lf 810742499986800684) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61027123601455) (lf 139652205379668) (lf 61027123601455) (lf 61027123601455)) (node (lf 14966988943) (lf 720658407778156566) (lf 14966988943) (lf 14966988943)) (lf 7315497005)) (node (node (lf 5838675991) (lf 17047224455) (lf 5838675991) (lf 5838675991)) (node (lf 34638441930775) (lf 1022431474152505358) (lf 34638441930775) (lf 34638441930775)) (node (lf 134704470204565) (lf 7231916398394055458848) (lf 134704470204565) (lf 134704470204565)) (lf 974953)) (node (node (lf 4228128791) (lf 1144026467081486380) (lf 4228128791) (lf 4228128791)) (node (lf 34638576148527) (lf 101161714024504) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 990896377800671292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326245))) (node (node (node (lf 1171591) (lf 3318163) (lf 1171591) (lf 1171591)) (node (lf 3825606697) (lf 7896125297933001785398) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 6789149494732342476814) (lf 13490512069) (lf 13490512069)) (lf 8781695141208057757862)) (node (node (lf 2214731789) (lf 102263507337262) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1144030867275546700) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712329) (lf 8560081966206000955414) (lf 1712329) (lf 1712329)) (lf 132507191877809)) (node (node (lf 2214797333) (lf 1026940570734198874) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669463) (lf 828744801452490774) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 8560289137286418513952) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 140204310257855)) (node (node (lf 10551960982613441822734) (lf 139654084263980) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 106115691323553) (lf 124809334456380) (lf 106115691323553) (lf 106115691323553)) (node (lf 6376087639) (lf 8117540277710028996676) (lf 6376087639) (lf 6376087639)) (lf 3309873))) (node (node (node (lf 1646727) (lf 3342697) (lf 1646727) (lf 1646727)) (node (lf 3154468899) (lf 1035933479894564922) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 675621311992741908) (lf 13758980235) (lf 13758980235)) (lf 1080992019110232232)) (node (node (lf 7674638256168252850316) (lf 139650056749063) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12282405043) (lf 1144039663905570900) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 8191345243114743496726) (lf 14430150867) (lf 14430150867)) (lf 2056437)) (node (node (lf 1269787) (lf 17047617541) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1022413883174158368) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 7231952430489609371686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211529)) (node (node (lf 12013838499) (lf 125357211287598) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 999917871176597592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 14832836769) (lf 3473723)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144016572013559860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 7674512145478718750734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731139018789)) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 1144039662160740410) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 7231979442191768993812) (lf 121509793800333) (lf 121509793800333)) (lf 1859787)) (node (node (lf 83418980840614172431630340) (lf 116561118535764) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1022398488668962828) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237843) (lf 8191327230915257237530) (lf 121510599237843) (lf 121510599237843)) (lf 974935)) (node (node (lf 14832279693) (lf 7527109346167288709164) (lf 14832279693) (lf 14832279693)) (node (lf 105015911276699) (lf 1022421580158320678) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955625000986) (lf 8560145035292481929272) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211553))) (node (node (node (lf 106501) (lf 3178841) (lf 106501) (lf 106501)) (node (lf 1035920284480454790) (lf 1144040761269731380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 7231817309306648477710) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 65427989127239)) (node (node (lf 11611021453) (lf 981879285692973100) (lf 11611021453) (lf 11611021453)) (node (lf 61027123585039) (lf 139652339597398) (lf 61027123585039) (lf 61027123585039)) (node (lf 1071978771065159878) (lf 8117288050842128351254) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 15906676941)) (node (node (lf 118209782161559) (lf 139651668025420) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 1022407285298987028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 7231952427191074488352) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 860217)) (node (node (lf 6375858209) (lf 1144030865128063020) (lf 6375858209) (lf 6375858209)) (node (lf 106115691405495) (lf 1044959920468590648) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241869901) (lf 1044942872669356092) (lf 6241869901) (lf 6241869901)) (lf 3309863))) (node (node (node (lf 204807) (lf 3424613) (lf 204807) (lf 204807)) (node (lf 11879653543) (lf 1080980471015964726) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8117396132835138928654) (lf 14027399365) (lf 14027399365)) (lf 7047258185)) (node (node (lf 5436088337) (lf 119855693643822) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 1144031966787190860) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027432137) (lf 8117396137233185439766) (lf 14027432137) (lf 14027432137)) (lf 1085498367919587536)) (node (node (lf 5972959257) (lf 139652607565914) (lf 5972959257) (lf 5972959257)) (node (lf 135802505322647) (lf 1130507970141470742) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610110881991) (lf 8117396144929766834212) (lf 122610110881991) (lf 122610110881991)) (lf 1148555359906676926)) (node (node (lf 1319065) (lf 1026920777309929518) (lf 1319065) (lf 1319065)) (node (lf 106115624206496) (lf 1022424880303865918) (lf 106115624206496) (lf 106115624206496)) (node (lf 1827031) (lf 8560280160873489334360) (lf 1827031) (lf 1827031)) (lf 3473717))) (node (node (node (lf 1646725) (lf 3506539) (lf 1646725) (lf 1646725)) (node (lf 3959775243) (lf 7896125300132025040954) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 8191048004439824875540) (lf 14698504387) (lf 14698504387)) (lf 892971)) (node (node (lf 3422724115) (lf 918834388467810358) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 1080983771698380886) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 720660606801412122) (lf 14698602707) (lf 14698602707)) (lf 2056439)) (node (node (lf 50031738707979) (lf 837764092583591980) (lf 50031738707979) (lf 50031738707979)) (node (lf 106115288719513) (lf 1022424878290599968) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1044926379994873894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 55528894275619) (lf 963882476215304238) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 7010438364923710062604) (lf 55531042021443) (lf 55531042021443)) (lf 999920078052524192) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 131954281709620) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736542807803314182) (lf 5903633721598635327502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130307766132933)) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 954875284074168396) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 5903651740395191353366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1663147)) (node (node (lf 14295408787) (lf 119859653435482) (lf 14295408787) (lf 14295408787)) (node (lf 828761849185206420) (lf 124803965485068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112149942421) (lf 738678303845810208) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 120957017735308) (lf 1144016571476688940) (lf 120957017735308) (lf 120957017735308)) (node (lf 1126004372998013082) (lf 1022435873809694758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610379350227) (lf 8191246182614638837816) (lf 122610379350227) (lf 122610379350227)) (lf 3326241))) (node (node (node (lf 1155205) (lf 3293529) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 1080966177364590646) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 720654009731645454) (lf 5973286983) (lf 5973286983)) (lf 108203214782563847118798886)) (node (node (lf 1171471) (lf 1026915279751708679) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 131956697727076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978771065127054) (lf 738672806287671318) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7449927727)) (node (node (lf 7896026202252887867526) (lf 1035944471454072916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 81370504724500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 972865486348320800) (lf 52232775721031) (lf 52232775721031)) (lf 2089211)) (node (node (lf 4228079631) (lf 8486484153190006341676) (lf 4228079631) (lf 4228079631)) (node (lf 105565935583414) (lf 124807723647036) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810651) (lf 7969876249829001691198) (lf 1810651) (lf 1810651)) (lf 3457325))) (node (node (node (lf 598033) (lf 3359079) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 1080983769550897206) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 999877188910546958) (lf 15638077641) (lf 15638077641)) (lf 132506789404873)) (node (node (lf 11879456911) (lf 16107233326) (lf 11879456911) (lf 11879456911)) (node (lf 1080969475564863632) (lf 1144040762880344140) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174948553) (lf 972859988790181910) (lf 16174948553) (lf 16174948553)) (lf 1085498367650955440)) (node (node (lf 12416393367) (lf 139653278367749) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 1044959918186889238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 972867685371576356) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 12953329817) (lf 918836583665713198) (lf 12953329817) (lf 12953329817)) (node (lf 4765294659) (lf 1022435875822960708) (lf 4765294659) (lf 4765294659)) (lf 17114587355) (lf 3522871))) (node (node (node (lf 1384601) (lf 3359091) (lf 1384601) (lf 1384601)) (node (lf 12550758563) (lf 1144026468021010490) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 7231844334202947633172) (lf 42336231399437) (lf 42336231399437)) (lf 811051)) (node (node (lf 10403094675) (lf 1035927978779656246) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1144040763551432790) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 8191075029336124031002) (lf 14698569875) (lf 14698569875)) (lf 2056419)) (node (node (lf 14698111115) (lf 864790096044785708) (lf 14698111115) (lf 14698111115)) (node (lf 864792845495992488) (lf 999887084851019808) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14564384981) (lf 7305739412282139934768) (lf 14564384981) (lf 14564384981)) (lf 3260685)) (node (node (lf 88253503491431971867082756) (lf 131955757334574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 7231952416195958210572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 120960776274080) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080980470881746996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520195) (lf 7231799294908138962958) (lf 127007083520195) (lf 127007083520195)) (lf 9003074085041039229124)) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 139651668508748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966988999) (lf 7231817313704694988822) (lf 14966988999) (lf 14966988999)) (lf 7315693645)) (node (node (lf 14295670933) (lf 16107700359) (lf 14295670933) (lf 14295670933)) (node (lf 1098977826827436180) (lf 1022399588314824718) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704738771141) (lf 7674593220167616217120) (lf 134704738771141) (lf 134704738771141)) (lf 16577781975)) (node (node (lf 2214813711) (lf 131954281644076) (lf 2214813711) (lf 2214813711)) (node (lf 4094124077) (lf 96763667513392) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 8560280143281303289912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195173))) (node (node (node (lf 122887) (lf 3440987) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 981890284097585206) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 8117288046444081840142) (lf 7047028805) (lf 7047028805)) (lf 135805324288199)) (node (node (lf 1140973581) (lf 139649520541740) (lf 1140973581) (lf 1140973581)) (node (lf 1369121227842846736) (lf 17047617728) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 184723389874192) (lf 8560036930209727168534) (lf 184723389874192) (lf 184723389874192)) (lf 17114718439)) (node (node (lf 1677910037) (lf 139652204912724) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 1022431474555158548) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 8117423164328507850784) (lf 52232641372183) (lf 52232641372183)) (lf 892989)) (node (node (lf 6375530511) (lf 1080989266438029356) (lf 6375530511) (lf 6375530511)) (node (lf 139650863194294) (lf 124808529051708) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810645) (lf 8560262132181328658494) (lf 1810645) (lf 1810645)) (lf 3457327))) (node (node (node (lf 79791760605869320014184452) (lf 3539303) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1080990366620762166) (lf 15637881001) (lf 15637881001)) (node (lf 6107521035) (lf 8117540248023215046670) (lf 6107521035) (lf 6107521035)) (lf 1080992019110461640)) (node (node (lf 14026940557) (lf 131953476018228) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1144031967324061780) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 7231979443291280621590) (lf 6107603027) (lf 6107603027)) (lf 811059)) (node (node (lf 14563877013) (lf 131956831461478) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 1022431474957811738) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 6789194543922755797030) (lf 122609976533143) (lf 122609976533143)) (lf 3514795)) (node (node (lf 3422855203) (lf 1026922976333217838) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 1022431477910601798) (lf 14161584323) (lf 14161584323)) (lf 14967054545) (lf 3309881))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1144030866067587130) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 738671706776043540) (lf 51132727140365) (lf 51132727140365)) (lf 1941731)) (node (node (lf 14161207443) (lf 139650191630390) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1080990369036681306) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 855768595756974106) (lf 51133264076869) (lf 51133264076869)) (lf 1728691)) (node (node (lf 10805797005) (lf 8412526040109193527340) (lf 10805797005) (lf 10805797005)) (node (lf 864792845361676440) (lf 90166597746724) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368585) (lf 855785088431390776) (lf 14564368585) (lf 14564368585)) (lf 3227925)) (node (node (lf 99517413499043) (lf 131956696973358) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 999876089398919180) (lf 117111747289283) (lf 117111747289283)) (lf 811075) (lf 3342661))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 864793395116589108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 5534689832924518449166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1859747)) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 1080983769819332666) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 882786895388966932) (lf 121510062301381) (lf 121510062301381)) (lf 2056431)) (node (node (lf 46732801155093) (lf 131953878687802) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 139654084722788) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200349672429731860) (lf 8117423161029972967450) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 134705476960436)) (node (node (lf 10805747853) (lf 1080963977670213676) (lf 10805747853) (lf 10805747853)) (node (lf 11584834534455803985946) (lf 1022418281623388198) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52233044189211) (lf 1044936275599523896) (lf 52233044189211) (lf 52233044189211)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 1080983769416679476) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 6789095451536813932558) (lf 15503777987) (lf 15503777987)) (lf 1892455)) (node (node (lf 9731940491) (lf 819749699107340332) (lf 9731940491) (lf 9731940491)) (node (lf 34637770711055) (lf 1026938375670366294) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966939847) (lf 7010483406417541988374) (lf 14966939847) (lf 14966939847)) (lf 16175177957)) (node (node (lf 5838921751) (lf 963882479503720524) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 1022399588717477908) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 7674638256163890004000) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986815065)) (node (node (lf 6375612439) (lf 8043735273822407524396) (lf 6375612439) (lf 6375612439)) (node (lf 4228341815) (lf 124806918275128) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 999903577189630012) (lf 1810525) (lf 1810525)) (lf 3162407))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 1080976072969388086) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 828740400788733966) (lf 14027399367) (lf 14027399367)) (lf 9076870067985174806694)) (node (node (lf 3288473613) (lf 12885991470) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8043744298613848326220) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 828744798835245078) (lf 16174948553) (lf 16174948553)) (lf 132507057856689)) (node (node (lf 3825410069) (lf 131956026155098) (lf 3825410069) (lf 3825410069)) (node (lf 105015642841239) (lf 1022418280549646358) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110882003) (lf 6789149506826970382372) (lf 122610110882003) (lf 122610110882003)) (lf 1148555360443678942)) (node (node (lf 1318945) (lf 837768490630152238) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 122052435230780) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070935) (lf 8191345268403510935620) (lf 14967070935) (lf 14967070935)) (lf 3309875))) (node (node (node (lf 1187973) (lf 3359083) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 131954281758778) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 7674521155976508391444) (lf 1663171) (lf 1663171)) (lf 1080992018976014504)) (node (node (lf 1204243) (lf 139650057429044) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1080990368634028116) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 8560280124589605617686) (lf 14698586323) (lf 14698586323)) (lf 2007267)) (node (node (lf 6107127819) (lf 17047617669) (lf 6107127819) (lf 6107127819)) (node (lf 101717107974313) (lf 1022418281220735008) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571222) (lf 8191183122324250886182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227913)) (node (node (lf 11476983971) (lf 16107700270) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1044959922616074328) (lf 1613893) (lf 1613893)) (lf 14832771233) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 918839889180065844) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172896167501956) (lf 8117234003248553295886) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13134568226422340206660)) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1080990366889197626) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 7969849205141493235732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859755)) (node (node (lf 10182981059645083369476) (lf 116561118552148) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025317) (lf 1022405085738827788) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 8191345245313766752282) (lf 119311307530437) (lf 119311307530437)) (lf 974903)) (node (node (lf 87971266199692) (lf 7822257251347178405932) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911211163) (lf 1022424878693253158) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287955624935450) (lf 7674728341350577111096) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244321))) (node (node (node (lf 172037) (lf 3211609) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 139654084329524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 8117261024846317568014) (lf 1646665) (lf 1646665)) (lf 65427989127207)) (node (node (lf 13758505101) (lf 981879285827190828) (lf 13758505101) (lf 13758505101)) (node (lf 91276186993368266130636814) (lf 1026940574693621850) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 999913480043151502) (lf 8191075027137100775446) (lf 999913480043151502) (lf 999913480043151502)) (lf 15906676909)) (node (node (lf 118209782145171) (lf 139651667558407) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 1022408384810631188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 8117396142730743578656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 729145)) (node (node (lf 1812127759) (lf 8043744281021662281772) (lf 1812127759) (lf 1812127759)) (node (lf 140200686117051) (lf 104460248924220) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 999913472794427452) (lf 6241820749) (lf 6241820749)) (lf 3326247))) (node (node (node (lf 204805) (lf 3457381) (lf 204805) (lf 204805)) (node (lf 12416524455) (lf 1144030865799151670) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 8191183109130111352846) (lf 14564270277) (lf 14564270277)) (lf 7047258153)) (node (node (lf 5436219409) (lf 125353251864622) (lf 5436219409) (lf 5436219409)) (node (lf 864788446778294416) (lf 1080983771027292236) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16174948557) (lf 8191183113528157863958) (lf 16174948557) (lf 16174948557)) (lf 1085498367919587504)) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 135801968320663) (lf 1022424877619511318) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 855774093315112996) (lf 135804653084887) (lf 135804653084887)) (lf 9408965512754617893054)) (node (node (lf 12953329809) (lf 131953609588782) (lf 12953329809) (lf 12953329809)) (node (lf 869299194036617376) (lf 990896378270679102) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114587351) (lf 8560289168072744091736) (lf 17114587351) (lf 17114587351)) (lf 3408183))) (node (node (node (lf 1253521) (lf 3539307) (lf 1253521) (lf 1253521)) (node (lf 11611234467) (lf 8412634134196832010298) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 6051252713483388846100) (lf 14698504331) (lf 14698504331)) (lf 909411)) (node (node (lf 5570207763) (lf 954863185486839862) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 1144034166481567830) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 7010483408616565243930) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 12550627475) (lf 981879282806931500) (lf 12550627475) (lf 12550627475)) (node (lf 106115288703145) (lf 1022425977802244128) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 8117423167627042734118) (lf 1777753) (lf 1777753)) (lf 3178765)) (node (node (lf 55528357437477) (lf 139651667558446) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 7010456379322219577356) (lf 55530505183301) (lf 55530505183301)) (lf 122060556402848) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 56628003266595) (lf 139650863104052) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 6789077437138304417806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 134705812644037)) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 963882483328925772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 6789095455934860443670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224444023323630321834)) (node (node (lf 12147957909) (lf 125357211557988) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319140) (lf 1022424876948422668) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510599237829) (lf 6789149504627947126816) (lf 121510599237829) (lf 121510599237829)) (lf 17114783975)) (node (node (lf 120956615032972) (lf 963875884916981804) (lf 120956615032972) (lf 120956615032972)) (node (lf 1126002723126591642) (lf 1044926379995193382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610379350171) (lf 8117504242315940200504) (lf 122610379350171) (lf 122610379350171)) (lf 3359011))) (node (node (node (lf 1220741) (lf 3342681) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 1144016572147777590) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 7010483402019495477262) (lf 7047028807) (lf 7047028807)) (lf 108203214782563297027211302)) (node (node (lf 3154255887) (lf 1035922481355735084) (lf 3154255887) (lf 3154255887)) (node (lf 1450033) (lf 139653279121508) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 6789149499130388987926) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194343)) (node (node (lf 963870386017198214) (lf 139652204494853) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091763) (lf 124804502355988) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 990879885126238240) (lf 52232775720983) (lf 52232775720983)) (lf 2056411)) (node (node (lf 6375563279) (lf 1080983768879808556) (lf 6375563279) (lf 6375563279)) (node (lf 1144019871287689398) (lf 108858295500860) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832853205) (lf 8117450202418946539582) (lf 14832853205) (lf 14832853205)) (lf 3522861))) (node (node (node (lf 335897) (lf 3408231) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 1144034164334084150) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1044913185855340558) (lf 15638143177) (lf 15638143177)) (lf 132506789404841)) (node (node (lf 14026940559) (lf 17046741038) (lf 14026940559) (lf 14026940559)) (node (lf 1080969475564830864) (lf 139654084526156) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16174948497) (lf 990874387568099350) (lf 16174948497) (lf 16174948497)) (lf 1085497268139327664)) (node (node (lf 14563877015) (lf 139653278638180) (lf 14563877015) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 1022405086678351898) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 990882084149493796) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 12953329809) (lf 954865381221548078) (lf 12953329809) (lf 12953329809)) (node (lf 97322144410151951708749891) (lf 1022438074846249028) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 14967087321) (lf 3211577))) (node (node (node (lf 1646745) (lf 3391859) (lf 1646745) (lf 1646745)) (node (lf 12550758539) (lf 8043735281518988918842) (lf 12550758539) (lf 12550758539)) (node (lf 51132458688525) (lf 7674566191972782178324) (lf 51132458688525) (lf 51132458688525)) (lf 614443)) (node (node (lf 12013707411) (lf 131953609588741) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834773) (lf 139654084608086) (lf 33538661834773) (lf 33538661834773)) (node (lf 8043744303020015894674) (lf 6789149501329412243482) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056403)) (node (node (lf 14698373275) (lf 7527082324569524437036) (lf 14698373275) (lf 14698373275)) (node (lf 864792845495992472) (lf 1044959918857977888) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441764553) (lf 7969822198936891752496) (lf 119311441764553) (lf 119311441764553)) (lf 3326221)) (node (node (lf 88255274378863047984037892) (lf 139652338729006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 7674674273965792755724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859683) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1144030865664933940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 8117243010447808053262) (lf 14430052551) (lf 14430052551)) (lf 9003074085041039229092)) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062946280693858444) (lf 963886881375436884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730823) (lf 8117261029244364079126) (lf 16040730823) (lf 16040730823)) (lf 7315693613)) (node (node (lf 7822230218758660702340) (lf 17047224325) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296204436) (lf 1022405085873045518) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307415701) (lf 8117315077937450762272) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 4228128795) (lf 139650863038508) (lf 4228128795) (lf 4228128795)) (node (lf 4094074925) (lf 1022424879364341808) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 8560289150480558047288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227941))) (node (node (node (lf 188423) (lf 3473755) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 131954281726006) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 8191075022739054264334) (lf 5973352521) (lf 5973352521)) (lf 128108608413863)) (node (node (lf 2214731791) (lf 139649519812615) (lf 2214731791) (lf 2214731791)) (node (lf 1369121227708629008) (lf 7896161338824648720460) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1513254010118275088) (lf 6789194535126662774806) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1958119)) (node (node (lf 2214797335) (lf 131955757719638) (lf 2214797335) (lf 2214797335)) (node (lf 135802505339063) (lf 1044959918052671508) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 8191210140623480274976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 761917)) (node (node (lf 6375858199) (lf 1144039661221216300) (lf 6375858199) (lf 6375858199)) (node (lf 139650796044470) (lf 118753900298300) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810637) (lf 8191345265104976052286) (lf 1810637) (lf 1810637)) (lf 3522863))) (node (node (node (lf 1187975) (lf 3178857) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 1144040761403949110) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 8191345238716696985614) (lf 1679563) (lf 1679563)) (lf 1080992019110461608)) (node (node (lf 11879587985) (lf 131953476034612) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1080983771564163156) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7674701301061115166742) (lf 6107619411) (lf 6107619411)) (lf 679987)) (node (node (lf 12416458905) (lf 131956831477862) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 1044959918455324698) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068439) (lf 8560081975002093977638) (lf 135804653068439) (lf 135804653068439)) (lf 3547567)) (node (node (lf 87650737709102135901454371) (lf 131953878057006) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624729795) (lf 1044959921408114758) (lf 13624729795) (lf 13624729795)) (lf 14967054497) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3539315) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 8486466146488078221370) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 8117306064141126238228) (lf 51132458639373) (lf 51132458639373)) (lf 2056429)) (node (node (lf 12013756563) (lf 139650191646774) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 1144040763819868250) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 990876586591354906) (lf 51133264076821) (lf 51133264076821)) (lf 9224480056518695862450)) (node (node (lf 14832378011) (lf 8486313016404165951532) (lf 14832378011) (lf 14832378011)) (node (lf 1531963) (lf 124805576097828) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 936849882932019256) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 125905692565667) (lf 139653278367790) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8117423153333391573004) (lf 125907840311491) (lf 125907840311491)) (lf 811043) (lf 3162439))))) (node (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 7822257255745224917044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 5903624714399380570126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876069)) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 1144034164602519610) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323589) (lf 990873288056471572) (lf 130306155323589) (lf 130306155323589)) (lf 1958091)) (node (node (lf 10182836929063844724740) (lf 139650460065850) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 139654084739174) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200348022960848916) (lf 8191210137324945391642) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2023543)) (node (node (lf 14832378005) (lf 1144014372453400620) (lf 14832378005) (lf 14832378005)) (node (lf 11584825526706189451290) (lf 91266109374502) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909905947) (lf 7969849224932702535736) (lf 52232909905947) (lf 52232909905947)) (lf 3522847))) (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1144034164199866420) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 693632411967373326) (lf 127008023044291) (lf 127008023044291)) (lf 65428391796839)) (node (node (lf 11610988683) (lf 819749699241558060) (lf 11610988683) (lf 11610988683)) (node (lf 61027123585063) (lf 1035945574925123670) (lf 61027123585063) (lf 61027123585063)) (node (lf 16040845511) (lf 7231844335302459260950) (lf 16040845511) (lf 16040845511)) (lf 16175177933)) (node (node (lf 84023517546404981246148614) (lf 1026932874152804428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 1022401787740766228) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117540287063797563540) (lf 8117360113933724549152) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7986815033)) (node (node (lf 4228128783) (lf 8412670155297269645356) (lf 4228128783) (lf 4228128783)) (node (lf 4228341807) (lf 1022424879901212728) (lf 4228341807) (lf 4228341807)) (node (lf 51133398294605) (lf 990899676335603772) (lf 51133398294605) (lf 51133398294605)) (lf 3211559))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 7046897705) (lf 1144026467752575030) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 7010591488410552565774) (lf 14564270279) (lf 14564270279)) (lf 1908841)) (node (node (lf 5435957261) (lf 112159112134702) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 8486466156383682871372) (lf 132503030833297) (lf 132503030833297)) (node (lf 1974481) (lf 7305739397988488773654) (lf 1974481) (lf 1974481)) (lf 132507057660081)) (node (node (lf 5972893717) (lf 131956026171482) (lf 5972893717) (lf 5972893717)) (node (lf 100617327796375) (lf 82470016352278) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 828752495416639524) (lf 119311441748167) (lf 119311441748167)) (lf 1148555360443678910)) (node (node (lf 158331889188880) (lf 139650056749102) (lf 158331889188880) (lf 158331889188880)) (node (lf 106115624272048) (lf 127550328954940) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827035) (lf 8191345275000580702288) (lf 1827035) (lf 1827035)) (lf 3375413))) (node (node (node (lf 1253509) (lf 3391851) (lf 1253509) (lf 1253509)) (node (lf 3154468875) (lf 139650863153210) (lf 3154468875) (lf 3154468875)) (node (lf 1794251) (lf 8117243013746342936596) (lf 1794251) (lf 1794251)) (lf 893027)) (node (node (lf 1543675923) (lf 837769595174993974) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1144040763417215060) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 8560289131788860375062) (lf 14295916739) (lf 14295916739)) (lf 2007251)) (node (node (lf 6107389979) (lf 17047617543) (lf 6107389979) (lf 6107389979)) (node (lf 101717107974297) (lf 87967574491168) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 8560118003799113007142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 17047224366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412128323) (lf 1044959922884509788) (lf 46734412128323) (lf 46734412128323)) (lf 14564335777) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 963875885453852724) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8191020979543525720078) (lf 1630279) (lf 1630279)) (lf 13134568226422340206628)) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 1144040761672384570) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 8117423157731438084116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056395)) (node (node (lf 10182981059645284720644) (lf 117660630163542) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025301) (lf 1022408384273760268) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530389) (lf 8560289133987883630618) (lf 119311307530389) (lf 119311307530389)) (lf 7986798679)) (node (node (lf 990879889287708812) (lf 8412553061706957799468) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1126004372998078634) (lf 1022425978204897318) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765561280206010400794) (lf 7969876246530466807864) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277089))) (node (node (node (lf 303109) (lf 3227993) (lf 303109) (lf 303109)) (node (lf 1035927981128999046) (lf 7527109351664846848054) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4899528773) (lf 8191048001141289992206) (lf 4899528773) (lf 4899528773)) (lf 57731273252903)) (node (node (lf 13758734477) (lf 1026915279751708677) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943850287122169894) (lf 131956026638426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074081079438) (lf 8560009908611962896406) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 15906480301)) (node (node (lf 819738705199775878) (lf 139651668041804) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104703966975552176150) (lf 1022413882368851988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 8191183119025716002848) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7047159865)) (node (node (lf 4228079639) (lf 1144031964639707180) (lf 4228079639) (lf 4228079639)) (node (lf 140200686117047) (lf 138001460478012) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853205) (lf 1044953867785797692) (lf 14832853205) (lf 14832853205)) (lf 3375405))) (node (node (node (lf 204817) (lf 3506533) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 1080981570527608886) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 972855590743670798) (lf 15638012101) (lf 15638012101)) (lf 13282128667113555558440)) (node (node (lf 9731956877) (lf 126452897726510) (lf 9731956877) (lf 9731956877)) (node (lf 1080969475564863656) (lf 1144034165810479180) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14027432081) (lf 8560117995003019984918) (lf 14027432081) (lf 14027432081)) (lf 8892402629997261095088)) (node (node (lf 10268893333) (lf 131956697243748) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 1022431474689376278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881943) (lf 882795691481989156) (lf 122610110881943) (lf 122610110881943)) (lf 3162371)) (node (node (lf 1319057) (lf 139650190983214) (lf 1319057) (lf 1319057)) (node (lf 106115221553312) (lf 1022425980218163268) (lf 106115221553312) (lf 106115221553312)) (lf 2089183) (lf 3424567))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 12550774955) (lf 8486421110491804434490) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 6789122476433113088020) (lf 1679437) (lf 1679437)) (lf 909387)) (node (node (lf 1812127763) (lf 981884783251111990) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 1144039664039788630) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 7231844337501482516506) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 14698111123) (lf 1026915279751725100) (lf 14698111123) (lf 14698111123)) (node (lf 106115288703129) (lf 1022431475360464928) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401685) (lf 8560145025396877279270) (lf 5973401685) (lf 5973401685)) (lf 3195149)) (node (node (lf 55528894308389) (lf 131955623100462) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 8191048000041778364428) (lf 55531042054213) (lf 55531042054213)) (lf 122060556337312) (lf 3359043)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 7896125296833490157620) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504451858438) (lf 675618013457858574) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 134705812644005)) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 981896881838440524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 693636810013884438) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941613)) (node (node (lf 14295441557) (lf 126456723185766) (lf 14295441557) (lf 14295441557)) (node (lf 1098979476296319124) (lf 1044959917515800588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705007239381) (lf 747685503100567584) (lf 134705007239381) (lf 134705007239381)) (lf 17114783959)) (node (node (lf 120957017686156) (lf 981890283426496556) (lf 120957017686156) (lf 120957017686156)) (node (lf 33539064504365) (lf 1044959919260631078) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 8117540271112959230008) (lf 122610245066907) (lf 122610245066907)) (lf 3457315))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 918839889314283574) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 7231844330904412749838) (lf 5436416069) (lf 5436416069)) (lf 131407277777095)) (node (node (lf 79174434898054) (lf 131952939147308) (lf 79174434898054) (lf 79174434898054)) (node (lf 11215841098488869093392) (lf 131956831944806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 747680005542428694) (lf 1712209) (lf 1712209)) (lf 17114734831)) (node (node (lf 963870385950048390) (lf 139652204896340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 1022424877485293588) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 999887084515196960) (lf 48934106488855) (lf 48934106488855)) (lf 2056379)) (node (node (lf 6375858203) (lf 1144034163662995500) (lf 6375858203) (lf 6375858203)) (node (lf 1144019871287689398) (lf 124807857881148) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 14832853197) (lf 8117504245614475083838) (lf 14832853197) (lf 14832853197)) (lf 3408175))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 1080989267109118006) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 8117423154432903200782) (lf 1663051) (lf 1663051)) (lf 132506789388489)) (node (node (lf 10805715085) (lf 17046757422) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8043744303011894837332) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 999881586957058070) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 10805780629) (lf 139653278367751) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 84669039607834) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631447) (lf 999889283538452516) (lf 122609976631447) (lf 122609976631447)) (lf 3293443)) (node (node (lf 1335331) (lf 963872580610506798) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1022439174357893188) (lf 13356277955) (lf 13356277955)) (lf 14967087313) (lf 3227961))) (node (node (node (lf 1646761) (lf 3424627) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 8486457139288823463994) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 8117288049742616723476) (lf 51132727140421) (lf 51132727140421)) (lf 13355938164704931299370)) (node (node (lf 10403111059) (lf 131953610235958) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 1080989269525037146) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 828746997858500634) (lf 1744981) (lf 1744981)) (lf 1859795)) (node (node (lf 981886983751221386) (lf 7822230229749414133804) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 833265998702641304) (lf 1022408385884373028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384969) (lf 8560118009296671146032) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 131956025802798) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 8117396131735627300876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 827491) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 8043744285419708792884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503794375) (lf 8191029986742780477454) (lf 15503794375) (lf 15503794375)) (lf 8707908163813707907236)) (node (node (lf 81000834017446539126980612) (lf 94567060062252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 981901279884951636) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027382927) (lf 8191048005539336503318) (lf 14027382927) (lf 14027382927)) (lf 893005)) (node (node (lf 1237015) (lf 17047224453) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 78071969841166) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 8560036935707285307424) (lf 134704738771093) (lf 134704738771093)) (lf 16577650871)) (node (node (lf 6375612443) (lf 7896125292435443646508) (lf 6375612443) (lf 6375612443)) (node (lf 1423171021246464044) (lf 1022431476434206768) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029609626) (lf 882809985133166652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260709))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 139650863120438) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 8560009904213916385294) (lf 7047094345) (lf 7047094345)) (lf 9076870068535266394310)) (node (node (lf 3288473615) (lf 139649520558124) (lf 3288473615) (lf 3288473615)) (node (lf 106114751766697) (lf 8486457149184428113996) (lf 106114751766697) (lf 106114751766697)) (node (lf 1712333) (lf 792716001816215574) (lf 1712333) (lf 1712333)) (lf 2089199)) (node (node (lf 3825410071) (lf 139652339114070) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 1022405086409916438) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8560262115688654241824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 208914457788476)) (node (node (lf 6375858191) (lf 1080990365949673516) (lf 6375858191) (lf 6375858191)) (node (lf 106115691389105) (lf 124809065988156) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 8560280146579838173246) (lf 14832804045) (lf 14832804045)) (lf 3244337))) (node (node (node (lf 1253511) (lf 3211625) (lf 1253511) (lf 1253511)) (node (lf 3154485291) (lf 139654084345910) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 8560289127390813863950) (lf 13758980291) (lf 13758980291)) (lf 8855486620552901755048)) (node (node (lf 14027071633) (lf 139650056749061) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 1144034166347350100) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 8117423158830949711894) (lf 6107586627) (lf 6107586627)) (lf 1666396739890462770)) (node (node (lf 14563942553) (lf 139653412855910) (lf 14563942553) (lf 14563942553)) (node (lf 3825655833) (lf 1022407286104293408) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 828753594928267302) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 11208532131) (lf 139650459451438) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1044959922079203408) (lf 14161600707) (lf 14161600707)) (lf 14966988961) (lf 3391803))) (node (node (node (lf 1812045835) (lf 3252619) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 1080981570796044346) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 6789149498030877360148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941707)) (node (node (lf 14161240211) (lf 105565599604794) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608782372) (lf 139654084640858) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48933972254741) (lf 999883785980313626) (lf 48933972254741) (lf 48933972254741)) (lf 16443547861)) (node (node (lf 10403094669) (lf 1080962878158569516) (lf 10403094669) (lf 10403094669)) (node (lf 34638710399003) (lf 1022424878559035428) (lf 34638710399003) (lf 34638710399003)) (node (lf 977398781112287384) (lf 972878680487854136) (lf 977398781112287384) (lf 977398781112287384)) (lf 3293461)) (node (node (lf 125906229436579) (lf 131956831207470) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 8191237151226128269324) (lf 125908377182403) (lf 125908377182403)) (lf 1876195) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p27914 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x350c2e18a52864704d4117866306be32ec6b38323199e215c5cac12515e1215e6b78b950d663bbc42b88870f7204946bb8aa915ea0acc1d6826514fd35de09281a11552075468f4ccf824a27ca1afc35f0f23085c74e8ab686bf08dc05c89e513e60aec0ea81250f86333c657884306be1e440e3408f816e023404786949abb016c08387790ec5330e6ae8d77064a330a784c4b309620f742154f078856180c1ef86fc9e0b1a3413a82730dfa3c0e27684ef00510256346868b012a38f2780c197032202140584eff8d3a07c41404e978092158a677c2c71d2d329e137817b053130de61b8ca7035a33ba77eccf1195606b461d4efb8d723be626086d09d2f1ae474b4ef7874623ea77ac5f91ddf1acc3888eee9de7191c3664ef189ae14b2777c2170c651f76162829c8ebf1d7c3ee4eed8d3217dc42387c7111e184418185010e7d1f3e09288870f9e0cb2775c7cb0f6721c43d94ee9806600e426684969dcf1ae426384b29bbb09946ee4ee5856a0aba74ac6b91d293b8e35a86cc8b2b00d40198011001e065c0c6859502ed151e2a386fc9dc3126c2b24edf84ca0e8c1c04edd8b7614b276dc2ff109b213443887ca9db3212c44387b09daf1a243684ed58f761f8a43bc88709ae21da769c5bb0a4d37ce6f986de9c6b172c2f842b18d661c4410b8e3505613b460f88b7c9d9f08d45cb4ecd899a16f424b4eb580b63ad40514ecb89821b2a764c6b70e8d351601b80391a8a359c3058d629d8f1ad43204ec58d723a8a761c4e50b6a14b2760c2eb06a13afe438884c8ecb21fc3b2805a9d2312ec748805a9d4b212c4438894940b054c03c478391161e0a4c4c15d1d4921d644988750dbd25ce5028989073225ca502c39b073a281275ec0c9038d3aee4168779911a1de275cc9810732264a75bc05b01363ad63b787629d671e340e34eb1910e1f3a757c88710ef21dc36f482f90fe20ba756c8590fc538b6387853d1c5a18c2755c049095d1dbe446876e9d531a3c34284b09d4f057c752c0dd00f13a8e26386ca9d4322ec1cd89069d3f037c03c4e9d839a0f3a74dc0ab05313a661f285029d2f13543684e95898e1b42749c7df0f993a463b2887f10213a3e16380788f3b21fc3ce4e8d92aa256403c4e8b8e661cdc1dc4e8981aa01e2743c4d500f13a160b080788a5f0b2c1648078870b09841cd83848a4f149c373852e9d070bc41778e3e9d030b740b38de50b161f9e3f387ed108139ce3898e729cc7398c3a34825910e209273fc0e100f139f63f687e69cf71f4442cc87110b139e616e83a5070139de6f8888e9ceb1a2c37b85a09ce704941994e7184ae0dea737c4c1095d39b617583ba9c8711742464dd3889e01e26e8c7371ba20e546e982ef05e2390a3b3c76700b5374639b869304e609d46e84e6b8f1a1f5e43f87d69cd3115403c47db90861f6a733c4dd0a7d39960e885ec8f5f18f4330475f8ebe1eba731c6f1071d21a643486769c831adc3a248918e6e1bec17782f11c82168a3acc7591121100e201848c9cc31ba437d85289cbb1abc72e4e5f84de39760578298906f227441b4e5b8d6e1d2a72cc12519c1395e07b81368ad3139c274802885a7096416642cf85a601bc16745638ad21bbc2b14e558d721a52729c46908ca00a2728c429096a12ac06a80b68c6b17e431a4e4f8c021af4214871b0c8939362b985ea9c77117471d4e4b8e2e1d12724c6010c0a08aa723c1d306d60f22432c75f10ca19da433c677055e219c44987b6907f092c166475b8eb620fa722c0af053520e644988389c8711b4720c46b005138fe231845f005138f630186050051202e438880a9c771abc7064e3989b6169c2c44e37816612ba3dec5ff0d5a38323aec75d0f7938d63198e338f7238c644388569c5f0994157437586ea19da716c85910e2209a715c6890d0a0eac1c74e298cee20f443888689c4f099416e83889c4b05540974e23906e227444747bb90e21eea710c0f1023908a602382288ecf21bc3b34639808e18e4115431d806e09240ef820886270c4c374831c9c3f011c12582289c3b0b941c74e1b825e1c7c098454d85c60d4a2a2c5450a9a1bf270cc03502b201e2703c63d0892381a70bc1df040e081470ac701062d384e0ef82069c230c5c18987011c1f095433044a5894a383c215849b07ae1232707c443088a1232706c73704de1a52703c0471c0d382e023824d00f1382612183609c0f08b4013842a9c0b012422480789c0705e418d4e01830a0c6a36cc6db0db219dc3198867112621523cdc88d0f3537fe124804703be08b26fec047049608ba3fec88b0ff937ee26580789bf31f743f2875f0eb6223c41f858d0cd21cfa6fbc45300f137d66fa873f111e1d7c3ee8873070219cc36f4df58cce19ac36f83811be721dc44387e08b5f13942d78de18e6a171c6f04df1913a1f726e7cdcf0b45367e6cf8bf908f236826edc5f70d3a376a6f7c2e5063537b641b84db07e21d7c40b85029bd717fc30d4de983d20ad41404de7823606426f2c1670711378e0e4820100f1174639a84eb0ba23786233859a9bbf1cd427585d108ce168a3efc8930fbd377616d83809bb707c43084dd984de0e4a1bac89310cd0dce1ba807306e5375e26d85a90b1137560b383849ba7168437d83949ba316846e7c4f109e600a232ec7190e99196e32d80770cb9) (q (ReplayFast.packedGroup 6 0x95c1b84ec989ba15bc6eb8ec78a7a3ad6412883a9c4f395c2c643239c4e0c8a74ec5c314a6297c6b2c467110e1bbc6b24e818c9218c634d863086470c8c6e78e6300da297c44386bf0dde186c3a54a578b4e295c43f461b8d7e293c52d85f911f227343598e17148a12fc22e861a9ceb080c18a4e639b9a297a72fc83910fd396e2dc85f29caf388c39f4e518d421cfa725c5bd0be5392601080b6880712fc22e86ab0b72100a722c4bf08ba12aa71cc60d0a0638b640f884e86470c8c713ca5f0b82221c6e686ef149e170c713432394be296c4e683231b9e12fc52286b30bf21afc4438dcd0e961bbc5278e17947a0eb451982651c2e389e52984671ac9385e34f84591c5237226e7c5cf14bd373635f8d749b9313742d58d9d88b216226c9c5b10b3535c634387449acb16cc2cd4b9584a208325a2c2c3057e01e252bc5031313206c41d4323864623d652f88738e2e1734443485781ee04ba3c8c4590b190af63b187c305791b762b1856109de04ba318c3f10c190d7e34c873e86470c8c1af8a4f11f217042e18a5f14a61afc784846701a6186a1afc323113a297c52d88f9147a0d7c324872b14ae1afc2e78f090c62034c33f861a8c6337f452d88871aca1b843178deb111a364a1afc323113a293c09a8a5b139a1acc2e78d9d19ce1e4439686790cfe18c43a58b4510aa0e841e183ad10e61f7c1af8a330dba066413283888f230c8c44e8dfd149e04d452d89cd0d6635c46e48d9d19ce084c39681231b9a15fc3c8887309ba16bc529479191f223d442b86bf01721e4244ec2590cc5224e2e788868c6319fc33c870f0c62103c25544ad8d0e12b2191c8f9064522361eb842a911714542bf48878d7e1d12442c74f0ea921fe22c8e3890fb1af472848578082215a43dc02b1d6921e61308b94811f010c04748738bf238b2438c3a51d0121be39a8dce90db00dc70b42b18bf20ac2435c7331cc5129602484a490d310f425d47dd8d521f72431c257131121863578e4490a70e8c713460d8bee1832083c02d020d18c62fc863083eb00bc0fa41f7805e07da0f9c02f03e50fd601883f487e700c41f943f780620fda04fc02b013d028601580a0813700ac04d409d80560272051c02b0145049e01e8126821700b4085421b807e086a10ec03f0439086601f8218844300fc110410f805a043a10fc03f043d0436016810c821300b408444138082104a20ac0410829104602084108833010420c44178082105a319c5f90c65206644988189093224c4244795913a1e521eac89d07a91da644e8768908b22744294821913a2082006c86f00191fde43787f68f3f21bc3cf477390de1dca409c86f10c11f0643787c0900721bc409480190de200a3a9c87f0ea51fd643f87f48f5321fc3d4477b90fe1dea3f6c87f10011f4e3f687d28f6b1fb43da47878fda1e1a414c8451051207e422881e901b2114406484b90e221a20eec87103b9210e44388848f93221c3e4481b910e206a3fdc88710951fae3f587fa906b1fac43148158fd620d2403c7eb10291fce3f5880685c3210c17047c390861f0a3d5c8430f551e8642187a08ea322343a847ef911a1fca3a7c88b0e9d1e9644587a48dbf21f436f47c590f61b7a3cbc8790dbd1e5643986de8cef21b433b476b90d619da1eac7ef07a90b863e282e083bb1e5c0ee47698f2a077202dc76b00b51d8e3b4805a8ec31d8c02d47558ec2016a006c75500191d5e3ab800c8ea71d4c00647518ea20032720c3f10d36120c04b829b1c5707a4308460f8bee183a308c5f70c2133be3548cee9c4b01147124e218e663b2270ec6011d8d386e3538efa9c271abc72f4e078d4e3ba26ecc7371bb137e63998e5a9aef1ccc7204d758e66392a6b9c0451c3518e612586389adf09241144d6785d638aa6adc0351c4134fe0228e56999f1cdc70e4cc98492384a663c24f1c0d08ae023822a845b011c1164231808e08c2215c04908551d2639987488e8f1ccc3a3474b8e661d2a3a2c7330e891d36399874c8cbb1ccc32e422f808e08ba103c037040d167e39a859e8b3b1cd42ce45a38e6a168a2cdc7350b35168639a85a083cf18140f343e38c060f8a322c6010c8904c60228130826701140994137808a04da09ac045026902de02180b6816300cc058411d806a0472097c045025d18762ff861c8c4317fc31046438c02190a320c6010c8118fe300863e840b00dc102420d806e0832104c0370411082e01b820a880f00e4203440580721012205c0390815102601c8408881b00e4206438f8e6e0e3a1c8c73707210e4e39b8392872b1cdc1ca461f8bfe187a311c5ff0c45330e39a8e74997b011c7244323997a0c8a5cac39b172932f652f867f0cf228f474e861a972b059c6fc8dd48c37173c784861b09552d1620785cf095527fe0e883ce86470c8c35f8a5e864723dc191806f14be1e4639985cf0e8a3c24376808e8e9f1d3c006461b816e008421543238cc608bc09a80790646186c6618d3e8c3704d411786630c361cac3948d5b197a27fc10b8b948c37296c3248a570bfe1cac3948d5b1aea18bc2bf861b1ae50c8e69f8323026a08bc331872b0e52359c3c889ff93fe333c324862f168a33244fd8cc70afe186e37f842b07ae186a6b3ccb5024a3a745544323864634fe74e8a3c90af10c4748435f949e34fc2bf85cf0b5e) (ReplayFast.packedGroup 6 0x404e46138056031c3aa44878c26121c2034feb9fd61d8280bc6810d26124a734c15d01a2374a00cc01900260584734501586160472800c44f0d4e40027fec6630f871a9433044b38e02188a256c4ad09650ae63b187c305711e667fe8798a01b403408450138dc21bbc29450118cf21a1c249500f8b7e14a2806c7eb0f01402e21a8764a01301dc16a43578e321d221a7c3570de20d3a803c25b1ec140160a380e70a6e049a801c8590f2d400630984069fff0b9c17683769ffb1e9410d4fd3819e3f4a7fdc61908113fe607e86fc9fef039c0844ff58c2e08227f9c6190cc93fc6083800701353fbe1a183370df93ea67d481089fdb03a40844feb8ef204227f4c1f71fcf08743d287989fcb1e843bf4fe3864a076410e4fe185d200a27efc6f90dda0d527eec25104113f6e381811b062e0c6c7ecc253040d374e01c8dd29faf10f40658e909fab1cdc4b94fd3810602c27e8c23704393f3e2de8f249f9b0b746fa4fcb82b20c6a7e4c4fd02113f1e0698e8b011d3f1619d81349f87137426c8ade911b110c4464fc183b207ca7dfc28d040d3ef659e82fd17013eee06982cc865f16cc1974fb982a204d27dbc6bd044e1912197c32f0b9e2bfa7dac3e300513ece0d68c349f630bac1d583909f5f13647be4fad87220e4c37886890e8d3eae34d8f0a9f531dcc3be4fa788b2120a7d2c16307293e8e07b81309f430b641964f9f824a0cb27cec71907621d1a7cdc2eb0df90cbe19785cf15753e6638186fc9f230bac1d5838e9f071af438d84290c7d3d8622a86649eaf07c43074e1585b23aba197ce15065e16942e58f8309ba3d5c53f85b902ce3d827c1c5a50b1616240b384591f050cbe2c0832f07560bac2d285cb0b7a0e440b18f609c2b173c7c88581065e172c2dd85bd0b4a2a447ab875b113220ec40d8ae915aa2bd42b7869f1e26141439f8b0502060e64516836305c638527cbc3991bb93e462c0832f0eb622642ec8f909f2b0eac7c9c36307913e4617583ab1e7216941e4836313863dac5164f8f86c60b8c7334f8d874e09946f24f8b8e320ebc35f87469f0f0b6c7bfc167070d3d760f882fe9e8b136c2c54f0b87e2184273ac2030635399e08d8f449b9b094416a4b738d7e1d2a197c32f15fe399c1978b73064637345424e73842e39ca72cce530d29373616e83a51e4e2bec4fb85f90e22085c2dd8add1b9a2bac26c8e730dbf1f4c36f4b73865e399c57f8323075a27dc1d486bf0e9a1c5c5758f5d1cb1295e3808e7490e30ef41e4432f8b4a0c8c785832f152221c42dd8ae890e3136c438826514010cbe2dd8f0b06461c347338ae909b616f40e88ad510fe20ec3ad8eb1104a3df457a8a57145a3dfc35e842905b20d7438d86450f8a083c5b9832f03460caa52bc32315d22b5434f8a0114ae2c1c172871b0d7a10a4322863f049e08a4011827303be0e540c0831b06261b9c1b7812f0ad5295e43f883d10b21d6c22c84db0bf21acc77a876b0c8e1ca4324825f14ae2c144e183e50d5a3e1a7c4c4bf08ba3cae35e8f2a9f0f1c046f54f858ce216227b5c6a11ed53c2e73383231e16399c7bcc3ad1e9f1d243a586f11e9d3c2e3868dcd0b7616947ab8f0b14fe29e42b78f7910fe3e0e2de8a709ef320ec42088251cfa3d6c7bc4e678b9e2bfc2e785cb06462bd409287130b7616f45748ad510fe20ec412856f1ccd3e0606581c69eff28b45838f6985b23da27bec1251ef715bc29f4f7994fe27cc0b388529eef15bc2814f758d3e395a7b9c14f025d3dc6101861c9edf1c6c3204f6d8e22085c77a8e7b9cf60caa7b5c39d0e7d3da62fc87111d5d3d9e17283909ecb1c0c08d852a9ec709d41c94f618b1a162c22c84dd159139e6130839b1cf13c2e0b382dd1e153d7e3f4877b020d3d7609b8d3f01f20e427adc1251ccd3c2e438858b0ce63c2a7acc69305313d5e26e84db15b13d5609287131ccd3d4e16e83829ea3055409a422f849a08ba7a7c689071d3d36381811b0a513d2e37f84069e9315cc7a3c4e30a513d1638183169e8705741bc4f4185ca0c5a79fc151025d3c3e26c8f0e9e7b080c35686229e7713642814f3984de0e3a79bc4610b6e168279ac2e50df93cce1b680789e6309bc6674f2f84e609d42b44dcf83f60a5a191c3231b9e3c9c52f4d9388c2364a796c4bf0b6217ba795c42909553ca61ed84049e4f1c5435d87449e4b1abc05784929e471fb44084f219d7e183278fc3f10d361364281881d102e3afc410860d0a7a191c207863e9e3b16ec2f94f1b83c6081278cc1751ba13c5e23085b102ea168278ac699107a3afc30781e9062520a641487c49e2713742b78e9c9cc7115431f4e17849e1992685c1cf0be5296e08b8196949f093c11448f581ee35ca191ca5f11ea119c19184c31b9e01c435f888709621bbc30d85a2948b07442f848f594a6373c47a85c31cc6293a47aca5311ea293c19184c31b9e01c452d85f9147a297c35f88870e961bbc1d689cd14661acc70b8167148a117425584b1088e112430d8d0f0e52342a788c3f30fd6016a787c56f0a793c3604784ae9e171d6c3e24e9d87e2295a30dc08b016d0c8e6e78e63149e3a7452f8a5b0646373c7318a4f0bf228f444386bf0dde1d2c30d83c100da13244e685f10bde1acc2bf8e170b722912784c0f702a604ba77dc25b0cbd3bbe13783949dd3))) (q (q (ReplayFast.packedGroup 6 0x3f02866c67b219940560ac9014a0a71a948294fb78e3a3eda7dfc2511f7d3f160a98fc4a10f110c84350a1889a428279ec7011e7935be0ef8d6e999300dc6644c4d83420694626517d876241528abc2e922ad3a0e71f8e8302da0e5275dc1471d7541ee380820310c241ec138826d00520ba4088831aa2f7444431f486b875a21aa8bcc2e306c6295a8bbc71d0c893a1612b8e84a2eb0944102517388a61b2412c8664a2e31554099516fa04608a28b6c8750f9a0caa8b5c43d019a1d528b4c4510afd448e29786628a47113c89145138a26148c37e5093a12615c28b3c07700e20a347df801f0161459603b80710599458e0ec81f485ab1ae416a51618cfe12c27e4c61904110fce07481471f91001601887f50eca00141f9515f81a6186a8aec2fb021d44ce33c8689052d006e00d84069bef036c899409384b237da048c09301221a528adc0e104b21b24168515999ae06a460b515785ce00a28aac45d0925454e0138206a2a31ae422e86a70d29453e34f84590b5611fa74fc1511d3d3a4e16e83331d260e0279ac7371e6945367778e0d229705c40b68e3ca293034c0474f3b8b5a3cea8a3c2e30629451617583ab1e71450e30185ff081145061b1854ca27f1a9c12c86c91ba61232881c43707a6440a7fbc13b1fed44f62ad8130a277054c19d812ea27312b4446911108ba1af42585137880a44441ec84aaa26b1af483f5133891202c27fcc0ff1ff144c623d912f80fa02ec04e512d85161a52895c44700f144a63ba88070971449e3f9805aa24b03dc0c6429d803a02da14ac2950d020a72873c15f21cd448e30c8660a24305841bb511f882a43941fb511d8c7a08b288dc44f08114466224842aa22f08148488208a22b0584889c4550afd44461eb84430809443e06384790139443603f809c882310c4208510b84b601e2884c6a50d99441e8148130a20b0d141a586fca20714ec208510181e204c219ac33d066a1bf287fc2551c0943f6272859ca017010480550fb8022005c03c430d801e005403c4305861a0c1437e4ff18ede3fc287cc47d013943de1ec84068917122c28a8404a1eb0c14104430f84b61982183c11d060e0c3c37e50f382863fb2043c08701121a52878c54f21d143be01681c70f161e343bc90ed8eca000c08450eb8c32101a7fdc44f1ff5420e12490829fd700b47f5409f80fa11e404f50a38d52428a874c1551f45439e01980d700f143963f787fea1c71a9476250e181d20bec0834ff3889e3fca86fc617063943760aa854f0261436e074814709fa3aee0848ebb0ae1155e2ab80fb0261436607b8e24a1af007c05b50d5846a07640fb50d384b6094c30e4df781c237da868c84910a9433e0458e3ca19b1a348664b79808a011c7ef4b35966a2de45d282fd16612c8e05e8b22a19b0a6c85e8298a173040471e4ecfa1722f6421b8bde96ef2ddc7678b80a1970bf47e050c98efa0422863c0cf218b020c05b50c3806e00cc14d50c1818642fe03f809aa17b17fc3028fdc857b04fc15e4b35a17a2cd417b8b2aa17b0be417d8b7c9f970dcc7e5837896ef090411d8b76a17700c40178b7ea17310fc21d8bd09fe31de47f850b781a60b5285ad0b5174208dc5cb50b5848a08ec5c1454b888e152a859c6c91df542c603a807706f542be2ff860104b6198403a837aa13317fc3029098a15b37c43e34ee18dda1bdc7708566a15742ac5d4c7290e562ea2855cbab0e5a2f92854c4550cc1429e33a858ea14b17fc3028255041138e634d83f11c71428e16386d0a14317fc30185150811152e30086030a9610aa15cc2a10571427e242844b080d4276160825b0d9905ce01a8172a13708ac1aa509984a6082284bc24b045505ce07980851c7905be0b9816f00513dc63808f708f5f11243d750958ec61f6c7045093900220c2848c6ad1bd5423e2248660a11b05542a98132a11705542a99089888e15fa3d7c24f0f5d421e1eb84088abf15642af86fca10b09341164d5b829e356a841c1df040942061778273071d41fe3228a4f0c7d41f631182551bd541ee35583fd0c4541e6357829aa0ef036407084909ba305d42db8dd0a0eb034430d48918df62242437c69304e609d4437465d87621972839c3ad1bf141c61f89044a0df094c106506d8a56122c2944f9989c63e627bacdc90b563dd236ac52f0da71b5433c86d29d971a9c765506b82a204c2834c3ad0e8d419e2148f8320c615ac3228e25049e008c114506582a604d2448c5a308da2242831c4290e361582830c5971ba1417e3b28eb2a0bb1ab414c4f9b8e6e3e6a7f0c26d04e23f8282dc4670955416612882cca0af17146c9505585d60e3a829c6510d6a1b2a828c5790be135d635b8d74a09f1ca4281504d90961e5a825c5cf1e4d4126794840507ae1582823cebf10794116306847f2087203442750418b921d1281fc255041940f6227840ca0771ccc38c903985c61bf281bc2610701390e25f8e42a06b080c3568296a06704541b78312a0630ba40888316a05f0a7414c81fb04e200a2715c3e51c553dc63568f70a05b3bd410b87d390b61f4c199502b854a0862814c0fb01f21bf2813c01f204b034405b449782aa154c098448f892e19fc247502385de09cc1ca5021820e407e1b087db0efd006612d8018a03b18bc10d501b803e009c20380b10dfe07f4356861ca033) (ReplayFast.packedGroup 6 0x49de1ad8730a4e71a7493952759d5e162641d8588931314144c485889e171a6c785863103d2191c89986cca4e70b6c1cb903703e2448a938c3f1209e18c2937cdf1108d49b6171836306a139f60b38f8d23ce1f848f885909c5b19443664dd587e218c47168f3a9137059c2d48dd50fca39f43ad889b24d149ae16283caa4d31cfc33491aea4cf17440be8ddea4cb1a2414c52638d4a37aa930c6a90531497e840822aa4bb05d47d850958486425292dc5b72329496608a8312a4af37c47bf52558322065c0428176a4a71c641d78e20a2f705d4777446d8d2611ac23690c3005135c638a917a8b3f16742cf86ef1ae1494616e924f9f5e13643ef8822a49b1a4c2d0524b806e00d418d513588521c6c89a52498de21d328bdc6b522f5219e2fc86b3042e219a7d2c4db112a223c757883705ae3e9483c517b8ca245ec6f5521382ce34123efc7df2425491e38e8e1ca48b09241155243812205da920c1751ecd40260389008a47f174c443523d8742388291dc0ad0599484e9098874a2ab1a9c2609154a473315c66f81a11a7548de260845d1e4948d6172826f229a21840fd8e82a467112c206523182ce41e28dad1b520fd26fe4dd8649137d48be8f28494a2fb09bc8be522d85c604541b383169e8b20e47a2522b889a1032914c0d1011d3a7626d8e9ca2db136c8b6522789e63cda8f4c4d923d13dee26c8f7aa44b05d40c9522388c23f3a6f4c12d09de040230ecde90c393c1638f8f04a4431dec408521f87763ce290ec1531ce1486e2d685a9159d486624991dfa3be12526fac2dd1be9485e25f85eaa42b1af431f51ef89b247ba909c6730db60e026fac4d91be948462d48f44a35f16a48d7520f85ca0e527cfc7131f3d47fe1f891fea41b06b462e479d8f3a1dc485f4df58e2637d2905c047009219127e6c70d1f99120622c8480a413077c11543d98d761c541ec520781d2041a902c8110fea0fd28f7c5f923dd480e23385c70b3d38c67188ef4a40338b430851ff8a0e3e9c0818097031947f634e860ca02f02bc80b8e5ca087410c7d351fb8a06207c3e246cfa2661b3a8fcc86d06253e9e2d38fa69eef1c0479e8f71040639d452b90d3089e0a540558e1897eb13647bb4bf397ea11dc5f951f780ea47d60398664a3e71f842c791f18ce23aba8f7c70f1d5d0f6679e83d920f609b4888907ea3db422c2564caf8b7a02bc7148caea3d7191c7b8519185ce46428f4c56f0a09224635f8890a3cf20ec4208eaf1cfa19cc1c451c59b3206d462550798b4e47121ecd07b07b138a60e5811518c1350e2d384591c5132be3578689202241e486182011bf530fe6a18c3f037632ba8c8c26d2321479633f86930535224622e889087b317fc3568f3d07b247728d4d1a902ed478e01b8033052947860bb80f3032d476e1ed91da9ef71c2c7bd51df899610228eecf3d1ee2476e2278404a3b312fc8aa51d7804a05da8eacff902ed39d63808e749b2b0a540bf831297ef365423c8bf69c2b1c3470a516d8bf245b28e9c07300da0b328e8c0d90161473e189831704a21c041034e299c5247128e6c257059945660fd829a9a8305fc18582949a6f30cc65181bb1a6d34be07b913a98f330ec65581bb1a81314e8ac81a50342314a626cc4d18f13336100831298f334bc65081bb186131366268ccd03523052630c5bd015e065a603cc6118f206ec60351cb80de01b41bc4891897e12c2437c86f11220e52646c5011919472637785a2a38f17e4388916d842e45b28e2c4db2389390675f880b1c81471622c858e87b30f6434a51c38d0e12328e0c25706f146fe2268408a37b065c06c8f00a377314469a81a119a946e61dd8390a36f056c08e51b58092109c0144e638afe422473151b39c52163a786c6890d1a1a4c78651b182aa04c28d7c4db0b1d41f68888deb089241f21f0c3e109e941f683e86631bd546b62bf815502c20d3a8d5c48f092600e471f51a9804213d28d3c2c5234b1aa436851a384ca0b743e8c21706560abc3dd87d09b9f09b46e751a1874a29328cfc153026146767e28135029e0c5a8cdc2dd02ce13746f98f52a3331a6430751978b66465c0b7859d0b3e13cc2368028a32f13c4235859aa32b118405786af0929464e01b8069006a019c1bc8312a32307ec0f3518f85ca3bba715c4cd015e405c2478e2b10c137ee2678dfaa31b1aa41378296a317408c7778206a313096c33251879f3a1a248be4e7b842e39ec8c2c6491de9415e25f845d1f9d3c662d98f1889d713ac82b518385d60e527eec6af20f23f7414c4e2788b216ac71351818bce1b4a743c4d31d0d40de16d8397206d448e3f187e11d7e1f24307872b05fd43be12c9122a0c3050c877430782b20c1a810c14520413f5e0a58fd69d931c2c7644f7d8e263df2782c7371e093c1e0248f06a05b1c4481645938b2641827d7c7131f5d21b6124886ca2bb05148ae4e9f808a3a7a8a3c363228d43860a290e0813f030404f50cb846a432a84ec6a9213939a612d8e68a03b08ec80e4ffd88aa3ff2197c5c1065d3cb62e38f2c87ab17ec1ea41dd8bfa07723b4c5fd0ed1222e226888a90d30334434517182aa45c2291c2550a453f2612a8fc8890f114c2434ff584aa3fd287ac25321e944060a791009fe709547f9517f84b64482875c44f21d54476127911c891711342454fc1846a)) (q (ReplayFast.packedGroup 6 0x21c457a83a5249d21c60e893148fbf074457f894b1292133496785f3077a470c29783ca8f8b21cc2e792b48713169427b870d05ba0df418f85a90e7a1f141c485cd121e2abc26c83a525be1f7c2e0928e8f8b1cf427b870d05ba4c2455d83a509d64b7c48785c1249d173623085c92622166a2cac70d1bc50e262e68717261d03f607e838909b214c427b870d0b2a1f1443886b7099a4b7c8d385c925ee1d244bc487189ee16f42ca83890a621f140e880fd09b21c343a492f712fe28942e48c6122d2056c2f647c58b2a03f41c484d90a6213dc3868a1325be172497b8a108b2b16f407e83890a6213dc1be831f142a28b40e884cd0be6470c2bf816110e103f61c4853109ee0df42de8df30f8a074495a85950b82172407e92870e924a4a3e2c5bd0ade1364298870d0f8a17042e4899b1c0e3a6448983a50e923df46fa8997104e1cec83d8ebf1c562ab274cc4d925ed266e97b8aae8f8b16f427b870d05ba3c9c96f8ab70bf21d2497b87c513362abc40f8e9923292f865f08f5116a14b7e26685bd253a17a40e592dea44f1b7c1964df38b7a0e2426c853109ee0df418f8df303a24c4c9139315899a17cc8e192cf0afd489e29884d91be616f427b870d05ba0df418f8aff244e4ae42e081251efa2d444145313a50e0e226f9cabb099a37cc55892230e922672943c4d91be71c3497b4389871237cc511870d2626287a6f9c87309d61c349898a2692230954189438989ee1c341be85bd0712243c0e88911256a17042e4893f01fb1adc26686a7234e3b2c36885f308aa44542bf815b24aa064401180fd239d24fe6f98aea92230b7449f894115ea13444fa89af07460994350839b2529243e555890f12222aa435b84cd0d4e3b2c36882590b9e45b626685bd253a17a48e18ea6871321cc1c447498d424a1a1c4c74903a213ac1c484db15fe172c94e43898e9207442de8389253a17bc2f6931512d2259426784cb0af20d6c03c83c9079e0e8415f916d1f990e263a481d109d61c341be8595074a0e247e6894b15fe0e6c26889b6a62b07442de929d0bde17b44b48965099e132c2bc807906da0f3c6c082bf22db0e6c4e1474989d61c3416e93150e2e4bcc2e687491e4e0e848b6872b155e2adc4f284db200545b638682dd155e2adc8b689e4a62b13ac3868ab12627136c97b4a1f941e287c0e885c9253a2882949c4d90e1a0b744a389b51f5e41ec411929315ed4c46377930f87661d2295ac1d10bde45a495a929d099e01cc71482d1079d4c362e0930b897e17ba95cc1d125714c262d48ab0a60f119c2cd530583ca08c2981c6b7234d4c0612883cea5ff136c26c8aeca59f072496752fd8ca2187a719c2171c66461243ec87d0cfe188a97dc75d056547ae16e89f715f62bdc4da8a2523d6400a97cc47f096e17c297bc3a507113b7e16e8edea42f172c90b52f5956a47ec54d52f38b9a35d2080c111020119c633885908ad71c6c2b552f187ae101a977c77b1fed4bb635c84ae9cb31ae472c50fd8b6a43f2975c5bb1bcd4ba6294852d0af6101a973c1df1f91434e8698376a5cb119c2e385a2a5c71a1c24a52e185ba0d740f89037072e4a443f05267839616cc23385c70d72131c93384ab0bd216bc84452dfa38615fa96ec44d0a594b6e0e88f2ca3871a9c2668455089a470c76552c38b964b0a96cc07906ee02ac10182949ffb131c2f883cf1d2a1b4c33f8ffca5af15ec2f94ffd9e56096c7fe44699fa6474423484b0a58716ec96152d5898e4af2969c3e50a594b4634d860ea59f0dbc43852cd86de3a1a965c5732593172c2f452c78b76138c2b98f4ca58b194487152c38ae617b295ec5b325791e660ec879903ed3c86271857320c51e5e3cb87291e4115ae214856aa5831ae476552bf819a1d8295ec5c70bdd4aee8d386cd0caa3a1a95cc5b3256a21c295bc067022a46f295ad16902c217b2959c67f0d0e1b32958c06f00da0dda957c1d1079545a62f691690bdd4ab6143828f0d291d7e3af82828ba316cc2e84ccd82f2333403c52ab8616065a954c3bd078d4a9e70f83cea54b03cc8db52a3858a4a863548e94a00717e48018ef4a53f216477a44218ca61c6c35a84210c7d4a762de929b899a17ba8fdc5f707e247ea7c4c5cb1f114a66054846309254176137905ca3e7053c0994fa186ba3e8272fcf5b0b86397c41150d184de0b32826c26525293bce35982170bf2219c82682b51de61b62740d18521a23a027adc70d0ade170c7ad438985ba059c8f391f3071113461628e5d0d1213428e4c5d308ce472491f52978d521b3294ace7707014a1e1cd8e791cef39dc39f4e2d8d6a38b26f1c5c31be5134635482c50d9a469c22980af09a24a1c3ee8de3079d4a4e2fb8874a44f04dc69f9226a5231f2417f528f90463df2946c2571c31423e34486811c36130416482cb0d96423c786528b80da0b42944c6a31a854a1e1b7836d0a5e01e426886d0a50b108c1f1528384a644cc84e5281842e1f84758832a9f0b22544478eaf106e3e1293fd029026d429e38682171dea1cac1954ead90a63ab477a4e2d8d4a38b21c4d0a7071138ce71982b29be70e9416e84db02ce479c2c88de58cea19c46f98de4a3cf0e9416e816723cd3b6676c8efea4fb1c7490a527b856a0d6c1e6484d83e23d5c4268302a15b0b6c13081f1070e42b418152798c8e) (ReplayFast.packedGroup 6 0x21d220ec41d0959079612581e504513b6e39986510d4a17fc35c84c71d2a45242568ecd89623a66232911885ab034c16a91489cd3113401c804301a63a12715c1b1199537d62a884ac9be718c41f890429bc70fc457c4dd78b661b62487c56d09fe4be226bc217157107fe26b8a6703fe169436c8ab10b562a6c82b890f1575244e08d87030635243e0ff84d714ce1ae42d286d9156216ac54d8e1b121e3b2a36cc175240507fe491891f09ae299c18f8abb098e07fc4898a1505b21b644ce8f6b1af6225c55a885921c6414c3238ab91dea279a36cc6b90d521b6437c868b229935ee7b5839d03e24a4444a46d98e6e09bc354921f05de0bc472c41ff9576131c26b8a67063e0b940ff86d902361c0c30e85bb0636094c7a183790afa17ca36ccab5123e248c78c8ab1098e1ae455184db0db235ec32386491d962ae454d8f831d3a295e2e18aaa8db30b942b6856f1556172c2f485f102fa46e20ffc91f1246135c5338f1915622aec263870d063e1a9487190531d2a2ae436c861d03fe136c55146d9a1c619643528e950e020b948e58fcb040647320ffc6570cb2191c38086a50bfe0b9439b8923123e295c18a8f41206226740ff8619022a394c72c86a100f2097483b89e71536085c359900308b21b626bdcaa30d722ad471c8a9b1c363b2c2de9057121f096491d91548fbf17c40c385e88c3b046c3818f408c1f10e421e914e89af135c5e689130fbd135e1ec8aa305ba1c34381811b157616ec307899d0d4209841cd89e707463b7c48787e315721ecc30e8ab51af61cac26b461d8d4a38b4328861c89af17dc3f187e11d7e3abc8fe84d725a535ee1ec8aa30c1e26741cd8261258e2aac38683a51af536263538ef89af70b746f983808c1f0f6455185bb02361c0c491891f12fe2ad434c89e71af60d6c3958313062e07a410086fb0c1e3d34423857d0af637c403c8853039e058c9754d7b87b22a8c48f89231576279c1d1831f06fa0ed44bf8ab50b760b743868e7b1572378c32a86531bae35ec39e8d889baf16ec08d8f4306f231842be8dd71e9937ce3e787e09bc71ad408d87031bc64a5c8e58af723823d0c03a811b0e0616ec2be8e29032e14a429380a7203615a26f1c313062e35bc3788e1c9baf149c273840692ff046c79e897f1cea0ffc7f04d7181ce3faa6b2c45910952f361cc8a1495ef0b049414799846a1e62566c5cb1e4126ce3538ecc935b1a747ab499b808639a24cbc1e321e925fe356811b1e7a080c14d8e7507fe029c8ab496d8c8e192431f8b06928f1a747ab81f11db524fe35386cc921f1c3476f88ad0fc61cac94f48ad85ba4a0476f48ab8b9219e433f90410dde166a1fcc16106f10f661fc8ac507b117361e782c51e010f661fc83d925e622ac49f88ad074a17342d68df50e9226b22e6c5cd07f20f64979899b115622b449f81d11342243c3a485c1098e16942f748ad91560f641fc870d05ba199c45685c1074237e2456c4db0b523f32455c3f907b24bcc35b899b03a2173427b870d05ba1cf41cc839b127e265c4b68979134222ac45689ad0746099426c879713621a943808945056a251c6b889b2928f47bc35982170f720aba4a2c3cf0da20db4966493f93364a8c1ecc5cd0e1a0b7449f8acd0d3e25141d18265252a0e641cd83d9179925164bf89f687b309dc6b2870d0b9a0fe4566893f0e6613dc16e831f132e251c4a28aeb144a13643cb8af707b247aa6b2c87307f12b364bf8acc979b25fc4da493f8b5216b456643f9933607441fc92d50e1a25fc2e6921b07f2266c16e8acf13f21a7c1d18265252a0e6c95189b687f3266c0e885cd0e1a0df418f8ad50b5a0fe457f85b314020e8c1de8bcd07920d6c2e8893f15e90fe62e68ad50b5a25944b4899b09ee1c3416e837d063e136c3cb8b0514020e8c7e68399073628b41fc89c29337266c6b2837d063e0ecc556c5cf1bf1266e6b285cd0e1a0df418f8a990b5a21cc55484d9155a266a6b2c5cd0e1a0b7454d8abb0b5a375c55584d90ade4bd46b283a51f99359638682dd07320e6c50a899d1aca279a6ebcdd70ba22ac26ebc5cd153616b455d870d05ba136c3cb8ab513ce0e8c7e68399073628544ce8d659ee2191c328900315712b162e48d64955b16cc2e4930f0dde4c1a49fc2dd09b20494913490f8b9a243c562491386ba28523cbc5f723f60fc434d879687f3080c81991dd1e7a0fe45a292a906da4b622e6c91309ee173497985cf25bd199e26d85a91f0a1cfc33386691d5e20ec6eb45cd8b7a03f41cc89130e1a0df418f897f0b9a0744439930b0b82243c2e4893e8b9b17345574a1f83a216f405786af18c2064c079924292270e9448981d1143e0c7c1be83bd24d613344cb80fd1e5a0b744fc89b71f2e4b843f187e115f221647589053214e2bf250fc9971e5a2bfa4cbc70d12ff136c2d492f6922703f41cc835d05e61f7e1be831f06e60edc1d28d7a88bf1334249848f2022117c88d8eca8f6f1edc15945cd8b6217321c4c44d0afd03f61be831f01fa16941c485a90e7a1f7c0e8891310e6287c986890e92270c7c1be80fd0b4a0e242d487df03a21cf45138a2d09d64a7451185c1121d1f7e50a85cd14211f1635386cb227e1b421c4c0fd0712169427b85a90e7a1f143ef490f874a1c3492847df89ee1c3416e837d063e1f7c27592b90b82)))) (q (q (q (ReplayFast.packedGroup 6 0x24ac497870315861b9c37092110b82170c20d8aca8a7b412c7da8acb0e062b0c66792411ece09cc29e8ace9f6b412c495892f0dce1b842e5841b88360f1a29ec4db125624bc37486e70ade1c2c2e1904110362094281853d199e05c40b683e5081e1a4c7da5041907648440b18390884b1af438087030dce1b8421283e3207a18fa7e2c4c70da9106e373841b098e36527d7c56d1c713e9635c84aa9efb0a1406282809cc7196c22a86bd23ea398a74ec1d10d6a0b2495b8e871cc617ca3abc87f1d3a20f43948ebf0c610b8617087569e671b9c7854f19884612aa785c5b31df305d4926920e9cd705240e38e6b06c139960e889ff1cca0f2a6a1c5c514ed21c635a86a923c64aea117c1d10e021c0c37486e70dc21a9c79b84eb08be350c0bf822f10e13bce1b189fe9db74b048aa8e1b246e03641694ec9899a1a9c38087030dca1b8c8a88e1b05963c342de90871c85168e2d185d90b412a0e38086e70dca1b8c37086a9058a478c1e7830506da0dbc54191331d0e134c366920b0cc139961b183bc9c9715b42f94e218d520b14785437584be0dd2708cf3313fd37ae34086ca9b2b15ac2148f2b1f6e04b47294d6d9a7e3f1409a910100e6462c1894d698d520b144a24d43899a392a666d0870b7a1232657c6610da52f8626d83f10b4e141a541c6a922661b422dbc5b709191f663cf87d894ef16cc50fc1d10bdd272e37286e304c6287a4abc6e90dc23e541b183ab1f6205e44ab441b8d7a1c0437386e10b96418c21485771f6e106a4acc3af14c5255e53b926c92a7170c6e447e98b5a18c4752873e8acf136c8ff44578b7a17ba117c36321d247e41aa41cd845e1c0c3808ae3045e1c0c38086e115c2173c6bb41c98b6e02bc911925b089607240cb8311022a2d1414a41c983920734666441b8c8a18fc83f82250cc9098e357826287a3112412a8664878f1af483342df84ca27f2117c6e10e0208bc16f83c713f62c1435a895912aa1ba41e88ccf21020e4413a8a6303a22a3c0b6907f07960dbc014841b0a5d0f4638089fb078e25644aa8f190dc21c0416f89fb07a20efc57c87010dc208bc16f89fb160a0b1435a895912aa1ba422b86450c7e47e432981150a5d115e38086e1045e0b7c4fd8b05058a0f1c35a895912aa1ba437286e3081e107c214852f15de04542e191f9239e3b24320827308ae1346362869487a31b84380822f05be27ec1e383ab14b21c3458286b512b2255437486e70dca1b8c0e889ff1e3225141ad830506da0dbc57c86810d4e3a1c9078ad10da6058c0b6817120f2191c097883b104a210c7ad873115de15b48da85670f5e079a1e3c70113f62c141e38a3115f10f1e3708701045e0b7c4fd8a8b160a1ad426391a7137a09841cd889b074e27f216fc893156908be38089fb045e2ad2131ccaf246908be4e589fb0e022c0c54183c70756296435987090bf225644a9895712aa0bcc3748be1137a45ec8c7826f15f2058c0b8816d045e00a41e88b0509a22b4434f85a909b60df47d28d4320f21cfc131826710760e7c75787e905be1d4a117d19103f637f41178d9497c327ec3808d6917c22be26b4c9fb0e022a0c4ac89551e312f864e5825f0d4227ec3808b0315060f1c1d58a590d661c242fc83a10dc6136c5f0920f0d021a245828ef308b2423c5684be184be1a840b1838d1a862b4437286e322a22c121e3ca8313f6272c38086e90dc2333c7988391210209740b18be10bf21acc1e3823114b226f410b86a1075235a439e8d6d248216f457c8d4315a10f1e936836324be092c1e34be193f61c045814a8f83a20f22541c70113f62a0c5318a0895072a0c546c6e7151316cc6f04a8393f6272c3808a8b15062be250fccaf143d2a0e1328a0915060d8c0e883cf058a2c12541c3a1137a29f61cd889a93f71b8444949e38b7a02bc357845e93b71adc82049cb8e0227f4370870113f6278c92989cb13f60f6471083ad13b529de8a291f894df172c2f74a6383a23e4a518d26725a9282652c83d91515209e5468a6f104e2a243528be10b4a399453b8a8314fa1364547870b0ade298c9298a311f5e208c41088191102224c8f485030dc21bc408183e51bd6191c32b873106b60d747088a0894df29bc53e8a83a5e62a3a537c5c1104e2a242988a8f1db6438a413ce6514ee298c54792f324a61adc53e8a3109b21c2c2b78125098e209c7ad8f7d0a822a0c2e0840f20b5209e5f085a51cca29dc41388231d7e206493885bd14dd2f865318e6514ee2a3454792f324a629f451884d90e1615bc0928ef917c214fc7ad85c1150635dc3778fca9df32a3c54692f31cca29dc2d685a914de2a0c2e492de97c3208c40c8a8d151e494c51892f314fa04947328a770ade13648f4850302060f9483b8a8917c22a3435288211102208c7328a77151e4bcc53e856f0e16136443a8ef905ae2824380831724f237aa83bce6514ee2a3c54692f314fa15bc26c88231032140c1f288271d7e49c453790438d4e390a819c87f208e3eaa80dc6bf09553f86223842a9f97119c2e9859a9eaf0b149304e9b8d523a6a048c09123a93cb608b85269ccb3cb454785bb1f962a345318d7524a629f451881251cca15f409a8ce31eae16bc5414fcd88a6442a7e5c8730b5e29f42e18a829eaf16ac53781d125393cb62e78a8e9e43131c2f84ef985b2) (ReplayFast.packedGroup 6 0x170475f92d104f2172c7ba8ada81c72a8c1b7893b126e0db474386d303a215b42f985ab08b227c41d48939126a219c57386b50ca625143ae86810172483c0b181830b1a038c41e88410166202c3dd8787055a070c0e0860f0422048482f40998e0603f453d870301fa1b9c0e681db02022a8c0e88a83135602642d581c8813309841cd8aa303a21a64179873f0a0a225c44782b51d7e1ecc6f88281050627c430681ed08f2026476f8a4d098e0d8c6988e6b1af914161e583cf07420d8c94a82dd1499106e41b895303932a2456f41018e062ba407ec1db039a1b9c34c850501fa16b40808abb1bc22bfc0e885c4820304040e680fd07e216b40ed8631109e207c5fa85050dce131c6f081c915da172c50f41c989b61d5c71c85c10ada17a2080c1cd01fa0fc42d681db0c62213c40f8bf50a0a1b9c55584c71bc2172c55885e909b63eba07ec0fd1576072454d40fd8a0a073434c81db0e0203f4391810115aa25944b48a911ba2255c57f8a5f0b521cfc6d888950cb620947c48f5b15e9040607e81d10e061b9c5418ec914e6106c080472381fa074439e872315063b24080475d8a5e3842080ca7312ae04044f647238e7a03f40e8850503b61c0438186e90dc22b54548895714be28041d484bf0be617bc2e58af51cc604946df8d6d19c903f6391839b0eba2b544b2896901fa270c2c089ca8ebb1c8c1cd81d115063b244d1472387b2141437387230646298c1d08a0104ca226c6f08afe8e473b240e88a8307b21414495892f148e268c1b18a6304c227fc1d082c9256e226c74392bd159d14162de85050e462b5454d8a7307b2291c2d981d114c62b3c54183a11346098453e47238a0a07340ed8631108e20dc3918a67246216cc55847238b6607340ed85050e461a642d281d11506171457f47238c62211c41b86990fd21c8c1cd85b3246226da391c5a50d3216cc0e885c5150d15961ec839b130d15061cd899c8a0b16cc2de85a5039a1a640ed87010e061ba437386e50dc61b842a08abb03fe2ac454d8a3f09b61d5c31883f10b8a38e42e085c3108e073c2f1818702fa1cb455588371bd2483c1c885650d72141483c913b0d02023c0da8c488a8316f42d281cd0d32076c4ab81d10a822a0c39189ed0b8a27e2391c5bd0b4a04040e6869903b61b9c370863107e217144278a55103e3a045fa8afd1f6a2bb2080ca47075204022e2c4db0c6211643ab8e39109e1704406881f121e2f82080c1cd0d32076c08089a315a6097c3599185042e215442d88490eb21d748cc873f04f20aba2a0c5bd039a1b9c3708ad515fe0cbc50083230eae3a042e18b07078e2bd229ec6b520fd1416843840b081a008403884c308c302dc256422f8b7a12fc50f41c9898e1ae438087030dca1b8c22e8e1b25821a9c12c82d5199a12ba07ec2f30dce25944b48ad515fe3cdc78b8a9101fa0e6c52f8abb13860d8c0e441db88c20734179822f15aa1c0c57481db151a2bfa230c22f0c8e0734380870305e61b8423085050d6a3874905863f0202103c84381db126e1c8c3958729154614f40e9836f1ad233242a08adb0af2363c3058d488a8316047e185c31d8e254a29ec937083e3f120edc3f109b616ac34c864d0e461ca43cb8503103a205c40d8ebf101620dc44a8fab229e3e9c83c873f03b6031c13f879d03e5141634c864915a62b9c2d384db07e21ca42818ab9103a206c75f880b112a3eac71085051f4d11860e6864908c22a3457e45058e7e09fc4e04461845e073438087030dc2040423085050a7a2a1c1ec8a55129216b41f886b50c8e18fc843840f24163e0c20f84c725fe2bb42b7870b1e3e3cec39588170da62ac4410852f06c615040e981a51a5514f629e84610a0a1ad432386e9098e3b143698ab10cfe1a0416584b10c360e5229ec4610a0a08bc08085ad039a1b8435a86470b8214f47c18aec8a0b1ad479985051e6608bc08085ad039a0fc438087030dc21ad4323863f210e482c70e86e70e561ca42d9859b1b22370c33f8693049a05843658da71d0e430c7504505845e04042d681cd07e21c0438186e10c8e18fc84385c10b8a14f454083d90b662944555872b06c63642230c703151a2b7a117c22f0d7208bc3238eca845f191c0e6870315d208bc57f8649160e16a426d86e90dc212fc22e8f830d7a2bd44b686410ade103c55d8d4310462064282810308c20d8c7e791f888c3297c6b783d908c20c4c548824d22dd350e385870315d2170c7874c5b84520db4953446182c63d6c2e18f45104508be0e686490dce118458384cd0b623c5c911822f157116de61d85dd18b511863708647242a1c0438186e7081e421c2308ae91b263c5c79b925b0b822a440b189c314020e9c1c287230fc213ac4128f0f15e911863808703210e118435384cd0b6d14f62b7870b1e3d1096069883e820327ec3818ac3020229cc495892f0dc22a6c56a89ed04ca0e9c73281d105920b144d1839b11362b3c2d992b71d3a3a1c6a141018e061b9c370810108361aec21290690a7a16a454b453d8e062a4a212c6e70b4a3be220dc5a515863be490d4101a0962a6c825841b0a7a24ac49783ab0dd20e5413a869320461c043738425226a00a46b681008837412c20d8175159d106e29e816320961c0c56186e70dc2106c41d882515360eac5238f5b15963ed62e583c68837)) (q (ReplayFast.packedGroup 6 0x11542ba459184b633322bac2590b2114962ff86011d4626f2248c5ff0c0a369a15fcb1508f62f42109c5751cde096c15f86830cf633343688e6f0aea096c30085ff0cc211542248f1f199a2df48578e890d061a2c37c867b0c0a1b9410984ab0b962aac7998aa30ade37542488fbf1e6e0c6a109c6011cde2df455c89e71ba22e241098e6f0aea096c30085ff0cc211545df8ccd1776112478f8b7d123a2484341868b0dee1b947eb84ab16d217642e38bc30a4a4c245514b7d8aea39bc12d82bf0d061a342ff867b0c020d8c3308ccd1e3e4264224845521763d147c88eb916fa2eec5df8bb700821b446e883c517123be45b44bcd979a299a75ccf3b1d713d16346867b058a0a5a79dc39d0736282a79bc923006a1a3437c86050c0605cc1ca8a670736267408880a700513cce37b8f649e3f17fc300825b1e3d2c4e5898bb308f22eea78fc44f0cc13be611a8fd69a57235446b914a96f322fc45d914a8aeb34ac2ba8b791df13c5e127822a9df31be42ff86e5062a3be455a4b798aea34ac5bc868d0df217fc33d86e51c420c5455a891f142a2cd40788e3d1e2e2df40f8899d014e0a6a78bca15123e1a0c34586f90cf62f341ce8a67229a267278ac24b19793c3e8a583948aeb07442ba4f0b8d0619ec36845759a562de474482bf0dda1bdc34686f90bfe1b9418a8f91079e388416482c5059632f41a883a10aea26f445d898112e2264c34c8b3504ca0e646ad814f0e462f2429785a51ba6115429245758df20afc1e78e210d1a3e443728d2b062a2de47858b35006a356c880814f0a5e15d41ce8ba50e5a2efa785c6e51a561be418a8e89057e0c7c505839b17922df45b48ba50d9208fc5dd80cb1cd534ae01b8b79057e1bb4341868b0df217fc33d86051a56094410382c5197a0d44764d14d077134ae15f86830cf63b2412a8d2a9df31a3433d8297142a3b1c4ce4eeb8912101a747c5ff0c0a00dc1288e8f040d3b5630086030aa610aa768c51d1b7d3b26341867b0d993b1e1ce8ed09d4719244e04d8f8c92209c4e0839d1b1d3a8632489609d3b16e42034e938c922b9a744c6471cdf0afc731c6830cf63a8a710c6010c0a425c7ef4095830a05e404a4e118df237ae37283169bd30b6c1cc82fe9bc306242464dd5956a2a8c5558dd5153537461278cbc9b8705f41ca4dbf889a450a6d3c251040d364e0f889c2857f0afc55d4d8f85b609840f88eff1dd60bfa6bec68b0dee17fc33d86030dca112c22684930a52102a6a4c5c31ee90afe2ff8b050c022c1c346867b0c0a07447c88a91057e0f3c1b483631b1e08246a44cc3a062029c71e42bf9afa1a347c88a910bfe2c143008b070df21b9415f83bf0c922f241cc873d145a2f9c661831703022d7215fc68d1f222a442ff8b050c022c1c37686f90c0a0afc4e18d8f212e0d426c7c35b06c628b4324839705b6251a15fcd7d0d1a3e4454885ff160a180458386ed057e32f49368a2d073219245e44d7d8c0217fc32d4d6d81ee433a661c16302ce2bfc2d98cc29a930a5c4e14d438d7a10a48bb4d3185f20bec6aa4d2b8da23336229859098c728a43248a2a989303748e64c4588a23a22604c67922c12a262279136920b2414544804300923b9a3aec4670eb92bf635c8049008611747374a8d8d761c549054a898b9e2422541c6b90cfe12643654a7d888e114425543758d420dd2531c03721fd287e12682288217042c00581f69397375c5628a90921b05d48e4490b9216243403c496d81e23dca4abc0492255251622e84bf095d243e1d688898b9e2dca3e9c7d30c69220638c8892855f1acc157486b84ae0b422cdc4670b92166c377889290ab17248cb4821a1ca10523cec0b70c363d8a3cbc19b18b116d627285b51f951d7635f84b48e470b6c94a4703824a3a4a380c6ef0b2e1d12307c22722ed183638888ac8b8b136c75745918c0217fc33044818d3e16ac240458d912e3afc4d642af87463b7c10b8ed5055d14f612d83768a0b0954103441b98c6068460443ef81320c6c18b82531e850d5e62281a119890c4635b886a855b02140144283813200dc01a831883ff07fc51f42118c8a0f4432041ed875e0d5a0f2c6ad1eed076e1ec8826839b0ebc8a0409993f602620e4c649156d070651e83d914c904861f7864b0c190406357922e81fb13740b3859081c7164442087870385026638180fd01322b0c5518ec915d102660e6870301fa1a6449b86e702022a8c04c895713e2293407181d11e1627fc5478a8315be0ad416482cb074226ac22c825f10ce2b9c09086b50dd21b8413981e50a7a473c32081151c09048608080fd0e062a8c04c89f10dce3c2c56f845901c62a3c1d08957149a073434c89ff056a074454189ab04be219c57382c908de24ec49b86e1241e04841898115030214bc74385f30aee3a72090c10101fa1c0c551809913e21b9c7858adf08b2038c54783a112ae29340e6869913fe0ad40e88a831356097c4338ae70d6a076c38086e10622332478a864512a610a456d40e386b61c0c07e8aa30132255c526870d13e204040e681db0dce1b840e88f0b150626ac07187311112220442c841b230a2b6c7da8ae681c72a8c4f8825f15be11641d4836f127624dc1b68e870d3215b452285c10242219c0718ae70a5e0efc35a86531bd6333a090c121107a254c2e58ada8243) (ReplayFast.packedGroup 6 0x86619d8bcb063e1e9c01685ff0c0a212410c8bd913822c4c5a481d916fe00dc84c8253040e3cc45d9837f164202fc05d8b6886ff01143008d6d16b20dfc5158826969340ac10e8b21145718bc2548bce84332d2419d8bcb02a6011418f803f0f4e096c5bc8b7f03b240ac10c8b21053e02dc5ce800f01060c3458a842d14561d825bcc25b0bfe181401b8079199a10b45e88761018e03345b4cb151f7e2e72424c051046e08ec5ce8bd9177621225a4c153008a17fc3008071169208d411b823b16fe2e745ec8e8f1df52d2605c8071007e17fc3008761168327041878bd894130c7c5c6803f0f0a00b437686f9169a0d6409d80e7024e2c6c5ce82370a762f5c5048b41164206845b54a0996822dac064876109462f442548a088a7714c430086030a6a14ec5e98fe1179d2d062ee85df17a62f4421e92be96371a0c34586f90cf6095c1df8b1b1642010c0698fbb016e186c0078b5903622f5c2e78ec8963706840d68b6b16b205f458bcbb30e7a2f52589c03f04761d82424c80f17a2212425d4b0f82ba28fe1e283789457031c05d8bd11642010c0494a0988622f3a4e0c42d1e3e10d44b8ced5179d258637c86e5062e42f246bc0e71ab9220e2b2857508aa1cb45e94849885a15d4767474d863e0c9479f8b4c8e632c848628b148d9b1a2c33d8de11fa515963958bd88a5715d415d8b9c8a4b050c08342c38e9a046204ac0350129084e292819903362c6a08cc11904260b0c1d283a913bd0b0e08c83a10d1a1be41c74213842615941614213842628fa161c67b1d2a14aa08cc213023228fc39882130bfe046452c82c30d061a3437c867b0dca14ac36686d1199a095414b8315130e3b1c50147318232159610986e50c0229742ff8a5905861be43028649110614ac16282c9130e081c1ce8315140514ae1098a5e845b1804302824b0459149659f81ad1639135e130929484631804302824f0459046608c82310586084c37c86e50a4a2d2426b896d062d135e26b89c68a4b135c1618ba504261be42ff86010c0a1b941928b89045a37fc127831518c62f2226bc2c306ba2e92118c23102321a3437c89c70732277c69583948463046446b89e704620b0c37c82831ba2277a118c2c30dca1be4118831706fa084c1cd811b0ac908c6161868d0cf608c414c86f905061b946614231858a280208cc6010426181411881190a4a0ed426b8b8a8a4b1a3437c8395023218043028213046214941dd8b8a8a4b084c3008961042e257c8a541198c021814109823105861a3437c81190a4a14ac5c483cf072a2e0c33d8ca702f62de413e8b0e8a57046410b860112be084c4b08dd08a4b046410986010a4a258410b895f1ba114963008605042608c416187311709046608c86010c0a084c118852b0a4a2e2a398c72b0e5a2e5c5b48b928a4b084c1de411982320b0c10986010a4a085c1ec8b8f1092220c161860107321cc2441cba517921cb42ba8455177d2126109837d05864aa2292c21306fa18043028231077a2e2a08cc6010c0a084c11882c302321cac5c241198dca0b0c3238e810cf61a0c36682c50a4a124436582130df217fc3008961042e2c0c4af8ba907b24b842288ef918c614bc08c83188e6328ac08d8e108a57209c10b89de8587084c29581610e62095c1bb8b13141214ac7318731077e1be4346838f04ae084c7878b970dca058492582c309220c6c5c08bc904261be42ff86051fb6159413f8b1703161cf45f342c38426180416282c312c201e42bd8e6e8e632c4c5048bc90cf614ac2b68e6306b6084c341868d0bfe1b345d0897106da270414b81e9160a4664424888314be1c3439849c18bfe18141038b8104f2270a4b8cb1314122e845e482131e1e2e5c33d868d0c0242645c0829704f227044c3821712e1282658986830cf628243668e8094132d045044be58e221acc1d191a29683095c29581611cc62c4c34186f90bfe19ec30086e524963a0436582cb08a214bc7508e8c9413095c295816104260dda295cb130a563a041098f0f172e18045838a5f042e2802295c6e51626398c1ad86830d1a1be42ff867b0c0a180c36586cd056a0b241df82c501c20e3c103852b1d96134c2058b41063628245ec8e8917c9282610985ff0c023be46318d8f141114ae37c8b131cc619ec34186cd058a0b2437282130dee17fc3028f450a5605647ed83769683084c7878e1900922d027a2cb130cf61a0c36585ff0c06112c96084069e7701d403b837896c32d845b64f3784f621ea799c5ff0c06427a5b0cb610c5e2dd278fc43b08822f4a787c6010c0a421277cc5ff0c023a4c5714e6395762c4c731496191fa258410b88d69d132f2437c86e506363ef459e84ff14393a062ff8b050c0219245834e6f94be2a446eac3d915d1135e26b89e69b272c146c98a2c9ba31a3437c8f0e971f2b9c10b8a4c89af135c51f4b418426180402288fd12c2235c770821712822e4c5a08537171d2eee2ff860108a642ca2b2c9930aca26aa589c6010bfe196c12d8ccd0426198403a837906ee115478f86050d061a3437c867b0dca469c3688505078a0efc18d838f0be217cc2e085bd0b7616cc0c58bbb16262f0e5238ac307b229ca589c2130bfe1804589839b146a2a2c4ef88271d0229ea5ddc5ff137a268c4d58757136d2ede3da828496fb26b4937903696d3))) (q (q (ReplayFast.packedGroup 6 0xe0758bd101762e9c0a2802d008a04841bf877d0a4a000c590803b0ec21e6c15b8b7f05f643840838b5901ca002c0f982ad14562c52156c6050c0600cc15642b781d62f4429281210176000c59081030df21b9418b80bb020625845ce803b174e051401685ff0c0a0c741058b8d04ee0ae2001c37f0efa011405d8ba7028a000c5bf80371ada2d6407482b7020d000e1bf877d0a562e740758bd10a4a048402280bb174e051401682fb21c2041c5ac8003001635b43b080330f362c5413d81f28a5702ec5d3810312c22dfc870915f16b1149605c80c1018e1cc21bfc0eb17a21e7c1bf80cd088a2e7478a8b8c86ff03ac5e8812104f3200c25d4121885a10f4218897117a503ae05d8ba7028a040c01686f90c021b9409080eb16b203a413c82f30632041c4b0877d173a1f041bf8b21007602fc3b3842d20420c7c6ff8b8d035a0a845a6852b13822f621bfc0d501d62d6407480bb174e09e417981030df21b9418c81210c02408418f8dff171a0dfc5b5829d0e990dfe0758b5901d202ec5d3827905e6040c37c86e50632051408387790f16258475e8b9c84f302ec5d3888304f10c9e13d832684f32e741bf8b7f01d62d6407480bb174e051415f81070efe1f6c3be879f0a4a14cc13c8bb28a6702ec5d381450bfe18044bd897d1f8219245c68bd91c120c7c118452586fe1a3433d829686ff02ec5d390a50ac90c9e03f80c501350afe05d82b7174d03ae05d8ba701d60ade17c8bb281d703ac5b580bb02061a2c37b86f90cf6181430186e5056e2c5415f8b7f06322ecc866827f114622840be816f17aa14b424a897912ee169c4ba42bf856e02ec081868d0bfe19ec3028961057e0a6410542bf81761be40818dea856f03ac0bd8b6a81d703ac06180bd162a2c840198043094635b45eb81a5169904862ff86010466091c1218bd9173a1b24229865e81d702ec5d38145038e02ec5d38145020600b42fa85ff0c021e2c3c6878f0ef21f040758b7f12c22e74121812105e6041c001872b0eca2f642168e0e824302ec5d3810312c22e741218145005a17fc30290a504160c745ec8277171a402c15b8bcf0542127c59040eb8f1a1f5c3c5879b0ef20514016823f05f6457408383610006002c07680eb0e1a1d940f981f70f2a1a74423812084331a6c82240bb84321dbc15f80bb173a0c9c5b580c90a4a14cc1bf452581b6035458a8b210a4a01f404d453396d62e742998b1503062c5a299c0c90a4a2122193c0bb173a0dfc15f82190ede040c37686f70dca05ec0be8bb3162a2f54296827d018a026c03e8b2109462f5c24f81d10bce2f3c2b08bd30a6613f454e40bb86fe08643bc85ff0c0a02ec58a8033010a3efc5bf8bb305fa05ec5b58143020e03940738e3d008a2d3205dc0bb04321dbc1938b2100fa026c13b849114562dfa193c0bb064e0dfc10c86f316fe28245b581431fe228ae13f8bb294131be4372815d078a380c73840bb864e0afc10c87790dda1bdc02780c30176041c5b58b2101ca039c0ae84a3169a04c42f3849f0ac1212604d807d0c362c821bfc32706fe2dac10c8b5901d20afc3bc8107028e179c5e9432785e64264193478582ba39c21bfcb5902862ecc07482190ef2041c17982fd21322dfa193cb7f05fa2eca161c19f17ad0afe1bf8b9d05862e34016803f04321e6c2228237057e2dac0a18bd1064e3a4229dc47b01450afe1bf8b9d04321e6c1618b8d088a1dbc15f8b1503122c5a15fc0970a4a42fc0518b59057e05f45ea45258bfe181413b827b1fb22dfa1bfc2190f360b0c5c684450ede0dfc5908525162a01f404d8277092214ec5bf45258c0a17fc7df8b7f05862e3410c879b0ef22ecc17e90cb04ee14940428b5901d2041c0a18b6b0d9b0f1462445258d1619ec8e8848d030606245ac8b6b01d214921bfc2190f360b0c5c684450ef2010c3798b7f06fe2dac0a186cd0066020c71e80e517660bf408346cd85862e3410c879b088a1bcc3668b7e8de7010c12b82190ede17fc30280372132081c7df82f304ee2c547f890bf02762d646b68b4c86ff08643cd82c3171a2dfc1bf86cd962a14ee5d9827f21950dfe366837f176511165e885ff0c0a033406080c701962e745908b1516d63efc3668bb316fe0dfe13b90ca864f10b41bf421984320b0e1268cbc843300b45c6803f04320b0c5a6813b109228243b083270de62f42193cb8d05862d3409d8849005a00fc5048761043211141938b15018a030c29d44458ffe1144222845317a62f3c5ec85370c5e105a379c0cd019614ee5ce8b6b04ae2c3a193c033171a0b0c5a6813b109200b401f878514121d8408186ed0dee1be437986010dca14ec5e98ee11e0e2f3c802832717962c6c5ce80c9017e2dac5908043010605ec85c453b971a0b0c5a6813b109200b401f878514121d84515853b0bb62f5a515c0e70276049c1938bcb16362e7406485e716d528265a6842d06fe16445ec8435179e126c24f8bd703762c821bfc5ff0c022822161c37f179628ac1618b9c945728ac05c80c5017e1cc2515cb8d046e0dfc5e58219171a00fc01685ff0c0228ac3b0842d168128ae3468143028e2dac5e983c121b20ecc907837294130c3c76742c3877e0b0a1bfc3a10dda1a0c3a381188587095c0a9837904332e34376868314120cec16182190286051c5b585dd17a5) (ReplayFast.packedGroup 6 0xe476145338b72381a295c03700721bfc35286228a4b17dc757452189ba20a47aa45058d3e389a26bc1b5035a32b2267cc3d0362304a116c22d2325124668882fd1a51111637086ef0a59101e6768fb319490e0e352896486ff1a6435088b0864b07440cb42c391f624dc1ec8906857f26cc49542b98d42135a15bc9ad072e3b62156c2db0b5a1a7c1cc8e7707050a0e1b182828463131c522422d81320b8c9254213a25244ba0f9c44325e107667f290e0824f356c287851f0df903ae17d8c8881771a6c838409583b201443d587a1043a0d7486a4003842602ec00181f321423b44118868b0cf6124c1928407045a02545ef8ba101d6090c5d54095845a02ec0938095048e09145cc4127887e10d41bf8bdb0f1a01241614095864a000c0f981271b7e13dc8308094845b19ec2038325000607cc8508ed104621a2c24982bf055a0ae4075c22d008210c407542ad817618043028233045642d2075c095024e050c00181f31b7e13dc15b82ad16ba03ac5a942b9857e07cc0b0867b080e0c9400190a11da208c43458493012a049c0a1846f1b7e13dc2268039015a382c15c8444845b000c0f9844d012a2f742a58ed504591116016843f097a20443bd90ec857f07cc0b0867b0176101c00190a11da208c434584931b7e113401c8601173e2f7c12280ad1c162e4401f8445086a0afc5ed4445812a000c0f990a11da20c9433d82310d16124c09381431b7e13dc15b82ad16b603ac5a744078bfe180432d80bb1e150dfe1928095024e050c0e343258176025406580c9173d0b0e3bd867b000607cc8508ed104621a2c2498095024e050c6df84f700721a0c2a584b1010638f40728108824f000c0f98dbf0c02049c15fc5731119049e00181f321423b44118846f012a02ec59780c91672049c59d8431097a201c3c9867b0d16124c0e3813d164a03ac593819b218e2c62093c0950176000c0f98ed1165e0324850823108de17fc302812716160afc59e8591166205240e3878b0ede028c13b827b0a0a2caa15fc00303e63b448508231057e2cc426782c2857f10d405d800303e63b445978245024e2c2c01580950082032415f42c3886a02ec00181f31da22cbc1228127161602548508041019208c423781c5007205841618b19008631141298b2b04f621ec0c7813d1ada2c92161c00303e63b4422681610072382c596862f1616428405d8b2f046211bc300912f05421dc446787a900f2407412981d9165502ee33d800303e6428476882310d1602ec25f8492845b2fa40d28b5281770364001812703e6113401c86830d1602ec7348eab1d0905ce21887668177000c04a80d9024e02ec86281728177000c0f98dbf09ee02ec04a81430c0a17fc7df8ed1166a002e0878779001502ee00181f31da218142ff8fbf01760364093844d012a00e459d80cb045a01140aa8ed51d0a01e459c8b310466010421882bf8292417a116c095000607cc76881271676032c30285ff1f7e2cac59282bf1c422cd4598822d047e2cb41928e6a857f025400181f31da239a40d08b18857317fc30290b51f7e2dda15bc0e91fd507ce0f980030bfe180c2dd85bd081509f612d8dd283e7000c0f9844b0c0617fc2038127056d07ce04a81c50be505ce0658b22817700b40178b2a812b02540018173163a0ae405d410d84b6386205dc0bb089e07ca05dc04300721a0c345867b0c0a180c5ba80bb0d963b4422690a11b7e2ca4118849309ee033c041802901ca04345b18e690e562d92086c46f16de2dd421f868b0bfe180406684bd10221dec08681091fee04e40a28b3f00f22d9476a824d04a62d845af8b0103e23f3c4df4173800605cc2f38dbf0d061a2c30085dd0ae622342554173800617fc30182bf089e101c13e844f02e50afe0018213057e17640e88173058642c485542c382e601dc34586f70df217fc33d86050c061b947a6840b09263c941038e0082e71a2c37b85ff0cf6180c3728172857f1a0c34585ff0c0617a425584431d3a421a109c2b9000505ce8a184070b7614a40c28492812b000c2ff8603057e02545b68443080e12fc2ff86030886101c8438601111a012405986830d161bdc37284b10a96156c59f82c320da05cc1098b54858711bc27b868b0cf62c34249912f0a421dc49778b28812b000c15c80030166025405986830d1612bc341868b0dee17fc30186e50886421c25884070a96403a15fc2bf000502560c2818701290afe15c868b081e1a0c71b42b98bfe180c2258407024e3ccc15bc67b23b10ab609d8d7084fb17fc30084cd0cb508c637b85ff0c061b942058407089a14a204ac68b0bfe19ec30184930816101c0318d7d02260252109c0b30d061a2c300888d0962156c10941f38d0617fc33d86010cb615d436841278bfe180c2258eea824305447d140eb808a03dc15640bb96ea1ca45b8400b8f16071a001cb1700062cdc0c0818716b22dac005814b17a61754161400b80062cdc0c38b6b03162c540c08b591766002c860876f0f16030c0e3400b84ee09fc13e8b7f09222e72001c00301762e9c0818243047e2e744b08b7e800703ac5e880bb174e05140018b4d01ce0afc083877d00161e7c0668445173a2e34710822c8017039c01e8bd101762e9c0a2802d0c02180c3bb877d0f061d9c2168ecf08622f3c2158531024e0c7c19282311719)) (q (ReplayFast.packedGroup 6 0xd461ac835101f6467a238c6750ce6136c2e2858888c7066c60e442d8cf219fc257440d834e068c60f43c590fe411c3184003a582386c12c84c10d4e1ae422e9155091a03641f280031c760b321d8c3450df90c6604c83188707153c7a8437f82a6155c7f7812f026a1574814431585c60c521b0c6551dc50d4e0078fcc862b1c7c7cc42e9828a0bec1b042c387a610bc1fb42bf84a61bf41828ff50c2e199418786b50c1d0aae21b8031019605243b042a3801e074c297428195c607c434e82f304ee24e416d8261072e0a044d682b7109a251c4238851028a090c6f887b5070e3df414280e91fda3fac3be842d0ee6443423783ed081a353c81f8daa85032b8c5748e930d6a191c0f882a3072e09840f8869d0f961f2475f87b3112a376c14082851ed60ad423e893f15850a8e3958de885070b641ae8f5c83c7026418a40eb81320ba418d406b801e37ec7924069801e011450240659b6e2ff423c8db4807316a472b91ae806f008423191df253100d604c83bf06260c5c12881e3040d00ce32986ca802700c423c84371e21003e007809900260b5c9254013801e01a414180650d3203ac01c801311820994300800f00d20a0c00988fb01d601ac1cd80331149004e01c80eb00d6003c034828300ca1a6400983d9006e235477b82c304ca4a541cd85bb006900de01c80eb0e9203ac1ec806b006a00cc2dd88a88067003c04c924b0de201a4019803723c60efc3a3822d8cf21a2414d40398e7a08b201ac039006a003c04c924b0df614b403480331152065c1e291e2845b169400780690506019434c8099045a23ec82588f311ee192470388eb0fd216ac476854b11dd08b62d280eb001e01a414180650bee004c04c803500721c341ec82a31dbe08b43f0904b1d5e3bc416142a38b4a003c04c88c911a2381c2a588c70b56232a116c0eb07b21c34035835b00ca17dc0078099006a00e41d18edf1cf61f84155893281d701ac1ad800f00d20a0c0328013120e230c473870d2096209c1d48e7a80d7003c01b8035062501a6116800e80cf0e6c7ba40658026019401c800f120200dc25986a5120501960078033006e00e40328f3d122a1f744a740658546003c01b803901d612cc48a88b105060e6c4788edf05ba0e8c3f187e110b23ac40078915050623c4034806700ca01ac74690a720962532075c0eb11621a9445b40eb873603ac15f89150d4a246215fc00f05060afc15182650026003c04c8353129e23c4353859105ba0e8c49392950a9616ac4a14353801e026401b803900d201ac31086a52096198a15fc38312a90a8e00780370072233425986a511a103ae007803700721a5c259837e802719ec007401187324132007c00f00222592007c01112320afc00888d1054603ac0338065001e004c03480b71f1608a447b837705b20d743868353075a240c1cc8f97115a1f843e7861e86a7311c1508d60857f004446886bf07520e9c47b8f9d12050a8e07580111112234448c83af075a23dc4818399055e412c4ad40eb91b6004615188d90546247c03482a300ce0dec0328011002600dc01c806b118a03ac32382bf122a14ac352862f0c46242c11589170dc21ba41a9847111d10d4e384803500720b641ae9003042e358c27c8c7e857f03ac034806b0c0e412c33040eb857e03ac47f42bf8a6624542ba86b700ce00440098069057e245c70e863f04520ec432e82eb227a0d4a15fc8c5002601a4312822b08e60afa2bac8c5002601a438a87190456245c15fc8e906ba0afa075c8c50aea1c5438c891711d20e8c0754575a47a03ac825891681d723147cb8533122a00d432487e31d7e03ac8cc4533806e00e42ba44738e320ec4760447186aa4bcc09842bf842e3512155c8770a590a8e033806905460aac47042a380d2019c15182aba4a60ddc01a80330022003c34681d1079206341d6817685470afc01980370fba00e445d839d0de60a8c7c883ab0d02188c4aa81f11a9e353415589b308e50aae01980370fba22ec0f888d504be0e74032800f0a6602dc4958c41055611c2151c033006e1f7445d839d120e0b6c15188d504be1a8449b86010b521a344a442bf806600dc3ee80350cee27ec45d839d057e241c16d86f90b4a0c9237cc8d504be1a84300c3a725290a8e16d88d504be0e743508033006e00e4295895503e2353c5f88533125611c423e873f252a225c1518600857f00cc01b87dd0cee27ec45d86f311aa019c032806900d63ec40b186f91d1a14ac317893712be17e435988d504be00cc01c925d12924a2415f46f9806600dc3ee88bb073a00e430381f10e0a353c5f88533125611f42dd8d548de70e7446a806700ca004c01b806900d608a447d837706ba351c6af81f1042e3a34317895e8cef1b8444988e088eb1c641d78746855f099415740eb81d6361417e8c8288e724ac1f8893681d70bdc0754471873a1a7c2fb81f108ea376c2388f6b112e1ecc239884a88e311c423e8bb70ced11d61ce869f108e21443fd88650f6a225414284751ed511ce23982848c5f1a94317468d806a00cc0e885b3032d19ee01a80370cbf02646f7462f806e00e497e461f802624f489a895a8c0b16a434f8e5710fd180e1f885ad0be918063d98efe8beb3dac7528dda8b2324c447883d9120115d6352861e8acb1cb43958dca85070b8c141454b806a) (ReplayFast.packedGroup 6 0x1afc39984ab0cfe023a587c4590071165e2cb91a8961b14741c44b0b8d5e0a62504c67925c526ce11c8d6a88c730dc4d9819b0332306a08fca09023e118c77e4a2b995606e461d4943928628ac6104b01810a02c215ec317057a0c4a3dac7b5062d2a7607891f29457069462f4a0d80ee2832036c07100da15fa506c0730afd282608f8c9c9257055449546bb83be1aea4b0c31312c24ab234ac25911c10a466558d3b035e33c2144c28905221a52502c67f1eb127ee33c9264938317dc2fc8b02861b43ec1868176937f0a4c8964491892231b463782f718e126f617d89189373007c4dc442b8856406a4ddc7230955001623e8004935b00848eb4901895a111c4d644079202101a4dcc02302ed139627484e524a926ce61581a1193526c60d48c10935b1afc4d3c4b1095a119421548ff819610fc82f4407880e23fc61181b9192526660cc81a3034a341a004c0ab00f10016002899900621d943b8847d21f2002478849998ee240624c7c0210855260e0b8802892ff1e6c0fb497d808e092c03c497b92f632c417e8cc48923124417c82fb1a2525ee17c82fb196525d626e92f692e335bc62d82e7063525be21b83f691c3010c4704965861a02c2480c8ff1202069c0d18c1092bf08041b68312803714b4465801b00f1256e12882570625002e0a1800a9293046c4a48e669267112c49949578e26466a4aac1cb039e01e2499c0db1265253e63a8c650342302a4a6c48921d5110e024844300f12526129831a927b011c49e40a384f6028a1efc3df0a59250e0d481a119cd24f63da802903be0c6a49bc1a9034231a2499c30d1bed24c637d8e66925703dc09949278b76065a48fc55b026d24660a2901f021d245e37a86eb08aa11242b043b1824e02641d8491581320c2437e490b851a4742483c15511052136175884c856f0b6c1cb82b724f6251a481cc3319d606b46514901993233b40d08c2891ff23fc0d9819d035e304a47fc4070336066460c43b18a920ec226bc4cf09ae06640cf8c1e899f23fc26b84ce91ff308c64981bb19e5000621b800087f70fec014486b81b221aa47dc71309ba16ac97b46ad82ba037c1a9458b89ba170c2c545ff8bfe1ab434a428b8b5248447118e50840b0a2c0f082048217051417d810a91ef18648a990ea91e710dc90284b891e3077c31c8047089e186466492ad0e0a43da477d02920d523b61ae832289af066c26b48eb80e64a2a08fc11f1dfa06640d08c2c91d330e468d82a11a49239e6808d0308f22fb2470c0d300f1236e30c903e9167011c1278078915f37b483c44c98992130c03c47bb80e201dc1684281943a26ac1408a7a8c6b0e9452345b5874e28d228ac5152455142664f81a1185d0cce1f8884f103e1422195c4cd1cb50af61738206816b26f42e78999016a07b44c140b59332236c4c783d9134e26ec4cc896f11b6263c79389b91bf202d42da89b08567090c82f40b58d66099445788b307420ebc4c18711042e0b747c687e30fc21eec42c8eb1056638bc77a863506560ccc05a8245086a0af246dc9bb0b9e41ca46cc20706da4c0246ac4c70be5234612a825b0631233e21686d0919b10e41fb452585b61492465d2dd0a5123264648a9f0b562a4a464c5a90b5a2a5a463c44f07b61022462c25704a60a52461c8bb03c60b9c11448c189121012337c0cd097919b6337866d24e922ee17181e2916f00b40a180c90ea921ee12881e28ad709249044087810e02c2112c2250caa491a113c52f0da1003e7c18d43049e089c214871d0d7a482c43d85610ad604b40aa8723001e12d2458d18f04de0b9473a86ad040605fc14d48ad815e479479240038b7a000a1b8c25306e1228e26a8d0a86bf1a64451835e9153036416848a585b23db2151c6a50b96131c7628e950cae0a8c828852e91473a9401780310c21228653083991419003e0078c4490ab003c42a4883801e255a43dc00f1b291b5600786d484c7003c1314877801e35a2438c00f22d9173600785cc90df003c4bf4863801e3962428c00f10dd21360078f049093003c8cb4829801e46f2408c00f1bf51fa60078e868faf003c74f47cf801e3a0a3e0c00f20f51ed600791568f27003c7424783801e43ba0b7c00f02dd024e00780928eff003c817477b801e3cba2c9c00f0b251dce0078f028ebb003c780474d801e2d123a3c00f1d4d1cc600788628a5f003c2974723801e394a382c00f1c7d15a600785688df3003c70546f7801e3812014c00f005101e600780788de71adc1dd46e58dee1bbc37a86e724fd1aee35d822a8d2f003c2288e7e8d1b0b14438467b8d6638ca33bc5cb1ff905ce02081728ce70ea4739401185b60042332c3990e4514ce3488532856f098415b46638d3637ca306c5c31ea90e8e1d1860c8cbb0e5c856463f8132380a009c13b002518be06980b6839b1c640e644ed89da4a122e9c5d30eb9188604c922c8c3f02647a0461781323cd2300c099228d164604c90308b13026481d431b81320c6a18bc099062d15d604c87048abb1b8c37286e70dc2147c1834557858a46322a5c3a71cf9117e353845e8a671a04786452b8e2239ea27cc09923390f1e38d83c689830264700446d8cfe11b2083c00f08aa0964753401381ce041a000c479000a1dc404e80010012004a259c473091b18f478344738132437a0b9c0cb02e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1322339c7130ce530ae5618a1d15b626ac1ce8d48984f173c2f84c258bf21acc3b54c2393e2277c1ec89ce98432efc60fc2c5079d2eee1df838e823304645dd44d1823213425eac11917a9306e08c92288a8f04642a34b6982322da2106c1190419305608c9104970304645c0491582322452144c11905112d4e08c8b52969b04645a64b5d82322d72607c119220d26fe08c89be876304641d848ef823223ba478c11911e1021e08c808686ff04641bf431582320c52605c11925590afe08c82be980704647f741278232049a16ac11905a9024608c809090c704644314c01823238ea5ffc1192291144e08c851297fb04648a846178232185a5f9c1191ff10c1608c8304866b046419a430782320c1a2afc1190abd2fc608c902897db04647cd4589823216225f4c1191f8d023e08c808e8a8b04642a24be78232383237ec1190df92f76350869f13452efe1b6836f0fd11b7e1b6836f099119ce2fc86df0ce522961ae88a4974f046435c86810d262e9a5d4c6810d121b2a1ffc3ff040d2e9e5df84ae973f2bfc2e18af491eb046447a9106968b2e7c5a28dba96e32e9c5d48dae93df155c162826f13de0f3a5b2caab1562254c54d493d927a46424cccb65180d1e5e5258dd514f1165e1fd8b710b2e266464c44d78356165a0d9c4d7036606dc0d581bf184506ce26b879719e606cc61e44d797ba2f9c26b8cec97cf067c0d48c2897bb1e5c69e4b8586c62dd25bfc43717b912f621f84bc911b22342564b6f82c62dfa27ccb6f09f12dc60cf8b7086a31bbc1a84287850e2e12290c7130a41236638c909a8417236410544b3889212ca035c5bd00d5255e1d2895697bf16a4934410b847e042a5eec479018e44a488746ed88ee12f2228c0e108a21e4a08cc6ed1126046215cc39b0571259606c896497b71b2c1674bd9830217ca5ebc25503c52f560fd828710c52f4e14690588a9b153445d834f0e3a49125e8c24f06a92f3e35b87c29797414c3e14bbb8d6e2eea5e4cb3125d92efe35c84a31777452436846c18ad60d3a268c6c109a12ede16586890d0214bc32c86cb0896498a5d9c5690a5108264fd8295140a1ef41044b3b96762ecc61881ad19412ece0cd8199182910c6218841317573c8c25d4ba9974e1cb46c24ba78e561ca46bf435786ae34a25d2c07500ee0dda28bc5170ae92e8664b81a1184d2e7e394872d1b151f0e36987c30da12e76121823d1a8d2e365c68a868cdf201c33747098e1a1c225ccc48922211efe3d487be972f1a0476b4b7d8d72302436849b3848e26ca31ec63d1e2d1c263848a5c8a8f15442a349ef932e0e524e6c9dd13de0f644e642b7856e2df25c9cab7042e27925c8c2d1079522be5748ad5115e2c1251dc5f90d663592508ca1106ba28ea4ddc4c913752e3e26686a709250ade1d082b6971b0f6452a4b6d895a1124541441f8ca6107a35dcac307b2291a1b0c0790a5e0d8218cc6bb06312d16394872b1b0d107e20f927c95672d1436842ef84e60bbc0f3468f8d0a1a3c25546d58d722cdc5418a7d0da92a0e33f86870d95223654192ec87bf3f8444683de87f70fec5b68d3c8b2f2dc467681bd19250af6162929681ff03fc2cb420d857a0c1410641c983922aca5c5c3d721d52e26185837a96ff2dfc5bc81af183d196632c865700f12e160f08da69707112c7944b818d8e1b0c8a44b7f83662de21fdcb6d07f52de662c8d07035a33825bbcd0d19c606bc5954b7585c60c5a2dac3a90b691e5e5ba819d0f2d2dd668381a7185d2db65b68999193e06ac64c4b71836206dc6524b6f81f20d1409b4b6d833a06646704b6b8336066460b4b6981b20a2404341f983f2079a5b2c937181d2d8e1378f56967b316467081a11a7928ae59e8a2b24712d866468db296bf008c08e43fb99e606bc65642718d5e281472e849504e209b41fd4b5d813240e25adc0db16012d665658125148d281e1cd839d140d1b2636483ce88c70fc42314b5599a606846274b5381b6021a5a7cc3d037232b25a6c6a91ca92d2651e835d14252d1635a8b448d0737d43414b45967232ba0e0c1c115412d060b08e70967f338c9068d0c9677325461281a119d10a4659d8290967b2cf40d181a118ad2cf666f81a718392cee59d81a30332341259dcc9d033a337a59cc45508a21b4a109c47904252cde02180490959262626d8988966b0b041638078966319fc34386d0874f0e9c0084b2995220e9c50049b19b3604fc672450998f22ca467181a118b9135e0da8c3487a70f4c2178414899f135c2678509034a26c2054c01d236d00060638000806f02a401b43518df60d42109c431042514ee6298d36878f003c1e340c5818e14ea051c0c50145135e0b184d6915f169c45742e9847e0ba2597c2351fc522462e7889091ef095447b48c188962302596c23522c51aee12486ba89db119427645678d36159a109c0c704251f3e34987ce9657337c68281b11b792ca60d281a918391a2e4f383a714cd1a0e25685470d161a0c2584b278d26079c3914b25809200a42b483d70a592c865908dc7180611e46e24b2397e611ec23e8d8c96432c845ff847718012c8623d847d1b812c768c183ba85ef321c64082f718f90af615e820c9637094c8904b1981aa186a58bc4551139063e30d818e962b16ec2f74943928630fa589cb131c923f82589c8870dda) (q (ReplayFast.packedGroup 6 0x8642f8422984520832151c6b9096108a62dd85e100da1754114818121d2186c2ca8b850a760b1475c83ab1f22359c1e48681222a1b2a114c5bb0bc217542de822902b615fc22a86d4845308a48f684ce84531ae48d38fd303190836071820d0b761754793806d0bc216d2106c1ff0113038c2ea8067011216ec7bc85bd0b660c8c57f8ae915aa397c57a408980ce038c2f085d50b7601b43028e6e80cf038c2f085d50b66019c39b85bb00da28342de8595058a0a8c89083c9011206040b6861b07161ae460484ad041a12c2044c089031a056c08e857f05e211545d483948113283481182290e6e431c8e8802104ea02241ca84d10de238747f084ac85470b1404c82e5054606040ad902307220e545db83bf186108367628e99198e18ec1f08b2720a60832151c61f02c2445444582a28b2b1b4c88a83ce88c7422425642a381320b9432f861f24c60a1c5dd40678b76019c2d280e30baa17842d98a0d00da3d442de82a30d6e35dc793874b26061bc42ca8b13077e133c29d8181062e25da151cadf17862b6c151846280cf038c2d985a50ada17542f0806d0b7a019c302cf270b6b2c4c4804067877a2e3493580668b2f3ac4261459596722f3a26bca571561118e2e188fa85732384267406780ce118c26b83a50571135e61b85c315b5118e5398a810b86372475a860c85730b742ca82b9135d019e51a8a4714a2261c2e1806688171ae42058be901a619fc05b898f1f49102e35c89a6874f0e9c55143fb87f6135c2cb43a79562181454d42198bae038c1e585b30b76086456f85b50b8216ec2d283a706c63e4c60f83a113410e9e2dd85bd2546170453d81670db908662e585c101c60f2c2d985bb0b7a16941d38f9506c63e4c7798c1f07420b2c3108b7511761e0c0c091010416009c00f840b016e118c3508b3b10f21cac4d1821901691a865398a8b1e262a02231cacf08c62be21d3c5a50b7a0f2c07185d70b820e9c35c91a70d4216d61d585b48d432f7475c860514e62f8c50c43a78b4a16f42d983cb01c6175c35c91a70d421b6c1d583a68db716f42d985d70d72469c35085a5074e16d639b8f910d022e9c5cb8e471d8a0b2416586f6874f2a1c51383a713f110864b69065062d0aa68e98da72382078a118c6a50cb21b2a071c3cb01c6076e2638c2681c707fc42585bb079616940ed82310546219c4f88a4501c6097412f920f1356060c5b140e38b8216ec52685a5054627c41d488670e6e1c342de8ac30d3e11642e58adb09ba254c092883b0eb63ac4412860d0a861cb42078331065a2e9c36d920f0ed6058c15480e28547293453d874913560b1473242318b76076c2de8a4d0796212c2d28a1d06ba0b649518a1d135630ac6bd82a315c5076e1e5884b0b7616f42d281db0842291c4e784590d3e08c42da8a0310ce29142e0887f0eae1d6c52c88b120a6261c52e825f184916d61ce92a3130d08c652386050b8208c2210c3cb0b4a16f42dd884b03b610842da8a1910ce291440c85cb159520667ad8823107220642c591e902c6040c9078f670c3e0efc5cb45b58b7a27b41d484db0b4a0d7416c91c715a616d41628e2d13dd16d64d18d7b258a2b42210c5a50b7a16ec1e5884b03b616d421088b113dd108642585bb0b7a0f2c2d281db0b6a219c52285c110fe1d6c3ab869f08b2397c210898d04be30942e58af320a62bba4c6c9f5054627f2433c4d3177e187c4ff81150a5d16d62d292a30842397c2da8a2305bf131c16f45b58d3e116426d839d1ed6181401c8895033e2d9c70a44219cbe131c4d782df8b9629120edcbc308b21a7c0ed8a3517c6059c501803907360b7c4c341db87b2397c540869f08b20ef4611926b0b6a264c12f898d1cca2a3c15a836f10ce14bc21081da931b264c505860305462a2a16fc2c510ee308434486b5148a40d42e082de909707fc2d985bd0b760f2c56f8b8d14aa2b3c2d284c70d7229148d385c10b9626dc57681251ef6208c40c875923d22fd47b58103144e187c1b78de30f071a9487186511d2a195c3c142df93821aa422c869f10fe2c0c41e86470d961a243588e4110960b7c5454977940e26341cc8976986f29ec8d089a0960721fc1e2883d160627f494f8a58934329ec43c89aa8d431a8434f89a09863369c0f149ef96c6060c4f7498395ba2a141ec8a5291f729ec50e8c3115b50f2e1e5888111f60f2c19185b3155e16cc2dd8add07b2260c54248fb879623ec43985bb0b7a22041918aa11532397c55448fb8796220419188730b7616f44c188fb07b229c472f8a7e91f72b6453c88fb158130c61cc8f7493070eb41978f4e90fb05b44c143cb879616cc57f460f8d7a3cac83184290c1e13bc39144c38e1a3e821e5cabb09860f2c2dd85bd0b4a21f456a4be382ce0b6c1cc873f0072223c33a925690fb2ba434f845909b62a440b39231007220f441d839b07323afc40d8a2d138649c48bc8b04843311641f883c50432170425b8a4489870f2c2dd8e6e87972aec261914507560f2c1e4825705a203841978a448dbb2b0c50e89ab073a1412261c5bb186216f457484db17c60c8c1978a2d148a0d7416c8a010752471c2618b070e3610a483191351f06393c82486dd0dce007c8fb8d6f10f92f8e197832315ea28b416c85c30ade2f8c2904c31865e291417286df13fe187c0f1811504a2) (ReplayFast.packedGroup 6 0xefc497894b117e16ac2e5894110f237247ba890910760e741d5882511ca23f430e8f5b12751af602480430b8212b2311c099066a22ea2b0d0131e8e149c2b086ff03e5183e6bb85ed02f2404a264c193254a065a007c71b0d7a393c7c1920b049e11542bc800f099201e477384ab01a62cc2007c00f1f06393c127871b0d7a482c5668e450af23d8426484ab151219fc1e38d6f0dce188a007cf831c9e093c38d86bd24163edc00784ef0af226ea1d1cf831c9e093c1d1812b0992183a3b5c0db01611d5e38882170fa518ee507835d1471167e2e4859e8b7311cc37e4119899a046444842718b7207440578c61022e044c13881d5099618ea3a5c57d1e591d260a4870f81920aca381c1b7036233422caccf7036233122aac5950aaa3d42380c54923611bd634f8b0e8dc703dc79f46dd8c320c2448a8513118d1b6e2f985ef0a8a4452338c0f1026645c433846d5887a05343b146bf8616420a1d8ca831f490d161a283b08d43056c880896d01e2356c6b9854916b91a1e28786fc8ce31524183465f88a622ca25cc47b09724884084463d9f5244c22aec96d01e244041a183370aba152437e463b8b76074496b874c8c6713145b6406b80d630021fec401091d01ae137886107fa07f40138e1304a202bc357868700d616f40e58a5b24310ff6057826f07fa3f722dfc2f102da3bba1fec7cf0f7a09bc4308e1304a202bc03585bd039628240c983fd10f907562df874d04e1074e0ea81d300f1135626a90a28a9721fc41d881b20660bf45f044f98b860732205c69f0e7d0f0e26392c8855f03645e9429989fa15c20edc45500f2096c4884091824a130a043c57d0af614ba033c067008e0f0c43986bf23921c040548fca80cf076c1588047077e0ebc399809100ce0e641cd80870d7e28944da859107b20a648c88add0e46046c4b0408783b60ac41df83ad0e661adc162897907b2021c4d2406790e602440ed82b1008e0ebc1e183a100ce2bac4fb8541041b412c57d40918562076c15a83a102ce02441068f530fca1d6c43981670e1a0abc4f9840b09ba19c44ab42af85ba0abc27c854b09ba412c57844f98b82170c7938af0841b21cc02383af0786083415881db0e7a02441d783c309f2457c08f44f987321cf43028a2109f2173c28446058e2625d2043ce670de2021a2cacbf11c49076e2ca809185960f0c97985cf098e18140ed408785960b141df83c30132164408d803524aa1a942df8091010e06322cac3af06450ac602383af075a0f0c1588a3325e6019e0338421898e173c2f742b188420ac46ba8047075e0f0c39980670bae17bc7a88b810a121cf429d42b1808e0ebc1d683c3056a0e848258dfd104e173c4ee82170bae2c5c4398f5105621cac2ca45d781c617b22ccd2550b32064214cc24b053116561df83c31a2a16548af8cb5033233d22cacd151886068465a42b1842e0ac2023c3ad008e2412210c74311250ac61588d1f034232ea023c3bf075e0f0c1d08595008e0e6c4538c1f11f1011e54683990736175c15a8421058a011a210c265116a2f9410b86b308421ee43958e30808f0174030806305a2227446e8265008e3dc44ae8951042e192433d8d1f03363ab22ebc89f183e234a2dacd3918aa068466c4595808a0f0c02185cf0a75153607185ea88eb02644268f9088430f241e783a11dc90e8e0228e9687272fc409b43819dde39b46ec4319963a0e4a0e6c9251596108453583a3039a0e6c54a899f03a22b2435b8876839b27ac2108a6b15960e8c54a81cd14860b741d2831907021f8475887e310b2429c8258ac686331084535826513d507360e68719075e11d493682e306c6440418c43a3884229ac50b8399159622048258a43158e0d741d189ea88432a544878aca81f304dc07c8420823f064c0c890c712da047a113c7e9044d1506132870f042e1c0a29fc3630a990a666b788c280132cd4354826f231a0a6412a80088a67220419144b1866a0dca205c5c313e50f9e37186f50a510e9e2b9921685eb074455d42e1897e1a042de91d91c8602b484385328433131c10a82191c6a099e2bb85790a5d086633b8215841a22040548abb015208642d2820d0b7a16ec2d985c10bae102c1d3837d063e1cec54d8b6512422aac48e8ab11546279c22c8f13107a20ec3ad84d90e1615bc55a8859103620944c485030a7e414c87183e701ce2ae432386b3184a47bc319821504ce0bd417043a78b6617042dd85bd074d102e1d386b9179a2a6c5558ab107222a8c3108f1319de08c455a43918a82299a10ccf21015208342ea85e10b7616cc10c82eb141a01b435c8391045215fc0b084b1059a1aa47778f3917ce05b420583e120a61c742ba8bec89632cc436986b91f4a2f2c3e187af0e3a0d5210cc5bb0b6617842ea80a9041a0ee403686b9045246b410c89b90c3612b4604863d1d8908a622a8a8314f908661dc83fb03660a748d840a9841a02a492981ed0baa0f2a054c20d0b7608641e5806d141a02a41d59145172102a61068219079608a42dd85d50b66169405490e900da186c29d8aff0e762ba45488be3145902a61068219079608a42f085d50b7601b40548391099d02a686380b7015206321c8c06d211646c414e84ac845316ec506806d0b6616f4779862105a2222c79e8aff173e2b545748af51e262c1210cc4c70452))) (q (q (ReplayFast.packedGroup 6 0x149439382fe852f18b410f4283813a09fe1cb807f08b60e4a0f7c60700720a0412086030c0e00e414085a707e21a6c22c80bb048222e445e8eb903dd00e601c827f0176191c12081d1050626ac14b854b0b8626bc7c18ea2852f169c34d873f0dea225c44a81631016206c2b3428384820e7412081f1007209fc0e886070b560d7c30185f512720fb4141821915d10a0e6aa8d35172a41bc6bc87491b0100e61208ac313462a6c2d48f6b112a1f241ce803902c63ec41418a46807316a47b581d1112e1ecc1ce869d00720a2c33a84f91dfe0ad433b8ad484ff2a8c1208603133907be39f86f5112e225475f880b10363eac241914f078e07bc03f843f018e3ada12ec5a917c503f62e180fc8177090405d8ae906c22a8c2d58279135609741cc8a7b0aae2d8c8a281e9012e29348cc8847109e2114406848113e212dc77a91a70d6a2b9a12ec5ab04f226ac16286a90d361cfc44b888f1d7e37c48cc81e90aae0a5c53d825d1f0d02ee05d8ad5048216a413c89a325462a6a13cc58d1ed502ee12086310b4e1fec44a8f6b0c62198c423883720f2169c26d8e3908b202ec21e80c7217e1dd440384ba8483286450e84590b4e136c12086630c6238e405d80c7108e213c21e8837103e41e45f083c7240e09e43be424194321a6c22c8a1d0b4e0fc413f847f10121fec26d8241103a49c213fca1d1432090441e9079103a2f841e392070efa200c1f884db0b4e140c22084bb143a28641f884db0b4e090440e869b018e3e9c40487fb24e1090650e869b0b4e0fc422c8ebf10163eac23f8241087e28741f8869b10163e9c22c85a708fe031c75f8fab11be238c25d8e91101e1dbc1e38817103620dc44a91af0e7e09fc85f43c789b6169c1f88be1028e140a1c9c4db04c20b6c32e83870fc61f9475f875b1bb614042c7432d872607b67a8896d202504d681182e5231e0aa208cc5cb078d02a612d87c480eb44047a88137026a1b942948527004a01d47a5401993a2277400c811913b10066196867f0032277c43788ab0b9207b40548df90de21bbc2d183c103020c5a08cc01913be25644e4811913a621bc4eb8e5f12a6275441d882503a211d42dd860d1072392a196c9df0563173c5b982b11d2904664ee89df0d4e1ccc08c401993a200642e789de803321bc4eb8019065a170c4ec432d865a16bc43781d114ee1cc42d985ed22d2008c8db815503222c64284432d8b5e27542d692db13a507b64ee89db13bd00664ef89c510e2276400c85a50b35006679388270bf227140f689c905b20d7443789d7024a21c44ec870b13ba1adc6fc83a1065a1f343ac88751ed613644b589d52606135415e81d10f7a16cc8e4860f00321b22438c86f13ae137443889d30b56367441d89df03da3c9c4e48f69104d21c64ee89df0d6e37e40338d8890df277497989de844716ec72641f9844607e22c9c26d22b10086010801d014e164a433d2010a05218e8f0819290c30b8c04c9101181e0d0c18b485586ca080445d48518e3e2d723abc2150be5073643981cc881f02a42f943619586214455f89e90d662a4c560925325e6290455e83a9024a22241d68a6905ba1d5c816840f0c8e173c26383b0844f00cc35a836100de089a019c6b509a600ca428d04b1585213654f853f95be214453a853f14920b7442689a50e1a2b749798ad71cf20e9409287e11d620cb41ad84748a7f220456f447593fe019c547427381321cdc7c88fb1075611d4310827311ea14fa428ca9f121e2b7a131c26300d521369518adc874710a42e5884b0746158a425c5cb001d212638287c2801f10a400744f38d121a0406a808e8657055434b4271a36243a427992e483a7074c1954015802a09c20edc01503b5021e00a80868a9b00542a645d7802a175a0e9c01503a501ae00a806a83ab00540ea4475802a11d210cc015043102a600a80a8811300540444231802a08c23c1c0150f05002600a8008907300545df46df802a1b7a133c01504cd038e00a80e2879700541e54227802a089a10ac0150429114600a8450904700545db46ad802a1ab240cc01517a9204600a8bb286c300541b04659802a19623f4c01525191f4e00a8b348f9f00548d547b5802a1ed23e2c01512a909f600a827c8d2f005434b47c1802a439a083c015020d0d4e00a8352821b005408647bd802a2152346c0150d19098e00a82628f270054438477f802a21ba3bdc0150f891dce00a88628e9b0054428446d802a11b23a3c01510991cc600a88488e47005440841e5802a0792382c0150fd11af600a87c08ba700543c9416f802a05ba049c0150125164e00a877e8ad300543bd452f802a164a216c0151ba50c3600a8772837300543a64177802a1d1a03cc0150e61018e00a852e80c30054391405f802a1c1202ec0150ad100a600a80288093005403c4047871a2ff2022c1b9193d010e0d28c34802f169c284401580be0054023891a802b07440248017002a010c02285cf1112174c1d6805c80bf25a4023c4c7008e1af44b4405d82ee133a023c047155a011c0248043085a2cdc35c92ed0da21a4c2338afd125e252c2e0805f00ba010c022806100c6248c2e581d1058a250445f84071eea0e741868ccf11c91ee612f8a3a8d7b173c59b40478d7a2cdc02385cf1245011e021804925da119c35c88cf15fa2cdc1d08047234e) (ReplayFast.packedGroup 6 0x41c7e488db04aa009c0f087c1161643aa02ac23704762e6c0838bc6809f17ec2fb896f03b90136027804d174605545848233048608e4123823f17362e1c5e38b7b0d2e0d1c1a680550dba115448a8bb917620124470854901b22c7c2598b1104262ed2027c0f1063e2c242fe85f90bee013c6ad84f70a3a2ec402a8b87043a1e9c3f782c3092e2ed202ac347069a049a027cb0902361a82026cb090ab9012e58485fd0bf201540258b670286052c0a4813d16662ef45d18b47009a0c7c19b833f0686049c5c38fe702d501360258b67027a2d1c0a18b3301e205245d1814b177a015c09c8b090bf617e42fb8a9d0ce2423429884f70a3a2ed488f8bb08097053402586e3168e04ec0bc8b32809705340258ba3028a04fc599896d168d012e5ab804f166604ec5a38147177a0534584804b01321552025cb57009e2ccc09d8b47028e2ef4074804d009601542fe85fb013a2c4406b814110ba1e943a78081163e04140b48b86828305348bf8bc700ae01542fc85f70c9d02760a68b57009e2ccc0a38bbd22fe2f1c074804d0096015c02a85fd0bf617e42fb807f0ea2217c327404f829a013c026804b0bfa17ec0c3818517822c4403f896d168e05040778bbd0e9e1db404e847b03bb179c5dc416b8bfa17dc0ee414d809e01542fe85f9063e05ac5de8147028205345998b47174605e40788337067e0d0c5ab8b87043a1e9c3b781f083bb0bcc18581dc83e32c240c3818517822c4403f809d21f211bc23d8bb11772144c5c1830682d70c7c026804b00aa17f42fd85f902d62d1c09d8b33041e2e1c10e87a702f207c2107c16b168e04fc5d1813b16660ce45d68179035e2d5a0f8cb5701de1d4403f81ef830a2c420f5c17916ad07760fb8b7a82d70c7c026804b00aa17f42fd85f903ba2c7c0b580e501ee03c45ab8b33010205143a88ba30f4e0cfc10e8b8682d70c7c02b805502722c242fe85fb0bf241ac24b8d730a6215245da8b5d082a20143d5821d02d5077602b805502722c242fd85f901a20a7483584971ae614c42a48bb516ba105440287ab02d205ae5c3833f068e2e8c0938145166505a62fe85f9043a0c7c05b801d1c49041619f9027143d03b65bc80bb817606d40d88c18817730a40dd8c988073181c01c80bb0d4e13342de845d23b2390c84390c725d900de01b8862817728b407680bb09b600e430385f715222aec03585a913863dac44a8e1514be0b847c840ed945a03b405d84db0c0e17dc16d89c31b2616a413c8d7b03ba1c9c3ca40bb8176181c14080eda0ae00e205dca1d017626ac01c80ed149a2ba408286472581041616c839d06ba251a076cae905d61cdc4d586072582191c13c85a5099a15d455183ab03a21b6c1e440bb80d600e604d80390176191c3248ae915ce2a8c35a82bc813703b42d384db07e202ec01c809b209e09bc2d383f10d36116426d86470bee207440b8ebf1016390441b8fab1f4e19e483c81e9012e058c14a8eef20460b5c37882eb0f2a387c3208708813700e407683f10d36026c5338105103a3afc4058fab1f4e07a404b87dd15210416076824109b6169c04d816920f2058c53383f10a0e05ac404880b0ff6225c0828faa82d7169c0e8856682d30fc441e883b0eb63afc40d88991f56141c082c2fd081503b604d8039017629cc54d826f0e6e191c56a82c525662d3204dc0bb0482160407686090136223c0828ac324360e6439f41058136223c0f88240813702ec076860b048207ac304802f007209dc41b810508b207bc49c820f0b560e640f885051b3a225c0b4816b09be026a107c1ef1272090405d803901da04146f8860b03d6182401782db04ee17dc10f820f0f2a137c27085870b06116416d839903e20e1c44b826b0137202c3a9847f09061dc4063809a841f24e422c88370dae16ac0f8858f112e05a40b5880b08fe120c21f80c7041e42fa10fc1ef1272090405d803901da041422c88370c1607ac304802f05b609dc2fb84dd0f2a16ac0f885390b1e225c1ea816902d6202c3a9847f09061dc406390be841f1dc43f6875307aa18ac20b41ef848202ec0768105106e48c2082cac30c120972076c10504ca27b40f78837020a09a413586750cd6090416d80bb041e24e449a85ab073207c444b88951d7e1f24308830305fe0fa40a2800d01da03a42c7400d801a4322107c5f709b60fc42d387950e4a219a082c241020a136c1b0820f111e07c2107c10509b60d8434d8459126a24e427084df04820b6c05d85f71be221942d583990cca1cfc1c3889502d61f246f48303048e051408487770f4a1d3c3b4862906420a9c10f410584820b6c2fb81ef020a1e520f7c241111e07bc0f8c5ab0732102a0f7cac303bb0b6c1cc8eec820b09040828707017617dc22c869b10ca189c34d85f708b221943588241106e0b6c05d86470b560e64205858f06be225c44a816902d63afc3e48fab0c220c0c17f893915ce0fa40a281090c821ddc10781dd0e9d04162c08ac30d32486c5f140398176090430385f700720a0426d81ef125a24a44d18a730d3a07c416d839704c2192c1c98eff1efa0a14122828304fe02740828771060619743d487cb0f8e05a475f8df10f2a184481b83eb0ea61da4194829f052d0e4e1cb82db03e2136c1c9428384c20e5c16d81f10d3a136c3b2877105060a141c9c7b10f92)) (q (ReplayFast.packedGroup 6 0x45c38239043a1cbc5e387a50f121e9c3b7814f000a2ec4227809d16ce05e40c28b57162200ac07d825904aa2e6c1938b7a81f70c7c2fe85f900022e1c11c821d0f5600fc0268bbd00921f5c05c86d5177102760258ebd038e2e6c05c808584b210b2002c31f0bfa17e40008b87043a1e9c3f787a5007e01345de804b0bf617dc01884390eaa0fdc27d8bc1030e062c5b380c3162100060268bbd16120cfc1a3834d17460274042814f0e5e2f1c00084730dfa138c6074001809a2ef419f8ba3013a13dc2fb85fb068e0d3458480850a262ec421c83f70e5e2f1c3f787eb0062053c1a48bad00962dec11f800116ce001405c805b008206ac09e8bb50ab62f12002c24f0dee197c5da8bb900820aaa000c04b030e06145e08b11000a000405c865f1771021604e833f17460d341a3804d177a0c7c5998b75010a1f5407d8bb10e5e2f1c97382e916f503ee026809d07ca3b4a042cb3309ee2e8c5de8b090bf617dc3bc879b0fde042c5bd81df063a1bfc37e805d010a23345d8408589c62ccc5de851117820fcc5ab8121010a065a04ec33f174601345de809d01831cbc5e340bd8bf617dc27f83f6813b0cfc5d1834d068e0c7c58485fd0bee02740a4834d068e2c2437380c1028e02f45cd809d049e0cfc5d1804d177a0c7c0258041086603ec5dc80cd02722ec41ed8ffb11762dec6ad802f16660bec84a40fb809a2ef421980410096114c3eb8b67019204e45d891db07b63fec237848916f63cdc58840c1817a2e6c04e824f067e2e8c0268bbd063e012c2fd85f90a6215645da80410866105440287fd0fb638241798d5b166600b445b916b16ce2ee422987d6817b02f4096812b01262ee407d8559176a050406080c7028903ee05e809d067e2e8c1a68347063e2c242fe85f710a203ec37e40bd813a0cfc5d1834d068e0c7c58485fd0bee02f40a4c6fd16ba03ee2398d5b16f62ccc17d81f70f361f5417440bd869a0d1c58486e701f602f40a08147976a112424640bd869a2c2405e8bb9019623bc5b340bd849e114c3eb8b67018602f40a2cb11218e2c7a0a0c04d177a10cc020809d067e2e8c0258b090bfa17dc09c8bb111e222ec5bd8d5b005e2ccc3b082fb12fd04e60268bbd0866010402585fb0bf217dc018805b0fe61fac20a856f07ed0276127833f17460d1c584805100b2051411f824301f62dec5cd81df11e218e45d88141027221b4103814f013a01c432b82d082831b9c58485fb0bf214c42af812b176a024c20a8bab177104e6605846d07c102762fd85f7012601245dc80d9162211e4479404d82aa02740268139170e0cfc5d18145048e15248898bc68273013404e8b09047208d411d813917462dec5e3871f0a92154c19b8455057d04e611c823b174644545e3407b83522f12026c14100f60c7c2fe85f902722e1c10e87a50f4e00fc0268b33005a17ec8748b5701d21d4403f8b1121d22d9c599802d009646c4012819109162ec42f08bb9019610dc3aa4141863e17f42fc8139170e08743d687f30bf614c42a98419176901ee18f85fd0bf204e45c3821d0f5a1fcc2fd807b0a62154c5da841103b901ee18f85fd0bf204e45c3821d0f4e00fc0268b33005a17ec0908b5701d21d4403d8081204a2c7a09cc09d009a2ccc0aa834d02722d9c0a083891762048458481470dce23ba0a3cb570bc617745e0859d178a14042c2884c828304e45b3833f17460d341a3809d009a2ccc18f8b090bf617e429885490aa61bf45da8141176210bc20a87ff0fde013c28085e3178105062268141178e093c30a8e170bc61f0422f922a8287092c0bb4141805a0554082813f100a02e43ed804905d209245bd413f8aa62ed4020804b020a10d4893413982aa0d245d68139027b06747d18b568273153c09e409d809a2ccc18f8b090bfa17e427b809d16ce04e428d850d180630545d18b75175a051448c82fb16f6050410e813f170e4b9c5e341418f4e1de48798b5721e204f60d58bc4827302745b384f7009a2ccc0aa831f0bfa17e42fb8bb102720cfc5c38141029104e65d88143027202745b384f7009a2ccc18f85fd0bf217dc5d18145027a1bfc0a38b87029308743d387790fde43cc1618b57176a154c8744147863e0c744de8b7a827b2ec40a1814509ee013418f8b090bfa17e4296813d0bf617dc3d387ef12de17845dc4145961208e4123823f170e2f1c5bd8347069a16e20a1c0fb0e01050602585fb0bee08cc02c823707ee2e6c3f786970f163e045dc413989ee0134599831f009617f42fd85f90bee0bcc5ba833f170e043c3bb877d0f4a1fdc10e805907ed02760aa8b09013a0c54430409d89ee0134599831f00962c242fe85f702722f1c0838b9b02821fac0278bb10a36143404e8c0316f62e745d182fb03ee1f64704414182722f1c27b804d16662c242fb87810f4605045ab81210a92050c5d8851b013a300c5bd810b1745050e07b8497176a048429885fb0bf2013c2178820827304e427b804d166604fc5d8804f0fe21fac3c081410ffa2d5c08281208283012c7f6413f863e2c242fe85f90a3614346018ba3048e04f610e8b87068e0d3437e413989ee0134599804b161217dc3d387ad0ef21e6c3f787f3009e2ec428d850d18062e8c0858b7b013a2f1c0828121024f3fb45ab41058bf617e42988553176a10d420a409d889a) (ReplayFast.packedGroup 6 0x12c2fc8fb90a6200343ff83d3176a154c5de84ff201a0282006c001000e1b8c5ab80e9000a2ec401885fd0bf61fbc0508bbd0aa6013c5da850100822f043a8807f03122c42003cb670002001c5de90d907062d5c0cf8bc4800f00044b68b33000a2ec4025843909fe02f43f787eb105a1e042b890f30a6201a2002c00112da001c5dc8005173617e42fb802f02a23ee479f800d10261e7c00e8bc7048a10fc327401d803a008c0128b33161200fc5d187b5048603ec7e48b7a801b00040178f3f003a008c0128fb902a200345ab896d16662c243be803b178e00fc5d187b51f9243845bd403f89de14f407583050e36148a01dc001005e3ee44b68b33005a00145cd800717720334122813f0e522ef2017c0051736012c5b3802f0f1e3af2017c007177200042fd8801005e3d44298855308222ed2017c00717722ef4401800510d22e6a006c00112da2ccc01680051736001c5dc80cd00961b8c78490d91a7e2d9c5d18bbd0a62090c21e803b106620c43d081730ece03ec3978bb5007e2dec5e38b8703be4472003c0011612001c5de800d16ce1b8c2258e250aaa25b4012851b118210142428194801b001c5de80011612071486c8e250aaa25b4012851b11820632003c44b000a2e6c000804b001a2d9c0648007005e25b4599805302a62e8c1218073091201ec5da8b9909ee01448308b7b08822e2c5e3407b8192010421982b280e715b4006800112da038c0cb4053800225b4024885701b60632017c02d00562ccc588814f01b60122003c23300e601bc0068b67089600145cd80010bfa17ec42b812f12da2d5c00e80e51666001c0168ba304fa1be45e38b87088200fc05b88b7163e02043a7400d889600145cd8001009617f42fd81510fae1b8c06f823316ae3cfc4b6801d01ca2ccc0168007174609f437c8bc7170e110401f80b7163e02fc0408884800f2ccc00e85f90bee1cbc5e382550cbe2dec5c382fb0f320a8405b8b1e800b00140178ba3001a2d9c0a88093178e179c003400d800a00bc5d18001001a2a745998053177a0cac495823304a22d5c0608b7a80d334fc5ab4053800a00bc3968ba280a308fc07d8fe522b90036002802f1746112c028800d1779014607081550656024c4be823304a22f1c5c3809d16f500be12b8068801b0014225800d166614c40e28001005e00ec2208bc7012604a4028403b8ada012c14c803a80a300140008b0908662ed448f83d7093a2f1424381a917fe2c7a017c56d000a112c0068531009620cc415882f0f421ff43c6872f178e00bc02981c6805f2ccc0e280050bf617e4017841500a2030c5da80fb16220f5c4a68b7a801b03840a787e9012601244be8ba3178e08cc1288b8716f60274003c72f177900160038005001a14c45b38bb9177a10f4065800112da00be5de8b670002012c599802f0077038c5e0402f853220bc759400d800e2d9c0068b1f005e03dc0cd8b56805f000409b400d801a2c44041862e801b000454e8007026e025c8924005800e2d9c0028ba31772000402585fd0bf60554226802f178e096434a842d163e036401d8b11005601f403d8133153a0394599800d09ee15fa03dc54f00f500be0aa80cb0002012c2fe85fb048e10fc0178b7b04a2012447080d9163e2c4401d802b0c2601f409f874f01ca04ca017c247000200bc09f892b153a2d5c59980c183b203ea003c005174600040038bbd089a041c0bb8143178e26cc1288b8716f63d4404ec02f0bf217dc082813f012a2012003c0dd02a200145d18007009209640604007889e0302002c00102a6095c0028443176a001c51f8b66809b25b459940079772032c2fd85f9086100160698b1f01ba2d9c0a98001161206a45e281a7175a0dfc1df80991dd100060008b87000e054c19d8bad000a2ec40268233047608dc5e38b9b085a0374069810916cd013604e8b33005a00145d8800702a600045c3803f009a2ef418f804b0bfa17ec2fc821d0f5a1eac3f980f104a603545cd8069177210f43b180b90886104c5da40698896038403440d5800e03c4129831f0bfa17e40008b87043a1e9404e8b33005a00145d8833b175a00fc0268bbd009645ac5dc844b0fae01a45b380d50213069c58f40f1863e17f42fc8001170e08743d3879b000a2ec40038153009a2ef42fb8b7b165a09dc078843d08822ee45e3809304b62e6c499827b162103c618f85fd0bf200045c3821d000e02743d58b33005a00145d88153007e01345de804b0ec602e413e8729178d02760028bb1000e0d0c19b8001170e0c7c58485fd0bf217dc07885131ab640541798b7b046a3fa2002c00706762eb40a98001170e01345de831f0bfa17ec2fc85f70872027459980f1000a08d411d823716f62f1c5cd901509ee0fdc3fc87f10f561ff411082a5163e1a542248bb5082a14c4098409d809a2ef421c800706762eb40008b87063e012c2fe85f909fe02f43fc87eb0f561e0410e8221046e0a945cd8b1f01a6186c093400780022e1c0268bbd063e17f42fc8ba3047208743d387ef013a2ccc0038bb1014310e405e4007974600045c38239063e17f42fc821d0f4e1e6c04e8b3301f62dec5ba804d177a1cbc5e387790ede012c22788db0c323f2413b8027081243ac27b846f015e04245888007014103ee2fe85f705f607da04ec04d177a2e8c18f85fd0bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x16ec22241059a8205641bb41019fe607cc32140f184de039c9308aba81cf09bc9308b0b13f6417413b917d01e20eb408486e10de21bbc38b8715072a34fc08080e7118a3d0a073d07506fa05d40be817901ce179c48040e78a52037e32d81c9119232444d88db119ca366c17c80e701bd04064fd80f122fa0eb408088c507f2175a080c26f02121bc41ca87170202187c7338115030245a2080c9fb01e204248be826f0de20e5438b8d3f0e2a0eb49308a0520ba040430d810500de009c104410993f61d12082c61b163201c421541018cb607244a140fb980e24dc60281a5133103de2ca8d8281e3492479c40ef86260c6c17183f881d716ac2d6853e81d30b240ad86970596220c0318455111903961e585f281bf3d7c1cf40db8d520a6a06ad15f2405033e3e99296819b460455d40c9883e08943e240c5842a17ba061c2e50c3a25241fc8f430bd5030630b82730e4102fe2f085e5079502f62ec85cb0429028e81e92330da5028604c833516e9027e35c808e813b0f8c014409b85ba099435982171dea3ab4816885b035a4bea04ac4f107c5020e1998faa810313dc04d407d8752150203dc4370dd900362a8800c80e71a44279406984da07e202dc5450d0501665c2897080ab0d2c1a24053820e024c2f4405189c60d42027c04f19ae33fc0d78da4809f1c0c67d81bd192d01360578295115a040422581b8809702bc0ea40418a8e12aa01fc15b161900ee10d87bf05750036223800d1fc100c6880896d10a2356a017c3cb0bd900ae1b6930103c5009602084330e9100761288176800f009c1ff400589c61582000c02f177a00740158b33000a00045a3804b004a2d9c2ef85e5178a2f040dd84fd163e001c24f8bb4805f001401280508057001401581eb000a00045a3819916ce06c42ef8bc4800f10cc8498006803b0014000801d168d00ae0128b66803b14d429b8bc509362ed2006c71b0afd00160158b67001a2ef40008b47034a2f1400285d517810016017801d00562d9c0008b4722be2e6c0068bbd000a2ec40d28bc500622c445dc804b08f600ec599851d01e646dc75e8099001a2ef40028bb10a3a056c5dc802b16ce032c584878b0f1e1dbc40180a3097a2dec5e383090a8a444a01dc02b16ce2c445dc847b019600145d88001168e012c7c0878b0f1e1dbc3bc8803018a028c00984bd04ee2dec17988db178d00c600e802f0116033c05b402f80562d9c000803b168d00760158b67000200745a3402b801a2ef40158b570bba00045a381b1178900ae0158001168e2f140dd9075163d00ae00685dd177900360008b47001a2d9c01580e701de07ac599402b977200345b3802f00622d5c0158b33009605ec588803f02fa2f0201fc0c7087a13f425c403180562ccc21e8001168e06c45e285d921b62f02015c005176200045a3817916ae06b458f872d005500be0068b67177200045a3802f163e06b45ab817d1782012c0bc8b3309fa18f40bd8b10805f00045a38535005e2f12015c7291746266c5e3400d977210f40008b4700562ccc0188001168e039c016804b001a20540d08b1f005e3aec14c84f7178200145d88001168e1fcc0038bb50b7a4442015cbb9087a00045a3819903422d5c58f818122be2f045cd817f162200ac23d866f001900be0008b470a6e12a45da40078bf617e429b8414800b00145de85f70bf6001c21c83f709f62f040508b3300022d1c0c08b57030e06645b34005800a2ee40288005004a2ee2002c5fb0bee001c21b83f508f22c440028b3312de14045e0802f03122d9a018c1a5178900be2fd85f7000e10dc1fa847916220014599896f0a022f040008b47030600760cc8b56800b001c01885fb0bee00745e3843b07ea00145b3802f174600fc0008b47007a012c2fc85f708a22e6c12280c900b620d4327402f803a1cac5e340058bee17ec003801d178e10ec1fa8185162211f4002401d82b600c400e802f1772024c5cd804d1746013c028c5e716cd013e0008b47007a012c387404d805e2ee42fd85f7000e00741fa815b06a6178406d8bc108fa2c42017c5f70bf6001c00e802f07e900fe5dc802f88f211dc588818b178100760ad85fd0bee016421b842f17722ed40498b9b004a2d9c00e80df0f4e298c3cd8b7b03ea09ec0f7402580022d1c0d081a5163e128c5e24007800e2d9c0128437085e2ee40178bb48077068458f402f80022d1c0d0849f163d00960038b670fd600c4006c001168e00f402581990342068c5ab8b1f175a457c5cd80c900b6090c11b8245047a2e8c5c38bc716f6077c19c8a4e800f1fc4018800d004a2ef427f8007166500963fc87ab003a1fd43b887eb0fe200c40008b47007a012c2fe85fb0bce2ee401280b901ba034406b805b17362c7c5888055048608f404f807d170e2e8c5bd82770e9e1afc0738b32804b179c5dc815f0ff21eac00e87f10ffa00c40008b47004a2ed488185dd178900963f587f900022d1c01e804b0bf217dc22388830466016c0668b9b12fa174c1288b87174602545bd401d80022d1c2fc8439086e10ec2178bbd17722f1c5da815f01be197c3568a63170e2e8c5978b7a801b1fac3c08001168e00347fb8b32801b1fc4018800780022d1c01e85fd0bf606140bc8b1116ae01fc077874e800b061c5e040018002013400080070dc62d5c07480051762) (ReplayFast.packedGroup 6 0x445c370810a833b0e54344869314f903de07b81790bc600fc2f3848f0bba055c0a3888103372a6c26b8b2082cb0ec455d4147a1fa2d7c39840f782f200fc2f185e70bba2a7402780f70db247241db40f786e603dc31d8a110b8636a467f8bfb1b5a05945bf40438376010a034c1d1028d017e35780af092a123c02f80690e4506660ad869680771cd4912803a830f1acc38887d082ef05dc0c38db509fa322a0c3c4ff09f6323a0bbcb611b7105ce126912082431314151406985da01a206ec2cf01ba048206fc0df05ed05ae2be857b037103fe2f686970bdd00ee0c9819701fe00ea0b4c215084105760b88eee807300e451441538d461ee2067c6b5009219540674151861e2f44330414f898e3b147668ee6829b1c644c1414b80722ad2029c5ef0bd22cc4541815f00a505265918bf71b21022e12d83f880533e447d88d6721021a4c13a816d011600a421184b4828b13b401440fd8e1613748f880fc82870a34454414183a2115a09fc1d10bad03e638980f88277173c1d98b7282433734116410f82363b4a07cc2dd074a13746f280fd09ba479a076ce290d5e02bc39185930f9d01165b780ed008a30ba060c179018101d61b98a9900ea16ac2d68aaf21fa2a82079c1b1036a3072060c2e507dd02e66258d990376332a002c96d000901d68e28cf8800b001403a40b5a2022e1407c40a1935226441ec898480f72e4c51e40618a92214202bc0b5007226da01dc0f3060d009e5ca906f079d004e0ef82490ad638b4103400b8b960e8c214884b226a12b4813854c800f131c09e80070236009a003c2e5098e003436988d116720c5c0b0804901722e5c66783951a5e0c6c01384f705e61cdc003831f230e3e4405083390a1a142c2f792a10d72410c3e18bcb0c4a45dc10384a903ae004c01d8a9b0016018423b873d190900ee005894e80272a6c01d87ad0026201c63b894f00f631ca01dc03b04423f444748d2708ee348a01dcd1d1a3611dc68c40138f4e1eb43bc8807021e004c02b84bb195100b609d802c800f131c0138b1505ca0c5c263800d0da623441fc800700b22e5c66780270ae62ce40b0804901720c6c1ca8d2f09ee15b404c82f30b76129c1ef91a717961894254820b03ae00ec00580610e7a106a030cc670342303201dc03b1a421cf4693403b80c21cf468b803b186501862db8d1d007708dc150803a800f0164263800d172e0c44013857305ca1b4c4688b39062e05842dd80070dde1ae432287c2800f0b94468831b0132030429682270d1a001c8004027801a2ce417284c7172e0e543698b3101321cdc0138317222a15142a38fa4804f056c0c0857f0a8a17ba006c14302820b940978099027e00340c08519072a434403692f30e8e46e2006c2e5027e1cdc04c84c70bde15140a0814501e6050c0308027001a143c29784f4801b050409f82e50e6e026426385ef0a8a050c0a28061004e04bc0a48ccf0242056c37e814b02360034976414b82b62a0c08d911280c303cc03082e5098e04bc0a48ccf02421cdc04c8545007e056c26892630296220c976414b825e0b1c03682a9040e143c311414985ca1cdc04c854521a2046c036414582860b94097839521a203640c94143828204540a281411f2a0b940f182cb098e02640a183950c3603a40a3c0e30be505161658141098e0b943f48bbb077e2ea47b3845517b105061728099062e0c6c0a08bbb06de050e411828682830b9418d8141055e06320a0c2e506360c5c09784c7013205047988ccf23a60b345d4828700e2414c30c83790ad61d1c09e91ad0ad23b720a0c4c7027a0b940a087370132131c8af805a82830b9418b915f063604bc26380990e6e04fc0b08141028617bc2858462828702f4157819682830cd41fc413f898e04f62f980bd0be104e61b7836d009104ce0bc863f04a60c5a098c25b17ad04be12b887a807b0d941b38048805b00f401688d682571ca46cd41298fa64692093c4eb0b8e119c2d886ab1c8612fc24990c7227104867458fbb216e1aa416a410995fe00e458240bb817606f40df81b71821040661681bb1939037e6988d4b05fa360206bc0d722664634084826f072a1bc40e8810a81af04042f380df0112035c05384608203022406b81d10212463c13783950e9a0bac0c28e130312040417880df0396408c05380291e7e398409088c90aca36647158cf882431bec12a842d08ca0f8a06fc1d10212463c137839505d6037c080c15d06e1037e709808903a209bc084839505d6040439b902305e2029c01483dd137e1bcc24e86e90312463c0c28b2507ae0a4c79f874d06fa09dc0909117212217a4506842701bd04861e8863720f9042e3a28aba821305ec044410182020222082c17b072904060bd8dd881e316b42d5884c8117022c58c8f190051039e4e58b9e813b46dc28f8686811309bc93080e705ea09bc930808901ce0f3c55d408984de417414a8737118a265c1c7839501e245141e08105013a05c40cb85d7224207ec182830d0111027614a905d13f609bc585926101ce23144cb838f072a03c48a2810502020f046978721013a07cc2b18515032d0276078914501ce0a5482e89fb140a09bc5859261118a265c1c78395020a040439086ef0dc20f0439b85bf02e2175c890854703f60272080cd6f0782084438d81010bae05847b086432112)) (q (ReplayFast.packedGroup 6 0x41df81d10c3e0b9447587bb005606640a7861d0afd011e0008067077e0744023856d02d62ba40298b05012239bc3008b7503d2040c0ad81b90aee11342c8821500be2b542d68082812315b48c7816302ea098c4578afe80a745e44588e6e808f00041df81d10796039401191730126080c0a1402396e21cf42b2812b1b2d000600081d10046086446a40238002019c0e8802f0b8203941e583bf074228b4011873d008e0e642518a910756375c035832311da047c57f8ad51a5a312c0b187910342165c41d402380ce28b400081d101ca03841e5802f077e2dc412c91730126128c168802315d2014c6ad83570e5a2d546994053832e31840668ad50b5a037a011c1d10796045c3a583e7032e031c24c814a8003019c0118053145a280403381d1077e000454882db0742377413287e10fca1d6c0488aff0ba216cc06a85c704e214ea048c89b01fa2ba42b98af4800300042b6837d0756375c19188ed15fe1c3416c8d2901222ba42b980e70a422bd2048c6670b8a067c41d889517bd014e01180671402014c2bb85790372011e02389c280a7008c03383bf0742014c19183ab0e7a1cec54880111459014e1d0831f0e1a0ef47a88dd715fe2bd451684dd00a5011e1ce8a2c80470b14165806703a2099c0438023008e0ef439b873d042a047c264838d17fa2c02029c35d05b2024409287cd168621d2023c2c500ce008c1d58eb88047021c13382c500ce0e840e882b50046014c2648047012e431c1d580e90322058c87491bb0e72260450589c704be1d7c1c2402380a6011c1d5808704ce0b1416482cb077e074426490c701d217340c8929b21d20d5c0d1872b040a420c78d917506aa008c375859909a216d2023c067077a1cdc1338f51010e0b2c1df81d10992431c0748149008e173207dc0fb0a75068e248835708360bec4bd81a11881020656d8aed01022bba07dcc4d05f203ea0b2c5cb005d057e36c8175065e1d320a5c4a10bfd050e1df9258819b09440a140c78d261a24340848916d1030e2638a6e8153052c558407981ea034c5cb403f8b5609e2016c1d1007e00b403c80a90f8a2bdc55d40a996722aea03cc1cf007e17742f381070ba6111c0b2403f911221cc01f8733005a177403c825704a644cc3a286e10de21bbc18d84b0805b00b4129815f03360dec0e781db0152057c0e788830bba179c0b240a9805a094c03cc8811e8500b62f3802d0aee01e43e2825b0da6022e4398aba805b02a41b982f31e8608cc0af8f3b0afe179c8e081a30116069401f85dd0bc6030c7dc83b7261e1bc437784c10c7e16745328aaf02ce00b42e18aa8805b34246878c9f18d62fbc063843f005902a60d2833d0bba221c55d86cd019a2ce405441a58d9a22240d2825b019906960d28b390f8906964448aba8347022c369419d982e32dc1508cbe8337094c5c44187a1623a54263807902d32d0409e41578e0a17ca060c1d1000d018e03192a080ab15dc2bc80c10ae604bc47086971152064c1978e6f03660cbc2678ea900a9053e2bc857701321cdc1728545029e17bc0c082cf04e604bc2aa82b8829f0b9400e807903c505264818b6b1741051e26380f4826b131420e4129858e3a6a085c11b0132232c79d893080bb16ec08d81cb0afa249c7a680a700b9008635485bb0efe046c04c87d31b9e405c010805d10224ba408580ab0036076c10086ce821716ec4d68194806f1af435780af006d017608d84e709d224f402e410192161302079cb3f01e6040207bc4c70015037615083308053172c01440c180ce222205cc5c10189023e12f83750f6d01ee44987170e2a1c6404788890e860eb405c890d01820c8c2eb8f51042a031403d8aaf163214242d584bf1531030638b8169017302e444483ad0de2030477781cf01ba0e5407acb9705a62ea206ec4c701710306444907501721c5c3a1871502fa131c48085e88173222438c87171f720eb43a1808f01ba41d41918125018205f41b98b4901721cf466240dd8e321c5c7dc8889075a1d0c04787190e2a0c8c8e4807b824a2abc55b89e500f613742e1867319720b64982920f1425023e48780dd0e2a1c5c39980f50e821d0c4ca8aa90d521354047814e81eb243c06e8717132a1bc479c40dd921e1c6438a871714722a9c4f0825f07522aa435b80dd000e131c0e781cb018208c49078135172d037651c863b141e0b6445281870a56191c15a9109154900665398a6114e2494c51782b10b9e412c44484c70d4a1aa4604882707420064536898b0166097c33d404b83a202bc63081170226012c26583fc81af131c36980870be501d60e782cc80a7074410c403f83a206140bc8075007e055c088811b2112178c2f385dd2036167c349805307c2483c2c481c080eb00fc2f385dd02ae046c2bf908908aa059201fc1790bc600fc2f3848f0bba055c07b814701ea04742bd87c50252052403a80d71dde042c06e86f10e8901d60bc8fad0bce224c3788741072a01d4340810717b501d60bc8fad230e1cdc2f185e70bba02741ca87410d022e5c60d8b4900e905262f185e70bba123c0cd412992e623145e689730bc6179c247810b114205244408b4882171adc09440f5a20200fc011811301ea28342bf908906f611540ce89730216059479388d9261e1b8488b80db0381042e22a8023007e1a245d49009052a) (ReplayFast.packedGroup 6 0x3fe3b9800481fb2bdc00240e9a53a0012073d26b000903968aa800481c33b2c00240dd8e0a001206ad1a70009033684e800481973b1400240c79d2a001205fce1b000902de32a8004816b194c00240b38d8e0012050c6c50009026e3618004812f1ae400240958d6e0012049c6a9000902463538004810b1a940024067858e001202fc4cd000901662638004806b0b04002402b89a60012014c6d10009009e3658004804b1b4c002402383fe01ec09d4015898e072c0e786b9046200540f98bc8802b1ae4118808503e62232006c00d255d003e0068005800a003c4878015004e008c002800f004a3e2c19185bb0b86049444985cf03da338c39e8cd6804f008c002800f004a3e2c1918a7f02ce0b741d289f310a61f8c3f088591d62412c8538af0804b21cc0024015800a0054439805e802b003c00280231f160c8c07c890f00cd003e00288731552003c03d8a64801f008c00280f90a65001655d8023000a00d42d58ad50b4a003c57481d1002a009454887370022009c04c8f8f02364b1c1968a010646065c02c8af5024a431c435819c804f008c00280350b562b540078ae903a2004400a84030056259c4b185811b26009c68980290ae6401c5cf8af51ab2355c326864b0bb6354406588ff20c2048c63d9101196500a678e8d5309961ca48c48d58804b008c00280350b562b540078ae9002a270c201802b005209840128a2d1b260b6c8918f7e804b008c0078ae91f1e4b1c19180f915e900160078ae915760014548839b0732270c00d8a2c800b00145168abb073a270c8a2832305b2024441d8eb1001e2ba40e8801114020d6c1d48f9f25862bd2002c73d06fa001455d800f15d207442dd92c70049024639e837d000a2aec0078ae9004628b41ce89c3228a01ac56a879102c607442dd811e811f451409f408b8d7208a2023c57b008d010e0de8042811318cc090408782b2066a03ec0011f75019e0078a7880bf003c56c405b88d6025202ac28f1031012e00083b8806b00a40078ae9004616042dd8035173e2bd455d81d10e7e3dd44478ad5106e100c00a858b02c6379c6c980271aa900d655d800f15d215cc0e8816480531a7c34c802a8037046c4af877f013216ec0e8804b00ba065c27280ab003500960118af509ba02d401240058046160400785c1006a01545cf8ae9152215cc01485bb03a2088c1d3800500b5015601185c3121e21cc53f40358046170c55d8873155100460088a8e8057003c5748ad508062c12011c02b006a017c5428aaf03a216ec011839b073226d451280150efe0264975811b135a1394974402380aa00d4575802300be2bfc54289f700fa083202fc03515fe243c55740358b5e00ae02a8023063e003c4268ad900561e5c53c88890b920e847938ae5139a01f404d83990736191c3248a1b01423dc4570402b8056003c550402b801e243c57440238046294c4408afe804716bc0078a4b001e00d4574401180020f3a007c01100f6003c27b8ac5029a224a007c889001e01ec0118aa914fe0ebc1ec8322804701ec2d484f71102173c19181c11cbe1814117801880232aec02f802b00222bfc2d4800f173e2bd426c84f703a202d4011802592c609cc500811f06460ea40b18713024a162c66f8cab107621040008eb1104a1e1c660860d0a86070c01280dc80bf004457f800f173e28b40178a9100be45147d889c302c60e74145405f80222bfc516802f1522074401585a9001e2e7c57a84d906461c4c09282d91f0a11c43368f6b1386098c2df8ad5026e047c34f845916a2058c8d9402b801e0cbc05f82150bc62912008cdd71576004427b802383a2008c1b18e6e80232a440078af509b213dc5168b2900222b545008f970fc21c2c2928127160900462d6869f00222802007c00f011607440158363004500ae045800f10e600ac5168873005e00a4548402f82ce09741cc82db0cd619a41c387e7235d00ae4398aff145a057c2758a9116522b542d6869f055a00440b18ddf13ed003e4398abb064621cc02a84db001e172c01586e7145a0b644768a010752471c08c8b0680570744015802e80b7158c24f8508805707444398055064628b447682d909ee174408484db0af2008c0b9917f21a6280433c83a9238e3dbc583400f864621cc02a84f71cde28041d482e50e6e02640e8802300560dbc02f8ad508b2172c017857702721b7c007805b160e02cc86380d30bf21acc10b8089011e270a02fc72300d215140a040558ba221cc57f4023879e008c5474029875600a201ac719247d003602a800d0d4e00d416581d1099a05042de85f3253202dc35386b92582251472184a507ae19448df400d80aa07442638215058a0744006882880ab099c16f405382aa43c407f404789a63c7201ac0870b760b1416482cb03a200d408b8156806b1d74293840103a500362f980e922be431c0c9400180020744011800d0592019c01a8267077a18843828e34806b00d40118001008e18843c1404780020744011800d00ce0ef201ac00103a2008c0068067077a008c164800103a20b1401a81150e0a0b2c300840f1b4e435c074402383a2014c07283cb008e0efc8ad802280a7011c0008067077e0744029805f1cde18045ba82e311d61eec128857f00aa06042e580fe80bf00041df81d100be0c4c066892680bf046c0004053808e))) (q (q (ReplayFast.packedGroup 6 0x15e021805681f3010c26b40ef80862672025c043009503a6021868a81cf010c75c40d180863992067c043132503160218ab88183010c4f340bb8086288a05ac043077102760218aaa812b010c543408d8086289a043c04315d901f60218a1480f7010c4db4079808626ba039c04315dd01c60218af880db010c55a403b80862872016c0431545006600b8019005a004200cc019141a016401d80bd00a601c4093806c80e3025c22a84470286056403e84ae80db0064029803b017a00b4036857f02b61d72029c04300120ee201dc059018a00b650685e7005900665068059003200b62ee808b0f89006601d8019017a00b4444811900da2ac455185a91456186c148403b80b20312016c05900da28340aa90e9120e44042bf8455034a02f40c84019951e005e0b0802d222a00ec2f081b3004a003c12b806d0afe2d041bc85bd111616cc2ea8099000e0b8c09b8019002e47340c6808701b5005e02d8025002e26b4029405b8cfa1a140134017867a0d0c00b40538dfa2fcc27a403b82c200ec0a1857e807700b488a856d001e095c22881b302b200bc05d80011682010c2f792ab1546170401d8ab108b2169c4c4810301dd00ee0b0857f089a003c8448257005a1cd402d803b0dde014c0b785a080c705640d9814d1fa6057a017d115005e011e04980ca805f036400791cc8033062c8b380ee801b025c7e9846902e50006000800d0086006450c800f1cc9006600c8071008e0d840178119159d011e00782db073207440238063134601cc04a83a124e62b4404280c680e7074402380631346003c1ad836b06d203740128647128e067c568406383a2018c008407183a2068400c8399016a1aec03889a3077a039a038ca4706ba0b6c970903715a21f8437f87c91d620c0426181031e922d62006ca9b001a220451b400d8002006408c8a97153603e40e64001800201ec54d4001815207440068001034200440608ba5256200243ae810d00df0164012402982e209d418c400b80e600a430d806f00e22c648af897302da431c067808d1faa04f403c83bb07160344005871d00da027449340d1812e064a03cc97320aa008a039c029163201e2014c973019e3f5418c86810d1201cc5ff8028811b41d4812808d0631033e03d89728177024424940b780b2066a022c3b5008902d631a801881530eac006409f82a6225a018c5130061025600783cc80c70dac031408f85ce024c0fd84c10b25005e8af8016808701ec021405599aa33f40d68c50808701540e885cf008501fe05b80b5009101562e780550bae01fc0ad887311120ecc00781430afe16ec0d1407f90e601542eb8f2701d20254021800f028600440b0857f035e16ec03780fd0eb9010e02a813a802f010c00b404f90520a240cb404587f607441fd804f008901ae049809e809f016403f806b218e178c901804f1656222455880e50b562a6a027c1bd16ee1cf4027406b91120344035888901a217a40c485b30b7a16ec3ce8ab11536299c0b388e72222025c54481a480ff2224068808f015206243ce868b169633745f5807f16fe336c068809f0cfe021404881f3033902a6047888901a202a40b3879d14cd02a69018ab0811f22240688c9900d71e7434540558e32221a029c3f91ce24aac7ff8b5d0682079a021c1ab008630640d48ca4808b02ec0224017819e2cf2004c009231e0b942df8737000e024c31f8055194d0026137806b012604a403d800903a2052c0be8381194e05e400b81b7000a149a00bc26f001201ec0e88737070205ec06d85bf0126375c07f81fd0151002600b80bd0012024c06381b70375002600b8dd700f6024c0358053228a0bac5588a9b154605742d3813f011e00240dd408f832e242c0c380df1429014e03d81b503fd00262df85db236e056c2bd81b70012009200bc26f02521cdc0be80171dde133c37482eb0aaa175a00bc26f025205f4035807b011e2a6c6eb8ab1037606e40d880db006a06dc0c18aa300a6005a0ddc059027905f6049817c837305c4035813f121606dc26485e1018a15e42bb8148836f15ec2be8148827f024c063408f827e45140088b1b011d05f639b809e829705f41c040cf881a2d3a030c09900c21552019c0930066033a090c121004a052c5ad41ab808606ac0df8c12802b003c05f4005802a0012006c00d0009011e02380048187030c002407980f200120c3c187000903de07b800481830304002406380c6001207ac0f50009051e0a3800481af035c0024135826a0012094c129000900860108004819f033c002401380260012003c0070009036e06d80048193032400241b5a5460012051c0a30009027e04f800483672ea40024033806600120d8d18d000906be42480048113022400241a7878600120d2c3b10009068e210800483430864002419f8f060012004c009000906767d2800483370a8c002408b811600120cccb8f0009064e3e1800480ab01540024175956600120b9cb7d000905ae5cb800482cb4984002415f911a00120acca830009055e32c8004829f2cc4002414d969a00120a5d297000905263e9800482872ce40024003800600120a0c8a3000904fe2ab80048273491c0024137a4c60012095cee70009049e76d8004824b4b04002412393c60012090c93f0009047e6c48004823328c400241178f260012084c77b0009) (ReplayFast.packedGroup 6 0x459400b4005802e002c004801b006a001408a80dd003e004c09e811902f2012c07480fd24260432009c017006a019c0058005022a012406e811b0206006c0498013006600042b684551ee2009c016822d03d2020c036401f802e00d4033800b000a045402480dd017a022c3ef4005802e019c0058005003e00ac2f285e10052038a00fc01700ce002c00f80290045007e002801f027a02f4045401f817a005c01a806701261f140e58097019602245ff86f70d1d001600b80350026002c00d8009006600040ca819720ea072c02580e901ba0014032401780b20064009816b02ca002c00b82e501fd005e012800b0262004c0b58165002e050c00c800b0f8a001c07f4017804a002c0988647029e04f40e581cf0f8a1bdc0ab8043002e17640ce40178066046400085e9005a170407e83c500d9004e019800b00460b8c31080130126002442a80ab0092037400b81e502ea010c051813d030a062407480b502ee00b200bc00b0046188400980ab10aa012406e80a705c600cc080890b027a244c45d8577005d004e00580230c420b8c0198013025e45944b2401380b2004c052801f0016008c31082e3004a055c03f8131040e42a4260813c802700cc00580b1039e001c05a80330ed602c40e7813d00163f4c01180130222062c0bf85ef21ba101a009c02500160b8c019809916ea0c6c47b8013002e1c7c1ac80610a9e3aa200bc01706a23b72019c091017e032c01b82590b96045a018c147241d00a601e8b74803300642de81268033002c000811900460b8c00c8009000e01640e780fd01ea483c0b181330dea1f1416680430059006608c80fd003214c40008119007d00660868119013a03f4000869f0232002c96380f10e7e223c41b92310059002e03e800380061cf40054003809a000a006c0e9016a2d12001c0310016003400c8003000203a405a8bf908f601646d0400380161694001805f2022038200cc00b001a046407e810d0b4a000c07480b502ce2ebc67d809700b204940bd812102fe0564027400d8232015c00585a5001a00640148199001603f42d58000805300e4175873700060364029883f059a06cc09c8077020a014c0018f1d0ae60494031898f23a10066001867f01950036001800d024a0002006c0cd00170164020800300660064028800b008e073c007803905e6015439b82eb059a20fc12882ef0052037c8808d5b0e3e0c340064055800600cc00c80510016011c00782f312e603a405a8da28017000c05e85e502b202dc00185e30bca016c00781cf05e601ac0058b70803300640dd405380be02cc04d8b52803300cc01c82f302aa00640968573023a014c02a80d3218e063a02ac0330032153c2a9812a80a7154c001854f0bc2069200cc0530b760062029c03302aa3e8c880819080a3003c179921c80670bcc0198057001e01640b4800f0f0901060018024806700c4001806f00b200e4019915f01a6000c0d9805b00d610941a78129016900ce0198041017a0172020c03300ae003c515804b00a246ea019c0410065012e00780528083072c02b85df0bca03740798251008100ce0018159016e015c0198003036602f402b800f00720bcc06f8179030a015406d918312e500ce0e781cb007201a4004803300961b02034c1cb039e0944024800f22c90176267818101f5015e001806e80a30e74077404d8006011a020c17901bd00e601180318006003c0374003800614c40188001006f00e4056801508ba16f402c8097006e042400c81cb027900c6018811901fa00c400185c31eea0e6408680030a6200c4004811901de0e7401fc0f91ee900c6001811900b2025c323800f01aa031c042803101520bcc07380a9007e01c40e8853101723dd201fc1d105e600fc15b807b1eea015c2e08b14807f02542d58279019d00c60e8805905e600c4034400380060164179802300d20744018d17f0021000e08c80590006003c12c80310b9603dc08b8001007e04f42f784550af216940a480fd01de0314060839d013e394201fc00f0142172c12c87c5122e0b5409a40318006003c04e4003812e191c09f8003023e031c04285bb00b24b2c000811900e6021c01f8078801b044c01881452201000e179800d00b2031c0b5814f010a02a400182eb02320164020813d1b86069c0404041810a0bac02c80970082177406484ab0aea013400c40418e6e010406180188083016404b80bd042a145c020400d827e016404b811f018e053c042811905e60204042903d0cfa016404b82f30b9603dc2ba84ab08921ebc187804d0df600341a780b503a20042006c0590b9600340008553182a29144b980e91b3d0136224871f010a19f42af81508087050c087844b089e009201cc5bd01c900de2dd8126804300e4046401b8b4a008400d8e29006e0134088820101d9006e010801b023203ac000401b8012006a01bc0af0649008608c85a5006e072c0e7808f0066008402180010d7a048a021c5a5023200dc0e5808f039e00cc06680218012026408d8043004202d403b810b119608ac02840378232169402e80371191033607e85a7005900de004803680bb002402e80430be615ec010404380ba046c01580dd0292080489980cd062500a60218028808b010c022412980860c62040c043010104360218a6681ff010c1c84039808600e207ec0431561)) (q (ReplayFast.packedGroup 3 0x2340008647017615b42e08dc90e1620ec42192770021002627b8009000e000c08c80c7010a0082003c009000a002c00380d0801707440024009801e0016002800b002e04bc1718022800b0014004800b001a178c00380ff003100360058017001200340028075027900362f285e101c60b8c310812f01b9002602c8005002e00cc00580090036004c09e81410d9a1f140bc825900620032009c00b0066005c00280090026006e4ad87c51051004e2b68009000a005c019800b0206046c08a802d0afe046446480fd0026073c36681070bba05e400e805b006222ec0308044802700cc00084590bde17044c44009800a) (ReplayFast.packedGroup 0 0x9000a002c0038003007616ec02c8119002a035c96587570bde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27914 : (runProg 6 (evenMask 217) (s27914,get4 s27914 0) p27914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h87 h94 h103 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u56 := (R u64 (R u62 (R u60 Z3275 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have good : Claims4 f s27914 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,(R (R (R Z5309 u56 56) u63 63) u87 87),Z901,Z901⟩,⟨Z1749,Z6871,Z1749,Z1749⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u1 Z186 1),Z3858,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,(R Z5558 u63 63),Z1098,Z1098⟩,⟨Z1948,Z7124,Z1948,Z1948⟩,(R u117 Z2741 117)⟩,⟨⟨Z436,Z4398,Z436,Z436⟩,⟨(R Z1311 u58 58),(R Z5853 u56 56),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2154,Z7362,Z2154,Z2154⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z685 78),(R Z5087 u63 63),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1469 u61 61),Z6394,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2295,(R Z7693 u94 94),Z2295,Z2295⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5386 u56 56),Z943,Z943⟩,⟨Z1799,Z6915,Z1799,Z1799⟩,Z2610⟩,⟨⟨(R Z253 u14 14),Z4126,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1135,(R (R Z5613 u32 32) u56 56),Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z7191,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨(R u15 Z499 15),(R (R Z4467 u32 32) u63 63),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1346,Z6070,Z1346,Z1346⟩,⟨Z2180,(R Z7424 u94 94),Z2180,Z2180⟩,(R Z3050 u124 124)⟩,⟨⟨(R u15 Z710 15),Z5130,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1553,Z6486,Z1553,Z1553⟩,⟨Z2346,(R Z7735 u94 94),Z2346,Z2346⟩,Z3495⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z5444,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R Z6949 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2661⟩,⟨⟨(R u4 Z341 4),(R Z4194 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1221,(R Z5668 u56 56),Z1221,Z1221⟩,⟨(R u103 Z2059 103),Z7234,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2892⟩,⟨⟨(R u4 Z555 4),(R Z4620 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1376,Z6182,Z1376,Z1376⟩,⟨Z2213,Z7483,Z2213,Z2213⟩,Z3255⟩,⟨⟨(R u15 Z729 15),(R Z5186 u63 63),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1638,(R Z6553 u94 94),Z1638,Z1638⟩,⟨Z2401,Z7805,Z2401,Z2401⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z5509 u32 32),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z7038,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2716 u124 124)⟩,⟨⟨(R u68 Z379 68),(R Z4310 u63 63),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1256,(R Z5775 u56 56),Z1256,Z1256⟩,⟨(R u57 Z2102 57),Z7262,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z592 68),(R Z4708 u63 63),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z6298,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2236,Z7579,Z2236,Z2236⟩,Z3351⟩,⟨⟨(R u65 Z843 65),(R (R Z5238 u32 32) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u112 Z2491 112),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,Z5335,Z914,Z914⟩,⟨Z1762,(R Z6891 u94 94),Z1762,Z1762⟩,Z2573⟩,⟨⟨(R u65 Z208 65),Z3862,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1105,Z5572,Z1105,Z1105⟩,⟨Z1963,(R Z7135 u94 94),Z1963,Z1963⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z462 u14 14),(R Z4420 u63 63),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1322,(R Z5914 u94 94),Z1322,Z1322⟩,⟨(R Z2162 u58 58),Z7385,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u78 Z693 78),(R Z5102 u32 32),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1473 u61 61),(R Z6410 u94 94),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2316 u61 61),Z7701,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u87 87),(R Z5407 u63 63),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u103 Z1808 103),Z6923,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2620⟩,⟨⟨(R u78 Z263 78),Z4150,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1148,(R (R Z5621 u32 32) u56 56),Z1148,Z1148⟩,⟨(R u103 Z2021 103),Z7196,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u117 Z2783 117)⟩,⟨⟨Z523,(R Z4509 u63 63),Z523,Z523⟩,⟨Z1359,Z6110,Z1359,Z1359⟩,⟨Z2185,(R Z7434 u94 94),Z2185,Z2185⟩,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R u15 Z714 15),(R Z5153 u56 56),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),Z6514,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u62 Z2354 62),(R Z7745 u94 94),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3776,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z5465,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6984,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u60 Z2668 60)⟩,⟨⟨(R u4 Z351 4),(R Z4214 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1226,(R Z5676 u56 56),Z1226,Z1226⟩,⟨(R u112 (R u103 Z2065 103) 112),Z7243,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,Z2904⟩,⟨⟨(R u4 Z563 4),(R Z4646 u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1384,(R Z6194 u94 94),Z1384,Z1384⟩,⟨Z2219,Z7517,Z2219,Z2219⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z796 78),(R Z5208 u87 87),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6562 u94 94),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u112 Z2430 112),Z7840,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z5522,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7050,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u1 Z392 1),(R Z4318 u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5785 u56 56) u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z7296,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2934 121)⟩,⟨⟨Z618,(R (R Z4720 u56 56) u63 63),Z618,Z618⟩,⟨Z1425,(R Z6310 u94 94),Z1425,Z1425⟩,⟨Z2240,(R Z7588 u94 94),Z2240,Z2240⟩,Z3357⟩,⟨⟨Z864,(R Z5248 u87 87),Z864,Z864⟩,⟨Z1718,Z6702,Z1718,Z1718⟩,(R (R u112 Z2501 112) u128 128),Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5344 u32 32),Z922,Z922⟩,⟨(R Z1787 u39 39),Z6901,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2585 u58 58)⟩,⟨⟨(R u65 Z218 65),Z3874,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z5583 u56 56) u63 63),Z1118,Z1118⟩,⟨Z1973,Z7168,Z1973,Z1973⟩,(R u117 Z2750 117)⟩,⟨⟨(R u78 Z472 78),(R Z4436 u32 32),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1334,(R Z5989 u94 94),Z1334,Z1334⟩,⟨Z2167,Z7400,Z2167,Z2167⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5111 u56 56),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1496 u94 94),Z6426,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2321 u61 61),Z7708,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3473⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3729,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u87 87),Z5426,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1825 4),Z6935,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2634⟩,⟨⟨Z277,Z4166,Z277,Z277⟩,⟨Z1154,(R (R Z5631 u32 32) u63 63),Z1154,Z1154⟩,⟨(R u103 Z2027 103),Z7204,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2806⟩,⟨⟨(R Z541 u79 79),Z4566,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1366,Z6126,Z1366,Z1366⟩,⟨Z2189,(R Z7447 u94 94),Z2189,Z2189⟩,(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨(R u15 Z718 15),Z5166,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1592,(R Z6537 u94 94),Z1592,Z1592⟩,⟨(R u112 Z2376 112),(R Z7764 u94 94),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3783,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z5480 u63 63),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R Z6997 u94 94),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2693⟩,⟨⟨(R u68 Z365 68),(R (R Z4238 u56 56) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1231 u87 87),(R Z5697 u63 63),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2072,(R Z7248 u94 94),Z2072,Z2072⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z4680 u56 56),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1389,Z6217,Z1389,Z1389⟩,⟨Z2223,(R Z7525 u94 94),Z2223,Z2223⟩,Z3319⟩,⟨⟨(R u112 (R u78 Z800 78) 112),(R (R Z5222 u32 32) u87 87),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1659,Z6606,Z1659,Z1659⟩,(R u103 Z2438 103),Z3577⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3830,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z5528 u56 56),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1929,(R Z7072 u94 94),Z1929,Z1929⟩,(R u53 Z2731 53)⟩,⟨⟨(R u65 Z415 65),Z4346,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5807 u56 56),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z7303,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z5072 u63 63) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1441,Z6330,Z1441,Z1441⟩,⟨(R Z2264 u48 48),Z7630,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3375⟩,⟨⟨Z882,(R (R Z5276 u63 63) u87 87),Z882,Z882⟩,⟨Z1729,(R Z6796 u94 94),Z1729,Z1729⟩,(R (R u112 Z2505 112) u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,(R Z5362 u63 63),Z938,Z938⟩,⟨(R Z1791 u39 39),Z6908,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2602⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨(R Z1126 u94 94),(R (R Z5594 u32 32) u56 56),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2005 103),Z7179,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u62 (R u53 Z2758 53) 62)⟩,⟨⟨Z482,(R (R Z4454 u32 32) u56 56),Z482,Z482⟩,⟨Z1338,Z6030,Z1338,Z1338⟩,⟨Z2175,Z7415,Z2175,Z2175⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z706 15),(R Z5121 u32 32),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u62 Z1507 62),Z6450,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,Z7727,Z2336,Z2336⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),(R Z5434 u32 32),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6940,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2646⟩,⟨⟨Z334,(R Z4185 u63 63),Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R Z5646 u32 32) u63 63),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2052 u39 39) u48 48),Z7224,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨Z546,(R Z4587 u63 63),Z546,Z546⟩,⟨Z1372,Z6142,Z1372,Z1372⟩,⟨Z2206,(R Z7451 u94 94),Z2206,Z2206⟩,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨(R u15 Z722 15),Z5178,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z6545 u94 94),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u112 Z2385 112),Z7787,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z5498 u63 63),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z7006,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2705⟩,⟨⟨(R u68 Z372 68),(R Z4262 u32 32),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z5757 u56 56),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z7255 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z586 68),(R Z4692 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,⟨Z2230,(R Z7529 u94 94),Z2230,Z2230⟩,Z3331⟩,⟨⟨(R u1 Z814 1),(R Z5227 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6622,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u112 Z2484 112),Z3585⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3839,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,(R Z5547 u56 56),Z1087,Z1087⟩,⟨Z1937,Z7079,Z1937,Z1937⟩,(R u117 Z2737 117)⟩,⟨⟨(R u65 Z427 65),(R Z4356 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R Z5827 u63 63),Z1300,Z1300⟩,⟨Z2145,Z7349,Z2145,Z2145⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z679 78),Z5080,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1445 u124 124),Z6358,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u112 Z2275 112),(R Z7648 u94 94),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3413⟩,⟨⟨Z891,(R (R Z5291 u63 63) u87 87),Z891,Z891⟩,⟨Z1741,(R Z6839 u94 94),Z1741,Z1741⟩,(R u57 (R u53 Z2518 53) 57),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R Z5326 u63 63),Z908,Z908⟩,⟨Z1755,Z6878,Z1755,Z1755⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R u65 Z202 65),Z3859,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1100,Z5561,Z1100,Z1100⟩,⟨Z1949,Z7126,Z1949,Z1949⟩,(R u117 Z2742 117)⟩,⟨⟨Z440,(R Z4406 u56 56),Z440,Z440⟩,⟨(R Z1313 u58 58),(R Z5856 u63 63),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2157 u58 58),Z7364,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z687 78),Z5096,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1470 u61 61),Z6402,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2296,(R Z7694 u94 94),Z2296,Z2296⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,(R Z5389 u63 63),Z945,Z945⟩,⟨(R u103 Z1802 103),Z6917,(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2611⟩,⟨⟨(R Z254 u14 14),Z4128,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1138,(R (R Z5616 u32 32) u63 63),Z1138,Z1138⟩,⟨(R u103 Z2012 103),(R Z7192 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u15 Z500 15),(R (R Z4468 u32 32) u63 63),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1347,Z6078,Z1347,Z1347⟩,⟨Z2182,Z7426,Z2182,Z2182⟩,(R u64 (R u60 Z3057 60) 64)⟩,⟨⟨(R u15 Z711 15),(R Z5137 u63 63),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1564,(R Z6493 u94 94),Z1564,Z1564⟩,⟨Z2347,(R Z7737 u94 94),Z2347,Z2347⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z5445,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6960,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2662⟩,⟨⟨(R u4 Z345 4),(R Z4198 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1222,(R Z5671 u63 63),Z1222,Z1222⟩,⟨(R u112 (R u103 Z2061 103) 112),Z7236,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,Z2895⟩,⟨⟨(R u4 Z557 4),Z4626,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1377,Z6189,Z1377,Z1377⟩,⟨Z2215,Z7486,Z2215,Z2215⟩,Z3256⟩,⟨⟨(R u15 Z731 15),(R (R Z5189 u56 56) u63 63),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1640,(R Z6554 u94 94),Z1640,Z1640⟩,⟨(R u15 Z2414 15),Z7808,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R Z5516 u32 32),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),(R Z7043 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2717 u124 124)⟩,⟨⟨Z384,(R Z4311 u63 63),Z384,Z384⟩,⟨(R u121 Z1265 121),(R Z5778 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z7287,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2931 121)⟩,⟨⟨Z599,(R (R Z4717 u56 56) u63 63),Z599,Z599⟩,⟨Z1421,Z6302,Z1421,Z1421⟩,⟨Z2237,Z7580,Z2237,Z2237⟩,Z3352⟩,⟨⟨(R u65 Z845 65),(R (R Z5241 u32 32) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6677,Z1706,Z1706⟩,(R u112 Z2493 112),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5339 u63 63),Z915,Z915⟩,⟨Z1763,Z6895,Z1763,Z1763⟩,Z2576⟩,⟨⟨(R u65 Z212 65),Z3866,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1108,(R Z5576 u63 63),Z1108,Z1108⟩,⟨Z1968,Z7137,Z1968,Z1968⟩,(R u117 Z2747 117)⟩,⟨⟨Z464,(R Z4430 u32 32),Z464,Z464⟩,⟨Z1328,Z5958,Z1328,Z1328⟩,⟨Z2163,Z7389,Z2163,Z2163⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u78 Z696 78),Z5103,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1485,Z6414,Z1485,Z1485⟩,⟨(R Z2318 u61 61),Z7703,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3725,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z966 u87 87),(R Z5411 u63 63),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1815,Z6924,Z1815,Z1815⟩,Z2621⟩,⟨⟨(R u78 Z268 78),Z4158,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1149,(R (R Z5624 u32 32) u63 63),Z1149,Z1149⟩,⟨(R u103 Z2024 103),Z7198,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u117 Z2785 117)⟩,⟨⟨Z529,(R Z4510 u63 63),Z529,Z529⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨Z2186,Z7436,Z2186,Z2186⟩,(R u64 (R u60 Z3070 60) 64)⟩,⟨⟨(R u15 Z715 15),(R Z5156 u63 63),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1580,Z6526,Z1580,Z1580⟩,⟨(R u62 Z2356 62),(R Z7746 u94 94),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3778,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R Z5469 u56 56),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6988,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u60 Z2680 60)⟩,⟨⟨(R u4 Z352 4),(R Z4222 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1228,(R Z5679 u63 63),Z1228,Z1228⟩,⟨(R u112 Z2067 112),Z7244,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2906 u128 128)⟩,⟨⟨(R u4 Z564 4),(R Z4648 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1386,Z6200,Z1386,Z1386⟩,⟨Z2220,Z7518,Z2220,Z2220⟩,(R Z3261 u128 128)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5216 u87 87),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6570,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z7844,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),Z5523,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z7065,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u1 Z395 1),Z4322,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1274 121),(R Z5792 u56 56),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R Z7297 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2935 121)⟩,⟨⟨Z619,(R Z5059 u87 87),Z619,Z619⟩,⟨Z1426,Z6318,Z1426,Z1426⟩,⟨Z2241,(R Z7595 u94 94),Z2241,Z2241⟩,Z3359⟩,⟨⟨Z873,(R Z5249 u87 87),Z873,Z873⟩,⟨Z1720,Z6755,Z1720,Z1720⟩,(R u112 Z2502 112),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R Z5348 u32 32) u56 56),Z924,Z924⟩,⟨(R Z1788 u39 39),Z6902,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2598⟩,⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R Z5588 u32 32),Z1121,Z1121⟩,⟨Z1974,Z7173,Z1974,Z1974⟩,(R u117 Z2751 117)⟩,⟨⟨(R u78 Z473 78),(R Z4440 u32 32),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1335 u94 94),(R Z5990 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2171,(R Z7401 u94 94),Z2171,Z2171⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5114 u63 63),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1497 u94 94),Z6430,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2322,Z7715,Z2322,Z2322⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3730,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z5427 u56 56),Z970,Z970⟩,⟨(R u4 Z1827 4),(R Z6936 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2635⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨Z1155,(R (R Z5639 u32 32) u56 56),Z1155,Z1155⟩,⟨(R u103 Z2028 103),(R Z7205 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u53 Z2819 53)⟩,⟨⟨Z543,Z4570,Z543,Z543⟩,⟨Z1367,(R Z6129 u94 94),Z1367,Z1367⟩,⟨Z2194,(R Z7448 u94 94),Z2194,Z2194⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z719 15),Z5167,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z6538 u94 94),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7771,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z5484 u56 56),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),(R Z6998 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2698⟩,⟨⟨(R u68 Z366 68),(R (R Z4240 u56 56) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1232 u87 87),(R Z5701 u63 63),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u112 Z2073 112),(R Z7252 u94 94),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z580 68),(R Z4689 u63 63),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1390,Z6226,Z1390,Z1390⟩,⟨Z2224,(R Z7526 u94 94),Z2224,Z2224⟩,Z3321⟩,⟨⟨(R u112 Z803 112),(R Z5223 u87 87),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u1 Z1663 1),Z6610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u103 Z2441 103),Z3579⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R Z5531 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z7074,Z1931,Z1931⟩,(R u53 Z2732 53)⟩,⟨⟨(R u65 Z418 65),Z4350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5810 u63 63),Z1288,Z1288⟩,⟨(R u121 Z2128 121),Z7304,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z634 78),(R Z5075 u32 32),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1442 u124 124),Z6337,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨(R u112 Z2269 112),Z7636,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3376⟩,⟨⟨Z885,(R (R Z5281 u56 56) u87 87),Z885,Z885⟩,⟨Z1734,Z6831,Z1734,Z1734⟩,(R (R u112 Z2506 112) u128 128),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5378 u56 56),Z940,Z940⟩,⟨Z1794,Z6909,Z1794,Z1794⟩,Z2607⟩,⟨⟨(R Z249 u14 14),Z3879,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1127 u94 94),(R (R Z5597 u32 32) u63 63),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2008 103),Z7180,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u78 Z485 78),(R (R Z4456 u32 32) u56 56),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1339 u94 94),Z6034,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2176,Z7417,Z2176,Z2176⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z707 15),(R (R Z5123 u32 32) u56 56),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u62 Z1509 62),(R Z6453 u94 94),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,Z7728,Z2342,Z2342⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z5435 u32 32),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6942,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2647⟩,⟨⟨(R u4 Z335 4),(R Z4186 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R Z5649 u32 32) u56 56) u63 63),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z7225,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z548 4),(R Z4588 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1373,Z6146,Z1373,Z1373⟩,⟨Z2207,Z7457,Z2207,Z2207⟩,(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨(R u15 Z723 15),(R Z5179 u56 56),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z6546 u94 94),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z7789,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3792,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z5499 u56 56),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1891 53),Z7027,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R Z2713 u124 124)⟩,⟨⟨(R u68 Z373 68),(R Z4298 u56 56),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5760 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),Z7257,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z587 68),(R Z4694 u56 56),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z6270,Z1394,Z1394⟩,⟨Z2233,Z7567,Z2233,Z2233⟩,Z3337⟩,⟨⟨(R u1 Z819 1),(R Z5229 u87 87),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z6630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u112 Z2485 112),Z3586⟩⟩,⟨⟨⟨Z175,Z3840,Z175,Z175⟩,⟨Z1088,(R Z5550 u63 63),Z1088,Z1088⟩,⟨Z1939,(R Z7085 u94 94),Z1939,Z1939⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z428 65),(R Z4366 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z5828 u56 56),Z1302,Z1302⟩,⟨Z2147,(R Z7353 u94 94),Z2147,Z2147⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z680 78),Z5082,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1446 u124 124),(R Z6361 u94 94),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u112 Z2279 112),(R Z7688 u94 94),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3415⟩,⟨⟨Z895,(R (R Z5299 u56 56) u87 87),Z895,Z895⟩,⟨Z1743,(R Z6845 u94 94),Z1743,Z1743⟩,(R u57 (R u53 Z2524 53) 57),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z911,(R Z5327 u32 32),Z911,Z911⟩,⟨Z1760,Z6884,Z1760,Z1760⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u65 Z206 65),Z3860,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1101,(R Z5562 u56 56),Z1101,Z1101⟩,⟨Z1961,(R Z7129 u94 94),Z1961,Z1961⟩,(R u117 Z2743 117)⟩,⟨⟨Z456,(R Z4408 u56 56),Z456,Z456⟩,⟨Z1316,(R (R Z5859 u56 56) u63 63),Z1316,Z1316⟩,⟨(R Z2159 u58 58),Z7366,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u78 Z689 78),(R Z5098 u56 56),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1471 u61 61),Z6406,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2299,(R Z7695 u94 94),Z2299,Z2299⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R Z5393 u56 56),Z952,Z952⟩,⟨(R u103 Z1803 103),Z6921,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2613⟩,⟨⟨(R u78 Z256 78),Z4130,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1146,(R Z5619 u32 32),Z1146,Z1146⟩,⟨(R u103 Z2014 103),Z7193,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u15 Z512 15),Z4480,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1349,Z6102,Z1349,Z1349⟩,⟨Z2183,Z7428,Z2183,Z2183⟩,(R u60 Z3060 60)⟩,⟨⟨(R u15 Z712 15),Z5149,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1565 15),(R Z6494 u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2348,(R Z7738 u94 94),Z2348,Z2348⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3763,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R Z5450 u56 56),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),(R Z6982 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2665⟩,⟨⟨(R u4 Z346 4),(R (R Z4202 u32 32) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1223,Z5672,Z1223,Z1223⟩,⟨(R u103 Z2062 103),(R Z7238 u94 94),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2898⟩,⟨⟨(R u4 Z560 4),(R Z4634 u56 56),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1379,Z6190,Z1379,Z1379⟩,⟨Z2216,Z7490,Z2216,Z2216⟩,(R Z3258 u128 128)⟩,⟨⟨Z758,(R Z5194 u87 87),Z758,Z758⟩,⟨Z1649,(R Z6557 u94 94),Z1649,Z1649⟩,⟨(R u112 Z2428 112),Z7812,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z5517 u32 32) u56 56),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7047,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R Z2718 u124 124)⟩,⟨⟨Z387,(R Z4312 u63 63),Z387,Z387⟩,⟨(R u121 Z1268 121),(R Z5779 u56 56),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z7288,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z614 15),(R (R Z4718 u56 56) u63 63),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1422,Z6306,Z1422,Z1422⟩,⟨Z2238,Z7585,Z2238,Z2238⟩,Z3353⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5243 u32 32) u56 56) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6682,Z1712,Z1712⟩,(R u112 Z2495 112),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z916,(R Z5340 u32 32),Z916,Z916⟩,⟨Z1764,Z6897,Z1764,Z1764⟩,(R Z2581 u58 58)⟩,⟨⟨(R u65 Z213 65),Z3868,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,(R Z5577 u56 56),Z1114,Z1114⟩,⟨Z1971,Z7140,Z1971,Z1971⟩,(R u117 Z2748 117)⟩,⟨⟨(R Z465 u14 14),(R Z4432 u32 32),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1329,Z5970,Z1329,Z1329⟩,⟨Z2164,Z7392,Z2164,Z2164⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5105,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1487,Z6418,Z1487,Z1487⟩,⟨(R Z2319 u61 61),Z7706,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3726,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,(R (R Z5414 u56 56) u63 63),Z967,Z967⟩,⟨Z1818,Z6928,Z1818,Z1818⟩,Z2622⟩,⟨⟨(R u78 Z269 78),Z4160,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1150,(R Z5626 u32 32),Z1150,Z1150⟩,⟨(R u103 Z2025 103),Z7199,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u117 Z2786 117)⟩,⟨⟨Z535,(R Z4511 u63 63),Z535,Z535⟩,⟨Z1364,Z6118,Z1364,Z1364⟩,⟨Z2187,Z7440,Z2187,Z2187⟩,(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R u15 Z716 15),Z5157,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1583,(R Z6533 u94 94),Z1583,Z1583⟩,⟨(R u62 Z2365 62),(R Z7756 u94 94),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3780,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),(R Z5472 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6989,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u60 Z2681 60)⟩,⟨⟨(R u4 Z353 4),(R Z4230 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u87 87),(R Z5683 u56 56),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u112 Z2070 112),Z7245,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1387,Z6202,Z1387,Z1387⟩,⟨Z2221,(R Z7522 u94 94),Z2221,Z2221⟩,Z3263⟩,⟨⟨(R u78 Z798 78),(R (R Z5218 u56 56) u87 87),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1657 u128 128),Z6585,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u112 Z2433 112),Z7846,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),Z5526,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z7068,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u1 Z396 1),Z4330,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5795 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z7298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u78 Z631 78),(R Z5065 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1431,Z6322,Z1431,Z1431⟩,⟨Z2242,Z7601,Z2242,Z2242⟩,Z3372⟩,⟨⟨Z877,(R (R Z5257 u63 63) u87 87),Z877,Z877⟩,⟨Z1724,Z6770,Z1724,Z1724⟩,(R (R u112 Z2503 112) u128 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z930,(R (R Z5351 u32 32) u63 63),Z930,Z930⟩,⟨Z1789,Z6906,Z1789,Z1789⟩,Z2600⟩,⟨⟨Z225,Z3876,Z225,Z225⟩,⟨(R Z1123 u94 94),(R Z5589 u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z7177,Z1975,Z1975⟩,(R u117 Z2752 117)⟩,⟨⟨(R u78 Z478 78),(R Z4446 u32 32),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1336 u94 94),Z5998,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2173,Z7412,Z2173,Z2173⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5118 u32 32),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1498 u94 94),Z6441,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2325,Z7719,Z2325,Z2325⟩,Z3477⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3732,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),(R Z5430 u63 63),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6937,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2639⟩,⟨⟨(R u15 Z289 15),Z4172,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1182,(R (R Z5642 u32 32) u63 63),Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z7216,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z544 u79 79),(R Z4585 u63 63),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1368,(R Z6130 u94 94),Z1368,Z1368⟩,⟨Z2196,(R Z7449 u94 94),Z2196,Z2196⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z720 15),(R Z5168 u56 56),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1601 u87 87),(R Z6541 u94 94),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u78 Z2381 78),Z7772,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R Z5487 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R Z6999 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2699⟩,⟨⟨(R u68 Z367 68),(R (R Z4250 u63 63) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1233 u87 87),(R (R Z5704 u56 56) u63 63),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u112 Z2076 112),(R Z7253 u94 94),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z581 68),(R Z4690 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1391,Z6234,Z1391,Z1391⟩,⟨Z2225,(R Z7527 u94 94),Z2225,Z2225⟩,Z3323⟩,⟨⟨(R u112 Z804 112),(R Z5225 u87 87),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1680,Z6614,Z1680,Z1680⟩,(R u112 Z2481 112),Z3582⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),Z5543,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1933,Z7076,Z1933,Z1933⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z421 65),(R Z4353 u56 56),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1294,(R (R Z5813 u56 56) u63 63),Z1294,Z1294⟩,⟨Z2131,Z7321,Z2131,Z2131⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z635 78),Z5076,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1443 u124 124),Z6342,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2270,Z7638,Z2270,Z2270⟩,Z3380⟩,⟨⟨Z887,(R (R Z5284 u63 63) u87 87),Z887,Z887⟩,⟨Z1735,Z6833,Z1735,Z1735⟩,Z2507,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z5381 u63 63),Z941,Z941⟩,⟨(R u103 Z1796 103),Z6913,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2608⟩,⟨⟨(R Z250 u14 14),Z3881,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1128 u94 94),(R Z5608 u32 32),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2009 103),Z7184,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u53 Z2760 53)⟩,⟨⟨Z490,(R (R Z4465 u32 32) u63 63),Z490,Z490⟩,⟨(R Z1340 u94 94),Z6042,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2177,Z7419,Z2177,Z2177⟩,(R u121 Z3040 121)⟩,⟨⟨(R u15 Z708 15),(R (R Z5126 u32 32) u63 63),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u62 Z1518 62),Z6462,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2344,Z7730,Z2344,Z2344⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5439 u32 32) u56 56),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6943,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2649⟩,⟨⟨(R u4 Z339 4),(R Z4187 u63 63),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5663,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7227,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u4 Z551 4),(R Z4606 u56 56),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1374,Z6162,Z1374,Z1374⟩,⟨Z2210,Z7458,Z2210,Z2210⟩,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨(R u15 Z724 15),(R Z5182 u63 63),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6549 u94 94),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7791,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3793,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1023,(R Z5502 u63 63),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7031,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R Z2714 u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z4300 u56 56),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5764 u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z7259,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z589 68),(R Z4696 u56 56),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 Z1398 60),Z6286,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2234,Z7576,Z2234,Z2234⟩,Z3339⟩,⟨⟨Z833,(R (R Z5231 u56 56) u87 87),Z833,Z833⟩,⟨(R u65 Z1698 65),Z6646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u112 Z2487 112),Z3589⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3841,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z5554,Z1090,Z1090⟩,⟨Z1942,Z7091,Z1942,Z1942⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z430 65),(R Z4368 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R Z5831 u63 63),Z1305,Z1305⟩,⟨Z2149,(R Z7358 u94 94),Z2149,Z2149⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z682 78),Z5083,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1447,(R Z6362 u94 94),Z1447,Z1447⟩,⟨(R u112 Z2281 112),(R Z7691 u94 94),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3417⟩,⟨⟨Z897,(R (R Z5302 u63 63) u87 87),Z897,Z897⟩,⟨Z1744,Z6852,Z1744,Z1744⟩,(R u57 (R u53 Z2525 53) 57),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z913,Z5330,Z913,Z913⟩,⟨Z1761,Z6886,Z1761,Z1761⟩,Z2560⟩,⟨⟨(R u65 Z207 65),Z3861,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1103,(R Z5565 u63 63),Z1103,Z1103⟩,⟨Z1962,(R Z7133 u94 94),Z1962,Z1962⟩,(R u117 Z2744 117)⟩,⟨⟨(R Z461 u14 14),(R Z4418 u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1317,(R (R Z5865 u56 56) u63 63),Z1317,Z1317⟩,⟨(R Z2161 u58 58),Z7367,(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z2999⟩,⟨⟨(R u78 Z691 78),(R Z5101 u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1472 u61 61),(R Z6409 u94 94),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2308,Z7700,Z2308,Z2308⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R Z5396 u63 63),Z958,Z958⟩,⟨Z1805,(R Z6922 u94 94),Z1805,Z1805⟩,Z2618⟩,⟨⟨(R u78 Z262 78),Z4132,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1147,(R Z5620 u32 32),Z1147,Z1147⟩,⟨(R u103 Z2020 103),Z7194,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u117 Z2782 117)⟩,⟨⟨Z517,Z4490,Z517,Z517⟩,⟨Z1358,Z6106,Z1358,Z1358⟩,⟨Z2184,Z7430,Z2184,Z2184⟩,(R u60 Z3061 60)⟩,⟨⟨(R u15 Z713 15),Z5151,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1567 15),Z6502,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2353,(R Z7744 u94 94),Z2353,Z2353⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3775,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R Z5453 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6983,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2666⟩,⟨⟨(R u4 Z347 4),(R Z4206 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,Z5675,Z1224,Z1224⟩,⟨(R u112 (R u103 Z2064 103) 112),Z7241,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z2901⟩,⟨⟨(R u4 Z561 4),(R Z4636 u56 56),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1381,(R Z6193 u94 94),Z1381,Z1381⟩,⟨Z2217,(R Z7512 u94 94),Z2217,Z2217⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5207 u63 63) u87 87),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6561 u94 94),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z7837,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1039 53),(R (R Z5520 u32 32) u63 63),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7049,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u1 Z389 1),Z4314,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5782 u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z7290,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z615 15),(R (R Z4719 u56 56) u63 63),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1423,(R Z6309 u94 94),Z1423,Z1423⟩,⟨Z2239,Z7586,Z2239,Z2239⟩,Z3355⟩,⟨⟨Z859,(R (R (R Z5246 u32 32) u63 63) u87 87),Z859,Z859⟩,⟨Z1717,Z6694,Z1717,Z1717⟩,(R u112 Z2498 112),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5343 u32 32),Z917,Z917⟩,⟨Z1765,Z6898,Z1765,Z1765⟩,(R Z2582 u58 58)⟩,⟨⟨(R u65 Z214 65),Z3873,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,(R Z5580 u63 63),Z1115,Z1115⟩,⟨Z1972,Z7141,Z1972,Z1972⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z466 u14 14),(R Z4434 u32 32),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨Z2166,Z7395,Z2166,Z2166⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z700 78),Z5109,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1495 u94 94),Z6422,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2320 u61 61),Z7707,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3727,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u87 87),Z5419,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1822 4),Z6929,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2623⟩,⟨⟨(R u78 Z274 78),Z4165,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1151,(R (R Z5628 u32 32) u56 56),Z1151,Z1151⟩,⟨(R u103 Z2026 103),Z7200,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u117 Z2789 117)⟩,⟨⟨(R Z540 u79 79),(R Z4512 u63 63),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1365,Z6122,Z1365,Z1365⟩,⟨Z2188,Z7441,Z2188,Z2188⟩,(R u60 Z3072 60)⟩,⟨⟨(R u15 Z717 15),(R Z5164 u63 63),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1586,(R Z6536 u94 94),Z1586,Z1586⟩,⟨(R u112 Z2375 112),(R Z7761 u94 94),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5477 u56 56),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),(R Z6996 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z2689 u56 56)⟩,⟨⟨(R u68 Z361 68),(R Z4236 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1230 u87 87),(R Z5686 u63 63),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u112 Z2071 112),Z7246,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2908⟩,⟨⟨(R u68 Z574 68),(R Z4678 u56 56),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1388,Z6210,Z1388,Z1388⟩,⟨Z2222,(R Z7523 u94 94),Z2222,Z2222⟩,Z3317⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5221 u63 63) u87 87),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6602,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u112 (R u103 Z2435 103) 112),Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),Z5527,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1924,Z7071,Z1924,Z1924⟩,(R u53 Z2728 53)⟩,⟨⟨(R u1 Z398 1),Z4338,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R Z5806 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z7299,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z632 78),(R Z5067 u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1432,Z6326,Z1432,Z1432⟩,⟨(R u60 Z2245 60),Z7603,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3373⟩,⟨⟨Z879,(R (R Z5273 u56 56) u87 87),Z879,Z879⟩,⟨Z1726,Z6776,Z1726,Z1726⟩,(R (R u112 Z2504 112) u128 128),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5354,Z935,Z935⟩,⟨(R Z1790 u39 39),(R Z6907 u94 94),(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2601⟩,⟨⟨Z228,Z3877,Z228,Z228⟩,⟨(R Z1124 u94 94),(R Z5590 u32 32),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z7178 u94 94),Z1976,Z1976⟩,Z2753⟩,⟨⟨(R u78 Z479 78),(R Z4450 u32 32),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1337 u94 94),Z6022,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2174,(R Z7413 u94 94),Z2174,Z2174⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5119 u32 32),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1505,Z6442,Z1505,Z1505⟩,⟨Z2334,Z7723,Z2334,Z2334⟩,Z3483⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),(R Z5431 u32 32),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6938,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2645⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4174 u56 56),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1203 u32 32),(R (R Z5643 u32 32) u56 56),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R Z7217 u94 94),Z2030,Z2030⟩,(R u117 Z2834 117)⟩,⟨⟨(R Z545 u79 79),(R Z4586 u63 63),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1370,Z6138,Z1370,Z1370⟩,⟨Z2198,(R Z7450 u94 94),Z2198,Z2198⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z721 15),(R Z5171 u63 63),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1602 u79 79),(R Z6542 u94 94),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u78 Z2383 78),Z7783,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R Z5495 u56 56),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z7005,Z1871,Z1871⟩,Z2704⟩,⟨⟨(R u68 Z371 68),(R (R Z4252 u63 63) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z5753,Z1235,Z1235⟩,⟨Z2083,(R Z7254 u94 94),Z2083,Z2083⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z583 68),(R Z4691 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1392,(R Z6253 u94 94),Z1392,Z1392⟩,⟨Z2228,(R Z7528 u94 94),Z2228,Z2228⟩,Z3325⟩,⟨⟨Z811,(R Z5226 u87 87),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6618,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u112 Z2482 112),Z3583⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,Z5546,Z1076,Z1076⟩,⟨Z1935,Z7078,Z1935,Z1935⟩,(R (R u53 Z2736 53) u61 61)⟩,⟨⟨(R u65 Z424 65),(R Z4354 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R Z5824 u56 56),Z1299,Z1299⟩,⟨Z2136,(R Z7343 u94 94),Z2136,Z2136⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z651 u79 79),Z5078,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1444 u124 124),Z6350,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2273 112),Z7641,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3412⟩,⟨⟨Z888,(R (R Z5288 u56 56) u87 87),Z888,Z888⟩,⟨Z1736,Z6835,Z1736,Z1736⟩,(R u57 (R u53 Z2512 53) 57),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z5382,Z942,Z942⟩,⟨(R u103 Z1797 103),Z6914,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2609⟩,⟨⟨Z251,(R Z4124 u87 87),Z251,Z251⟩,⟨Z1134,(R Z5609 u32 32),Z1134,Z1134⟩,⟨(R u103 Z2010 103),Z7185,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z493,(R (R Z4466 u32 32) u63 63),Z493,Z493⟩,⟨Z1341,(R Z6061 u94 94),Z1341,Z1341⟩,⟨Z2178,Z7421,Z2178,Z2178⟩,(R u121 Z3041 121)⟩,⟨⟨(R u15 Z709 15),Z5129,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6470,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2345,(R Z7733 u94 94),Z2345,Z2345⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5442 u32 32) u63 63),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z6944,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2660⟩,⟨⟨(R u4 Z340 4),(R Z4188 u63 63),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1219,Z5667,Z1219,Z1219⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z7228 u94 94),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u4 Z554 4),(R Z4618 u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,Z6174,Z1375,Z1375⟩,⟨Z2212,Z7481,Z2212,Z2212⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u15 Z725 15),(R Z5183 u56 56),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1637,(R Z6550 u94 94),Z1637,Z1637⟩,⟨(R u78 Z2392 78),Z7792,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3794,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R (R Z5505 u56 56) u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z7034,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2715⟩,⟨⟨(R u68 Z378 68),(R Z4309 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1251 57),(R Z5767 u63 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),Z7261,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u68 Z590 68),(R Z4706 u63 63),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u60 Z1404 60),Z6294,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2235,(R Z7578 u94 94),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R u65 Z840 65),(R (R Z5234 u63 63) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u112 Z2489 112),Z3591⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3854,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,(R Z5555 u56 56),Z1093,Z1093⟩,⟨Z1945,Z7096,Z1945,Z1945⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z431 65),(R Z4370 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u58 58),(R (R Z5834 u56 56) u63 63),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2151,(R Z7359 u94 94),Z2151,Z2151⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z683 78),(R Z5084 u56 56),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1450,Z6370,Z1450,Z1450⟩,⟨(R Z2292 u124 124),(R Z7692 u94 94),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3418⟩,⟨⟨Z899,(R (R Z5303 u56 56) u87 87),Z899,Z899⟩,⟨Z1746,Z6860,Z1746,Z1746⟩,(R u121 (R u117 Z2538 117) 121),Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27914 ok27914)
