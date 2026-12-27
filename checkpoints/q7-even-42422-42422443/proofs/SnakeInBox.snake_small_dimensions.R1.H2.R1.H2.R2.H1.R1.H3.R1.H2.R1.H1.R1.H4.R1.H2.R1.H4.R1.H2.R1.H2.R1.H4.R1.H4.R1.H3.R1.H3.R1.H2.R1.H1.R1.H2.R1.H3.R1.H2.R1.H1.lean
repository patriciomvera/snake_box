import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s37599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544902529118) (lf 7969732118148251156512) (lf 90117)) (node (lf 15100813457) (lf 12214255621) (lf 15100813457) (lf 15100813457)) (node (lf 34638576148527) (lf 138552156323916) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 7010555458514021908492) (lf 15101321435) (lf 15101321435))) (node (node (lf 7379454317793767374980) (lf 3359011) (lf 8560118002699601379364) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 17046683653) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1022420478901846028) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3260753) (lf 118759067680816) (lf 5570207763)) (node (lf 62125695688749) (lf 11677319212) (lf 62125695688749) (lf 62125695688749)) (node (lf 14966939847) (lf 1022413883442593828) (lf 14966939847) (lf 14966939847)) (node (lf 15906676941) (lf 7969786154746709934100) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269907) (lf 3219847) (lf 17181573200) (lf 1269907)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1022439175700070488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549845) (lf 6789194535126662774806) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335431) (lf 17249050849) (lf 8560081971703559094304) (lf 1335431)) (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 139652339056726) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7674728317161321299980) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3408175) (lf 118758262374436) (lf 1155085)) (node (lf 3020251147) (lf 1008922873689800788) (lf 3020251147) (lf 3020251147)) (node (lf 15638143177) (lf 1022435872199081998) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 7674737325460087685134) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182836929063844724740) (lf 3359067) (lf 127555697705016) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 15301640236) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 15235072038) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913489) (lf 1153025968144105492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684845205) (lf 1105925) (lf 12684845205) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 9371954894725486215220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 6789041407241773760524) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 104463671476246) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 3178765) (lf 8560172043696106668064) (lf 1351813)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 15435956326) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345441489) (lf 5534689832924518449166) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1187983) (lf 3178809) (lf 8560181054193896308774) (lf 1187983)) (node (lf 90673421184014633310388236) (lf 1135024762768031830) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 1022413882503069718) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 7969669061156398088212) (lf 909355) (lf 909355))) (node (node (lf 12282175639) (lf 3424613) (lf 1153049060572987452) (lf 12282175639)) (node (lf 31339638579221) (lf 1144037459110920236) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698602707) (lf 1022420481854636088) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 118757188632596) (lf 811091) (lf 811091))) (node (node (lf 10805764239) (lf 139646903238700) (lf 10805764239) (lf 10805764239)) (node (lf 1531963) (lf 8486421108292781178934) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 5903633720499123699724) (lf 15101272277) (lf 15101272277)) (node (lf 17248755897) (lf 17181098006) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 598057) (lf 3326229) (lf 17181179936) (lf 598057)) (node (lf 127005875298467) (lf 15301640197) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 8486529212276024311894) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859779) (lf 82472901722126) (lf 1859779) (lf 1859779))) (node (node (lf 5436219409) (lf 3490115) (lf 103365904662576) (lf 5436219409)) (node (lf 131403519221927) (lf 1035951068658057312) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886822541) (lf 1022407286104293408) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056395) (lf 8191075026037589147668) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3506539) (lf 127556503011396) (lf 5972959257)) (node (lf 101716973625493) (lf 11677859886) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 1022431477776384068) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859795) (lf 7231844335302459260950) (lf 1859795) (lf 1859795))) (node (node (lf 855771900466610318) (lf 12080021509) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9224227824150620029082) (lf 8412670162993851039802) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066907) (lf 7231844329804901122060) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 7674728324857902694426) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 115457101795695841518534718) (lf 6494001599448057430048) (lf 548871)) (node (lf 3422855203) (lf 918834388467810358) (lf 3422855203) (lf 3422855203)) (node (lf 1432213954964668462) (lf 123159530176596) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1843423) (lf 7969786150348663422988) (lf 1843423) (lf 1843423))) (node (node (lf 2885787659) (lf 3227941) (lf 1153024869706203172) (lf 2885787659)) (node (lf 12416524455) (lf 954875280114745420) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1044959917515800588) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 7305703364793423233038) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 3473749) (lf 17181311024) (lf 10403094675)) (node (lf 62125695672337) (lf 918833285130780716) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074081079438) (lf 1022435873675477028) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7584211047) (lf 1153018271562596372) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627475) (lf 3441021) (lf 1153049062452035672) (lf 12550627475)) (node (lf 105015777091751) (lf 138550545711156) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 15235530846) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 7969786155846221561878) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3260675) (lf 7674674284960909033504) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 954865384510095418) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570650179) (lf 14630649946) (lf 5570650179) (lf 5570650179)) (node (lf 53332287299617) (lf 8560181039900245147660) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121270128132100) (lf 3178801) (lf 17181212708) (lf 9887797121270128132100)) (node (lf 12550791339) (lf 1035944471454072916) (lf 12550791339) (lf 12550791339)) (node (lf 5167996939) (lf 1022405086275698708) (lf 5167996939) (lf 5167996939)) (node (lf 15638257893) (lf 8560226076996030562318) (lf 15638257893) (lf 15638257893))) (node (node (lf 10182981059645284720644) (lf 3490139) (lf 7674728343549600366652) (lf 10182981059645284720644)) (node (lf 3959840787) (lf 17046683692) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 1022418282294476848) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 1153029266679037972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12684894349) (lf 102263507337260) (lf 12684894349) (lf 12684894349)) (node (lf 11511025036863824265240) (lf 102266795671606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348761) (lf 5534689831825006821388) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 8560172038198548529174) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 188423) (lf 3293453) (lf 8560181050895361425440) (lf 188423)) (node (lf 88858040197222780681601030) (lf 14362001413) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904068) (lf 17046683760) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564909264) (lf 6789068429939049660430) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 11745222795) (lf 3309881) (lf 8560262118987189125158) (lf 11745222795)) (node (lf 34637904994343) (lf 1026940570734198874) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386436) (lf 1022431474689376278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133264657432618) (lf 5903651739295679725588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429642899) (lf 3408231) (lf 8560226103384309628990) (lf 14429642899)) (node (lf 33538930286613) (lf 139646433361964) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1044959920468590648) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 122055723565076) (lf 2023669) (lf 2023669))) (node (node (lf 14966595727) (lf 11677319173) (lf 14966595727) (lf 14966595727)) (node (lf 94905178124558541550665770) (lf 1144014369366868022) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 7674521151578461880332) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913395896) (lf 7231862351899992031258) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1384583) (lf 3277079) (lf 6789194542823244169252) (lf 1384583)) (node (lf 8486322021408760414342) (lf 15435874309) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 1008926170815397978) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 7231844330904412749838) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14026940559) (lf 3260741) (lf 7305793455477668479024) (lf 14026940559)) (node (lf 105015105904807) (lf 1144037459110920199) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 1022418281220735008) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941613) (lf 6789140490831622602772) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3441009) (lf 114362497499206) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 981880383795314734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 140752723673156) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 87970996813846) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619536014) (lf 918833288956182580) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1548349) (lf 9371927876426256826426) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 87970325725196) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1711436586065690684) (lf 8560226083593100328986) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 286739) (lf 141304358756543) (lf 1153012774809681952) (lf 286739)) (node (lf 11476967587) (lf 981884783385329718) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 138552693194836) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 1153018271025725452) (lf 14967070935) (lf 14967070935))) (node (node (lf 10403029131) (lf 3211559) (lf 1153029267752779812) (lf 10403029131)) (node (lf 15637749925) (lf 1008918475643289676) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1022405085873045518) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013723795) (lf 3424599) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 97318457376912) (lf 1144014369366392876) (lf 97318457376912) (lf 97318457376912)) (node (lf 1712209) (lf 140752723410980) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 8560117993903508357140) (lf 7449927727) (lf 7449927727))) (node (node (lf 14698111123) (lf 3359103) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841255) (lf 8412670159695316156468) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 2097403) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 6936804516513626652694) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1153022670414479392) (lf 7158066364012550996100)) (node (lf 125905424130211) (lf 102263507779642) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738332016672) (lf 8560226075896518934540) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 13758505101) (lf 3326257) (lf 7969786164642314584102) (lf 13758505101)) (node (lf 837765199679471754) (lf 981902375437156438) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 1022420479438716948) (lf 13758980291) (lf 13758980291)) (node (lf 15638241449) (lf 17181032462) (lf 15638241449) (lf 15638241449))) (node (node (lf 14295441557) (lf 3375457) (lf 7969930291925018607676) (lf 14295441557)) (node (lf 12148170899) (lf 981902372551442476) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1022435874480783408) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 8191246162823429537812) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 103364831690900) (lf 1105964) (lf 103364831690900) (lf 103364831690900)) (node (lf 101717107974313) (lf 119858981978166) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210438467608) (lf 6789068428839538032652) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798329) (lf 114359276273686) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1237127) (lf 3244303) (lf 8191291205416773091360) (lf 1237127)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (node (lf 117111747322053) (lf 8265123241897275113548) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397715736690848) (lf 8191020979543525720078) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 2214731791) (lf 3473723) (lf 1153049059096592422) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 119855693824090) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124496039062568972) (lf 140752723296278) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 6051252713483388846100) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 3211625) (lf 17181425726) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 102266258800686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1022431477239513148) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 1153049057888632852) (lf 2007219) (lf 2007219))) (node (node (lf 14966546583) (lf 954858787440328750) (lf 14966546583) (lf 14966546583)) (node (lf 94905178124557991190806554) (lf 117660227125306) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909905947) (lf 6493947545257412608012) (lf 52232909905947) (lf 52232909905947)) (node (lf 1024123) (lf 7674638252865355120666) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384581) (lf 3195163) (lf 7674638258362913259556) (lf 1384581)) (node (lf 2751782949) (lf 917509) (lf 2751782949) (lf 2751782949)) (node (lf 14430036163) (lf 1144039658134306916) (lf 14430036163) (lf 14430036163)) (node (lf 130307766132933) (lf 8560009904213916385294) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879587985) (lf 3260743) (lf 1153029268558086192) (lf 11879587985)) (node (lf 131404458745999) (lf 126452763590758) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989003) (lf 1022431475360464928) (lf 14966989003) (lf 14966989003)) (node (lf 7584194605) (lf 1153011674492731412) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416458905) (lf 3391859) (lf 8560262136579375169606) (lf 12416458905)) (node (lf 1499191) (lf 819754095744565300) (lf 1499191) (lf 1499191)) (node (lf 52232775721043) (lf 1044959921408114758) (lf 52232775721043) (lf 52232775721043)) (node (lf 7852564565) (lf 6789140491931134230550) (lf 7852564565) (lf 7852564565))) (node (node (lf 1297089471455625232) (lf 1026919680013271092) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701915) (lf 6493992581253686394892) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153060609606975724) (lf 1153049058291286042) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 7674638256163890004000) (lf 1335429)) (node (lf 12013887651) (lf 100064484524086) (lf 12013887651) (lf 12013887651)) (node (lf 140200551833775) (lf 125358687682646) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114587351) (lf 8560136003903971360780) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 3440941) (lf 7969930278730879074340) (lf 11476787339)) (node (lf 8560118009301034123428) (lf 1135019265209892940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 1022418280012775438) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 1153022669206519822) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 114361557975096) (lf 7748434236364146507923)) (node (lf 97318457376912) (lf 14227767340) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192777) (lf 1022420480646676518) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 103364025614356) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805797013) (lf 3473791) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925158) (lf 9371909858729212428340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 5460875833932270125068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089207) (lf 8560117995003019984918) (lf 2089207) (lf 2089207)))) (node (node (node (lf 303109) (lf 3227913) (lf 104464342564896) (lf 303109)) (node (lf 1026913085091496068) (lf 13690830853) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 122055186694156) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 9961448974183116652550) (lf 3408183) (lf 1153018272770555942) (lf 9961448974183116652550)) (node (lf 26941055082509) (lf 1026938371710943318) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794251) (lf 140752723279892) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 6493929535256949604372) (lf 893003) (lf 893003))) (node (node (lf 47832447000599) (lf 3490145) (lf 118759872987196) (lf 47832447000599)) (node (lf 12550824099) (lf 1144031961552699436) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1130525564072607792) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 114359142055956) (lf 958515) (lf 958515))) (node (node (lf 10805797015) (lf 119855693643820) (lf 10805797015) (lf 10805797015)) (node (lf 12416639129) (lf 12214730806) (lf 12416639129) (lf 12416639129)) (node (lf 15101272279) (lf 7969660049559096819724) (lf 15101272279) (lf 15101272279)) (node (lf 16443580633) (lf 8560262110191096102934) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 204817) (lf 3195157) (lf 8560262115688654241824) (lf 204817)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 9371972926716181774420) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 811075) (lf 6124994650483552600078) (lf 811075) (lf 811075))) (node (node (lf 3288473613) (lf 3309887) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 105015240155307) (lf 1026943869269082208) (lf 105015240155307) (lf 105015240155307)) (node (lf 112713566560397) (lf 10335576090) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 7305631310497920057364) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 3359083) (lf 8560181070686570725444) (lf 2214797333)) (node (lf 103915996995749) (lf 119858445107246) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 1044959920737026108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 6051252714582900473878) (lf 2023603) (lf 2023603))) (node (node (lf 12819030159) (lf 1035923580867362862) (lf 12819030159) (lf 12819030159)) (node (lf 103916399648923) (lf 126456320278586) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002650) (lf 6125039685380314759180) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072827) (lf 7231952423892539605018) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646737) (lf 3178785) (lf 1153018272636338212) (lf 1646737)) (node (lf 3288670245) (lf 16912449541) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1022405085738827788) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 90169483231246) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1204243) (lf 3440973) (lf 114361021104176) (lf 1204243)) (node (lf 8781505959783715651726) (lf 1144052852273938439) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 1022439171941974048) (lf 14027382927) (lf 14027382927)) (node (lf 8389501005) (lf 6789194534027151147028) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738707987) (lf 3539315) (lf 118761215164496) (lf 50031738707987)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1022439175163199568) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 90170020102166) (lf 2007269) (lf 2007269))) (node (node (lf 1319065) (lf 1144013269854748677) (lf 1319065) (lf 1319065)) (node (lf 16980091067) (lf 123158993305676) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145188302934) (lf 6494001588452941152268) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 1139548161054703804) (lf 6936714450018637217824) (lf 1139548161054703804) (lf 1139548161054703804)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529086) (lf 90170691190816) (lf 155653)) (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321431) (lf 7231916387398939181068) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3522851) (lf 7231970443788607258660) (lf 1138699)) (node (lf 7046897705) (lf 17046741118) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1022425976460066828) (lf 5436416069) (lf 5436416069)) (node (lf 65427989127207) (lf 6789194530728616263694) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812127763) (lf 3342673) (lf 8191327243009885143088) (lf 1812127763)) (node (lf 62125695688745) (lf 954858784151683116) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966907023) (lf 1022418281489170468) (lf 14966907023) (lf 14966907023)) (node (lf 16980484301) (lf 96766955749396) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269899) (lf 3375485) (lf 122060286967896) (lf 1269899)) (node (lf 93696104730989123407855638) (lf 125356405981236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1044959922616074328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 6936768487716607623190) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597575) (lf 141304291885280) (lf 1153018272367902752) (lf 1597575)) (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 123159932829786) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 107761535320076) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42334217707533) (lf 3440943) (lf 1153040262869221412) (lf 42334217707533)) (node (lf 3959808043) (lf 1008922873824018516) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 15234875406) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 108861181181966) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 17181376568) (lf 10182981044251920580612)) (node (lf 3557187619) (lf 15435874348) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1044959919260631078) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 7674728321559367811092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12684845197) (lf 98964972404780) (lf 12684845197) (lf 12684845197)) (node (lf 1515577) (lf 9371972909123995729972) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 7231763265011608305676) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 7305793441184017317910) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1613957) (lf 3195149) (lf 7674737335355692335136) (lf 1613957)) (node (lf 30239724216359) (lf 14228168788) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 138553901154406) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 5903624714399380570126) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11745239183) (lf 3211577) (lf 8191291208715307974694) (lf 11745239183)) (node (lf 90673421238059478307651596) (lf 1144031962022789206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 1022418280549646358) (lf 44535388921869) (lf 44535388921869)) (node (lf 811083) (lf 82473304375316) (lf 811083) (lf 811083))) (node (node (lf 14429659287) (lf 3457381) (lf 7674728344649111994430) (lf 14429659287)) (node (lf 33538661834773) (lf 125351842578476) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134467) (lf 1022431476971077688) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8191327227616722354196) (lf 811059) (lf 811059))) (node (node (lf 12819112087) (lf 139647037456428) (lf 12819112087) (lf 12819112087)) (node (lf 34638710399003) (lf 8412679167994082541622) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493337) (lf 6493929530858903093260) (lf 123709622493337) (lf 123709622493337)) (node (lf 15638143161) (lf 1153049058022850582) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 79791760605869320014184452) (lf 3162391) (lf 1153043561135718432) (lf 79791760605869320014184452)) (node (lf 127005875364007) (lf 15301910628) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 9298194958719975735382) (lf 1630279) (lf 1630279)) (node (lf 1859747) (lf 6493947546356924235790) (lf 1859747) (lf 1859747))) (node (node (lf 9731956877) (lf 3178821) (lf 8560136023695180660784) (lf 9731956877)) (node (lf 105015240155279) (lf 123154228707424) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027697860) (lf 738678308073668640) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056363) (lf 8560009907512451268628) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 3285391) (lf 17181474884) (lf 5973155865)) (node (lf 103915996881045) (lf 138550143057966) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109380) (lf 1022435875822960708) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763))) (node (node (lf 999887088542466190) (lf 12080685108) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 9224227824150619963546) (lf 9371900854828492554298) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868874) (lf 7305631306099873546252) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1711436586065756268) (lf 7969930273233320935450) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 155659) (lf 141304358953183) (lf 7231871362397781671968) (lf 155659)) (node (lf 3422904355) (lf 954863185486839862) (lf 3422904355) (lf 3422904355)) (node (lf 105015911309487) (lf 125358553464916) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114603743) (lf 96766418878476) (lf 17114603743) (lf 17114603743))) (node (node (lf 1812062219) (lf 3260709) (lf 7231979450987862016036) (lf 1812062219)) (node (lf 15637749927) (lf 963882479369502796) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 140752723214348) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 7674638246268285353998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3490133) (lf 1153043562209460272) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 963869282075574316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978771065159822) (lf 15235055652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523751535) (lf 7231952420594004721684) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627467) (lf 3473789) (lf 127558247841886) (lf 12550627467)) (node (lf 105015777091735) (lf 139650057355316) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881991) (lf 15571116136) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 96767089967126) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7969822190140798730272) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 963872583764852794) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97322144410151951708749891) (lf 138553095848026) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 1153030365653811212) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797121270329483268) (lf 3211569) (lf 1153049058962374692) (lf 9887797121270329483268)) (node (lf 11745452171) (lf 1135023663256404052) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1022407285298987028) (lf 6107521091) (lf 6107521091)) (node (lf 15638257865) (lf 1153035863346249742) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147925139) (lf 3539291) (lf 107764756545596) (lf 12147925139)) (node (lf 12282405043) (lf 1008918473160097836) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 1022420481317765168) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 7674737328758622568468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684796045) (lf 360453) (lf 12684796045) (lf 12684796045)) (node (lf 11511025036863824265240) (lf 112162400469046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 5903624713299868942348) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 319495) (lf 3326221) (lf 1153030366995988512) (lf 319495)) (node (lf 88859811084653856798556166) (lf 14362386518) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289283) (lf 139654889193596) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 7674512145478718750734) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1433743) (lf 3359035) (lf 122056931524646) (lf 1433743)) (node (lf 26941189316623) (lf 1026940570868416602) (lf 26941189316623) (lf 26941189316623)) (node (lf 12248998395249496195084) (lf 1022435872735952918) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958125) (lf 7674539170375017906196) (lf 1958125) (lf 1958125))) (node (node (lf 118209782145171) (lf 3424615) (lf 1153035866567475262) (lf 118209782145171)) (node (lf 64325524332597) (lf 98967723868206) (lf 64325524332597) (lf 64325524332597)) (node (lf 8043744303020015894674) (lf 140752723574840) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 127553281785876) (lf 2056437) (lf 2056437))) (node (node (lf 14966841505) (lf 11678031918) (lf 14966841505) (lf 14966841505)) (node (lf 94905178124558541550665754) (lf 9372080996614564446262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 8559964867118130970636) (lf 15101272217) (lf 15101272217)) (node (lf 1108019664322756792) (lf 8560027925209495666714) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1646727) (lf 3293463) (lf 6936768495413189017636) (lf 1646727)) (node (lf 8486322024707362447494) (lf 15436128358) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430052551) (lf 1144034160576168026) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280612) (lf 7674566188674247294990) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715085) (lf 3342661) (lf 7674728336952530599984) (lf 10805715085)) (node (lf 96218744414351) (lf 1035953267681312868) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 1022420480244023328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194661) (lf 7231862348601457147924) (lf 7584194661) (lf 7584194661))) (node (node (lf 14563877015) (lf 3457393) (lf 8191291226307494019142) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 1035923579323858990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1022435875957178438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389566565) (lf 8560009908611962896406) (lf 8389566565) (lf 8389566565))) (node (node (lf 999903581216882830) (lf 954862085975212084) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 33539064504365) (lf 1008908578629353530) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956382669815962) (lf 8191075021639542636556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347516) (lf 1153035864151556122) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548883) (lf 9445881521099734106334) (lf 6789194540624220913696) (lf 548883)) (node (lf 12013838499) (lf 1008906381015384118) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 139652204838996) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 7231952416195958210572) (lf 17114587355) (lf 17114587355))) (node (node (lf 11476770955) (lf 3227943) (lf 7674737337554715590692) (lf 11476770955)) (node (lf 12416589993) (lf 1008918475777507404) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1022407284896333838) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 7231952417295469838350) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161207443) (lf 3490135) (lf 8560172056890246201400) (lf 14161207443)) (node (lf 11879694504) (lf 12482723884) (lf 11879694504) (lf 11879694504)) (node (lf 62127843418185) (lf 140754334023716) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735087) (lf 1153022669609173012) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627467) (lf 3383707) (lf 12550627467) (lf 12550627467)) (node (lf 105015642841239) (lf 9371900851529957670964) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 140752387334238) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 7231952421693516349462) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7231970441589584003104) (lf 1089541)) (node (lf 125906229436579) (lf 1135009369605242938) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 15033303136) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401054597152) (lf 1153035863212032012) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 918813498284261508) (lf 3375413) (lf 96768163708966) (lf 918813498284261508)) (node (lf 26941055131661) (lf 981902375571374166) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698520779) (lf 1022435872601735188) (lf 14698520779) (lf 14698520779)) (node (lf 1049465172316979368) (lf 5682272796012252938260) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295670933) (lf 3408225) (lf 114361826410556) (lf 14295670933)) (node (lf 12550856883) (lf 1008923970718318636) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 11811971120) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 8560181044298291658772) (lf 974965) (lf 974965))) (node (node (lf 103364831690892) (lf 112159112134700) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210304249880) (lf 7231790286609372577804) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577667257) (lf 8191291199919214952470) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1368199) (lf 3260687) (lf 8560226086891635212320) (lf 1368199)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (node (lf 125907840344261) (lf 8486484170782192386124) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214162190496) (lf 8559955861018387841038) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 3288473615) (lf 3506491) (lf 7231952435987167510576) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 119855828041818) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124497688531337228) (lf 1022407285701640218) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 6493974571253223391252) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 3260777) (lf 1153043563148984382) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 112161863598126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623812) (lf 1022435875286089788) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056439) (lf 6493947550754970746902) (lf 2056439) (lf 2056439))) (node (node (lf 12819062927) (lf 963865986829303854) (lf 12819062927) (lf 12819062927)) (node (lf 105016045559987) (lf 119859250413626) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909840411) (lf 6789095450437302304780) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 96767358402586) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646725) (lf 3244315) (lf 96768029491236) (lf 1646725)) (node (lf 3288670247) (lf 1089648) (lf 3288670247) (lf 3288670247)) (node (lf 15503777987) (lf 9372081021903331885156) (lf 15503777987) (lf 15503777987)) (node (lf 128108474179749) (lf 1153009475066789902) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14027071633) (lf 3342663) (lf 108863462883376) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 1144040758115811430) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027415695) (lf 1022435873407041568) (lf 14027415695) (lf 14027415695)) (node (lf 8389501029) (lf 7674593213570546450452) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3424627) (lf 127556637229126) (lf 14563942553)) (node (lf 34638441930791) (lf 102266661453876) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 140752723689542) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 6936714444521079078934) (lf 7852564533) (lf 7852564533))) (node (node (lf 158336117121048) (lf 1026919677798285319) (lf 158336117121048) (lf 158336117121048)) (node (lf 1423171021246464044) (lf 116561923440716) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825498701911) (lf 7231862344203410636812) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131196) (lf 6125057710773940551712) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1597573) (lf 17249067261) (lf 7969786161343779700768) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1135007170581987382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325175) (lf 126458199326806) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 1153024868095590412) (lf 1827031) (lf 1827031))) (node (node (lf 11476885643) (lf 3457325) (lf 114360215797796) (lf 11476885643)) (node (lf 1400875) (lf 1144026464464650316) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1022420479036063758) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 104463134605326) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1220629) (lf 3277145) (lf 8191291218610912624696) (lf 1220629)) (node (lf 11879645328) (lf 14362001452) (lf 11879645328) (lf 11879645328)) (node (lf 62128917192721) (lf 1022421580158320678) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089199) (lf 8560136008302017871892) (lf 2089199) (lf 2089199))) (node (node (lf 10805797005) (lf 3506559) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 8265123228703135580212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 5534662810227242549260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 7231970436092025864214) (lf 2023655) (lf 2023655)))) (node (node (node (lf 565253) (lf 3260681) (lf 7305793446681575456800) (lf 565253)) (node (lf 8412526037914533249156) (lf 13691297868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734412128323) (lf 15301738596) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345490641) (lf 127552744914956) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1215997189231337478) (lf 3424567) (lf 8560118003799113007142) (lf 1215997189231337478)) (node (lf 33538393350157) (lf 1026938371845161046) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663115) (lf 140754333892628) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 6789077440436839301140) (lf 892971) (lf 892971))) (node (node (lf 10256632912558071889926) (lf 3514795) (lf 8560262131081817030716) (lf 10256632912558071889926)) (node (lf 12550824083) (lf 1008926169741606956) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1044959919931719728) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 8191291198819703324692) (lf 974947) (lf 974947))) (node (node (lf 10805797007) (lf 125353251864620) (lf 10805797007) (lf 10805797007)) (node (lf 12416622761) (lf 138550679928886) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 81373255860236) (lf 14564384969) (lf 14564384969)) (node (lf 16443449529) (lf 1153040261929697302) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 335889) (lf 3227925) (lf 1153040262600785952) (lf 335889)) (node (lf 127005875314855) (lf 15033475168) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412634141899923931268) (lf 9372081013107238862932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811043) (lf 6493929531958414721038) (lf 811043) (lf 811043))) (node (node (lf 5435957261) (lf 3350935) (lf 1153022671488221232) (lf 5435957261)) (node (lf 97318524510351) (lf 1026943867054456839) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 15234973722) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 7674566191972782178324) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 3391851) (lf 114362363281476) (lf 3825410069)) (node (lf 103915996995733) (lf 123156980039726) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530437) (lf 140752723607612) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 6493974572352735019030) (lf 2056419) (lf 2056419))) (node (node (lf 14966513807) (lf 1144009971319816199) (lf 14966513807) (lf 14966513807)) (node (lf 105015911276715) (lf 12483166266) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696389844702937114) (lf 6493974566855176880140) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2089211) (lf 8560117997202043240474) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384601) (lf 3211553) (lf 6936804524210208047140) (lf 1384601)) (node (lf 3825541157) (lf 16912523388) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1022407284762116108) (lf 4899528773) (lf 4899528773)) (node (lf 8707908163813707907236) (lf 8560027918612425900046) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1543675923) (lf 3457357) (lf 8191291214212866113584) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 1144052852877934716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845521) (lf 1044959918857977888) (lf 16040845521) (lf 16040845521)) (node (lf 8389500973) (lf 6936768486617095995412) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707979) (lf 3252619) (lf 8560262142076933308496) (lf 50031738707979)) (node (lf 65424767508503) (lf 116560312827956) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232641372183) (lf 1044959922079203408) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007253) (lf 8560027923010472411158) (lf 2007253) (lf 2007253))) (node (node (lf 1319057) (lf 1144013269854748679) (lf 1319057) (lf 1319057)) (node (lf 16980091061) (lf 125358016593996) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195735) (lf 7231871351402665394188) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 7231862355198526914592) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 8560027928508030550048) (lf 90119)) (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 117661971955796) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 7305703363693911605260) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3178789) (lf 103365099356196) (lf 1006739467)) (node (lf 11342766245) (lf 17046683655) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 15234859020) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 6936768483318561112078) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422773267) (lf 3375445) (lf 122057602613296) (lf 3422773267)) (node (lf 62125695688721) (lf 1144009971319816236) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065159878) (lf 1022420480512458788) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 138554371768524) (lf 8191147083631627206676) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 1532059) (lf 3391869) (lf 127557845188696) (lf 1532059)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110882003) (lf 140752723837016) (lf 122610110882003) (lf 122610110882003)) (node (lf 16443547861) (lf 7231916392896497319958) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 3162371) (lf 6936804522011184791584) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5033730115) (lf 125358956118106) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 8191237151226128269324) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9887652990688889487364) (lf 3457327) (lf 122056797306916) (lf 9887652990688889487364)) (node (lf 3959775243) (lf 1026937272199315540) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 1044959917650018318) (lf 5167996995) (lf 5167996995)) (node (lf 13282128667113555558440) (lf 7969930266636251168782) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83418980840614172431630340) (lf 3440987) (lf 8560289150480558047288) (lf 83418980840614172431630340)) (node (lf 3959873587) (lf 917548) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 140752723427366) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 107762072190996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805747853) (lf 98959536521223) (lf 10805747853) (lf 10805747853)) (node (lf 31339772813353) (lf 9371981916323250487348) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603545) (lf 7674485122781442850828) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783927) (lf 7674728322658879438870) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1105927) (lf 3244301) (lf 7969885240535582031904) (lf 1105927)) (node (lf 30239724199971) (lf 14227767303) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441441) (lf 6051198666989325418510) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11745222795) (lf 3227961) (lf 8560226090190170095654) (lf 11745222795)) (node (lf 90673421238057828838834188) (lf 1008926172224684122) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 1022420479572934678) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 8559964871516177481748) (lf 811051) (lf 811051))) (node (node (lf 118209782161559) (lf 3506533) (lf 108864402407486) (lf 118209782161559)) (node (lf 29140480991253) (lf 1144040757645852716) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1022435875017654328) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 8560262109091584475156) (lf 679987) (lf 679987))) (node (node (lf 14966595735) (lf 810743599364210734) (lf 14966595735) (lf 14966595735)) (node (lf 33539064487963) (lf 8486466144289054965814) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368585) (lf 6789077436038792790028) (lf 14564368585) (lf 14564368585)) (node (lf 1153056760913527000) (lf 7674566195271317061658) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1187975) (lf 3211543) (lf 1153049058693939232) (lf 1187975)) (node (lf 6715398561535624495238) (lf 15301640199) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 1144031961552912470) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876069) (lf 6051252710184853962766) (lf 1876069) (lf 1876069))) (node (node (lf 10805715087) (lf 3195205) (lf 104465416306736) (lf 10805715087)) (node (lf 131404458762415) (lf 1135030260460388448) (lf 131404458762415) (lf 131404458762415)) (node (lf 936861435992506508) (lf 1022408385615937568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1663147) (lf 1153009475469443092) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 3375473) (lf 1153043563551637572) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 139649654702126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972894631594852500) (lf 15235317828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 7674566193072293806102) (lf 1728691) (lf 1728691))) (node (node (lf 999903581619568790) (lf 12080021511) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 9224218816401005428890) (lf 963872582355566650) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331868826) (lf 7674566187574735667212) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050675347516) (lf 114359544709146) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286731) (lf 141304358953151) (lf 7674593220167616217120) (lf 286731)) (node (lf 87650737709102135901454371) (lf 963870384741597238) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819325111) (lf 126458065109076) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 8191147079233580695564) (lf 14967070935) (lf 14967070935))) (node (node (lf 2885902347) (lf 3309861) (lf 7674728330355460833316) (lf 2885902347)) (node (lf 11879653541) (lf 963882479503720524) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 140754333827084) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 7969786151448175050766) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14161191059) (lf 3359063) (lf 1153049059767681072) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 837769590141796396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071978771065127054) (lf 1022439172210409508) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7584210991) (lf 7674674278363839266836) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698373275) (lf 3506557) (lf 17181687902) (lf 14698373275)) (node (lf 135802505339063) (lf 8412634130898297126964) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 2097251) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 8560081966206000955414) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3416479) (lf 101165807632416) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 1008908580038639674) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 7969930265536739541004) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9731940491) (lf 3244337) (lf 6789194543922755797030) (lf 9731940491)) (node (lf 12550758563) (lf 1135023663390621780) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1022413882368851988) (lf 6107521035) (lf 6107521035)) (node (lf 15638257833) (lf 122055320911886) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295408787) (lf 3162463) (lf 8560172059089269456956) (lf 14295408787)) (node (lf 12550840499) (lf 1135019264605519916) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 1022425978875985968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312605488510795824) (lf 7969885233938512265236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 846764701211852940) (lf 1089580) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1405154423445192728) (lf 116560447045686) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103971162662587912732344344) (lf 6051198665889813790732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 108861718052886) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 581639) (lf 3162383) (lf 7969930276531855818784) (lf 581639)) (node (lf 88859811120682653817520134) (lf 14362001415) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 8412670172889455689804) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564909216) (lf 7969660050658608447502) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 1187857) (lf 3391803) (lf 127554489745446) (lf 1187857)) (node (lf 34637904994319) (lf 1035947769988956250) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 15234940950) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941731) (lf 8559982885914686996500) (lf 1941731) (lf 1941731))) (node (node (lf 14429905047) (lf 3457383) (lf 122058542137406) (lf 14429905047)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 1022421581634715708) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 17181081620) (lf 2007267) (lf 2007267))) (node (node (lf 10403111055) (lf 11677319175) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550600218) (lf 112162668904506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8265118743802991411352) (lf 1153003977374351372) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1153056760108089528) (lf 1153011674895384602) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1187973) (lf 3326231) (lf 7010555471708161441828) (lf 1187973)) (node (lf 8486322024707295297670) (lf 15435874311) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 1026943867859796064) (lf 15503794375) (lf 15503794375)) (node (lf 107598382910851810972958756) (lf 7969714093854136991758) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 11879456909) (lf 3162439) (lf 107763951239216) (lf 11879456909)) (node (lf 105015105904783) (lf 125353251962980) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027648652) (lf 1022424878290599968) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8389533805) (lf 7674584206371291693076) (lf 8389533805) (lf 8389533805))) (node (node (lf 12416393365) (lf 3482023) (lf 8560226107782356140102) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 100067638165556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070629994644) (lf 15235334214) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8389566549) (lf 1153009475603660822) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 963869285229969460) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 9371972912422530613306) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 8560009903114404757516) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 8560262112390119358490) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099734106302) (lf 7231916398394055458848) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1026920779524898870) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 119861129461846) (lf 17114325179) (lf 17114325179)) (node (lf 1827035) (lf 101164465455116) (lf 1827035) (lf 1827035))) (node (node (lf 13624254603) (lf 3309863) (lf 8560181053094384680996) (lf 13624254603)) (node (lf 15637815465) (lf 1026932874152804428) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1022408384407977998) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 101164599672846) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3178841) (lf 108863999754296) (lf 12013756563)) (node (lf 97318457376912) (lf 1144016568389681196) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192781) (lf 1022413883576811558) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 7231970434992514236436) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698111115) (lf 3408255) (lf 14698111115) (lf 14698111115)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 140752723886174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 7674674279463350894614) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 106501) (lf 3178761) (lf 7674692299359418548256) (lf 106501)) (node (lf 125906229469349) (lf 1144016568389681159) (lf 125906229469349) (lf 125906229469349)) (node (lf 14161633475) (lf 138553498501216) (lf 14161633475) (lf 14161633475)) (node (lf 123710025179345) (lf 8560262104693537964044) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1171471) (lf 3424565) (lf 8191147093527231856678) (lf 1171471)) (node (lf 24741897609229) (lf 1008923973201428566) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 15234924564) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 5903633724897170210836) (lf 909421) (lf 909421))) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 8560226102284798001212) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 1026938369496236076) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 15235153968) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 1153030366190682132) (lf 958563) (lf 958563))) (node (node (lf 103364428988556) (lf 116557158711340) (lf 103364428988556) (lf 103364428988556)) (node (lf 12416639157) (lf 125356540198966) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 7305577262904345001996) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985321) (lf 8560226081394077073430) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1630343) (lf 3293455) (lf 1153035864554209312) (lf 1630343)) (node (lf 127004935774371) (lf 14630469639) (lf 127004935774371) (lf 127004935774371)) (node (lf 125908377215173) (lf 9298185946023162839116) (lf 125908377215173) (lf 125908377215173)) (node (lf 827491) (lf 1153002877996924942) (lf 827491) (lf 827491))) (node (node (lf 5435957263) (lf 3522875) (lf 7674674293757002055728) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 1135026961791287386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724082885) (lf 1022420479841370138) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 6789122476433113088020) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 3309929) (lf 7674737355146901635140) (lf 3825410071)) (node (lf 103916265447603) (lf 116559910174766) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623764) (lf 12617277500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 7674539171474529533974) (lf 2023651) (lf 2023651))) (node (node (lf 14966546575) (lf 981880385338818606) (lf 14966546575) (lf 14966546575)) (node (lf 105016045559979) (lf 123157785346106) (lf 105016045559979) (lf 105016045559979)) (node (lf 50033349713947) (lf 8559982881516640485388) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007707) (lf 8560081968405024210970) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253521) (lf 3277083) (lf 8191147092427720228900) (lf 1253521)) (node (lf 3825541159) (lf 917511) (lf 3825541159) (lf 3825541159)) (node (lf 15503909063) (lf 9372081023002843512934) (lf 15503909063) (lf 15503909063)) (node (lf 130307497435301) (lf 6493992582353198022670) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14027202705) (lf 3375437) (lf 8560181059691454447664) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 1144040757645852679) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988999) (lf 10738229280) (lf 14966988999) (lf 14966988999)) (node (lf 7315693645) (lf 91269397528596) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 3473779) (lf 17181491270) (lf 14564139161)) (node (lf 34638441930775) (lf 7896044232040197341236) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317923927) (lf 1022435876628267088) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852433461) (lf 7231862349700968775702) (lf 7852433461) (lf 7852433461))) (node (node (lf 158336117121040) (lf 98964972896308) (lf 158336117121040) (lf 158336117121040)) (node (lf 12685107381) (lf 117661435084876) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 8560027917512914272268) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975676) (lf 6493992592248802672672) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1138823) (lf 141304359002337) (lf 96767761055776) (lf 1138823)) (node (lf 1351717) (lf 1144014369366392839) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 14362214486) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 104463000387596) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624369291) (lf 3522861) (lf 8560226089090658467876) (lf 13624369291)) (node (lf 3154485291) (lf 963886877550231636) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1022425976594284558) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498665) (lf 7674728318260832927758) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801122323) (lf 3293529) (lf 8560226100085774745656) (lf 46732801122323)) (node (lf 1466419) (lf 14630469676) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078722576) (lf 1022425978204897318) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718383) (lf 7674701299961603538964) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684894363) (lf 3539327) (lf 12684894363) (lf 12684894363)) (node (lf 9076626847213796245654) (lf 9371927873127721943092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 5903597691702104670220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023639) (lf 7674692293861860409366) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1155205) (lf 3293449) (lf 7674728328156437577760) (lf 1155205)) (node (lf 1026919682161262724) (lf 13690830855) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042021443) (lf 138553766936676) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 17181016076) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 96216999387275) (lf 3473719) (lf 104464745218086) (lf 96216999387275)) (node (lf 33538124849165) (lf 1035945570965700694) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 7305586274501646270484) (lf 909411) (lf 909411))) (node (node (lf 10256777027746147745798) (lf 3375461) (lf 127555966140476) (lf 10256777027746147745798)) (node (lf 6863008549520194945170) (lf 1144034160575987756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916739) (lf 140752723509296) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 8560226080294565445652) (lf 974931) (lf 974931))) (node (node (lf 12819112091) (lf 8926396460) (lf 12819112091) (lf 12819112091)) (node (lf 12416622745) (lf 139650191573046) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 8559955859918876213260) (lf 14564384921) (lf 14564384921)) (node (lf 17248887001) (lf 122055857782806) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 598033) (lf 3277077) (lf 122056528871456) (lf 598033)) (node (lf 100617059360931) (lf 15033171975) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670170696942895236) (lf 981902374027870294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876195) (lf 6936651389728249266190) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3547567) (lf 7231970450385677025328) (lf 3288604689)) (node (lf 105015240155303) (lf 1026943869403299936) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 140754333941786) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 7969714097152671875092) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 3441003) (lf 8560226106682844512324) (lf 5972893717)) (node (lf 103916265447589) (lf 125356003328046) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 1022431477373730878) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 6789122477532624715798) (lf 2056403) (lf 2056403))) (node (node (lf 14966841495) (lf 819754097153851444) (lf 14966841495) (lf 14966841495)) (node (lf 105015911211163) (lf 138550948364346) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 6789122472035066576908) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056411) (lf 1153022670011826202) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646745) (lf 3244321) (lf 7231952429390097743908) (lf 1646745)) (node (lf 7046766629) (lf 16912449543) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1022413881831981068) (lf 5436416071) (lf 5436416071)) (node (lf 9003056068993060733092) (lf 1153011674090078222) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812111379) (lf 3490125) (lf 8560226095687728234544) (lf 1812111379)) (node (lf 8781505959233624260750) (lf 819750793317302316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966988943) (lf 140752723378208) (lf 14966988943) (lf 14966988943)) (node (lf 7315497005) (lf 7231916391796985692180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1270046982567772170) (lf 3449251) (lf 122059750096976) (lf 1270046982567772170)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 140752723771472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 1153011674626949142) (lf 2007221) (lf 2007221))) (node (node (lf 1843361) (lf 1144013270459334708) (lf 1843361) (lf 1843361)) (node (lf 138551150198964) (lf 126457528238156) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101321435) (lf 8560036924712169029644) (lf 15101321435) (lf 15101321435)) (node (lf 69826975227967) (lf 7305649331493499338784) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 155655) (lf 14093884496544365527102) (lf 1153011675298037792) (lf 155655)) (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672815) (lf 119860995244116) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 7674638245168773726220) (lf 17114603743) (lf 17114603743))) (node (node (lf 1812045835) (lf 3195173) (lf 8560136017098110894116) (lf 1812045835)) (node (lf 11879653543) (lf 17046757502) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1022439170599796748) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 7010555459613533536270) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 3424597) (lf 127555160834096) (lf 10134659219)) (node (lf 62125695672361) (lf 12080021548) (lf 62125695672361) (lf 62125695672361)) (node (lf 999913480043151502) (lf 1022425978070679588) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1957999) (lf 8560081965106489327636) (lf 1957999) (lf 1957999))) (node (node (lf 1794203) (lf 3416479) (lf 17181638744) (lf 1794203)) (node (lf 105015777091763) (lf 12080513076) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748167) (lf 14898978910) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 7674638250666331865110) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3195139) (lf 7231952427191074488352) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 918836587491065914) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570601027) (lf 126458467762266) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 8560172032700990390284) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9887797105876965343236) (lf 3522863) (lf 127554355527716) (lf 9887797105876965343236)) (node (lf 11745452195) (lf 1026937269984591879) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 140752723230734) (lf 6107537483) (lf 6107537483)) (node (lf 13282160193960348811304) (lf 114358739402766) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10182981059645083369476) (lf 3473755) (lf 7231979464182001549372) (lf 10182981059645083369476)) (node (lf 3959840803) (lf 16912449580) (lf 3959840803) (lf 3959840803)) (node (lf 15101206673) (lf 140754334040102) (lf 15101206673) (lf 15101206673)) (node (lf 62129454063665) (lf 8560172037099036901396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684894357) (lf 100064484048940) (lf 12684894357) (lf 12684894357)) (node (lf 31339772813337) (lf 1144013269855240244) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 8559928838321111941132) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 107762206408726) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3260685) (lf 108862389141536) (lf 122887)) (node (lf 56628540203047) (lf 14228185172) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 16912449648) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345375905) (lf 6493920524759159963662) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1171595) (lf 3277113) (lf 1153035864956862502) (lf 1171595)) (node (lf 1433647) (lf 1008926172358901850) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1022425977131155478) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1153003977911222292) (lf 614443) (lf 614443))) (node (node (lf 12282159251) (lf 3539301) (lf 7969930293024530235454) (lf 12282159251)) (node (lf 33538930286629) (lf 138546787516460) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 15235219512) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 1153040261795479572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819112079) (lf 837765197128482862) (lf 12819112079) (lf 12819112079)) (node (lf 32439015923739) (lf 981884781841825846) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 7231799293808627335180) (lf 14564368537) (lf 14564368537)) (node (lf 1153056760913526968) (lf 8560009910810986151962) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1253511) (lf 3227927) (lf 8560036937906308562980) (lf 1253511)) (node (lf 8486285992611741450374) (lf 15301927012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 9372081014206750490710) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139018789) (lf 6493974567954688507918) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456911) (lf 3227973) (lf 1153025970023153712) (lf 11879456911)) (node (lf 131403519221903) (lf 1144037459580928096) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1022413883174158368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 3408241) (lf 7969930297422576746566) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 963865985285799982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 1044959921273897028) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9224480056518695862450) (lf 7969714098252183502870) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619568782) (lf 12080701492) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 9224227823600260169882) (lf 9298140900131284402234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 7969714092754625363980) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1711436586065756220) (lf 8191291202118238208026) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 548875) (lf 141304358887615) (lf 8560036935707285307424) (lf 548875)) (node (lf 11208532131) (lf 981884783251111990) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866551) (lf 14227996756) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 8560081960708442816524) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9597722763) (lf 3162407) (lf 8560172045895129923620) (lf 9597722763)) (node (lf 12416524453) (lf 981896877879017548) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 96766553096206) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3408215) (lf 7231970454783723536440) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 12214255660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071978770662473870) (lf 1044959919126413348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523735143) (lf 101165002326036) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627475) (lf 3539325) (lf 17181769832) (lf 12550627475)) (node (lf 101717107859607) (lf 9371864822732938641460) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 2097379) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1153018271696814102) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597603) (lf 3514795) (lf 8560118000500578123808) (lf 1597603)) (node (lf 99517145063587) (lf 1026922978548154426) (lf 99517145063587) (lf 99517145063587)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 114358605185036) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13758472331) (lf 3309873) (lf 7674638259462424887334) (lf 13758472331)) (node (lf 12550758539) (lf 1144030862511161428) (lf 12550758539) (lf 12550758539)) (node (lf 1679563) (lf 1022418280415428628) (lf 1679563) (lf 1679563)) (node (lf 15638241481) (lf 127552879132686) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147957909) (lf 3318163) (lf 8560181066288524214332) (lf 12147957909)) (node (lf 12148170915) (lf 1144026463994478636) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022431476434206768) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 108861583835156) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 87971266199692) (lf 360455) (lf 87971266199692) (lf 87971266199692)) (node (lf 1405154423310975000) (lf 117659958689846) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691760790363645214744) (lf 6493920523659648335884) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798361) (lf 7969930271034297679894) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1171591) (lf 3211535) (lf 114359947362336) (lf 1171591)) (node (lf 88859811120685952419553286) (lf 14362402902) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182403) (lf 8486466156383682871372) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 81373390077966) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1140973581) (lf 3440955) (lf 17181229094) (lf 1140973581)) (node (lf 34637770711055) (lf 1035947770123173978) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386380) (lf 1022439171270885398) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056429) (lf 1153006176934510612) (lf 2056429) (lf 2056429))) (node (node (lf 7896026202252887867526) (lf 3539303) (lf 127556100358206) (lf 7896026202252887867526)) (node (lf 33538661720085) (lf 819750797209681966) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 1022425979681292348) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8560289130689348747284) (lf 2007251) (lf 2007251))) (node (node (lf 12819062935) (lf 11678048302) (lf 12819062935) (lf 12819062935)) (node (lf 94905178115550791936065562) (lf 116560715481146) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 5903651734897633214476) (lf 1794139) (lf 1794139)) (node (lf 1153055660596461752) (lf 7231916395095520575514) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1253509) (lf 3162395) (lf 7231916400593078714404) (lf 1253509)) (node (lf 1384489) (lf 15436144742) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9372081019704308629600) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076771388835266596) (lf 87970459942926) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14026940557) (lf 3211591) (lf 8560172052492199690288) (lf 14026940557)) (node (lf 105015105872015) (lf 1144039658604183652) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415751) (lf 1022425977802244128) (lf 14027415751) (lf 14027415751)) (node (lf 7584194637) (lf 8560027921910960783380) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877013) (lf 3359091) (lf 1153035867104346182) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 7527091336166825705524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1022439174492110918) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 6493992586751244533782) (lf 8389566517) (lf 8389566517))) (node (node (lf 158331889188880) (lf 1008905281503756340) (lf 158331889188880) (lf 158331889188880)) (node (lf 68723570860077) (lf 1144016568390123578) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034775) (lf 1153009474932572172) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224653501) (lf 17181130778) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138821) (lf 9445881521099733975230) (lf 7305703374689027883040) (lf 1138821)) (node (lf 12013854883) (lf 1035927978779656246) (lf 12013854883) (lf 12013854883)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 8560117989505461846028) (lf 17114587355) (lf 17114587355))) (node (node (lf 10403045515) (lf 3375405) (lf 1153030367264423972) (lf 10403045515)) (node (lf 15637881001) (lf 112159112429644) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 8560117990604973473806) (lf 1908841) (lf 1908841))) (node (node (lf 14161240211) (lf 3211609) (lf 8560181064089500958776) (lf 14161240211)) (node (lf 11879694480) (lf 13690830892) (lf 11879694480) (lf 11879694480)) (node (lf 62127843418129) (lf 1022418281623388198) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958119) (lf 7674692292762348781588) (lf 1958119) (lf 1958119))) (node (node (lf 14698373275) (lf 3441023) (lf 14698373275) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 8265105214304626065460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 140753059471464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 101165136543766) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 172037) (lf 3211529) (lf 8560136014899087638560) (lf 172037)) (node (lf 810740302977712260) (lf 1144016568994218042) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 139653010145376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345490649) (lf 1153040261258608652) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1215980696489771014) (lf 3473717) (lf 8560081975002093977638) (lf 1215980696489771014)) (node (lf 33538393350181) (lf 1008923973335646294) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663171) (lf 1022439171136667668) (lf 1663171) (lf 1663171)) (node (lf 893027) (lf 6051207677487115059220) (lf 893027) (lf 893027))) (node (node (lf 1237015) (lf 3473761) (lf 1153035866433257532) (lf 1237015)) (node (lf 12282388627) (lf 1135024762163740716) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1022439173015715888) (lf 6107586579) (lf 6107586579)) (node (lf 958547) (lf 7969930269934786052116) (lf 958547) (lf 958547))) (node (node (lf 103364831641740) (lf 117656670355500) (lf 103364831641740) (lf 103364831641740)) (node (lf 12416639145) (lf 126456051843126) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 7674512144379207122956) (lf 14564384981) (lf 14564384981)) (node (lf 17248985305) (lf 1153035863883120662) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 139271) (lf 3178773) (lf 118757993938976) (lf 139271)) (node (lf 100617059377319) (lf 14630838362) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 9371972922318135263308) (lf 125908377247941) (lf 125908377247941)) (node (lf 843875) (lf 5903633721598635327502) (lf 843875) (lf 843875))) (node (node (lf 2214731789) (lf 3309885) (lf 101166881374256) (lf 2214731789)) (node (lf 97318524510375) (lf 1144034161046044762) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 1022431474957811738) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056431) (lf 6936696429023057936404) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 3342697) (lf 108864805060676) (lf 5972893719)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 15235252284) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023635) (lf 8559982887014198624278) (lf 2023635) (lf 2023635))) (node (node (lf 14966841499) (lf 1026916381478387758) (lf 14966841499) (lf 14966841499)) (node (lf 105016045559963) (lf 125356808634426) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 6051252709085342334988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007675) (lf 1153018271965249562) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384593) (lf 3293467) (lf 8560081973902582349860) (lf 1384593)) (node (lf 7046766631) (lf 1106032) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 7231862345302922264590) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7674638256168252850316) (lf 3391821) (lf 1153030368069730352) (lf 7674638256168252850316)) (node (lf 8781442908838841073806) (lf 139646903238768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 15235022880) (lf 16040730823) (lf 16040730823)) (node (lf 7315693613) (lf 8560036929110215540756) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269787) (lf 3506547) (lf 1153049061244076102) (lf 1269787)) (node (lf 65425170178103) (lf 837768494254080052) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232775720983) (lf 15235416144) (lf 52232775720983) (lf 52232775720983)) (node (lf 2072821) (lf 7674584207470803320854) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 98963563118599) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 119860458373196) (lf 139100906021045) (lf 139100906021045)) (node (lf 1576329145255452758) (lf 1153011673955860492) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1153060609606910140) (lf 6789140497428692369440) (lf 1153060609606910140) (lf 1153060609606910140))))) (node (node (node (node (lf 1204359) (lf 17249067233) (lf 8191147090228696973344) (lf 1204359)) (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (node (lf 1144019321196298414) (lf 138552827412566) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 2089183) (lf 8560145011103226118156) (lf 2089183) (lf 2089183))) (node (node (lf 7453250302387237781643) (lf 3359023) (lf 1153035864822644772) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 981901275925528660) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 1022431474152505358) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 107761669537806) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801155093) (lf 3342681) (lf 122058139484216) (lf 46732801155093)) (node (lf 3691421747) (lf 15033172012) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1022431475763118118) (lf 14027432137) (lf 14027432137)) (node (lf 1958063) (lf 104463537258516) (lf 1958063) (lf 1958063))) (node (node (lf 10403094669) (lf 95666437472263) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 1008905280094470196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 6493893502061884063756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023607) (lf 8560136009401529499670) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1220741) (lf 3326217) (lf 107762877497376) (lf 1220741)) (node (lf 1026919682362613892) (lf 13691314252) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 139653278580836) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490593) (lf 1153049057351761932) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11745239183) (lf 3522871) (lf 7674728331454972461094) (lf 11745239183)) (node (lf 90673421238059478307651620) (lf 117656670568534) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 1022408384944848918) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 7674521155976508391444) (lf 909387) (lf 909387))) (node (node (lf 10256777044238889312262) (lf 3391845) (lf 17181409340) (lf 10256777044238889312262)) (node (lf 1482805) (lf 123152819290156) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 140754334122032) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 1153035863748902932) (lf 974899) (lf 974899))) (node (node (lf 14966595739) (lf 7516553223) (lf 14966595739) (lf 14966595739)) (node (lf 833265998702641304) (lf 8265060179407863906358) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622493385) (lf 1153002877862707212) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248886969) (lf 127553416003606) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 598041) (lf 3293461) (lf 127554087092256) (lf 598041)) (node (lf 127005338427555) (lf 15033491552) (lf 127005338427555) (lf 127005338427555)) (node (lf 8412670172895966150788) (lf 1008923971792142422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 7231799294908138962958) (lf 1892579) (lf 1892579))) (node (node (lf 5436088337) (lf 3424579) (lf 7674692308155511570480) (lf 5436088337)) (node (lf 97318524477583) (lf 1035951068523839584) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 738678306463055904) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 87970862596116) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 3457387) (lf 122058944790596) (lf 3825475609)) (node (lf 103916265447573) (lf 126455514972206) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 1022425980218163268) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056371) (lf 6936696430122569564182) (lf 2056371) (lf 2056371))) (node (node (lf 14966841487) (lf 837768495663366196) (lf 14966841487) (lf 14966841487)) (node (lf 9224227824150620029098) (lf 139650460008506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 6936696424625011425292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 7231970438291049119770) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646761) (lf 3277089) (lf 101166076067876) (lf 1646761)) (node (lf 3825606697) (lf 16912539772) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1022418279878557708) (lf 5973286983) (lf 5973286983)) (node (lf 9003074083391570215076) (lf 6494001589552452780046) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3422724115) (lf 3244369) (lf 1153035865627951152) (lf 3422724115)) (node (lf 1450033) (lf 837765192095219756) (lf 1450033) (lf 1450033)) (node (lf 16040730767) (lf 1022408385884373028) (lf 16040730767) (lf 16040730767)) (node (lf 16980484325) (lf 7674638249566820237332) (lf 16980484325) (lf 16980484325))) (node (node (lf 1270064574753816586) (lf 3187075) (lf 127557308317776) (lf 1270064574753816586)) (node (lf 34638307581975) (lf 119858847760436) (lf 34638307581975) (lf 34638307581975)) (node (lf 103366625961301253300994070) (lf 15235481688) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 6494001593950499291158) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100813465) (lf 837769595174993974) (lf 15100813465) (lf 15100813465)) (node (lf 1564735) (lf 13691125836) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 6789194529629104635916) (lf 140202833862875) (lf 140202833862875)) (node (lf 69826975096895) (lf 7674584212968361459744) (lf 69826975096895) (lf 69826975096895)))))))
set_option maxRecDepth 524288 in
private def p37599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb64438836a5d7233445c483b9076048c4b1885ca5d316cc91bc063246e246a47fc83912f623fa973c04f05f922264bd8888a5cb03a404052e382ea02028ced1a30eda1ae43f1456d8fb246722b2c5650e9e15b2970c33b067249fa949c7db0e3a4a4a495c8d511ba24aa96fc7d7080624e2926c7d9249924464be8910a5bb168c8c352db8a76178a945c70b0bea1e3c94552d991ba235245ec8bd129b25b44a652518fae100c92849919322232c401c7d310061cfc1e452d7926618b296ad1e313054b4e29a85ef0bad4b4607a852d00fe0c6a700c2bd1c014b3e3c6870f10014b362258030a59712bc27152c989360202963c4b30a7617a2941c7df23320f948cd833906764a0a437c97f10dd4b1643f92c3a46e018a8ccc7df0dca0ab41579198a58321f4462c97b1189247648e88c9925e232295fc5350b0120ce3858832a57b1c2c400495f92be1b2295dc7a310254a063ef876506720cec94085ea930b1f7c4c285e4a5731f7c0c685e70bca1b944c2c76507cd20b64168984a56f0ccc92d52678faa129c37c9266a56b49fc37352b38196142a93bc45709c520ce3ea8923106649da490c185254920ce490880110661ccc4c187e2a563264c49052778faa176c2ec86bf24ed201e3e98806a55f11d48ca52ad8f021fd28e8c7df23a124e63c8880492471f444c88995106620b44c18923255920be4178938a473018c91c83aea55b176c2ec86b90e6e1f8a955c70b0f222002954c7810acd4a9e2d18580a54b1f7c199840d07c14a5637d929510014a8e29e853f00614a863ef841510310c5e060831086270c5c03b83128b3b1eac0a683a084a3094417e45978b3a1d5c2cb529f8e261f4c3c8840710054a7625d84b700614a6e3e987e324b24a663e9878d0e1e200a345c6570d154a5e32f871708ea1e9c34a5295a4b21fa2949c41310294a4620c8814a51f0a2c1428678a51b197c3318266a517469c4005289899e492c47a874112b320cc4ac86c892b71b24168895b130e2282943c6c91306264c4ac4929905e24a2934c7df24d14a164c38922a50712fc940c4bd006149fe25a84b1006149f640091dda3ba248a93dc09d086a045c01852798d321a224a5c94b132d49de39e8800a4eb19843318030a4e7150430885ea91f725b447d52718e5649be4c2898712cd49b68cf8964913f1bc492a872b113e264c4b2526b894e1f4c933526987f21fe2933c995105a248c4c8883313061f8c39b85d6a4c31b4432f92610cf211b43a4868ea4cb1c2c931c7d31005498636884af096e19e433d878508b1497e32e877f0dfe19e2923c7df248d497606582a908220be292dc7ab029a0e6a92cd2431321229e3b2859e906320c445348a39146252e4be894aa4af0a8c1685255853a0c0416851a5a34a1b22929c6c9124e25b44af5251864a0f22927c2a3064a0f42400c7d3100149363c087f0a497175c26792499242264c47a5247830a0f9a922c9212487264c4c148a592da2292920c2650e3209a291fc107026948f602982650e3247fa91dc3ad00c648e6463923792c620ea91ac3370ece044c1cd438b80820a14107823a86df0e2c1df436586ca1d441b7523390b248c64c0887aa45f035c0f7410b821a042c3b3522d800a001c0be522b865a0f7a914c32b073546563d49194a44f1d643b28594a44b489480982832041489613f8281205d488e911905909164132911c48d0912414a910c03f02da0202906c68d092a483290fc20f047148763be8368a4371974330845aa4334864820848320a540ee81d904908f6410281dc481090e40ea1eec2e907ba085415852198916121c81e45018a02486423b84f5085a138a90cc48f0922138a90bc717201f12bc3734ff39fe6403c13890049fe709dc13e8ff2a42b09cc140900ea41b014c9065213850209f47fa521180a60a24040520f84fe0ea2906c269005e11da905c055092a0202904c65f0fb61e843b35207877e48163be836ca40706640ce836ca40306940d4836c910f260444351fb80a647ea8ffc28500a6083c13451fd81da03bc80c4dd3835206746e951f985ba47e28fdc269003202028fcc053050e09aa476c97f11d947de2948080a3eb07f4305864ca3e720cc3f5c9830fd547c63ec86ff0efe1fca8f7c49f010147b64b9897d119d47ae2e0864ca3d314ec8dec7dd0bfa46f28f3c0750b99479629885a30af9065638f850e832306440ca8030a3c7264c46551e18fa60c943c883d12362200a8efd1c30c5547764168994a3b705340f55197a32e17aa8ecc471006146b632a87730dee46b28ebc14d0b314756196836ca3a7168c31546778cba19da8e8c3e107c61d4436987f8a39f219c4bd8850a39b1eac3b351cb8c3616628e4c7dd096617a28e3c1330361471624c87c4a387467c49851c1889a00c28dfc7dd0a8218348dec4b90bc546ee3ee85410c1a12e42f551b98cba115c33f51b78ede1bec1f887e4a36b12cc27551b38fa6201440387330d6a1f928d8c995119b261c46651af86420f228d6c2230cdd46ae3e98921124620cc4168983132a1f8c35a8800a3531f4c389829d1006469e3648995234b261c4ad51a38faa14cc2eb51a1885a123c3bc877b08b9467e4c98990a33b1e043fc519b8bd21d941f251998bd2465e2a385490061465632f871904c61a528c9c7a51031464603a807b0635) (ReplayFast.packedGroup 6 0x1122116c0390459093e025824e824f00dc0934123806e048a233c04d08cd11a6026846888cb013423248058fa62012344c6570d1123de4c388f69277261c49f48839326220a41ec993107924364c9890c802b258c00a48e992c623a2445c9631115211e4b188469203258c4a9485392c6214a478c9631201239e4b188f091bb25ec473489392f6224a433c97b10cd216e4bd885a841b237410648bf91ba22fa44ec8dd113920fe49d883e922724ec489490b9276242a47ec93b11f9255e4b6895e928325b44b5442b92fa10aa45ac97d1169241e4be890691d725f44a048db91b623aa4aac8db12ad247e46d891e9207236c48148f391b623ca497c92f12a9236649788d891af24bc46b48af925e22ba44ac92f11292236497888c904f260441348e593022392438c98110e120964bf8824925b25fc496488f92fe223a3a3c9790e8d23864bb874691bf25d43a3488392de1d1a364c9610d9122064ae86c88857237c215483f91c210aa106c883041920f6440820c80c720fc0314837907a018a41ac83700c520a641a8062802b20a400a482b90560052413c827002949e6384865724f10f263eb83c887a31f5c1e843cb8fae0f2a1e7c7d7079d1f8e3e887e28fd31f443f448098fa620222edc7d50bb5177e3ea85de8baf1f542eb45d98faa17622eec7d50bb919ae32a866a8cdb1954336466f8caa19ba95dc7db257548f6142923ca483014c92052ad8fb24ab2947c65d251d48fe01f923ea4bb1c7c92e52738fba49ca915c7df2455487e142921e87bb026c1ee520d851648328fec0eb23f90996029826484cf014c133426980a609a2136c05304d911de02a8476902f1f6c40b48158fb62052409c7db102520663ed8818a3271f6c8c9426b80a609aa11cc0410471179e3ee85e68bcb1f742f243e78fbe0f9a2f5c7dd0bd5178e3ee85e28bd31f742f452db8fba4b6a3fac7d90fe9086e331821a886f198421b46958cbe1a520a7c051029d02ce01e80b2826b00fc09a46798cba19e233ec65d0cf91a4e32f86928d23197c348468f8cbe1a3a11bc041046d08fe020823e8477010411d423d808208f222dc04308b51166021845888bf010c22f445d80861172230c04308c10f7e3ef83de87c31f7c1f043e38fbe0f8a1f2c7df07c946de3e891b68cf7197433d467f8cba19fa3fcc7d90ff11fde3ec87f68fe71f643f947f18fb21fc25f3c7d117cd4b1e3ee92c6a6e701049b9528d80a64a3290dc0432435468602191a09bef0aec15b8df6904b209400a48ff81c223fa868c0dd01c240a247fc47d11fd431e8688727218d4e866238b6306022c9a9cfc4770cc210cc3b3539d8ece04649cb539b8dbe0abc15687672733150c2a28030a72f1b7c9cb531d82ba00ec98e53978dba027c93a5395873207741ce5393836e06c404880b2a7231d343aa87c4a71f013c02982f697cf1f543eb8be6a71b1bdc11182bea7170ccc206859ca71301542cb4c638f1a1e3c63151d78c0a475a9bac3b926e94e1e1dc814507394e160a29378a7071e742cc874f0f914cd63ce877b0b6e1f22801d03f0cce400a986c02909764c323e7c77b26691f363e687490f9d4e0625d937f818e027a991c5c926454df63ac87510f8a1f1c0ba83bea6f712bc28553798b7a165a9bbc77b0a761d9a9bac3b701014dce034802104754dc6028805307414d3e14f840324a2235646a88dd269d232e3e888caa6df467c49e536b8cae1c443ca936aa6db0a8c9b4c40526d14dae1238688a6d31c4c4c8c7d113214d9e0ad923aa6b700fc021935aa6cb1d3c2c487c8a6c7228c16853618caa24f4459866b06a21a5c1d187c68fd71dac37987d10fd54d7e3b586f30fcb1f443f252938f324a4a9aec8b7113725b444d535b8b8215929acc3f523ab00fc020877d23a91f9e3e887e6a35f0a8c8d752438a6a17d42ec49918fca490c4c851f38bea2002465d1f311954d5e2758a3aa63b154498e53558b0e1d9a9a9c33d0ecd4d1e3be9346a6a31f5c151840107914d3e4ce9298a69b0d444a1c94312da22da9a5c94112fa22629a4c8a511a125ce4be852f12e547b68f68746a68f00fc020832b076a0daa9a2c2711a454c5698a8062a687018c98a80aa862301b40388310a683047c91d4ad595aa4cfe29d856aa67b4924264533b8b6e165299cc96d12854cde69f8d130572323294ac5f125294cd62e08568909b011c4bf884d016d4cce3878686907325ec41c806291ff147447f8062a5db018c9768224a6631dac379865506d60da410e83e90cd61f94997c94112fa2622996c84d12fe21e4917532b82d20202994c2dd04cd4c9e2c5859103d14c9648a886392fe218a991c5cb01014bde0b892f692e3261c4b88746a6434c8458983ed160d4c861f783f116e520ee41d8062a63f07c497fd2ff10cd4c7698c81232637245c42cc98110b14c6624285b2a62f018c0529315a5f620da989c87d03ed2156457892f10a94c4607d813ca61f30dc61185f5182d48c618683ad118a22b2421d23110854c3623b850ea617312c2028b62917725f445d53098ee64c1e4be897392e61d1a48cc97b12314c1643c930392fe2132980c1f112324bfe4bd887ca5fb2f742018bbaa5f7260442152f982e64bde0788080a5eb015428449a387de0fb44d152f3893a1f12978c0f301014bbe421898110c92b2e5658ac90101)) (q (ReplayFast.packedGroup 6 0x25bca85c8652a132164091424d86f208141265501810a5402a83d2fb109d52ee09094bb0279541604280b8aa0302dca80884eaa07040c0bf813d10ce21caa80d2fb014d53fe43788409007467c8f18802a9fb1d8c3aa839ca9f71f5ca7c895711a2266440154f98e761d0ca7bd26329eb46c41e451d9a73253342ca814923b153ce146823aa9e349c43f147898f1204cc1b4836d051e08e2a77c79f073153b60a994d9020653ae428886702794b2602192c8a9d34c845c48b2707d62f72a73c08f01655396065841ea9c7152c3b354e18d6a498aa6fd1ed12e9537699786688e7f1cfc1e454db81a6034480c54d9811602daa6bc0df01aa399a127c273049d53562448d7aa9a7223441b54d1a03a533e880862921f153369cc8598a9971d64a64c7650b314a262479288a98f081411251c3900e470c31754c58df61fa2a61c7df06664732a56c333295953062988554a97f1c5c1308694a97b0484a5dc85910c952e63898808a96f0c7ca37548585525212a5ac27d258552ce3b693cca90f1bd4a4354b1908e2172a57c075063152b620594ab85520f9a636c4a709a12e7e96194aa967f2e7c6368223167d52ae48d85aea9531ddc3e2548f8f3e523aa53c2630741529639e86bf0bad52561da9494a9470ccc3b354198b425062a47c77d291d52863c48766a93f1c5c3d384750d1d527611187730cd5526e36383d0a9330fb44ba54978e26201aa4ac32b24391ed63da868ea9271db43f349778f4a1c744bb54918eee1f22a47c3b50f91523619583b506cd522e111835096871bcc37d8b42a91314cc2ec5487888a19baa42c3f5245551b61fa946ca9070cb49cd922aa89b04cca265481918a0ebaa3fd39b07c951f6290947b895e50ae38b942aa82f1de4a0b54798d86175aa3bc799102d51d60478030a8e71e6c34a4b6b8e262daaa38c32d07c922f645e8380a8df195c3ca9306a8db0cb41f0546b855e0f8aa34c6970d21519e35b87e2a8cb220c4c154638e82255aa30c0df28bf4b140f7545d90722142953c531254d516e19283caa8b30a2413554578d2e19e2a2ac07908b5514e35e8800a8a31e240998566a89f14e42b3544d8f120da2a25c44b0ac5512603a852ca88f0cb41b4544590b220d2a21c70108b951063b693af248a468a941c18d250550fe38f86e6a87b14c42a9543b8f1e168c40291c30c5950e61968766a86f24a44cd8804a86b265441687e2a8671bcc3b587e2a3a30fe48e85431855a50be15792a2a83714cca0d542d82e20202a0bc79b282d50ae23a8504a8531db43c785a3284218b29d5c6a92755509e2188458a84b1e8438a8812a35746ac2eb86b90d7e1f8c92c8800a8471dd4983541b8eda4f1c8d585d7132a506a175c2eb0dcd50864998931105a467ca0fc7e30d6a2002a0ed19f0bae506e35f88008afb1f1434785a108c615f2a0cc6970f89505e354928ea81724a42ec528f8d1e1a4c3658719251e502c1325415a4b21f92a09c7190d1d50461098236a81f242c4c6540d81d20be2a05c20f0cf14b36099832f259a15aaa04c4450aa61324a03c8fb1211501629c8562a807116c2b15401851609929ffc16d077d4ff610b8264a7f74a142eb53f98f8a1df41df53f78eda4eba9fad253276d4fce22393f191b6018a9f7c6ff0efe1fc29f6c493092a1f12229c70108a619da9f5c97113294fa615482fca7cf24a447053c18dfe4f02988c44526214f963bb9386a7c70a5c35952d78b464f1c96b53e187ea0f929efc293077d4f7617c82fb054e09a29edc27710714f6615483dea7af088c93053ab8e024eaa9eac837115e0c32969c6f525a54c4698891a2a7a7148432753d1932a4a148d153cfa48a1f929e6c6fb0fc94f2e29d93c988ae158a9e3d285105a46729e2c4450b4614c43b88552a787218c41453c18efe19da9dfc4570a7216d43c28562a4ef1484257870124ed4ef636887f0a77714842578504a7731c743cc8812a76f129c4af53b58cd24ece2a993b1921625129d7c6f90fc54eb638087852757115c33b524d8dfe49329d4c6f926ee4e9e92287e2a74b12e42f153a38e364aea9c3c7030fe14dde29a9365894e175a9b0c71b0c0e204a9a1c27f24754cce146823ea6631ddc3e35329852a1aca988c553120e2492986c5fb25ef15042f152d3888a19a294ac79925231c6c409528b922215f2283c6d90a0d4a262168476a4d746944a451a3894e468a930c77326c149563ea928891ff013447f524f806a4d0a925c7d12661490e3e9928aa3c31f5492551d7803a4c328d7c7d1252946763e8919c913f0c0444f51978fba465a8cdc71724c1264e376926a8a03015428049878fbe466a4c0c40323c125fe3d591d692fb1e749c3497b8eae4d924bcc7dd26ed25de3ed929092eb1f5c8d7496f80924c424b6c657266525ae029932892c70a4c97b49618fa6490a4afc7d525a50dbe0b4836e92bb1c3492a4251854e09424a9c401249d24e63e98938927f03b418d43cd8fae0f32334c6550cd1048601b81208d0f195c343422b807208aa113c039044d08a601c8228844b00e411244478076111a054c0350151029601a80a4814f00d405340ab806a02aa09ec049027904fe024813e8277012409d4125806e049205cc047017102de02380b68177011c05d424b8096092a126c04b049909260258248825300dc09444498076) (q (ReplayFast.packedGroup 6 0x5a0616580b8907700dc41d567f806e0574244883aacfb00f40758080acf713cc27f86e6acf31274320852cacef11ec2118465088e239447756758e3620629d1c619274559ce218845e85cf18542f142db85b60b9c37355158af204f2a63c0ef09ae025405940a981525454a635671809654c441b566f8072055c024848d29694c6e091931b0b59479e03c91e6acdb09c41028228acd714e42db877b0ad154360a880fb2a1959a60f89233024547be07a91eeaccf022c05c493b8cd624ec4a45665985e1a646185663812e49d2a76c57901a253b2b30c3b52bf5597e028805329f959765ea965b88062ecab2cc051021e595e0c19274ac7f58fc6818d41069e32bab2ac0d1193d594e3938cf0aca332a40ae8cf2ac9f131c06d80aaac9b0544b1ec0fb027535866b08d67090635ea9a2d63d268a343a008c0110449592e1a794c6ac9305840ac8cb2ac8f021c05254f38cba198ca79564581c2034c64f564383920bf2b20c34f172158feb1f8cb1068e32aab1fc349069a3412b1ec27d04ee33fab1dd4d30459358624584871ac14bb610292ecac6f58dc41a5639907220d4422951b90b2546ab1bc859025158d61b095fa992b012c0238c94ac6758cc69d82731a4558ce14082771a29581e2499606ac6321a409e562f81fa4c72b16c95711a20f3ab15cd231a760b2c65256299aee589e3938d34ac4b055c2bb9325827a4c942d6562396f62e0c2228b78ac434c0c05c4843908607c2aadd55b10f157ee32e86632bf5587e8f188b299db199c676561d82a604f2b0dc04d0092331ab0cc7550ec2166c27a8598ac2f0304285561599ee584e6bb86291afd584632e8663052208ea9dac6f5088a4ed2b07c515088a3582b06cd690aa23612b05cced0aa233cab04c5ef0a6a176290dc65d0cc21174af0921a925f24bc41b56078cbe19842c58476ac0b4bec0525603892e116aafbc03f2bed236e03188db0891580624b80ef09ba14b2affc65d0cbe01ac03486b291ab101446a8974abfb07041cd52f38eaa1d3424f92f2a7db1d543a693ecabf70a3c11d4d8182b209dcaaa4d6f8ee6199c1a84ccf9ade36042bc8cceabf30a5c1df55f78212024493a55f58cba197c03e807b0d6557ce3bf87f8abe31c6c30f9192a46f48dc2d655ef906e232490755ed8d961b4c17c55eb842e0cf2af4c42d08b9579e25c850aabcb0a24134523f82ca48faaf1c20f046d57863c09386abbf0ce415683dea8031a54a00868eabbb19fc14886768f6b1e6c3da8766abb7014402781eaabb3065c94095d8a32f465c1f244b38966179aaecc197232e0f9a940c7652501465e37282ad055e465aaebc4452b6d57563c89262aba70a3c11f54a18a725282ae8c78f0a6a46aaae7d415100117863b285e123320f9a922d2450bb9573638d861f2541572e23185110a094a062f584bf2501572623a87a70b2947ce3c791f2a62720e498955c78f3e528aae2c5110d2e1ca290bc65f242d528e3ef94a2ab87467c96755c1a5b2267493151b98f0a46e2455c61b029a165a185c0d90616029497d88aaab7f498c36083c8ab7b255c46f55bba84e11642168594ab734ce449355b78cd21324adac8fd12894716230849b238956ce2ff8812ab630a4411f55af89361182ad6c7570a7a1f1424d845aab571aa43e555a9925226343f455a7926a18aaad2c7db0f4a568e1958766ab431c2c37785150e51567e14f83c8ab3b1a5c17f872aab37129c9215599841e0992a17c7652ac650bc1f255978a424b2aacac3630ac9564e49d8966ab23467c931558f866204ac1b4558d8e02138c275867701de1ac43578080ab1714eca2855898d3219a2ac3c7570f9556163cf83b52451560e3b783ed0fc956069368800aaff1454315557d831a15048e454838fbe520aabdc76d0fc555e69b582472aef253c45f8384a7fb1ab49fe8694aaeb106c0a755738a5a03a428755718222044cab7c7b90f5e1d9a092c05f00c20eacab08124aadb485c23b556b829e55a608981110ecd559e2a880fb02495596a3986b289db13b436884e4aac70ce415683e4875304841d495619192217aa9fc47b0846048ca9f8446804f009c059555f81ae00d40ac812910ba211c961955d800a029a807c45d08b21c04807555b90c604eaaacc03501b620a2aabc67109b6116aaaac0d7006a012407d883aaaa71b4c37284e8aaa305c407292c8aa9f0d8409a450d8f0e19fa283c5070a19553638a8818911f223c442484b888e236c42553f9893e127403f807d27f1552e07a852caa9354cc29654af80f652ba124c13b00220922aa3c53b2749551625992daa6f71c6c9bd55438e921d5c2b355418d961b64274553f91b62182426c08b109953c637694f0aa7b120441c553b80fe0c62a9cc32b29dd229e3d5814d114e1672a9bc7a90e32098c34855358f061fe2a99c4d709be1b9a1cfc27b007201240aa92c2872f0e7c3ac8396aa6323241d5552f8b9a1dec3cd87668abf156c2af8766aa5b054407d81232a4e02daa95c4af09d154a64a688de911f223c12554e781c6539aa93c85b10a1549608a8766aa4703ec091552190be23241d7551f842608eaa8ec05f00ba0184112888d10be2124a8dc12100160292a88c05f00ba00340089510aa331de433c55178ade1732a8ac88d1091544e44488450149544605294b10245543e07e8122aa1b) (ReplayFast.packedGroup 6 0x47063c391c0a9570f9c36d86e510321d5c2f544d989b213843734413882652aabc4c771088a5e24bc7c533094e1772bc6d5930e555e2e441893caf1356e43375787895e4acabc2c6cb0db2138abc1c49908b95b56b6a83e4af031c34395577f8d525df63cd8690a3831c0433b91c10cf14f6611980308817102c9ec577b8ef21aa4a0b97798cf219f4247842d0e021162bbbc16f02695dd6199925b27160a2413357738db217aa929d2530bb95dc690f82f505fa0a34bae4c758d3231d2bb7c51109d95db614a831aa94f1ea4a53576b8e32097c10d95b10d215da618d82f8aecf14cc2ee576580a2013c0f4576381ea0c6a21ac4350a9526164c286e50bcd5d860c283e2aebf1f542998970aebb039c18d575b830a5d4abacc6090196079a8e0c23323815d5e33f95dd046d5d560c294acaea70ccc20683e6a5671c7c9595751855210441f353fba3e614d42fa93fb13295d3e4ac89648cd74ce44a0866b056e1caaacec71905ea5674348574d8d2e1caaba5c0c10a0d465e0cb9196ae930a9c12e821aae8f1bcc3b5866a8323151c0c885e50bce152425f80308a8f151c25e85e2a3ef1ea40a684752856167ca5f8545253914ae29591f6ae8b04ac0d85363848e4d8cb9d562d85461c443eb962cae870a749c6493b8dd61a6449d973aae830fc414e8301236e4e34b9fc89d131d5056a0a9262917b1e5412388bd2e755cf6ac192d529315cee34c936aae730c841f5959ead1b195cb4645b382c616caaa4c0ef2a9156363bc958caa5f197ca9751d98c364762a3fc7df28fd49562539254a34f1f4c8d354358dda50d2b90c6ed2e41245e0ae891686af11ec1ab43ab82aa0eaa054c27101511ed632f87b4acd30564b3455ad8ab656b21d4c15b07514ff63ac93fca87717cca1d539b8fbe4e6a9cfc055273d478625391e0ab831e44ae0543d8eda50f298fc103263d5a060459680aaab054caaa55798f2a55e2a7cc6bd29f14b5e2f792d6a6231dc4988489f8e1a227ab91c3252e45575638595d4ae1f05acb8756f782b65bda0b3c05102cd5cde06a94d8ae6b035405b551582ae5452b25c2712c955cce0ac8122aaa30a5caa8556782ae559a41ec65b1079083632d820c907f196441f442b8cb210aab98c0ed2e295c460b59710aaaf127caab553587f654d2915c3f7245508ee147823aad13126cb4442e789720b9aaa7c16d2a9d54e61da9538a97f1ea4a5f572f819e5412b96c28d0471536e06a94daa9af0384a6b53ab8ef24eaa5a1c6ed16854f2e3c293ca92df05444b7496d8f1a25b24b5c28712d5254e3eb8952ac430a4c49f48a981a60c34b1088a8ae5720849f25599850a5662b94c0471d6157a624795e8abe3106caf8554d8f425532b93c7030ad948f6107923ca43f010490f57258e3e032c17e55c1880657049285723853e100c1e451a78cae469c94c5435a86a5752b78c3312de15c86a0a95d4a637057498d571f83f607e4040571d82560db2495c92b079d5c6e35a86bb29ed5c663d48694a5c70a4c971571788b600a40595715851a0c6ab89c28d046d5c462c9814eae1f0e3c2c4814eae1b1164b5f845cae171e1433e57098e061fe2b83c02704715c16024815710715c0e30d8596ae031b4428556ff8b72165ab7ec71f0a115bee01d88dd107200260048446adf31b6c372850eaa235444a8e56f7869a04a2030c05f00ba0182b7ac21905615b1e07796c6a3df0a548f7409d813a026c37344ef89de1b9ab79c0f30a595bc61978030addf00bc11c52f18df2129c264416782ce4bc2975c325070a4bac1e454398fbe50e2b76c71d083a2052b75c32f06624a72b74c18b2dcf062493a56e5a4de1cb2b71c74f0eae1f22b70c5970f3a25ec2ca42fba606218c05b800b02750bce17d86db05e55b7e38682d2adbb1034a3656db8cae1c244ac56d98d5254dab6bc7770fe957ce37f95f2a45748ac3c196d58da61fe2b69c99d100d510ea2184e889cb139427487012bd15b464c593390cdd4f6619993d8ad9f198432e845cab131bacac452f785462602308c61125ed542e07d950aaa470544a9156cda586246c2d856cb88b25a9c2178504ad934becb5056c789ba02ca1d5c3ab10d604eab62c66717055496a878476822f045ca9256c1810a5b028dcc70123715b0e27c859ead83033c05356bf8e0219e2b5ec03b09064b0a426c1f1109a21e2b5dc49301015ae60a9968ead6f121ca2f56b58f6e1eb4ab4545da8ba02dab59c34d075d5ac6042952caa1305ccb3e49178b5e542448b56af88461192b56c49b08b95aae24a8476aab7556c0f756a9871a0482b53c42d091e1162b52c4990b995a8e06d84c7014d5a8604380a6ad3f1e8c30c9674a63f054c98f813cad3b0a5c040563d8a7617a2464c155050604ec1d6886b919221aaa85c1512a1658f2a80c0cf2a015a6e1c7969985120efab4bc6d10a1d5a5604280cf016d4b060f792c107590e3642c887b03dd0e1e1c683870ecd1e963d28816ad2714ec2f2550d8af65432a9ec04d2a795a46109833c802f005c00e8080aa374beca8d568f8092517ab46c97112921a2a1abc04d08464fca030c0610572544411388891116211442e80a50016048a11dc35704755a2e944950f8e2e1a4248ec1592a1d025604980950dcd16ce2d9891d075d5a26339845aad0f0b3c05c5685850a578ab41c87d03dd)))) (q (q (ReplayFast.packedGroup 6 0x32c0f058d78e824d92c6ac5150dde1cb2c69c70b0e512cb63778b2ca64b055c992488d80722234b3657e7809601241c244cd8e525f9c266549ba936177ac68c7d70e260a8c4ab47838f061fd2c67c61b2b9163363eb829f0de2255ac40c3250fae17c42999880b197182432758c9893215aa9e8d3d110115e4ea7397930976142ac63c4390ad562e638f98b8b18b473cb3358c38a7216d4a2858c1a5b2267446989290a6a17d440486bf0bbd62fe2da864cb17b1b9417b58bb8be24d92447c205111e08a2c5bc539316d62e606582f6b16f16d4ae458b5a7de30eac59c4750b3d629e14f98b2a77b17942f3874f2779629619284032e361f94c5298a6b1671c2cae0446f8f4e11bc2ca55298cae54a49b558b1a47e078abdbc655088a5eda97bc71325ed51f6301947cb15f060c06281e6b15b06040a481e4b15702bc0c181b2b15302bc25a84e88f0f1c0493f8787006105960b2814e8f0f1134271450d8f0e1432c53d71b2829538629994e0b14b260c36091e324a1227e123889eb1470a8c46558998f4e6242c46d88d0fe1564600f989883eb196432d81f519e9232e46583c8a9c3538435b86bd2b221f8ac50c70b2e41627e45a8350b0ff0c94c3f589da8f2626e37687e2b133019c09a54658caa5194a19589788e210dac4ac051009e0782c49c043007a13aac48c6772d4e4a3ac47c17902f607d2c46c74f0bc5622e14f95c0b113091c46788bb0701621e4cb880883eb00540fa54799312260c98392b128f107d643f81f383e601640fa559d854e5672c42c2f305164f72c41c70b2869620696f983b132e1af4983587f853e0fbcc2b92d5079161f6154976187f25d82a70c7d112e24c1c4ca898929c146764c4919caf5b1dfc33f97ad2ead61ee4b091dda3ba47caa41c78307ee520ac3cc70b23e51b2637b86c8b0771f54400899730762652c3bd21f073961d69a5938cb0e70c841a9561f86420a7c11183cf2c3e0d4aa7bc4050e260a8ca7b4b2b8de21bbc5955871a60e24942eb586f81961c7cc36d2b30dca0be2c35c7d30cae1c3cade5869a3c624f2c33c78307f61fcac32c0cb03d14bfe97f813ea5174a2c4cb586384ba0e62c30c989120e1552c2fc18730a55386a7087e2b0bb1c3c345536987de0a7c37d9368b0b71014c1a58438f0e610c1b55859a47e06b2c2bc3ef296561463758956ac5b195cb1657af84261d9a95dc3352f5d205e40b92bb07ae1b64c2858558f461d9ac29c4b90c2a179a286d4390a1961462a0860f0bd5613e37285e8b09b010401f836cb0971e0cad158498c2659d2a00c4750f4e1c5ca0058478e1e469a4adc6570e22091c4ad5845833a07a293ed27d2345610e11a823304cd476e20b91dab083032c179583f9252468ac1ecf4d230e15448b1583ba60e60e694294788d8b1f4c362583787f22482a0dc5f5283550de2fa943712c160d63899262b0671c2c3769414ab2356444c15229882e48a2a7cc751063a1fe41f483c88d8b1b143a3930725b2265cadf46c58d8a53e2c18c0c5013d5b760c296dcb05f12542cb582d8e9e167a40bc7a30c1e205aa9dc0792a7560ae30e8816b05306348cc52bb8c1e4aeaa55c617082a065ca5558278f46187495058258c2e5e92c11c1e11022078aa5ec0fb02a252f29e1d3c30279608620e981f8c3e59d2c0ec1370b01606e1fc840ab0330cac09783b306d1605e38a868eb02b1264230580b8f461c74c0558138efe1bfc33f58118c3e5532c05c61d301550e602180410cfd4f6632e94388a1b4f642865439a8720cb42a1947f0a1a062c1199398b01f1a5ca4f580d8e3a602e20e8818a62314cc988580980ca00c2c03c8fb09915b9e3aa8333081a5d4c0c993712dcd60160c2946c8a5313a429484eab0071b743b358018a42192abfcc79d0efa0cb49cd93e0887f10fcbfc57ff830e5f0abc3c6092f0d5ff608d81aeaff75bc43b357f98a261322bfbc76d0fa25e8629897a0afeb12e42f357f38aea4c1aacec25f2b395fc63cf877d076a1f2abf7c03d007e06babf6c5cb0b72053abf5c7792ead561e3a79586a7c30cb49f057e98e3e142abf3c697087219dabc3c5212f0d5f9615497e388220f8abf0c32d2ea15f7e3cd868eafbb1044bac57db80a6015434a57d98df25f5e25384ceafab091c4ae57d3841e099abe8c3f525055f3e01d803509a54c1698281f0a97b52f409d57cd81fa0482be5d23303e15f2601b803b0ab15f1e380867aaf8b0c741f357a18cae5e82415c89510555d2619a9748af8712e42fe85e6a6a700b40179352af8312e495953b1a76219babc6c7710dde5e3496957bf888a1dc432a84a70dde4ce447d895725a61c84264548d8efa5232a53c417294d5ef62a89056af771bdc33457b9ab6a31b2bdbc55312162382bdac5410ecd5ece302814d03c95ec6017844d2ead5ebe19b8030af5b5a1419a859caf571c0ca9a57a9882e5d62bd3c6012f4b061c259492b92565e3abd1c1e503ce48fca7381aeaf431e4c98348a385a2228c344579f826e167abcec8a512820b443959469848251a2446c88d10555e6e38a87a10d21116624c8458af33181cb3a5791895e5e42bcbc2a704be086a272c50509da123c27244198e3a10648c944c389861cb2286c50d2f2e19e2294c52908b95e5e24d845898ab1bbc3758c54af2b1044a42579381da02cabc8c5210a15) (q (ReplayFast.packedGroup 6 0x2fac2f991bf17c95e7e3c68247253e101c4cc8997129a22ecbcf97c0b31b66e4cc654698ef21aa4a3459b9882a2f6acc6d98d17b5530e3bd94c2b31b17b495c54ab832e52ac3ac8765331925e63cf89789487290c523808089df13dc27759b78c360792b5dc0552d75624e37286d331255ede3b897b6a46309fc9184f19a2563c642a89138b36b26544668997116a266444d93390dee0a7c19083eb0ee6088ca4e9251057e0d44cba83530cde121c1409366aaef55dc34553498e224d22cd9c3ef053e1014cd8c7130e6563063c798c0a34f1c3c14f86fd234d61f6208987cb35f570c4c159ad8732073c1ce59038a76640acd5c71b0a1d5ff605097fc8d8317d429a98c129360f444ca86c110115fa625797e8b007124423b57fb8e721f923eec77d0fba1b7425f97fa8bd71f74c0185ea8d8b14c43c786c4b3531e3440459a784c25c622ffc7950bfd508e2999422b34b197c3d384750e2e62cc3b38695029a55a4af559a38976031c28758518caa6142cd0c0af09d54a1e32a86f3250e4d7acbbc9830fd1134e2ea89568997134c35c84caa9eb65dc4c14991a7ee4cbca43473393221ccc39c94f48e67498c3998990b33f0fbcb91599d88065752ccdc3fb06cd666637687e4ab7f1e44adf46c98caa1f5c14f86c8a69310049a8824726920b42ccbc77d2b3209941448366b32b0a4411c45db86720ab41f345d98bb6176435f873d1011515e3f794570e55664e29a85f50f1e46aacc8c09100615ed63ee97b4b31f1df4020803f06d5585e2919616b20b06149f054698f421c54c0b99050d211f8e38686ed0fc6262c452830112ba51a4a7848678096219acc6d7731031662e96a935eb3130fbc59459878c061652cc2c2110561660e37994dd286565eecbd92d2b30326249fb597f880a101c5d4597d888a4fdca07943cb2f74cbc9fb5979880e620acbbd19f253d65d616280d9057d65cecb9862f01ba035c161597381c2036c1615971af0e2d62a0ed2b12839613e2388504831b0634c2793e0b2df496440354c18b465302c52c3ef314965b62028806856b1b1c15a54bfb16611d4a1594bf02964a7239fc807100a1b0439f596b8c2e6032cb4c791101124be298892eb2cf14cc2228558925f168c2a944d1894e14cc37a84450fa61954ca691a32622249c492933911f6255c48392d309a21324387855904fa122c06d815d125d5ee622297b9290d5e7e1c284632f3d65963e9832523da4942cb1c3050a2e1cb28afc44522bd4cf63758445094e468c28a933cb1031e44c40541b8f1e506acb0c70b100d5b7e14e83012dbd657e969932f0fc963be34c98eea523187c948595d81fa5aa60ac96a8b2b71e44c5259598dda55eacabc04d00965f023d2c60b0f4965569369262b2a717043bd87c8b2a3088cca642b5856a1342497c92f0d4d653e28a91deb29b468cadc9486b2971c6c28259498a0a651e2498476b28b1e743e559438f021c0cb93856b035613aa9d3c6f90e7a1ccc9d39364b28303c418d593fa962548ac9ec2bb1c7964ee0988564ad3b127cb4e59398e164feac9bc4b931e964d63cc881b252164ce30f9294b26317ccc97c78f257947260c391c8a58f061c96347a588361e92c96c5f5275164ae34b949cb0db1e1433c54cd863e1dd44b848ab8be249f2453c807278e2652235c2150739026e0a687ab0c361c7c065841723b607a4c3688a704ba095cc9494cd1156166404d846b0eca0be44b1839ab25305cc0408493093a141a453c4170c36229c2ce972508e20aac95d586d81961c7c07980f130d9649e2da853912fd649629c85b70b31648e0658508a5db1e6440c486784e24bb2124c86711260922c90c7770fe1647e24c8043009e039c971591d855260c2c8dc1852ea1646614382fcb22f4b4c22297b8b1cf1a5c33d536b8b421544c73526ba4d64daac8ac24718894f9e3ea93b70a6a4f9ac14d829130d644e00a887502f95f8e15481852fc564460c697c2b13f46dc1f88223313e2622c87cc45293e3082a1fc2a9287d5d1eba3932f2865633ec678c20b21b14ec1735595a372115caca590b8872046c2b5590987f64ab2c79c0fb10754f7606593dcb16f129c4ab588da4be5a1434858899652088c5c5585d87f657ca447c271111d612e3ec984aaf631c04bd8568181a65a02ae8c5f12ba160ae30198b6a90f1dc4a4357c18f1a61723d1c7a330555b9e36f96e6a5a71dc49694c558dda3152b87c6152f81527637b949c8227044cb875551809e55422f1c81d0bc508ee109823a930f0fe40c683e50ea263cc4c352cd8ea24b32b38c0392ce14d3637b949d04464d32ad9c159107517fe192988926a1178e2ff85e30fe262343a486d92b65178e2ff86cb0da256cc3ab85e2b20f182c9dc4881a8de22029dec1870c024ef2c0bc7a1302d1ade35b9582b20b5664bbc59038c264e92c80c21504d963fe38a87a12b321a423c1c3fb0f0563f640e93eea80f501c26858fba50a257ac7cc6ff287163de4668952b1eb032c0ca58f38da21fe2c78c9330c5563be3848728b1db10e434b93c0b1d72d4c1808b16b1d32e1c5a58301160d639e26485110ca14d461929350b003180cc0054bb81f652eac72c2a3079162ce3d398b2b1c730cc2f88c28b1c330242f88c06b1bf1b442b658dd8dca62e2c6dc42d08b5526e46692852935590e0e59642b1b3) (ReplayFast.packedGroup 6 0x19a432f8663058e09b4d0b8d14b43733141bc8d18b43301f403f83beb42f67a46245a158ec61974331866107f65eac3c4845eb427069c2b355fdabfa33bad08c8231b1d5356a6a848d091635d2a6ad4d51b05683e240847f1b05683606c82b9249d57f6672868519f5365eafe8d96b417198c32e8238ada31bcc3b596d1286568261ae95fa9ac7121c2468d62b37705b4cdd560b8cbe198caf24d5f9abe199c68355fd9a4a1a146b95207add25d423f9cc490fe6359c6c54d6985265d8a688d60b1951322e6cb8d690cce344262dcced19f53166c8a8b6493831b7c3b189c107c91fce334865d0cbe0a5c3e187bf2bfa57fcafa93e32cbe4b2424f83bf0fe60d8462c87630e9a48043294c598dba1b34273831b1afa35a464599e3098e2cba3f9c74d0f7e1b34d0487f3052e19a4afa865d2bfe597c96495fd0f861a5c3b08763240e1f3c10e960d18b25d1c62d595f8ee2657ad04d5ff2cbe0a5cafa92c90ec257f433483bf06be1f3c3df87c3341125ae36f876312d56826b068c12b22b64545de5a0797be10045de55fdabfa3122d02c65d0cbe4f8ac34d49d30d25ce2d01cce7056e33aad00ca870dbe1d8cafb83e5331366245ef595f8de6657ab06d60d1971602663c8ce7057233824e1c6630cc201b4c0449c193862704b7459ffa93a23ac4c491b6b3fb2e2c1f88b28b3f74c8462559f987ce0ff2cfbcd351a07342c15c8c8498ff34a468182b918fd67d632e8663332967ce26e845ab3e3197c330859108ed53f62b095ee92d75ba41f2439b8eaa1d8c32f8663073625aca7e4ced99da338263ac1a503324e5a639cc7518e567b632e865f33d959c606c967087530d341d446898f261a22cf7c5ef2751668636e86cd334167b65d1869917496796366874d0fe119a633483b51892679433459eb8642220acf2cb8b2bf6359c32e8c3f1652088c68787bf1a21589eb138d8aac1f088c59455fd986e197461f86dd0ec21b3432f874d27c61f0c24f849b0ac6304cb0795fc8cd319a46c759e39a2234f415c8c8ab3bf34446a5834d1971673e145928cb2f71d543b087630eb61d340e181bd2739597e32e865f2b3f01e403b86b29a7714545a046699a761974cbd865f10421a5c62486dd0d9a30fc6228c370dd61c24334959f11d625a439485110a2a57f62718c02ab3f2ca432e8c3f0d9a1d343fc949d07f62e2a334cc490cba30fc375865f1a7665ec5948a830d9a1d343fc83e90f7a57f434b965f0eaa1d843b1866108725ab424d85670d660a2c1cc839d07fe041c93a99cf12d2259c47588cd293a19a45c5873907ee567c5ef59cf8cbe3114384865d187e1bac395830116ca0324ce7597b8cba34ec3de869718921d8c331874d332a312c5a18c3f16521daccbd84390cd223ac4c491b726be2e2c1f48366b2f7197c62287090cba30fc36e87610d9a1d342b18c1332f6300c27185110e52259c4169432b3b7197c62255fd8cbe197469d86d50dba0a5499499df093e12542844d3b9892678c6b38d3aabdf1264b674d678cba197ccf28c3e9a773124afe8ca51ace33ecaf78d3b33b667a65b283011651676e36a86df082e0be2af7c7550ec60c4c078831b082e095c1cc4d67808e3524af78d0f04f600e41b880d102be19746b38c3eabfb3524af78d0f04f600e41b8865d33b634ecafe8cfb02be037461f8a851acf304c91d847908865b3c6b355fd8eaa1d8c0e395fcb3cf17bc61659e38ec61d34cf499e72bde343c594822333c62e2acf4c65d187d676eced8312b3cf312432f99e58d323112cf1c13306d55e3634c978cabdf197433195ef047967863e387cb0b72208aaf7c65d0cc65cb4af759df81ce0c64cedc7550ec60b8c16f8398abdf197433182390ec61d34ced836902660cfc62483710eaa01fc13782852d9e0e641ce81c30cba197c61f8c45150a2a0460986991a9234ec67d8d6702be037422195eeb3b71d543a699db0f8d677632e86632e59676e1fd99daac5358a46c5565399f6594c67359db8eaa1d343e586d50dba1d8c3ad865f104619042e485b90c6e67669cf8504b3af0c843b9829f04464e349ae8350b3ab342c3338d64b3a71b743b0865d0d9a19843a68497093213a42b3845eae67002cb995663821e598ace8c7550cba197c3a6828b0f92128435959cf8daa1b7c12b82f6b39b1c5c23a9718b3970d241a69084b39316e4a5459c782b207ba62fd2b718bd5f0615781932ea53c867908f09059a39524a5c5990b3617b4231894aa5cb1274972494ba59e252cbe059c5a00e37bc15c9022b3872d641808b1cb38341848c08627231966fe83091870c524602cdbd0ff213e0ae471957018d965c02a61c53929854ade0c292b6a71718142dc864b2dfe13e40f452b7807a006402180732716103495b828906660534ba883e704ce1b4c36d86e5336e13ac30d84752ae650aacdbd9b70c0a11d4a1586430b2d317e20687ab06664dc40c2975118bd66f62db87c4b3770d7c1df51cda5764732b4bc6cb2d2d66ae25c99aab3731c6c257850eb1e363c4cc6d285105a4d9439b93ae8f431c543d097da862f4acc18b5775892612742824f2fa566600cc7a4c69977610045b14c5f829a186c20697530bb60abcbba93993165317662e85f30bea31a262ecc5f0be231725f7c05100aa167a5f5c5731e5d2f965f2819730a52f96cc68bef2ffe))) (q (ReplayFast.packedGroup 6 0x1b7c3318661037626946438b35a70200c2334ccf71906359433480430cba2cd402a848f2bd267f4b2b9803343d2cd6d0e80430eaa1b5436e87610ec61d6c3a69657166a06a49ce81c50a1d2cd636a86dd036a600c2844669b112125cb679a1d0cd1049667b8d650cba1984b568b35024a57fc33441259aca04943de976c966b359424d865d0cc2116c67b80430dba1b3459a8b37134a13a259bc49b29fa31da59accf7024a359424d99d10cba198422d87bf2d5a1a5c3aa87610cbe1d34c0184f90d6613f414582910f7a16542b381c119aa331c65b8b35183e31fc3aa8763073a197459b8bc31a06330259bc6df0ec61d343b597bb11d626249af91b707d20fbc1f2836716e92cd659a8ccf166d32de0d39726994f1d543a687ca824b320c0928cfc99330a5c9104b0b86c658424d2c6630cc2013c0478ca6824b359402187550dbe1d8c33186610e9a3264a7e849902e6486c09289a501e6600c3e39a1d0102595c1dd81b527020ff401883e7161665ea653c031190f1d843b181c103760462585c04f0ec21d8cb2b81c10231269636e95ef0daa197c4d24125abde1b5436e865f024a26962db92890a120e960e48504824b1f0ca7e849933a2600caf7854d0ec6197432f874d0b6e4a2435983a504de0a441b589a5039207046688d251a961d8c3a6836b024a35cccf199df0af62c2a092c37902aa32dc6438d371a1a0d3407d81252ce132666b29391193255446534c998e9a1d543e44c778dba1d8432e86cd0cc21d34d0d49a5991e31dc64c8c971926056cb7b834d01b252c44d25a1d809e328ad0dd6cf08b6159c0d284e8b3db0544a5d4c83b3da33dc6b2865d0cc2686c24b980308b61304d0e95011905687624b96cf300602d40219a1d343f01543aa87610ec61d6c3a69397025a159ccf8939cb43b0154b2bc1812cad686e6b280b5311202d436a86dd33fa1422d00c847014967f636a86dd0ec219743a695e90a16581c2b359edb3da3592c44c1a5311167b6cf686dd08c61b5405a8508b3e71d843a68566b3db1974330849708b61304a8099ecb1e70544c7959edb0063212cedc6d50dba1422ce8c65d0cbe4ca2ccdc38f2c1566466bf85791999663e1f787e48ab314c42ac59158ec21974330874d08be116c24c8566b1131b7432e86cd0cc213a422f845b00d6674c334c12d0cd1600e32e8661092e67ca667c76b3305331e66798030ae615dc66358039ad615ec665520780a2043c903576d8ec21974330874d0ace5ab2b59c0852cbf5a54b07d5070149547636e86d50a15546e24999f0a8eb1d543b0805100aa166a09ec10302795116027947493fb218c4fe53d58d0a2f62973c10724e933560278cd4a48f197c3309802a40f198c330803d332147e614382df2519359e04380d90149269601b82b9014a546c4d2800d2a3a20d26a6c87d118a056c13d96b29a2b1bd4adb4c9b8c8e1f1263ac04b04ee20d262cc00d0149264605d824910a11fce6128223163919a601f8c7487bf298ca4e89ac874b1d543a699d10f8d0da64c887f306d20ffc3348b65074a1b5436f865f23fe53cc17a43a587be1fccc44865d18b20e946824c598fe631641ef83fc98b30da41ff86df0ec6491a4c8cc5906d20ffc36f876308022f7c5438a8319351fce62c836907fe1fcc36f8763331e26442008bdf150e326eb7483e693232d941b483ff0cd21b5436f865f132247fccee82f493231fcc3b1874d06d6663c1b483ff0cd21b5436f899100a6353468a82f893231fcc3b1874d06d6663c1b483ff0daa1b7c17e804f1a290f7e4c883df07f22f7a1efc36907fe1b7c3b183df17bd26464c8836918b210041ff87f30daa1b7c3b1865d0e9a2d94bb8999a98b319a45de43698cd22ef462c8b6506d22a0c69543698cba30fc64d8c4b06d20fa45ef832526be260c8f183c9053e2ca26a6c65f0cc60a1c1344d2b9a56014c36a86df08224b9c6954d158cc61984062812b006133066608d149a571d8c9034d1982520134240944499ab00fc3318661012e042401848cb853e232a660c3791981326e1b483fb13212706b2f976c9323198c32e823d074a342a1d3c65f0cc60a2c134436998b2676c4c883691a990e965c5960f187d0da63f98d4113821d8c3a683a7198a0e94cc78369020e070c0ec927519d6326c041815f15f70344454ca3701710e961d28b8a874f0e943f98d410cd21d8c32e865f0cc61d34024837902aa3464134826d05de47e48ff826f0516326c69583671ab2034c4fc8ba333da1a6c9ea43a58fe635044e086690cbe198c1d283a71a3209a413682ef23f247fc1458c9b1a563414b1f8d5911523354afb8c810572021418548a98116359c45443a78fe635041d38379198a073c0e181d919aa33ac64d80d12cce28de98189fd90f207ba4e0c05100a6686a4c8c7f30cba1b344c89915003e019c9b989fd2c7e04d42b68afb07e20fb44e08a36b22b26445418b8b16520fac4b58bdeb11367f462549918fe61d8c32e86630e9a0d9ccca87f30ec61d341b487550d9a1f2ca7e87f90fe61d8c3a683690266304c32e8c3f06ce087436e86cd18962644d0084eb1805346e34c974698b319a432f8663058e09b4c44841f18b2346ac44c669058e1b7c3b19a1f343a0f94cee865f0cc609b432e8c3f322a33fc1fa9888b43f2a1c54196e8b43b0b1c334865f18b2) (q (ReplayFast.packedGroup 6 0x321466d920719993426240955e99fb4bec42c9733014d2cde06e81f681db03b46b2845f29fa645426095ef0a9a04946558c8501ae34246b68cfd166e336a684cd6508be03b464286cd29fa645436e84e9098213e4a808ca299fb04946b2845f01da321406b849929fa6454ce88d8b1956056401b84c12bde15342408cfd19465b0442292fb10b654f463a952305063484666999b1a8d33f66b2845f093203b4ce88d8b190a32acaf7854d024a010c02791f92cc634846c08ccc966f2474a5896a081db359422f94fd196a2cdc0d18d6508be57bc2a6812501da34246518cdb123a215c981973681db04940ac8b37034603b46b2980308be57bc2a6849929fa010c3b08763009e023c8fc927501f204640b599f1010219a46b6826f052a33f441d847d090235ea667c0fd2cd12cde0768d653006117c24c80430daa1b7459b991f25ea4b8a59bc125195605646b2845f29fa198c32e972d166e57bc2a6963f025221746678cfd1a12189c6858d471b1209ecb038d6d009a343623e92c29a133594c018d769a0712049614cfd9aca334ec01812501be35da667cd6508be57bc2a68cab024a0564331865d2e5a53f4b1f812910b221ec0f94cb7af9604a2655cd6508be53f465a4ca58cba198cb19972d2689324e8e7964c99075b2441a4c7d8cd2666cb0d4c7b81fa20ea5e1c65d0cbe1aca59fc28104f209fc68796351a912cd614b92c884cf1b5436f865f0cc60a24133826924220e2407a940c88bf359432e865f08be126c59a980319fa1aca59ac45f1aca126cce88d3508be359432e86610ec25ab43a68567025a010c59f8d6508be126c32e866108b61d84b5694512c221b3436e84e91786321409299d116ea130432f961911fe4a2459a8d09057202ac97d887b245d2f0e32e865f04de1aca59acb350572342a59ad61b249e11fc6b6445f9aca010c22f98030ec21d3424b96cf0ace04b459a8b3f8cc2198c02880312cb2031c9cb4b359aca117c24b96cf0ec2514432e8663167e08f4092865f1aca58649448b3511fe586cc018c851aca600c63d812501a21974330849708b6130404296c1108a210441c930318fe0b1c05c4b3f9aca117c24b96cf0ec21d342b3812d02623594c01865f2c324a2459a8c851946049406b80350cbe359424b96192512586c32e866108b61304c0180430cc6013c07480310102020c1378b3e96eb037406b8c7c967f23fc41a92fb014e321259ada0f1ad612346b848ff82c2054c66545298af248da22fc1251aca584ca6a8cfd3416117c5e18b350a5232846498ccf11fd14a60928d6508be1b5436e8b3f02c2054c66580510a512cfe0928d6519fa682c22f8bc329aa584c36a86dd19062cfc9a280530a512cfe6b28cfd34162cfc02381252c264c4a59fc039166e31ec0cf8cd2966b049422f8bc31aca33f4d0594d52c2632946c18d0f008e058401c81f110f221f4981883918fe0b1c05d48ff82c200e46554529996e2cd222fcca71aca33f4d0581252c2607b4021804f166a01e4294845f24ea023c04b99d303660d7c59f4669809a012c68e445f9aca013c59a852908be329c9c887610ec61b343a688230ff26854d0c81470cd2674c0d181188cd31b7432e86cd0cc206ac09688fe88bf3594334845f1686013c33086630086023c01881252c2614a459a807919fa682c3b0876303b6595c08c812b167f0c6c32e8d771a16589c59f4b47b32235b25a1c6d50dba141222fcd650cd21b5436e8505009e359459a99d30cc2197436686dd09d2117c3b09451024a07b466a81b32722206c36f8763102267e2294c125272207b43aa864b0a52340c1b448ff89d2117a294d3911042197c2948c430a52197432f8c391aca013c59a807919fa19a418d9a0b0ed60494b0999831aee35fc6b68d0b1a6a589c0b0803904fa23fa294c12503da192c2f68ca7259e26544168b4716ea359467e804f166a682c09281ed0ec219743a68b430a52159ca28845119aa539c0d983e90fca1dbc5c1452980861b743b086df0ec6197436686630cc2117c29498a9006234344b596e907ce06ac1fa836f0231343632e8b431a1a1f943b68c0a9a1b1d8c3a683e92e3a4c825bacd65009e33f4d0580430ec21d8c32e86cd0cc21d349af83e912d64c84a28836d08be04acc549274968f04940f6864b0bda35949c892cf13324ce467e804f1042010cd0586dd0ec21d8c36686630cc21d345ba8d0d09d262a40188b4702560db40d181db02312d1e5c48773235a56245a34d0d9aca33f4653804f024a4e4441081ed00861d8432e866108be6454a739451025a33540d9927533765f041fe4b7590422dd2681c8112f3133f603f80691669333e0268045193a123c59a4cc182be351265bc48f0a1132ae13e931298f700e401a8c7a990721340924c7f84de4a349a24c77a60a599a5e1c0df2ca92cde01b803919552cd602187610cba1b34330874d2d9e116c2b398a9025a49d2334c04f00861d543b0865d0d9a197c330874d091e4a24af4850308b616642b398a925cd04966b28cf7024a19a40278b37034e06945e18043009e069466a86df0cc6198424b96cf025a2cd25e1c04312d61b7432e86cd0cc213a422f813317864c846ab4bc38d9a1d343fc8d8b16ea311c32f869918852dd632e8c3c966f2cdc02187610e9a159cb6789a533a52cde027804329fa) (ReplayFast.packedGroup 6 0x10c01f966b15822bbc94293b7153214d401f803d0086159427685a10a2218c40f697ef02ee06145198403064a526a6bdcaef008600fcb358d7b1b0364346bc4d7b95de1e4495e8a729adf232c9ad8aef1ade1e443bd8043007e59ac4c1919f14e61c2c400933f1af335e455a85f1156135e62f985f5158935be3bd8043007e59ac4c1919f15de283450c8d658e1647cc6afcd07141d35768db89e29a9f1c2c37695ce9a971e44cb24d458e0600f402191b49a8746dc3f283ef13bd34de25393fa9a634b3c5354d2f8552098cb924d2d9ade46b239ec73d2579349629d803f00861e042b54d21807a010c3818d1f895e13aa68ec6552611341e01f8043267d33e637687e899e31454c784cef87fa06da64fc03f00862bde3a487570ad52bbe541879930412b9e81f97bd1dbd2b5e28a908c95871bec3e884a72fb20accb6d4aafa006417a550c3f723a92a6e6648a62919701cc037807100da290a17ad1fb05e9106637d88ca85f30214067960f2a09006e2f68419193e0204021803f05f2006c557966b0bda2a6cb8791e92a8a14b254dc5ed08322b0c56b85ef26b62b9a00dcc9f01022a6c00d8a4b0bea294a54fc65512b2225c9c6401b8196105c00d85ed326e2bbc23b4a9b81960be420b8c9f010217b40a691db03d2061c01f804303fa59ac54f85f1154115a63b893b485f30be40a684170bda032c0f481fd0bda105c2b480cb0e3e14b495986e52ed115a664f8081082e1c7c065856894570674b8488228ad3624cbb442f9993e020417c85691456105c00d85ed08322bdc54d8a950bea2a3cc9b80cb08ee54dc13186972e4a0bcc9a3829b05520bfc4f489b315e6289a57bc417193e020400d85ed019612bc7978aef84c633ba515c41715162ae4577953704c61a5cb9280cb268e0a6c15482f313da26dc51582ff15e752741f5987495df006c2f684af1e5d15a664f8081082e17b4678856885f3327c04082f90bda5b642b4c01b1e5e1b443bc943885f3105c64f8081003617b420c8cf908ee15a4577871f019663d4b7c82f909460bfc57985f515922b34387978d15a12bce2f685070a222ae455e84450dea1dc4adb8699157d2bbe2f68c9f010233e400d8477326d15a600d84770bda2bcc5778569326e2b5a2b4c7710dea11142f684a70196141c288856915ed33e620b8cf184c6032c677c31b05e533b63d5877d06565ed266bc4452359334e376929a99931dfcc7c4ca98efa0cacc264ca390426722650c053009e1b9436c82fc993f0154029804f0bda1c7cb7c841705f9108e211806306ae23cc2a6951708c91a3614584950d1a1aca64ec48f31b5325e0c7833b2ea1324606a96bc991f054caad4c61866e0462627c7952a5115a634c95b688d31bd4aeb405980b233321cdc37911910c5e69a80d31945016618b845f00b2069467b4059862e117c02c819b19ed016602c845f19ed01663b0876302320e6c18b805901da10e432e86630e9a05cc0d4856b08d203540698d770c8612742e6856f1a6a5cb465a8d5719a6342a234c3a519450e6e6278ca30ec60c5c2348c4f18c206a43a686630cba5cb490080d51aee35fc331865d2e5a1d8407684390e9a15a4b0c924716ea32d407684390cba15441cd8d711a9e341c6af9640873703ec1cd4c6188be01640768cf3195232442a880fb01aa048c67888572c32491c431951519dd313e18b803d0ec21d8c02783a52cae0462234c45f08d2339c6798ca901a6038407d8c9119e213e4677839b8af20e6a234c3170ec21d8c0cd8119074a11a46308ca10af2313a630c56f01aa034c6978d31248e15e46964c4f992e3274690964488d334d40698c8f01f60e6c65043a5807a198c3309444873701740768551122d0c5e64280d91a6a0c5c6b4839a862f0e6c5ba8317194d0e6e18b8c8501b2033c06d845f19e2327c69791f91a3e35d466487550ec21d8c0e38d5d074207241bf8d790b3215dc5d74317990a036406780db0dba313c64f8d2f074a581c1cd8293062d0e6e3aa87630e9a0e943ad865f09264e7c2b78c8501b6313cb038d7901b234bc0678c9f23f2347c66484691a860e6c1bc80db08be33c40678c9f00b21d540e381bb027e3574c0f8cd710ca0da408180872a0621c42f8965b02f90e9664280cf01b6313c64f845f19e21b5436e83a4989f313c64280d91a69313e64280cf019a313c63084f9194531866768c6123f2328a676cb750eaa1d343e380ed08721b743668d1c98c30a4c36a86dd0dbe0c64b2198f4989f321406c80cf08be324467384fd09f2117c5ba91f92bfa33ec6778cbd01da10e43aa87610cba197c67c859f0af63184cee8cec88d3321422f8469189e190c67b4c4f81b6117c67886451af911a63aa876108d2180c2cc4469990a349469b8c4f1afe11a46664c4f81da10e42d6c6dd0d9a13aa234c62101b2033c22f805900ba03b432e865f1a8a32446738cef16ea47e421185792bfa11a46278c6111da111448a85ac9a8b191c6c74d37990a036c6bb4d25990a036c22f924703fa33c2690d619248d3476275967888bf034422f8ca299a70d3ca5d46c18f220c943604cab8a42539a22fc0cb0626117a5bac49f33a1117e06e8d34824b04b42b540ed9aca0494076845f19a62dd222fc125195605640f7887b1aca117caf7854d1956049442c891d29fa64542608cfd2a46))))) (q (q (q (ReplayFast.packedGroup 6 0x5274350835126820d4a4eec8cb0032010c38097ea9377006c02080430e564e3434b97c713ad19ee4d9831511960f7c53986ed0e16010402193690602284c4ef8d432e82262c51789410e025d3433d49b3936626b21efc7690eda1dac1ef8aa4936729cc4fa83011406232c53986ed0e1600f4021929f136626624d3c69729e1232e4fa89a7080e280c9a38a73062a26ec4fa88cb0eda1c2c020804313c626b40c283012e825d4ca788a630da6639a4d3c9bb062a01bc036807100e627ac4d391d507d227743b68a4293bb29cc38597211405269e4f589ff13ba1dbc18a8a730dda010494d9883142e282cbbd89a693ff27ac18a8a730e162a24504876d286927ae51d831500de01b4038807313d6265441693f7148527ae53992650f1e292c95b89bb8036272c18a8a73137627ac51489ff0eda65e24f5c405062a01bc036807100e6290c539870b0eda50d450149dd862a29cc4ee89eb141b1db4c4149bb94e61bb450989bb080a28624ddc9bb062a28a49fb898323c62834509ca730dda32a41f48a2113d3101450949bb94e61bb4513840514265cf41f48ca913d126d628a9180862b0c5401f80430aca16849ad8a730ef659ac2b5853b1af226d4c978ab519e22ac24dac99b24ce20bcabf8ac4862b4d6c53986ed007e010c18a8a910ef659ac2b58a8b0eca14ecc988a8f132a5744416876f0fd227a41f4984c862b4d6c01f8043062a17b4aa2966b1af10c563bd8043007a13b42888041237229cc376803f2cd626d4c698697062926d64b38965105a467ca1989b4862b010c01f856b0a764d6cb358a73007a13b425784eb0d9601048dc8c9f14360c543b5869914621a3c27a90a4862b01b400d8071062a01044eb89bb060241ca50dc06d14e6006c0388315007a286c51689d713760c047054a2d94e600f4021876b0d32199c5188e2509ea1a3a50dca730fc21fec50d876b0d32199c518868f09ea28b2518cadf157a57445664a2d8086208c8b24a1b94e61c2c56c8ab9159226ec3c782bd235d268e4d1936c94335cf44f14a158f1e17ccae74a13854666c2399c3ef0e65269e50a89a711c22772506ca2113c61014a4c49f58036272a4f8c31f1a3926f63b686f9279e468a4dcd2bd136f4964c4d48e1888a2382335c7790cf918c63c8866a8a9f26644a098d28037006c9a3863115de26b450189b70a9e29ec4dc87913149153e4d6801b0c6201b401e804300e2332453189bd2f5628ec2a78445057a0adc18d8e02937b006c9a38a031542288457789ad31161c2c53949b78ee21db45318cc914f50f7e02080430e0219fa17ac70b0e55006e3188aef00de01b4020804300e201cc4f18775135a0f7c5318cc90ef219f433f86a914f629cc18d86cb0da61ba453583f10e161e3466995cf07fe006c17a43df935a088c1ef8a7b0a9e1c0c4db454f8c6201b4020804300e628ec22290911042296c2968ad714e50f7e4d682230cca19543188aef00de01b4038807307e24d7c4c5898913064ce445a919f07be46b434b854f1406006ca9b8d308a9f1dd43e98791063e220c2a78352936f088c5778d452e56294c52d85f1007a010402184ed09d613c485249b392825dbc39648e1a36e4cbc8d6466b853e6592268c77109a118c631888e1136629ec021803f2cd619ac4de86ed136e4d1c3f483e908164c824f7d53704c61f0c20b94ee936f01c4037806d00e6006c5778983233e29ccc9789b68cd7010c01f966b00e201bc036807300362bbc33589ef259e2af4c978af093df4d1c4ca89ed905a3572335c6fb268e01c4037806d00e6006c57796d92a6e1a5c4f68999132a20b48db89f513e21c2c3b5866b26bd27b64da99ff13ea64bc4f649b595da64bc55c49b391c218c49a3807100de01b4039801b15de27ac55589b5236e262c4c19339233e4b3c55496d92a6e64ac55248e18c6226cc4658655268e2bbc01f80432cd63494690935b11c22a4454589e9151e1dcc4f79931152d27be29a8aef0f1e4d1c4f487d3132e4c1c190981b144d23869ad8d21008600fcb35934700da010403988e1156a27b455f852d0a2a426c11189b691c34d6c6928655268e2bbc47089ef158a1dcc506870b15c5283629a934713de2bbc3c7807100de01b4039801b0fa620044cb93070642606c51648e195de1e3c37a8d2500e201bc03680730036238450688011332250456885150e521a5c34c953715992836577870b15a12386577878f0caa4d1c038806f00da01cc00d87d30a6a129c9b293fb12521c2c387899b100a0ffc4fa8af10ee634bc4708321146126ce6648aef00de01b401f804300e201cc552966b1a4a348455c8acb152a129c9fd870b15d918c631888cb141a2a6c4d94a0d8ef6010c01f966b15de010450a8a0d2372282450c870b1a6e357a4d9c8cb0c6229cc50989b314c5284e577806d00e20c6c53d8a13333a49745104a1395de2654466882d333e46dc4f189b9a6b228824d9caef0e161dec021803f2cd601048dc89b7136634dc68389b8941f0124c79463180de01b403880730c624d6c52146319ade2bbc01f8043119659ac3bd8631141a284c3c785f30ad614bc29d8a0f143235944ca928526ca28246908a1b0ed646aa318ca5b15de010c01f966b0ef636046bd899513364a1441794330c623484692856b14a614bc9b28a3a8c631dec01f804315aa) (ReplayFast.packedGroup 6 0x64b74496b803225aa4d2c01913491f7600c87dca5070064b8f528180325aea8e6c019239949fe00c94be8137006404d527b803264a293ac01930511e1e00c8786a4d30064aec526180324aea925c0192905488600c93d8a4370064bfc521780325f42908c0192dcd470600c91c08a5700642954191803206428fbc01923ed465e00c919682cf00640b3520b80325baa901c0192de1480600c9282a3df00648f751f9803259622f0c0190bc1476600c9430a3ab0064a1751b5803256328d5c0192501466e00c91d8a3330064a3f516580324e628acc019259943c600c939aa17b00649c9509180324e72844c019272d41b600c927aa07f00649ba500f80324c8a4b1c01912c53a0600c92e09c4b00648cc4e1b80324a72700c01924fd37c600c92a29b1300648cd4d83803249d26c0c019242135ee00c920a80630064018408180320202294c1570a5135e670590f9098e43b26b7c15506ad359670d82b92111357e3b098c701d935763ed9854886710d42a584330a09351632a8773063e25c26a1d96f333104ee0aa813a9537013454d4d318faa508a124c37f049133f606b8cfc991f040c6474d2f8fa24a1a433c03910cd0ad635d82b49a4b1dbcc4f420580960812566c76b15991d1e0268746942f186c50b4d218fbe50fa648c04719212f0e24f8bc295e70a7c5794d0d87d6675a683c6fb331d33c625796168327064cc8e4ccf8ee2659a664c6f5322d32a637a97b88bff10042ff4aab87d62aaa64fc6f52f112a965529672990717cca144c778efa480a090c15102412e4623d96ae919712ec4654af18c2a64da577c41529552bb62a1989695c7184ccd54adf8efa606256cc77d288d2b5e3be958e95ab1df4ad243678efa0d9a568c0491f79223637f97ac840b08144464acd8fa25192565c76d29c12b263ea9478958b1e34c354ac1854e5daa55fc70926c52af6b67900e95731df49254ab58efa4802558c77326992aae3b9961e95531f54bdf435780760d5a552c74f2b592a862f891aa953f0064250829525f1048607d81208037131cb7d8845014e0014007801a9537037c6864a9982a203ec2bd84652c612a5e41688cd0642560c35d83c8952b53d49d74a9180321decb7397c1030a571c2ed92a2951f1c0c90b4a7394e606ba545c77724d12a263bb87f895070fe4af94a5b8a72296a53dc5390b6e284a539c065003a02ca535c6cb0da21422531c7490e9e166a52dc05500a216dc3ce859a94a74fbc3de93c08593468cadc92d284930b24139824886d71df41b54a4ba60216c2521c019246a4ad251dc2bb1acd20ae00c969c8e8f12044d6424b809620ac12543d18a661e4438584032ebe1d1cade899525b220242e983d0946700d46414a3181a2333a473c0d118ed119642988e7016e003c2324a2f81f65452516c6670aa22e42414c035019e20a2514c3b729dd289e3cf87ca944314e43ce933a943700643ab87c52dc60a5ca164a1981961c7c20893e8942f006438f87a708ea1a54c7a99a304be4a749cc81490b3d284e3bd85669417035cb504a098906122c8ac4a03806e00d46d549ffa5da0bbc0ca49f5892e15924f6c3ad10d604fa4f5c2cd059642f24f1ce8f1d020b2474d49cb8f3a1deccde49c58de20a7418082be935b00e4a5a436d8efa0cc41b648cb855660c245ec01901024b8c14a87c680e3006407a91ef25c61f1a037c1a703420782021c7192db25dfcb42977a80830064028932a807f0dd4b2640338eda4f3cbb3401b8076131c24193f28033010c4e2803300360064038934704ca232c5398a831396280c3cc8325080200fc1d188bd14d65e6c3df9290807f232c00d89cb138a4d1c501806f008600fc020836507d2662c9a848cb93c62882021c9e3144226b403783ef138a4d1c4f1877d0082010c531867d0d52232c53949e3a6b227124efc3012e8527763b7989a938b00cc4e28a8293af1e6495049d188025cf24e2ca7300de278c4e289f50f321bb41ff973d2b9a28824e3c82d2af527163cc95f12d3e278c037876f0fa259d4c2485ed14e6292c5298a030a6a0c7c3cb989c93771e6440f9360936714d42ee49a9810a4c5a037c06f14f5268eb9c822323c649824cfc5311a39232e00d89cb135a0c0400d89cb14d62884501838785464d22188c8150d961fc2039c773291501be037881b326501be0198a8280db0e1c3b3835526f900f6333906880671f4c4fa871300661ddc539806f007a101c5019347135a0a741808072807b27d4019806f14e61ddc00d806d00e20c6438987fb0fa600f402089ad053a0c040398aa1268e2884501841f31163804836407394b633245318a73003601b40388319008201cc4f1822320f20c44b848a3b0a5a1454838431187d21fbc188406f9992298c539801b00da01c418c806f008601cc9ad972b1042290c51d844521e20c044d643df8eee20843fa4315864253da188ccc9003600f402080430622278c53186f704462a7c6f8906f094613149ab403394f627d44d98033062a0fd46544315919629cc38589ad06021bb401e804309da144439689ed12cd00ce4d9831511960f7c53986ed006627d450989a3135119ee1f689e8806726cc1b8831511960f7c53986ed0e16006c019867b133e27444e383ef053e615c4c589892672226c4a088b5268e271419089bb060e0c244ee89d70446)) (q (ReplayFast.packedGroup 6 0xbc19e4a1182b6058c7a149d580fe01ec2e645ff93aa28442ff8ace960b2c442008b0495fb10142018afca6fb1df419683f72da94dd63b783ed32b54db6a9c921f1a754da625e84bf00614d8e1978238a6c31814326535d8efa0ed43e3535b87f2558a9acc7670ac610e407652698c2a49a29abc79932d54d3603a83be9a770cac1da836a87c31a64a4e418f8676063c1f04b2f969234ec59753498e1a25629a3c533094e1114a43994d2682251431188fd09914d0622293b3290d494e3ea9252a67f01f4a24533b85220a5c1b5532f8ede67ba37cc6f92b524eda548c40d152126de4db9930a6570c8468e4f4184c63d02991d8c90acd4c3615b9309868e2c1a5b5c70f0e162daa982c35d046d4c0624d92f9886211721d4c0fd0751483e9078367065e0992124c2492d054bd601a80d92585130e37789410986255a972c0db2d412a5e1f68a96a5c3206c9d146bd8d7e1af4c3852dbb2fe2d342018b5090975a8c263884aa59b2ffc1808b52a59320849f7527f8cba1de43b352758cde17c4a0552498cde17c4c1f52458be219bc40288071252529290bc2c928324c42907c32b06cd26461398990a33b05bc2b096a4a2d30794a7281e29e831c5cb8c84730196105c17e82ab054e49840188147294d2d9e20294b88d871e4433789290be21f4c29985d70d7e1b0c40494cd132919be2f8899b100a17c44cd88070be2266ccb08791177217c45b3899b0cde6584620878f255e30725b3c5f1133619bccb08c410e261e3c3c88b67169e186c0a5457d8f3615f2337c70f33510d0e32a834f06865e2c3374f25993a59ccc0a85949c6f1b2c4094beb826629ea534c4a7248a4eba130d5f10be209846224a4986560ed41fd839d06ce0a14be942618bda17c42f782609343473cb4a489d812a02ca379c49f0a590986610814b8f521c5cbed99cd08ea527c130828b0296459425d942b0a1e127c07493850101052ea4f99cd0516098423a87a90e2e5f6c93f85953166052c0b58e1b251a143a336c3012f01184e3ea98b68aaf411c31491688a8f0de464744cd8f5a25520c6c54714d206345248a590de629442ab8a79099a28e4538803900765b443ee8a6114821de429c85b7279113362ab8a79094e1be496688f5233e133454087d514e25a7c20a980b2db6287c15189c88aaf29c43368a390c26155c47a8a61233e4fbc40d8a81099b1334967466d94e2268401a80390e066484544881b07d22a0426692cf1332265499c889b250a19b4530889d148214cc2eb86c70d722faa379c18d237e2922266c5f1237e29420c6ca59031a29842668a3914e2155e33695b50c2513369848a790e066484538881b0cda2a0449e85f32b85063652c818d14f21bfc2668a8110366482266c6ff0ef200d401c870f0aae2904af993ef14e20fa4c98899911f6226c4a086f31472145437784cd0d8e2fae16289aa8de726849d68457095e1ef4c9d91b48c2700d401d92f88aaf17cc2d1853125ea00ec01b85570eea57cc1fd89e0831b296401b86f314a2184c54085f3259e265c4ca8907105a12e471b89a1031a467451c418d8a761be49d787e90ede27840c68a1f07de26aa309cbeb14723c944c486131e81467622b93cb0b8e46d27a0d545148265645384f25806e241c30995451c6f29043b694c097d712e4309930525b62902379ca590de628e49669249276d1bce2f789a1006e1bcc44e8a412982241448392b12339227601a803b006e4eb422b86b10d5e388c79280b102620202379c9a10eda1dbc520927513c1151e44e85470de629043b692e5120e2624c4d8a708de72fac51c8a690de629249df98c314c2278496483f113551bce37989971a0e26ec54046f391d61bcc93b8a6097d7129c97092cd148223d447d85c12562262c5f589e10ede4eba5f5c03728a2630c099852f149215947a085d725122faa379c03900761bcc9074d078e1e47ca3eec76d25ca503cc4d45fb9b9a38dc2bc8e2a8a8f151c8f48a508ab30a3c1df4547913a2904528854713c21564c888a1e8ab31db41f69301116a2624a4945479342485c50f855914921e742a085fb261a151c3ee45598eda00ec01b8559120e262468389aaa5eb570c482527582661df401a803b006e115c8dc856b1b6608cc0578df0a25700ec97a912a913b29a444e8a78928f00d401d84a70dde501c972489d9356208401a803924ea29c452086f1255a4fbc1f48a610cda251c44e82c5053e0fe450f527590425cac3bb8035007226845388a390de24c8c52893ef0fea29841f49487128e227493a82c5053e287a991c6f1006a00e401d87d51952129c6368a6111f223d48f889072db64b9414f8775143e0fdc4f0466d8dd619b298ad8bd2df9255608597769163255445853058eda4c144839980a61300e401d96d0a60b00ec01b8558a60300e401b83ed30e519b601c803b0d3219b297cc51509954bd601a803b006e388c0d58f24a5cf00e401d87730cdd4b9629997c8a5c70d4c9ae82c4a5931bcc9af932f25914b863b685332f92242447d92cd806a00ec37c8c6ca59300e401d920f8ed619ba435c02f0422136422d40038016000c06a945c827705541ba813b10d6483a95dcbcd07da2de295bc6ff0fe21efc9e052b5820605f2951c3792979099e98a8d6680330064133529d8032595a946c01925c934ae00c8d2aa50f) (q (ReplayFast.packedGroup 6 0x15342d98a3103ee40c47898cb782b232da0fbc13b0b6628c40998621067e153432081f6995705742468129286221740029a009463037406c8ddc83ef3c3c0fb815902ba40aa0fbc12910b221ec0fb902c8b6716cc31081330a9a068cad690311e263f745188cab1d3156b6099877d0c82550c46145b3826616cc0db55a98e4e0bfc719913714763f5aa40c1330efa5202ac7cdc11bc2557e2438a0eaa0703a4a555481aa861f2a09dc54d02760cfca94828129dd36ee087814e918719043e548c18e3622722d9c1330efa51340d8876501225b1c2b5413ba90254a439382ff026616ccac788c101b2230cad28f3f02763df2461c133035236ea460c1332a521c9c79c958f2abe06740d485b32a520a04099877d118236fc767808711861d5c3e348c3806a03cc099877d0ad652ac26080a72a02211472a84f903823cd476381552a792306ac780f32abe06740d483fb0b6654a414081330efa208c3cc87cb0b8a29ec3ed9679098257c4c0f861f0386071ccdc805511860554460853d2a065492460c4c10efa04cc6af833f0ece0cc48ac808311820eba461ce412a0236a2460c8c111864c0c97d80b7014e3662aafd58f0b665204a9482810e4e04cc3be833f289a2b5c3ac832b2b4a3c5c79f813b036a36dc15d95051d7e05541d788c325f6392e05280850376392a09dc1332b4a51343b2877d264615ac195875906ca2b5c19f955f01d63b2cad488232a0a3afc08188c902760de420e95991de556a6bd595f32e2d5696a2687650efa04cc991856b0eb203ccb00852d036a06f4b93981f10461f1aac7d48102663b7a9b6ca7b0efa208c3cc87cb0b8e0744a829575301a66b4aa6984326d9002601d83af1186231c472800925855636077852d275a02bc38d94cd042237c40348238ab130cc4099877d0ad6357c26d809d22b155fea2687652ab516cea4095290e4e04cc19f854d0c4216cc78ecf1d1dba3d1c3238f368b670a0424685b29e3b3c7432186451e7d3c7676d86411dc904ee765813b1e39557e0cd96011db5520619f952901ba057c0f7815f05025202aadc1330efa06dcb00856aaa5354a48905545859a22a2a40d48110f954a613f833f0a9a53bca7e55278c4a3d3c4088f50aa4303bc296551791ce394aa82c7cb0b8e16dc0a7550380a61d941b5820f2b32232c6f854f782661df499194f68277040c09d54fd82663d2a7abcdcb1ace3d5aa7bd50928a153d6a938126a9e34b6c5b254ef82b6548409454e39dc6283c7b54b9d8ef219da5cacb951739538607d88c8a9ab1f6c3ec8822a1771b8436b850aa16f4c0cb4a50ada16e42b41408273217542b685b90ad04ee436285bc275050609fc85b54cdaa6602ca72ec16b2501235e72e81ab1c810fcebe683c310be235c1f9546ba8d600c293ac53324e92646017975690970b2c4c8401382a60544769400ba63a15440058013109552fec9f80a49027460471e84c722c51fc640d87770f320c4440d87770f321fc436581cb102552ee13d827f20f137de241801a9acb37dc6b246198e361864c27534985464d2235ec6bd307552e62258030a96b113c33e54ab892e14b2a53c7590ea21f1c35786b10101529602794e7011e380421b8030a9370fbc14f86fb2ff60f22a4ccd451329522e377894111f61324c768728a9072f744a98bbaa8ff1934324947982e203cc41546878e121e5434c87292b961a1a399c29f0e6551968f1919f064a100cadf54498e165122a2ec6fb3365512614f83ef2b814be63ea8515094e1cb44b3928531ae469262cc04f251908ee24c87b30f7608ec3b3855f25f108ae090885d108e222c116822b00b63162a23c2190ecd511624682832d9950fe1088236a8731d443b28562a86b0a0c01b815b2a7949066f082b91ff509a60b58289071e4a0413492412e221a3aa19c48d02c2189491b5431806e58e2a17c6732dde5a22a16c0fb2c3950a62bc80fb122d508e0b985cca8331484304940d8b82192aa05c77b1436284a907d5990516483a33fc65d0cfe5fac015821329c5501e32a83210fae1e4cbc583e0a7bb088c9c6934b290d477e2d199310be6477a9ebc5a3326217ccca750a38e3e648a84bc71f27b931ee2fa91a295ff0c8444193d695fb2bf457f4bc5842e09a2588d39f162211da17cc2b905f12cf67c38fab1f4a3afc06e804d08f631ea59dcd1d12492cce3fd8b3116662cea598cb3d0be217cc5984b3d967a17bc59c4b158f221e343c78bc495ff2bfc58a4f7d9efa36dc06c8efe9efb036c0708dae9cfb3df473e90071f9a425ca7690a2a7d301440298396a7b3576c0f581e501ca02029e7c9310c594f2e38b9384a7930c7c3c8983aa77f014c1458080a76b49b493243d1864a0f429d9d1df32c14ebe0e9850aa73b084c11e49a386420fac4d14b338bea2cca5cdc5270a4a02025cbc6d10d96013c02a850e972b2e5c2f885f317292e5e5cd85f5172d2e765d08b9d0bde2e625d1c7710eea2e8a696c3eb1a592dde3cb93e696e32ddc2018b70928701cc4a191ac9fe30af43338b209fd71e74c924fd79fae3fac3938ff0a73766d4c9853998e1634da9cbc79d305e1f12516c34f14592c162f8933c95ff2bfc2038b0c95fb2bf45825393807600e401a8df2a70b1e6c354988c9a5b0c84c3497390d2e234446787cd267222d41d18d2c9e8700841584b11805a) (ReplayFast.packedGroup 6 0x36fc79082f8842b01440ba849d01de01d61dd808080bb000409d823b06ba04cc19f805d042a0334074852300ea0924165854d1b523594094885d0e8e1594473866519390b2e5018eb51da23b746d58ee31c86012413e82b9091a055c4d442498a9a092419f81590252216443d8215019a07ba124c133027608ec1ae80750002017410a80e911ae0a045998523019a0fec19f854d28a2550c2b2853d0a72580c33282491b7e3d1c7789729006a123415c963a84931df433c86cb10465fc41248e491031092633c82ff09ea204494795ed28b2092203ac3b1042a148c0748075026608ec000805d02760d741fd833f28a2550c2b281af0a7a14e40e78db92c06607c1c7866510464044b4590071ce6412c83286850596223a1d8c3b1042a03342a6833f07190ec610a8075026608ec000805d07f604cc0d781d11c2a208c7a64215842a04cc4fa421582760004099823b00ba0ec41aa835d07ea0fec3be833f0a9a14b425785671abe550c2b281af0eba136c56a82151b323594094885d1b52416c7b690071bde0364b374da99bda03646d64d99867e15342d9c0dd071914a67e1896f231215e48bb42158a72550c29684af09823b9406e85b3009e025c27f85291be208540e9824895ab208c38d83bb077a1b9c04e808130423d0a2d9cdbf2a0239521d8c13313ea05a4099877d0082159c1d881af0a7236ea02ed6010ac900062e0800080b7034c06c8d9c8003149429085273186188409d823b06aa0d74099877d067e1534aa194510aca14f429f845b0cca19e436586d10da63adc2d981af0a52000401b8b3711ce016c02e48e79aca04a442e888b1b5a0a044738a0f091a379c030900091cf37047ac82b9045900060008a031da23ad476e8dab1dc609f415c822d009212340ab80d929a514a629e804f012e13f427c8df10d1e3cbc10d945907663602000cb3301ba188429484f511ae0a044738049000239346cc8e51091a00d42bb923680030a0406e800091cf2ccc7608da91c8207c42468035008e4b1246bc0dd1b7a3bbc7298ad510a70ae4b2f45b38276630c293852528a214fc75b823b06ba1df409985650a4214f422d86790da21b2c33295430c420fa419f854d034602cca738027010616cc59b8d650252215c42e93031116214c14088d701a60c241168e6491af02dc7368e572cde3992429cfc71ce2034ca6c45b38c4216cc7728eb51d923b74771863b0206123499285771dc116ce29285270c42037459985b32d160a246c083b304ca0b1c75e88d71b6a214c05c8e4d2cde391246bc8d711ce3aca75ed5171d9916ce287863b0b653ade0b49030997715343e087b31d8e3cd465d855f02a60d5c7944db994f636ea124cb331d863c7c1248ef49b5b40147b58ded04f20ae4a888a0e8e8f359401b8281045641147968f628a531884288903b05022bf476c85290c763b1c7a38f3521a23bc2294cb3315fa0a043a380490a5236e497a8db48a5301246d680350a5248dc2bb8f308e8f3adc75e87471b6b21fc0f84dad9b5a36d46d490d1807214a282cc481141d3c7671a8e291b9611fc5074ed98c42280c78e8eb51db214a60248528a0773b8c7628f451b7a3ccc77780dd1666012401a847f0af209e491b4dd3a076374a818c0410762053a7eecb2106022d727b3c03b2d6d374e5078f6c80bb017402b8dd29e5b12345074e4981ba392414080011c8236647268e51009200d479640019666000451b4f4fa40600c4107920480032ccc00080851d9e12346dc4f2d8aee50ca767c04728bd39267a78ec51e8a15dca938c169c2b1c6c0e791932d3e36ea6e9cd650252217496192f501a636726b2c15d02a23d9a51bca37016d2cce0a981611d812bf624684811e592b5672980851b7928ae90a9059209211fca7145b39d9e3b1c7a38f3529da395211dc13b02661df46af85b301e628ac6818dd315aa127429693ad14f603cc24e81b505fe14b40de81bf28ee05c46c09841030e06ec0c284af292a0eec0409281172e143c27586d70476685c6b28b3315fa454a56ac13301e605c4a2885650eca125c56a94aa9ba704cc09d85b314561df43218da1aa861f12681c0f302e204cc3be8d03093a190c2969601275a15ac3b292050f120a3c01095089a0704cca2885650eca125c902828f1463005cb634a2b81e604cc3be864714625804a5581b5145606f40df871b25d928c63e085648b6704ec09981b701de16cc24e81751462556c296876515ab4eb49028789051e00840404a318b8216ce09981b703620244b63856483ef1f6c56a96b5029d04ee09d95290e4e07dc88c422b809a340a0fbc13b224608ac07981f7027604cc2a694812cf21304bd585b30352208c30f87992cea070c0e38a311ba6034c06c8da09ba7374ca808e949ba706a46e98dc51b42022ca964db1963e0c045ad4a319b62540472445b3845607dcad2422b8276448c0fb957f07f604cc09d95292902208c24e85b3035e28c453d85c705020cfc2a68f0f1c2a40ac7ee832b06b236ec7fb8f5d0572283c350822a9fbb1df46af88230fb61e6408b854d1fb940ae2a6838d82b20e340944fdd8abe4db474cd0272abe3d7259bc159025248cc59b45b38fb61df40998d5f2c0215ac3b2958d06d507de0fb81fd026654a4393813b1e1a188419f854d2052434465b41f783fa188409d8133067e)))) (q (q (ReplayFast.packedGroup 6 0x17ec2bc86848e8f5eacaf997068d0b04cc7958823076a605c8ff8c1b0d0a3bca2fdc6210c7e17ec79d45b38e4e00047d8452998025d1c5fd42cb8b6614a4116813b015604cc19f854d036a0d742ff80a90f8203847a582cb10ba211c3a38819141e09e41838fcb1ace37d240cc4890a2638d49728fec8e8f3d5c6e582b91ef517fe3e09450815305c405445b382761f0409d822d0a5253f428180eb035203840b88133067e1534a2895430aca0b2c3b28857240a218c147848f1f7e17fc13987470b6643223a3d64d145e0dc4860923d0d1e47fa2ffc0fb0092283cb3f847d22e1123e02a848f010117ee08196248a5302ac000813b02660cfc2a68fe91e7a03f4093885d108e14a471880d91476591c89a82b906ba4272294c33f000204cc79e80ab1fd208b409d81a9226a140c7da81510a52034c18483f31d52071c8a44529800204ec11685031f6a06a407581710f8204cc79e854d28a2550c2b2917b0eca14e49028529141e09cc86285b39b02083c22a87888a5311e423f8d812d1645b2281c7c102e25144054c53f0a7202a2055c13b045a05c400081330a9a06740cd80ab231e1c9c1408f3f1c6644dc06c82bb03723edc50794bf08f21204350808522de01847558055213e03941478080815704ec3e0850301561c9c11681b90336067400081330a9a5144aa185650a7a14fc29c852901a603640dd8da48a530a0419f85290aae548c507885d091a12044238e2d22ce029402a968b01063d3a2abcfaf19563722294c2810a52283c2469131057638b2294cdc905763e72281c0ab05021c9c116813b0372066c0ce800105fe04cc78b8db705761f04099819b1b6e00d475f8f7d1e6e1234b8288451c9502ae09d87c1015508ee289851917f102ae000822d22fe53f40dc819b033a04cc19f854d28a20b2c29e853f10ba211c7df804901f6140c71d80e1297e02ac04185130476283c13990cc8a070384183967f1c6a0aec89d422d800208b48c7872723010ec675f8f230092054c7b3438f8fb655d4406956886ab03dc040422d845a1f0409d42f9851e4812116c38f02760be409981b706ba159400082ff067e15341dd83bd0a060ec4911822d0e4e410c7b28edb28524132116c22d1b5a0d521d8c0dd07621c9c79c81590e8e04a442e8fab22ce59bc849450380aa123c04080c101ed0ec62d98b3706a90e3e17c813328a214e40d7852902750be61c782810e4e0be4000813b02661534a2885650a7a14fc29c83b5077a053c79c83b11eca488c82680fb141e50a448b80d3208615dc735850320a10ec639381b106ba0ef479c83bb05020cfc0ac874702522174480888b0762155c02a848f2512020434080b1015a3274018866504061a94114848d21310ec639383b11e710e3e17c8001027604cc19f854d28a206c429f853906ba5fc41de814f06aa17ec82f4355845a3cf47718ec51e8a3bbc59984890b66012401c827925d10be609981a30122514429e853f047617fc39394510a7204ccaa185652d161a4c000813b067e1534294838f05f2155c3a38f65201a0d548264747806e0a0406e81591a31155e2ab91668bff000411694510a7204ccaa185652d1604ec19f854d0a5228ac7a585fb966e16ce8bf8629230914a60b483b51b750ec619f8b36802305a400842f9966e0be21c7cef31e6e3afc79583558af21a1460d42f99eca410c911904d01f615e498d423b80a63d3a116c0dd01c2414a054c3b5029d00461c7814e800304ec17f833f04760d74000817101e606a40ce8011093a190c3e08d810a5a13041168cdd1a264cdc6468d27010e02a2116c7b3000203cc008849d0c8614b4257813b04764b1c0b88d8107f61f043be81331abe06a41aa83f507d20e8c17f92912a1e52842af84eb076a0eec3699283317228949d08db1342e17fc4d8870b162a46ba008c23b000206740d480f3027605c41ae83fb02660cfc2a694512a86159429e853f0a72125c8188d812d160ec4a5584c10022017441185290492217442382f9050208b410a96a11f9914a61408afd1d8e3d1c7788dbf0092055cd06405db03e187c0e399b8802303cc0b884971b020cfc00882cb10ae218c294805d01a603646d34529838e13f4b3a88230a510ec600081332a861df464d42f981b20c242fd8b1a849304a4090815d1f7508b66e690591c550176165885d1116215c98182490982017422d82790cca08b4b3682b91bf90b2e094812102ba3ee2124c85710ba4c0c423805d042a09e478e4215857202aa02ece7b1f965a0483340119d8a3d146de8eef1dee3ccc0ab80d9057211fc4334001800204cc09d823b00ba1f041248ee506ba0bfc19f854d05f241941408e73200e37bcce280d3010a0294422885b111200440934001826604ec000823b00ba05d424e87c104923b941ae877d0a9a03bcb0082151b0215ac7f987570a7a14e4a9283bb18b239cc0698dd284931534124833f0b650926124813b047601740ba87c106ba04cc16580dd1de239546df808510a50926124813b000208ec02e8175093a0d541ae81330efa0cfc2a680ef2c02357c2968d810ad613043ab853d0a7254942d980dd0a9a0ec41408cba876303747628eef1e4e3ccc0a9827906ad092609d823b00ba1f041ae8133067e153410a82f90b66092217cc17505970eec62c4249835e0bfc0e78ef11caa) (q (ReplayFast.packedGroup 6 0xb5e06182490f7a04cc000933b0597650488440c38492171c3de813314f6000419f854d018609bc145933b052a0cc419590db20463c2485c814f02be04a47c7885f06f254c2061c55704921ef409980010efa0cfc2a682cb0ad61d941b5921f01860c4c86d8f09217209d4a7740c38492171c250855702661df4165856b0eca0daccca802101020334108921f0a7e1acc3de8a7b0a9a1c644f7814f01860bdcb9884e08597092425085570d661a042e385c10f7a08040998a7b0efa357c000833f0a9a156c2d9833106560cbc1ac814f0596099418990b921b6408c78490791f1e09d4126815f0252216444842cb826629ec000877d1abe09242e085c70ab616cc198832b029e0804197875f0942155c3de83fb067e1acc38c82cb089610b421787052aca1b9c16b82e921b63c247c790e706ea52f22d9c7bd2ade0dac69f97312ec616ca339d66d2171155e35882490b8e1ef425081330efa000419f85570ad61d9429e853f06d608cc165c67300620b2c040467380a2014c032831b0bf7436c78490b925463e3a2abc2490b8e1ef40998001089e19cc1b586b10bf6155a338c71f05f917ee032831b2211155e90194a7059702b43384249826651442b2876509364cec1b58673332a0084941813328a21d941b585650ce66654108849b26761acc90f853d2d121d743be95430f9208041fd8a7b1abe092441187150d2a1364257956d035e136cc08861f275d099e0ea81ae849304cc2b294510a7a1d941b594192d110806099877d06ca51343b2832f0ad619cccca40bd8e621ad439740a99d22408c78480d1196d004687b8f091f1e5434885400181520b2c00087c3077a0ed414b801102660cfc2a694510aca29ec29f849b2aa2053c05e836d281659f410080f31b6226d471e8eb11e9a5b04a588248817b0b2c1da80010f8651441de813314f602a42b29551093614f43b287b1052e004417f80bd154a5a24354920507ea07f4b76928903f652ac8fd8229b1ba155a05ec1330aca126ca28853f0eca115c359871904d2502cb3e80f32aa60bdc90f825f18ee380404f8df081530044c8482cb111e00043e1813310b6159424d84390eca562c1de82970d2e02f49d0836d0dda020411483e90d0a3f74aca80a8845306dc90280b1285d02f600882cb111e00043e1813310b6159424d83b50a7e0ef429c814f0ec21d943ae87b1052e0bfc2a6886b06ba08a405e92890d6656543d7871f0bf6648c1338b348f5f52ac06680e909c33d347588e3d2d623f02116c70b31a62c54caa40bd893614f43b282692f2e1ebc0408df12aae02f407b42298eba1d943b087c302661594435835d058e0ed429f83bd0a72053cc84833f0a9a068c2708aa5045a539c33286a925121c7c73e889d012a09e403280cd1be2080c114888511164c0c42e80bb04923952270c49b08ae13843d793e290d7126c09981b7240a19cc9f187890e3221aa447c00105961f0c00888898c121932433c0ef1461216e16580010f865142429c47d28511ebe3b297970f5d206668f852c8f5f1d843ab875d0e3209a46f88095013a06ba2d9c36b0b6650bc274c6cf0dc213a2342d35f0ed65372338c183035d0b2e2a6833f0266004416545fb818603da165d12305963d322d9c7af09424ceca97927f0d65155ec2094e52df9140e032920287e702aca73436d939e0c044d842cb84fe53ba134c7192fb5004600087bf00021ef400842678dca4e3a116c6710e0902660278099042237c2115c76528a102a66d893a10dda1fa44c588fb04562c5c0548b1c84570c049668b5901531454978401180220fec000869705fe04cca2885650eca0dac99d8673243e08e410898b9015104ee0698e6a8227283c7b28f5502b22cf2055c3310eca02bc8ac40a9a7422ae47ee406182661df4a28856b0c825802008c001289a1d943de945080030bfc099833f0a9a04ec00080ab00c23f5c00880a90e4e3cfc71980fd01b2049c42e88472b52591c1ae99b681530cfc71f8f5101b203f4093885d108e591c51d82b921560d748a04011800202ac17f80611fae04ec116817102660cfc2a681a901d602a439382811e7e44dc01b80fd024e217444580111f6e05440898267051e4a048b7822b01a60c241f98eab038e452a133d1371e7e1df49028269213d044e09980610efa3682008c33f0a9a02a4393813300c2000479f80ab05fe3f5c07e812710ba222c11681a9226e03ac09d80510022099c14781c31cba53dca36914b22de1d5c08983c3218e1a4c9ea4267a26e3cfc902836d04ce427a008c13328a2550c2b2853f0a72071400881c12d16141a134c765056e592c9918d81218d099e19782b72c9609a486340a9a31e018628182cb045a04ec055800102660cfc2a681b506ba17fc05487c105021c9c2ab82670b6612343508e2d00c242622d9d52310ba054402492f51c5d099e024828105fe3df47658db71e6e3bb401a848d02ae0ae4133455785023afc6e48f7701b20ae42ab450382761f04099822d0276140c07581a905960a0439380ab02e2000419f854d28a215943b29205051e123c2d985fb006e0544a91885d0d0a44c47f191670456034c18483f31d4a071c8a3468581f60a042468a0f01a650a448b8ea10aee07248b545fb835203ac09994510eca4814147874702e2159424785390a9a3b2c79b8afd1e56) (ReplayFast.packedGroup 6 0xbaa165c0690efa04cc6af8313051a0be43af876506624564901856b296a10bc38282da8187018400980c3015a0b2c2e08133036e00040fb91088597018409981af0186043c05680a90efa0a4c17c875906565412061c13300c202b40098001067e153416586730d0a1cc431080c28e6301dc03f852d09823a44a808e108d0b004c0568061059604cc0d7806901521df4189828705f21d643b28331065e15ac34298c30c6a5a2c38ace1b03291a163af807700d201fc296871f0d0919ce09981b707f606bc03b806900020cfc3209679104613043ed871b0d0a0be412486731cce54046ed42498492399c0678dda8d0b1d94ac442cb826602b400980010d0a1cc2117c22f0e2a0b2a398c07b00ee01a403f877d22121cbe17c875911791a1600985c1026602b413780a900020cfc2a6872f05ae1a14781472f8efa04cc03081b707f6208c00987ad14f602b40548313050e0be438e87650ad65a2cc06881105fa1b94284471581b603546ce42cb9bca033c735422f81ae037c0688da4822f08bc1b540618e5e04cc056806105960be4009800122121c5408b472f826602b403082cb29ce023c08b81a300d21df4397822f07760daa397cdf10ad60464a5c46b3826601a43be87c129aa1eb41b58767045e37c2030c013015a045c03086b30002442438ac5c103ef0fec03d877d0266357c41194d514f65ad40fb814f071e1d9469d828514511ace00080612212004c2e080ad022e068c1fd982310450186056807f002601ec3be807700d204cc17c875900c222f2049c0d1263d0186056828700ee01a409982f9015602cc049831301520a343be807f0eca15acb8b86790d960bf408b83fb00c21acc41188112f251ace05480ad02660be43b28061051a1df403b807f0ad601a405597170cf21b2c00986372f25045e03b80690266080405590bc815b004c05481330002153405681b7035e045c3598715039a5d74281cf09067e43fc8118f8f01be140c0904715aec64422359c04f026606bc05480010a9a1f042e385c5039a316404080cd01ce3c0c359901920423d6c91282e08d670cfc09980010b8a171c0278081019a039c339d02b1e05045e09980ad0002045c884831320c23d34163833f0a9a05640948857260638f4b978eb0871b1e7c9ae41178266000419f854d0ce6045c16b8f03071a4072342d02b0aef40648108f5b05c3122c5074117826602a405681af036e0fec17080130f8229ec2e3877d1abe208c3ed87ad022e15dc189861f04cd19ce09980a9015a06bc0db83fb05c2004c3e08a7b0b8e1df46af88230fb61eb408b857700020cfc2a697631e06607c40885b3019a0e347338ddb2d623d6a2fdce8f2d2a382a2d9d679250266e22bbcdbb06564db2281c85d02b243fc8868e111f1e122c0249555135a0a0c83c835d21b513560af81531d75099e20e81e881873c241339022815b0004054801305c202b449f9108815b1df40998d5f01860fec0d1882314f6171c2e280e3015a608a22dd1050c4e43e2056c7db0b8a171c099877d00a25ad41c781f70102053c29e80ad2a7234ec107803081871f0406143f38af659da170c5c10025038e02780e30101030e09981b10122030a16bd4db29ae3a2a165c04f07e5030e099877d06ca51343b2832f0ad608e49d6844f0a0642f2009c0a9000204cc3be94512a861d9429f85390f961f14bf883bb077a053c06183fb06ba004c41182cb035e0b5c027809703aa37c40e9980d25da553413586db04350b5e099833f000202a4a28853f2a861df43e587c52fe20eec1de8539029e030c1fa835d00260fec41182cb035e1d742b28d5f0a9a0b5c22d84d5299e0b8226ac45b067e3c0c26a80cd02b204a442b930310ba15dc70496951d1915de7c590732cde441a26ac4972956135426d8ad488b7406c7338ddb1da63d6c8109213091a033c50742e184ce3c1c7808daf1d723b9c599848d006a035c02485fa85af04cc00080a92a861df43e587c507760ef4061801307f6208c18981332a866082165c565034619ccc1140138266550c3be87cb07760ef4061835d28a214e429f97f10f8a159419f854d0b660b5c0d782e10c42053c0098f0304ce116c9099020802718840a7863b0026099c80d8f5b203e15dccf640139d72004c16542d78aca0b5c2ab4673809e038ca738451010117ee13e92e88b675d8c2abc6090c951386339907888b7099c9118e671eb6536c50742f9851a0a4c1b5420182660be4a2640c3a8a21d940998565036e06c490282010122030a170c04f03aa192c07484970101099e0ac81292466099a16bc49710cd0b2e7838ee71e0a3c046d78eb91da600e413e848d0aee035c024923684cf07c4124c0d701a2367a061c0c300f2114485e4201826600840328789275a42f2061c53d010237c4058823308b502a600080c30f7e0a5c16580c30f7e00048848313018600043df91090266030c3e194510eca1d742b2877d1abe21acb1081af02ee0a5c18d80652ec6153419f80010f7e0ef4ac5849b14f60fd4054835d0a5e1ec40c18df12f2e0a9c994939f043656541709923094666fc5958b1f17aa308c618829f1b1a1c2492940a98c4219343298d6910ce099c05440c3826629ec000833f0a9a080412487bd0b8e030c16b833106560d640a784e105160a542fd44e1b282436c78494bb29dd))) (q (ReplayFast.packedGroup 6 0x283c3428f8282cf08f411b93ad0cea01dc46040c3800248942a69685047a059c9d694e701851cc6b0086392136123e79c827b0a9a123a397d2251db6123c7ff4685869253ba31cc54d0c72037c34290a70e4e122c1418ee7141e3dba342c54d0d0a15347a586b384f6123a342c0df0e4e122c7c5827b141e3c0a31cd2250c723fd439390048c73153480e8727091e3b8a061d4d701861c9ca7142f981da06dc17c81ae8bff1eb401345bf868e2e0c333915a8a7f0d1c5c144e18072199c24388da89b7062c018448f869a53ba22ac82926065cba228d219141e3d9217cc55f07b20ff2175c04b008e3962170c3472d890b2e165907f04fa4482165c27b0506429a115d4f3051a5ebc11b420180a60a1c04041ff8072517a0b3c5112432122c23e968b209104a61a4834d1ff1049e7cb8349069a3dca075c0fd2cfd039642288dd0891035601b963681873b4c804902104ee15da055c15b02b205447ae40139dfe43f487590d500263e1a054c0ab1dfd004677f8f071b5e3be40088efc813300dc2458a0f18ea3dfa02ec26f215a00fe0298080802f43f424390ea80270a0caaf401182be0a0c243801a8003004c0fe877d0266030c0548013002e039401f805d28a214e42b2849709f214fc3b2875d1abe00042a694ab09b613f4b3d809906d635a475b801080bb04cc2b28647295603ac02e40c3807e004c00b80e5009e02a400081330a9a05cc321849d251a14b40e481c703825eac27c80c705960044056c82300c31e64c0f403f81521df4099803f2a861f1400981fd026600fcaa185650026005c072804f015252040b881c703760eec040845129ce06d41fd981f104500fe009801701ca013c0b9803f0b8a020201fc01300c21914000803f22110186030826f002600fc00b80a9000204cc2a681bb038206d40568f091c2243fc8868f8f01b60b82056c0c705d502ae86a8f87254642ba01fc013002e0394054813306260c6c22a83fb01920b2a00bc017002604cc0569941007e02ac0b38497093a1592055c0a9000204cc3be80ab2a86030c64d81330aca125c07980a900020cfc2a6852d098201747488f092d8252c409440c38002030c3238e10818704cc2b2849701e602a4000852d1c220176bd581332a861594a40882302e2123c02e40ab81e60cfc0b98643093a14b404084c100a602aca808e471d22396c73f87c1040102ae6d78e111b8637e43e092a31bfd00fe00980ad3282005c0008133015606d401f8e0b1e0600040dc833f0a9a04a442b930301a900fe0098133002e02ac0da81b90002004c0569941026602a400b80ab036a030c19f854d037a3c0c01f87c1221100fe0ff812710ae396c7418e8710c600fa093c12703fd030e2a68e0f1c2206e406182830f8237fa055c013033a02b4ca08017000204cc19f854d015615940fc81fb091e0be411581c50a0d08ae09980011e06000419f854d04563a347458e5b10a63a22115c1270253548c094815d1f1102ae0ce80a9000204cc19f854d02e607ec17c80ab045617140288080815706740008133067e1534055422b800204cc19f854d0f821714040805304550be66e88d9f1b5e381c07e808b29ea5cd2056c01303fa004c00b80ad05f201dc03f80010a5a10be2608e0b2a023a3a17cc07700d201fc099831305f211543b28331033a5144321852d11964562056c017002602a409980010a9a02b40da81b9085d1156146829306c910be137833f07760d941468285018608ae78181ff024e39fc72d8201a5463a0a0ffd5230252056c7c04127a16e215a056c0ad024d07de3be83bb0f95030e0618dae824f02a4075c3bb290102b600981fd000202b4884807b00ee01a403f81330efa1cba056c013033a0fec00b80a9000204cc41187ad004e07dc781826f067e153405680fd024e215c98180c301ab5a5474740c39b3e383c7038dc301aa0b82056ce631faa3d4c7e88dd1019e0b82013d8210625005e00981a90152005c68195a5289a190c1154017802603ac0d4813300c2005cbd587470166481400e876529ed005e030801301d606a40548133004e07fc05694510aca1d9400b40ad802607fcca080eb000204cc2a686450c7216fc940808100a20042013c01300c265040cd80a9000204cc19f854d004e02ae7eb8f0901fa049c42b930321fe5cdc748402781d606a4099877d10461e6405594510aca1f2c3b28171002f005c22a8451004e1e2200bc081002e008405993ad0f1102ae07581730f821714b3e8365002e008405993ad0471018600980eb033606a4054800102661df419f854d00fe01a41008765015615acb8b8665046a0d9414482930bfe3f5c78480fd024e217444584e0802702a40008133067e153400980ad00c206dc0d783fb0186025c0e682cb085e13f434286210c821acc27c8f0302b204a442b88630e62035c65b47319b863834702857b28591ace00090228d0b04cc0d784fd036e09bc03b807f0152000419f854d0a5a130427f84f90d0a43dc70890231e123424886468587f6208c339c1d325d910be00985c1085d140e28180d701be381a281cddb01b64062217c0a9015a04cc03081b707f6030c0d780970596004c0e680010a9a140c175c3fb059601a43be81331abe208c3e094d50d661d94198832b065e0d648ac92030ad60a64a5a842f085a1c14c0b826d0e3a) (q (ReplayFast.packedGroup 6 0x6c7c2403d8012206c3d687db000210e42b082f8801317fc3d687c10b8a17043de877b0fb600042a6803d0aba1584096819f0356002409390d70f120d2ca9084d709be13049d680af07b6030c38d80dd0fb6044c6a48f9906f63f6a089c0dd05020ec40a98f7102263e421edc71b01ba1f6c0768fd91f260dee3b386e70432323c1b895cd06790d2e06e91111f2a447401d804902a60a04b5b41278ef61ef42e085b70b8a1f043d685ff007a15742b0812d033e06ac00487db0002049c1a5837b084a0374a9083db0076109c6b084870ece3ed47f482130a8e08dc14290c4884f037413f815f29ce5a14b5c82eb28bd0f6e0768fa51fc21d9c2a38213217e0a1411b437b81ba09fc0af877b0a9a5c2c21384c106f60d5c1d88451261a42741ed909488a344d489783db89ea13e40f1437b81ba1f6c076837b0ece135c26f871b0dce0864228930d1f923dd4647837106ea0cf41ed908a88a308647cd8fdf191e0dc41ba833d07b6449a213d52122fe109c84685bf2251109e01d8487084e16fcb5c8f76884f5ae47ce437ba11a4c34894434b8ef61f6c000834b06f610969d680af01850dee3ed96852f360dec209d39d047a0e6e331876686f7539c288927f0cee084c36586d1046e01dc0598509005211da1a5c72701ba09fc1cd803b09060d2c986837a8737423c986912c86f75ae47bd434bad723e7a093c77b0f7a17042e287c10f5a171c2ff803d0aba1584096819f0356002400081270fb61decc1183a50ece4e749d694e685c309bcaf190ac82cf120c24590ee824f00042a6970b03fe049c88381ff0fb6059c68090711ede41bc3b395210076121cb5c871b01a254cc73a821909f252920b3c1ff02be1f6c876866705c2059c26095210b7e437a170c05901a22e0c3b3834721be3a1462c84f90532085ca5241ff84f60a0c83b4127a20e037c0af848b024e00ec0ff866702ce145415bcadb262507feb5c8f6e82cf199c270804913e60d1c7c1412782be3e14837804903fd00263ed8001244a00243989029202640bc8138ce9204a03bc3b3852d275a4e747fb81138cce026615b8b2080131f6c000854d203a017404c80ef0a5a13049d680af0e360024061d373273a360c3b34009801240dc98690048013044c01d80ef0e4a1c8c0618487024e33847ac8ce319be3fe43b394cd0092055418e829b27e648ec0048427084a0dec1a595bc824f121c01d930d0cce3d7c224804902aa4fc2089cffb261a40ca061c30920062c8204cc7db2ca63d9482990351f8a1d9c0818099042608dc142839b20190266829903d1ffe5c2c170405d8e4e417a01ec5ff1036171c3d687c10b8a16dc2e087bd0ef61f6c2a681670132030c01e84d500ba3c3477c8f111d7632bc78580ef01ba0a04024856b0a5a1304270958d1dd10176000805d01ba09fc3ed80010a9a15ac6af811301de14b426080af0e365634a668413024e114478d930d1ddd114606e83b1890e04a6b7d9682824f3bac9868f1482270ec479e405d8fb6153477f8f071d723bf465680ef050601242b5852d09824eb4057871b2b1a5334773866709c22e0c06883471c8e3bec02791d907f900f62a680ab00ba00f406e811301de1c6c29680af09821f6c000854d0ad6357cac694cd082604a4093828104f24202093d12101ba121c5078f71024e27942704129a21e41f41a782b7160d044e8888f95223a121c1408a0e807b1f6c2a68f8121a6435486c8d292a46121c077885d0ad614b447484c10892563401e405d800201742a6827f29de0d2435980dd0fb615ac6af811301de14b4057871b2b1a53342098f73210e557c84141138a7a153435980dd04fe000434281a302525a14a92811322fe121c8ad41299eee4274aaf908c80bb1f6c2a6856b1abe04a4077958d08a2017435994ef069241aa228d5cd07f904a62a68f8700260b5c24780e320e2542c1428379215d030e3e0902d0132059c2ff881b0f8217142e087bd0ef61f6c000856b1abe030c7698edb01de14b4057871b2b1a53347688413261a3b5a061c0c3244a1f6c2a6856b1abe157c094958d08a104a691287db0a9a1cbc077852d015e1c6ca66812908271d9400081a307fa104c1b691d88abf15ac3b28d5f244a1f6c000854d019a034c18283090d6653bc1a4855f0aee563481a457783462c0420983fc8abf02ac2a6872f1ff63d64732852d01f613e4260953f1ff9030e3ed854d20323d6c81091fd19ce40542969523090e13042b5885d2b1a23a47fa8667089102660b385ff10361eb43e085c50b6e17043de877b0002153404c87310ebe037c05590d70e4e3e64889804901f6120c41d826f04f242b4af190808133030c3a3815f01be00042a6856b0cea1d9429e81a30c725a141fe90ad2a4a104c04c87271b6214548b0835722e5026688380df091602645078859123a3d4a061c0c31da61c9c77140c38ad614f42889219244a153405586390186083ca92855f01c2145c7ad9015202e03eca9f455f8a22538c3938576825304a4a7741678bfe1eb43e085c10f7a1f6c21c960101da157c0b3911921ae1e2639391208ebf3be43938f108e63404c393902e82cf00040b387308d0b1a1413f94ef069244ca342d0fd21be0a0c3424167842610e407687db02cd1d1e7a587271e0519d633a913d069253bc13f91068ceb037c393848b0506) (ReplayFast.packedGroup 6 0x141c249820e87b7316cc048b208763086c70d43a988fa28221bdc74d1abd0d5e7d38fbf0cce3de21a5cfb322363f9c2a390c285d7022c51b41198232360a16dc66126a50b5e20d81e8857b0c241828b0084770ec4869405d80ba4072113c04905d5085610b8030841f1c6c28581678a0e12dc23b413b81be07c443e887f10722a6c504412981ba0b5a093c2db0625002600482d681cb0154283405f82b2135201ec15325fe07ba008c7db101a0f4c3b3400d86ea0ea2004c0e102750016000854d0ef61ef42db85c50f821eb42e385ff001200f400280110036003427680e5024e059c094805f090e11ec70b911707e613e474b4129898215347cb81530251059e9d684c1000215348898e131f26054c10783f302cd083e0a98049249e28cc50782bb1fb23c2c0d0910e824f4eb42608001003615340af812706ae04a4243820f02be13b41f98eaf09f245ca107c15f0fb6372c0f78c890a9a21ec43e8859118a548c1d783ad1b7a0dc41bc83750aba04b46fe8e1f0ece0e2c10b8df5067a0d1c1e98e18824f4eb400081271c46057c1f9916102cf13b434f86a118725e6c1c58b211fba0ae412c8c591ced049e00093ad024e3e9c0af968e824f4e4c0b3818c81cb4eb4260854d00221f6c093902719d237748178e991daa15743b380e5273a3fda072c4870cce039410a4127a75a13042a68011024e0d2c2a68f69007601240aa835727e65bec41a8421001e211447280a7089237b46f186672a4a0e2c6eb412789823d8482081270d3e1a8459092411872059e1c5979a824f05540248de1006a493c9209685024e48ea006c0010f7a1f042ff803d000a006c2a68009002200340b3401b850209e413f82e12101003640d85c70f5a1f042e285b70b821ef43bd801b00be0034241848708f645fcb3c807701d2083c70b83f31d2d083e000854d041e0fcc757420f9c52369c0f7820f10f221f46fa9303118a1acca6c83af11ae37541a381a11c31083e11b802f041e5492006c05f001a371c7d4872709023e947d184f91cbe011e042932d016d003602f80472cf203a40068e1307e63a4a006c05f001a0fcc74f400d80be389c6d186a103de21e443d930305f6221c05b80bb06e20de400682c7060237ec11395991be5011e1ed804701da017c3ed854d0476457424086a122aa0af41bd855d0ece0fcc74e842500ee109c1b8837906ea42fc8a1821705de0992212c04707e63a7402a8081084a109e1d688c510fa48ba212c37906ea42fc8a1828505de5c2c7ee43f3810a48bc454887b0602581215ed52310b221ecce340479c4e1c9c710401b8002011c01d82bd003659e4074990307e63e5c0008425147a297453e8a4d13ca4cbc52a442582be004c73043f39b8a366c0af8ece80370fcc00d8f990e4e3e5200dc54d02be006c7d843f39b921c9c6e542bd80765ae2023c7db057a0fcc7c98fa902be1c9c7d2967901d2397c023801287e700d4b5c43dba2220ec6393911286f73c8c3938f26857b03b42a68e131b8e389c0aa8049141e1c9c6d98e210aba59e43b3807728be50449c941678a9a002401e8005002217fc3e087bd000248940b382bd0697121c82f42bd80021ef43e08009007a00142a680110bfe48940b387ad0ef61f6c15e8f69244a0d2c0aa902c86971534024801b209e59e407480131cdd0af600081670076153463c8ddd1bda3704393958f009205546f28dab10724b0cb3c855d10a2231c03b80e90ece3674a6c8dcf0342377c91d83af06f20d1c6ec8dd7042e08da0b3cde11ec2410481381550e4e40f4b3c80e91cd2021405b8851109e231497d80a524820eb4b42812786f2402a009c085006a20e422a884506020292008c0cd01ba038406980d91b3a37846e08de52cf2130427e84f91bd60fcc6f14005807a00242ff85c70f5a1f042db87bd0ef60004008855d024e4eb40b390d709da4eb4260881b0ef61f6c000854d02260d2c00280c3248e1d9c9ce837b090e383c7c690770026068487182bd2611004e70781b31faa004c1fe437b9c063e14877906f0d422c8415e90dd03420ff47e780138782021c0818a0b29fe05f2002c7db0696057c009803b2df6211417c8049000a029c6e1401381da380c7c287670092004c92781a121ba4e7415e906e869740547ad902119ce01240aa84e10ece4e747fa416789da1f6c02c82490ece316427984ff09fa13e49769817273a0a6410b89ff072209b2093c5ff0f82435c2e085c50bfe0024093803d0f821ef40008113203a059c8768487220d059e7c5804902ce00ec17cc15f28bd059e024815f1c0600d4a2f401782ce005a009ce0314663f3a008c03d001217fc40d87c10f7a000400884c109da06dc0d7837b05f23be47c090d9069609f400942f98a9a044c17c815f1e06153401b834b1b863e347c28cfd090e5bec41a88452ab90d2e2a68a0f018613e41a5437b89da092427f84fd25da0f5c1fe4011807a00242ff87c10b8a17043de80010a9a049c0088ef921a63e0486c80ab2a46121c024885d141e26b4009c2e120d100462e085c50bfe0024093803d0f821ef4000854d02260be40af8011002659e40748f8b1e060d2ea918857260617ea061c0c321de11ec87a40c3890e120487440118a22059c0088a0f0186370a17cced3202a3d6caaf9020824f0334296850282270b840ff40c3941e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c5638f96f90e2a085c17b439383ce078c1c9841e884303cc0d484209117057c0a98f9687e7016c75691051c72447c82e815f07e52216b9394e684db5664136832f06cd0de6d0b8a85002e517a113cb1716362c7c9db8b1c8027089c1bc8e6f20be004c823486ba6d258f2433cbfb0d322ff2431c4210da6213a235c41f08d60ac242fd4a323b25d4a114c39d0452107a009c4810025216e01b9366842b0154a8784730429212e0799678901b30dc58f8bd5314e2eca3fbd5810e591cc637586f1164112ce3fa87f70e9238da016c4b30e625ddc016845c88c3016c884846120c1202ea7391d70165092632799c11b61016e02d824886f337746ce8dc106f23762230c4611f811ebe0ac815f1e251d7ea1f86e68ceb4c8433a8b8889bb2c045938b132e7a2c1a219c4dd0a2a10ca036c06d0f8d15de03b83be891f0ebc398875e827704ec9898577091d1d7e27681b308ba12cc01697768e631de438095190216553c3e34125824a5c32348cd4d215119ce3e183648c8b12bcb7e41298e9a1d8c3b0909080b7037402d40098252002231cc0d3109517ee01d80392119174658f83f11701151ea808e3c87230e44281c33d04320bda26fc069117913765bc8bfb179a61a458b446182a638f41f98eb088b305bc22c8461284e00b493f835b026912ce3be835f0f8d10ce6178b81163e61a45ea436586ca46021eec77707970fec4aa4365a2121c9c8c7434b893a14b2198d09b0a8e3ce2073c0e711790bbe81f92610f8e4efc1ce420f841e64ca054c5030151099639889e31016439211dc7650739083e002820f02de10cc107816f000a08ec0848135030e187c38d867304c9083e00283310476187caf8871b0fb601841778185101a074c0d184b526f6147cbc884dd09be66e44ea87bd0f82491c3db86772a920d941ee8691041d0cc640f91e685df018420e823b03a620341ff8187030606140c08005103617ecaf881770c3e1c6c0db83e907fa1df4132849d0c821e848f387bd0f8214b425799b923820d2c18e920308e618e2132c77d0e36141c285841b00aa10d4905920884770f2c30f871b0fb600142fd881b0476531c077849d0c8214b43d087c1015a173405784df0f5a1edc20a841d02d605bc3d781e3023206c43b2967b07fa66141b5423b8796001430f871b05de539c2579775047605bc40f85cc8477187c1e580050fb657c438d82ef29ce12bc282823b02d617440a7423b903e0f2c002881b0bf606c430f81e5082a0ff43be833f101a0ffc1f4871b05de539c25797750a0a032c18984b3018e013caf887db13aa1ef43e0805f06960c743b2832f0662480c3d782650f0e10b423986e900ba1d7c15e823a85df17ec30f87db03c60bbc28385d1aa365ad21e5c00510b605bc1e58433893a19042e643cbabe2216c0b2800510361914c2981b30c3e1c6c3ed81e303ca013c063880d082a0ff43be812b06b6360c219876686971f6c1b598ff273d08ee85683cb047602a41a58db12742670c7ee85ef0ba22b345d787951835216e32281ae90a713b4aa984af09322af421685048f5f078c02780c702321d9cb7a86e68c8b00142fdc6450c3e508c8f387ad0bf5116e1ad876687530ea422d475f9e061ebc7c544b5812202ca1d7d5ef09c500a62768029096a510a11dc1ef10fa231443f83af0ebe08ecb5480072d79213e25a809e8f6345847df91211ade45ca177c1e30f62079a07bd3bf05de03da414c0491f59138e36686dd09c50d961b2921c8b7f3804a5c85be9023577c0c7946a86cb4d8c1b2480b859e42ca08cc7630ec204620b2c10702c91ec60b595748f5f435c95190b28f4301ac03385cc86f30de44254577827615dc9894431893210c4b8646398c720f2a1d4c0dd0f120ea42bb917e8f130634a2f4113884213b200dc113003641a413e90d880bb0174827468797b22f7468d8bd687971e244a489670f420f2c96c898f0fd22eec621868718791e865ec8bd70d0e2ea23c4c8cd105a0f2c3f48bdc8bd71e243b186d50bd60f5c97647898fb61d9c00883d92ee64bb23a3c71b2ae6652a398c9eb13c51cbeb0399da8e4b1a645db469f82be48e223bc2871789017e02f84768d0b0fc458b4675a6420fac593455d975614545d9442586022c3a002c61f00090496209969124fd001600281fb0c8a1f6c000877b0f7a16dc2e287ad0fe2603438d96752b9a57c40e381bd041e197c3d0979b2506566412a83fd024a59e421281b52a9202bc15844258aba04b42124125b02e1e8438d850b26f612ec6c48e1b193a37c4092420f8fb62c4410799b92cf118e637686eb187917fe5ec869917ad17ee03f806b24f6071cb3a45bf806237c421b4577890e12048aa4005800a202c408981e872b0e5410b826c8abf671c919891c8a8f0d3488c45039dfe43541a6907089ff1bb43788b2c800b1eb40029674871f300428a8c34800b13fc2db877b000a05ac1c795750ec2049227fc81b0b6e17043bd800502d610e4076838f015913863b79998884f057c96043a98752109c09d44d58dfe5d5a228c037007600d46d9439b846e547c1cd444988a21122247d16d08f64572006c27f001911de0558eb502aa3b5222ac26f04d642b2089c01b0225114606e85028893140c07080d91bc9109e06f862715a2517a212d79b24120e4610b83910679108624e88188837) (ReplayFast.packedGroup 6 0x94c55783570f62222c02486a10f11030e80e8e0b21e6030c87680d71116013421142538fd21db4c30423b90461f6cc118051020e48fc2c4908908b5085e2db81d58fb21e741ee8113abde16b2006c5b70019025e30d85070b22078a006c1d50182013c0898097002616ec2de8081035e071c0e0800d06c90756089861b012e15bc283859104210036148800c8227025c009849d0c36085caed81af02e603cc040834b0f3a07540e080c709f2017c2cf81130e9e1d948b286d30f8e4efc148821a842f004c0ea81c7035d075604b8013035e03cc109834a80bf1e7402f87c70d624c041294097802646ec13581730f6e1ef430d949f012e214c10b969f015a1fbc2dd87ad0476070406593d9058e57740ea8d7923760754433910683ab239c0ea423b8c36141c2c881ea842f09ac04b94d50c36214c3db80130ade071c0e1850700aa161c2c796a721220f4c10b8823101e142c90583fc842f071c283805529aa1edc0e1909107a654741ff881b14a6085c20981d3047635e4474423b8e4e10ca0e9c33103a5085ec25920b2566107a04bc61b04d61ef43db801301e61eb410b804f038e070406384f9015a04642cf87d90fde025c132421784d605cc24e87ad01e6212c30d87bd0f6e004c10b87db303e203c95087f10b6666e40e180690b0e11c4848823b10c60a6690183fc847757a4b86823507f9085e135849d0f5a03cc30d87bd0f6e004c1f488230d4a1f643f782652d9e08ecaed81eb029a16240a482170ecd08ee24e8823151603cc13287d90f5a212c25784c10a221ef430d81ed237616842b783ff038608ec03482990b0e11c427b9091157a0a6c47482d723b620343198933126223348cf94f917be49145e942d7b42e239c9d98db08533167c0ca87650862107cb42839c842f208c35287ef151616ecb48833d2506085c14c42c7a84e5a9c2cf426b802606ba0ead17d220a1c9c8c541d39e7267b47d841cd89325b2a0ddc4f92cf6167c1ea876508d5011e0f0858d03cd004e0d181a10b6e004a01ec7493059004e02380c10376004c0e981cd0ade07541a5906122463f048a8844900790756009804703aa0734060804f10a613e4429849d030a16f43ce80810b3e1d3c3b287c726762302132c49d0a5a1c0c40c4253abd2167a023c19d008d084671e8f4d1d6208447e040478346004c0d0805b20c23ac471e87af008d084e26084d8842326844b7405f8f3a1d3c8d0859e802716dc00981d32d3e017a04bc43122ca0844b3d405f90461fbc3ec87ad0b7a1ef42dd87b7002607340dd81a100be074c0ea804f0346061404b844901960304429808104de084c3b28587284e496c228805d03de0de443e92db11b5084e0e681d50b3e11c41094097809e4a740c28097039a075407488192cf6032c13282b1042210c201ec3750079004e0ce801283af141ca8e9354802706840c3879d04a6004c0eb85070b0e11c42de94d50f6e075c283805509261ef40d1821306a9006e170801a84cb2fbc2cf8081085a084a129c013264e043e30d8506802716dc08781cf07ae186c3db87bd0f5a004c034825308e2161c27b83910fb6084e034818103064a740188767042e084c14c4253893a01dc29684af3372094c365850e80271eb43db810f039e0f5c30d849d047614b4032801308e2161c27b839110361f6c0c08183253a00c41ec87668027127430d810f07ae073c11d852d019a0194a9087bd293e1eb402f83ff06b205dc2b783e90b3e1d942a2942704ca1fec20e82d710361d1c22a826b0da2128c1d888c7173a087462a801311ae0fcc0f7868710f20dcc151945b064a24b4b1688d10bf2303461c8aa917f9099624e852d019a54843de81cf118e09941b8841711ce235c82e426584fe03341eb841f058e0e5211dc7ad0b7a127429184af0b664a0404081950b3e014c11d841e821f186c24e976503d24c9c3db814d0286164c2c487bd293e043c296952100ee033484b826b0f7a1154132839586e606341ca8edf1bd239bc816905f208e5cbc0ad953d10a10e56ce381ef02be3c3a1b9c87910fa4c0c05d8e951c9e3abca1a8ea286b30d640e783d70c3612742b787b70b7a0dcc40d83950a5a16cc034861b3372161c238818103064a740188d5d07b30cbc1fe439581de40747058f8b1d1e3c0cb4a91cf2859094e24e80770a5a12bc034859f032a1d9420f839d050a094c2189165012220621b9c3590f5a1edc0e7861b06e60154238858709ee0e4641187d907ae06040c1929d0d4a47343b38391083d0dce3de87ad0b3e068c24e805b085e509c46e43598c361274bb281e9264e1edc0a681430b2616243de949f021e14b403b909708aa09aca90805b203a435c87290b306e6109a087c10f0a4612bc040850f032a1b5c36a876707b20e5414c83592d2123a67058f8b1d1e3c0cb6092ef12dd239e6d89a170be2670a472c0852a89231e7cb8e951e1e448488a88c7223d23767478f031f16441487980c31531236e8a7953d2289214ea9595410d9e214a46bc27f084d231e2408a9891834f941fe46a587f6208a2a3c4af2f0a1412006cf4d224644247e091511fde003485443b18dca0ec226cc5471d610bc624586a485db10e407682f105da1362454d26524da0bd2448c6610cbe1b7436a994887335a14a088398911f223c06f80dd21f5223e80f80e120a1)) (q (ReplayFast.packedGroup 6 0x39e9e389952489017e8d88b6680531bdc4d14011a67246b2006c011001a0c4c01480cb03a900a6006801133ba017c24e954b09822dd407a80ed08721b348c887c12ec6080440c8421334201a413781a303560464a8d866901da00ec6a38cf71ada362c0af845f0051017e5ba80ed0872322c5ba865d0cbe1d34138805f00aa365c575403dacba30da008c5b7001a0c4c065861b001a004407387bd293e0c4c38f881b0f821f643ce83dd0eee0fec1fc803d07d215bc283850b2fd201542c8858708e25a9c25d97930456473452981d304921454406424990ce0b5a0f5d6c12a0e5cba073c00d00220c4c01e861b25661b44c904097809e039a036d19101e2137cca040138eee0c4c3ec825126524cc4149806c8023003400880cb0625004630d803d021e16440088249033a07aa008c0110346068401e810f0b2200342b782ed0421004601e8097035200f404b81a70c36043c2c8858f0b0e15bc10887b71046203c00887db0025094617282dd0d29049e376927119f104563768832807b003424e80f52a9612bc01e919104020a6438182bd0eee1f641fc83fb270e0c4c6b49763024e5c543ce85b70f7a1c7c17e839700d2094492f82ab22ca1d9c16d833d08ba045421081e0857b1f6418982d905ca1b9a02fc79d0b7a017a01ec00d057a5a7c41182990c360bbc06594af00790bbec2281ea857b0034177919105790bbe00682ed90460b86c05831285af3abca808e3a857b0a6415e42c78dda5b9467c42bd801a1274aa584c1057a071c0d484d8857b003424e954b0c36130401e81e30346136201ec79d01ea1274027803c8533003424e954b095e16442c698f5062500f627c803d117909c624e87550e9a16f400c87c684db1874a12426ba5b6681ca78426581d20d2a126c27d050642b41c5906884934c9c283423b81b637da114c70b1a85086ea2c826c842f156c2184213904247aa0ffc777256d0766378866c83af09c412641d58e5e54720ddc27f03fd04ee3c294b4824b0a3c98241178f3a328a089c61715dd043625b8aec81ef4fa452140d78e1a5e72047c3f5244101c63bf945680bf1274038405d8c366692016c61b23ed00a6240842280270ff428381d70a160154905400d801a1f043e18365002600341af85b72eee043491f87b30052186cb614029802600341af85b7247e069c0d08216802746fc01480130c364e8c02f40298f820032009c00d00261f043e18365001a1f042dd81a904265bca009c013001a1f043394013801a12743e087b30f76004ca9084d72746068c30d804703c616242c8814904a60172009c00d0f8200a402d91511c7a3d34830910900263ac2014c1af001a1f040e7846080270564472400d801a06ac00681a90f3a00a49488029001a004c01685bb0b7a038c83083651e9a448c09287af05221a440f7402d805a004e00991bb0052186c047805f8196017a047c5bb001a186ca908029002646ec0f1859109ae63d402fd18d11ce4422014c00d0b6e06ac006805f29ce1edc3ce800d00be023c027811301ae00a41d780f7095e1864ca595cd0b0e0a646ae405f80be044e006849d2a42135c06b80290352004c2de879d01ee5734c0f8113009e13e404780e303b2167c1fe8765022e4592089c71b3046164428740f78052208a06bc0290c3a208a014c5b71036186c009800d035200a43f687ef0f7a035ca7383fb022603da092c0dd01be43e2089c00d29ce0ebc3ce87d9002616442c381e50ece0f4c965808f009e10b417691cd083d03de2a3879d0b761f641fc80f7029a16240a482db024903de0f2859f0eca10c4b42822881af00a402fc00d035200b2014c00d03520034b00849d2a42135c576861b0fda1fbc3ec8013005201442c985890b22052440d805d008e023c1d28031288e59ea02ec05103b2044c28786d50ecd00a600681ab0c36004c0f181e50196023c02781190fde1f643ce881b037500362db800d034e01746c780290026017402f906108920d94006879d0942099444580d7058e67040f8887b25f638f47f788132d41035e3ce85851b22035a02ec00d034e00343de802901ee017c02e84492c520fa4a6a88230f6e16ec3ce861d099a11641b1835b22560b2c6ae85890b0e605c09d816f809a20a209dc88b075204ea07bc79d01ee0034cf287d907b903de3f6800d0f7a017c3ce962901871f641e5402d8026025a014c05f001a05bc00984ed2aa613a424c85612d9e00a43ce81a70186013c0ea802d0f72035c4aa87650b1216148b2836303ca086c07b82492211075624c85612d9e1ef43db84cd06c60d6c35284311ab9030e27684990ac213a4b67879d034e075406181e30b0a035c24787b70475035e3dc80d680bf0034009849d00be5bcc1a5806501d2186c0f18107211216dc06142538dae1b84287411387a61c541c940c38b2648fc3be83fb0476099202fc5b7001a004c24e816f0f3a044c0d380c304ca094c02780c109e613e462c861b2746032c063805f0b3e0794576874f0eba0bbc4aa83f5083d099691f85890efa0d6c6c8876684a7004c00681a7042f186c0f140d7aade0d6c4aa40c3801a05bc0098217093a1e743db87bd034e08ec62c826f293e031c065861b09f2013c260811b0b420fa441180ad0fb607642cf852f0ec215142a184cd23825e0c1b193930e62030c9d082bd1fba) (q (ReplayFast.packedGroup 6 0x1c0c17743d38e1649f21d7c70b23ba177a177cc1718462f5461b8c2f163e2fe461984a70caa0a7c9214191a40201e400795f305de2a243818c1717aa30dc6198c2f18122fe458f85310f1e1c2c3b88445072a2e041d7926510020ffc01e84050bda54e45ad825d03210ebe3b886550fae26644cb9339260e4b4c19286972fe22eca1cac6550fae0c84bc591ac85df57cc2b687810da214ec2f481770ace046cac58bd5185e2e045558b1e80f3003c1e98078844f17cccf34079801e089c90082ef2be601e460a8c19072a308203cc00f044e0bbc90095f3030a4df40d881b3247e539c0f185ed00f230fc6168c031652304cca88b8a80f306cca7391d107fe4df4af987d90fa61e3c4028997132a244494283a915121b2c36886d300f214241f28463063a47941d793b7180d0bbe2b686d30da21b2cb9395f3030a0f940d99439110a3274b00850880f34cfc03c81b3036e062409a407985de5484012807886c72c645908445162d089e007985f044d0af63eb932a844f57cc1138bd317a22f7c1b18bcf0b460f4c15e4363ae4e2f349cc8bda844f089c1b183d38e062a221b1d5f306c6308461f8c2d1806304c2f783cb8b464c421b1d5f306c6305460c839597ea30145828c1c86c717cc1b1829f072a0f1425393fb0e1630ec53a8a7109a2303a1e2cc2927ae301a1cac78f0fae2fdc5f98bfb17fe168c3b883310e1644e41e2987a844f57cc2b697270dd2089c6108c2d180631242f785350a2a47840508001036606dc0bb811b0729089e3c0856d0dd25c9caf983cb07aa089a1b1cb1d07b22c5a113c22718322c6c5be8c1d0446629c8428baf2ba656c451342278f1e0f74113829f07a60fcc5bf8363170d0fce32a878f06421dcc9f38c2914aa29449cd43d3984a30ec2538d552485089e3eb8b07163a089c590832107a50f7651e8a3917f62c5c5bc939b17fd0f2e1ea83ca87b34e645924363894e0d8a1ead451026614f42b2945521790f2e1e58b1b07d62df21e5c3cb0f1e0f541d48b7f17062e1c58389270caa1c2c14f861287ab1f5c19083eb163a089c59083d38a6a2cea1e5cb1707d62de21d8d3d7170d0ebe5f9899f17f50ea65bf93b716f10e5eacf86f280fb0cac1da948d0f3e61da03cc07900fa04d485e4395971630fc5ef8aab1651003ec2f800e87272c641f78bce87232334416949a86f3061cbfa4373878e4c1a03ac3bd00e90da63a787570f890d961b483650c4a189c8bc4369a0ae4174311904e86cb45f4314918286b741848c3862523190d663bd944a801f003c411913f06b24c3c60b8c23186e30d46198b1f325e506c1f8892318122e040bb91d528a10d66830918702c21894314918d230213f475880d1030a28dc0458fee85d7034417541ef96fe0fc458e400f801e2f741ac800f06b630ac60f8675189607bc608882325b90d8e32a86eb248507be09991c702ee525497e86c11775003e1ac81ef10462f7c0078bd283df0d6c1f78b2907de2c74411800f8be24634830918702c218a48c084f509fa45d4758847f01a228dc0f7800f011621e443f892311da1194683846686b30d641adc823227d0d665ea8c3507de2c7a1a6c34d05722c22198c5f106610d5e4cb88b513324ce41118355a35a642c1a943318a661af2177c0ef29990b9623e848322ad0b86076848708f635c216dc7ab24510b665518add088a2a4a124cc0f187611145ff4013802616ec2db96cf0492679400683fb0f7a1d843ce865d0eb61d342098d8b33aa30ea16bc0ed00760164666804902aa040c9e1424985ae0f04009800d04922f9416c88230c1a3652124c2d7002616dc00683e904921b54c134249849234ac18942d780260b5c36e861085af004c00683e905ae0da4411861b31c63652072d2d92da5011e02780e480270034619801307f2011a061c81b2525011e06182e1008d01b62088312808f030c411801305ca10442de879d0b760614ba8875100da025c023401385b60bbc40d80c30f3a16ec189871d277220542c2858b27de004a177c2db001a46fc1f482d78b6e0b5c60742bd97a617c415e42dd894e469a16dc5b7001a303c8df82ef05ca0b6c16e800d07f629dc6148b870eea620404d8bb885df00345ed42ed88062ee216ec82305b90b9618980c285bb46fc0068c290c360b6c2f8918c85b7003462442d98f3a150430788170f6e17aa061c2d901861e74ae642d981864b842db800d181e46fc061800d07d20b5e5f38bdb188e30a43b68533274657c43de8bb92926527c192898928de310215ecbcd26222f5a14cd9af292509c63e9878d27d64b3a073d41d1261030e2db800d07d2030c1fc91bf0491030e06185b7001a039c8df85b7001a303c00683fb189229dc5ed8c2918662c945c38bff0a661bf414f83210eea49242538ac503a6285c620425180863102073d1bf07d2311c6248c0f1852638c4de8bfe818716dc3ce80e70f6e1ef441186a50f82030c1fc91bf0b6e0034607800d189230cc0068c290be22f6c5c3877531022ee40a6861b23163ef47a494e1223d039e2db800d07d24f94073957d0493311c6078c491866317ca498983233e49741248bc7253e2da2124c76d045714cc55087911771039e8df93e50b6e003462384af181e0034614800d0c36312407383ff03a663d4065859105dd039e61985f101cd074e5ed840516c1) (ReplayFast.packedGroup 6 0x94653961110c61d6c23f827a804b120c310875b0cbe198c1d3816d2c6a009425a810919aa08bc23f864b0ca604d43df83b52bca219c9a28c9503c112d600581b3004b0e9c076843909c6120c310865f0cc6067c32586530f7e00941da812b2bca0e946528c95096a219e3028164896b01640f0c83710f900963ad847f02da48fc09a802503c21c7405941e1896a0e24a7381e0896b20dc02c8ca5106621f21d3c3a7001606da1d3c4830c42197c33183a710c6481c02c84b52cc257946528833019112d643183a727222084076843900161884271809084e7016407684391ab232c46828cc51e3209f45074091812212d403289c312d603e424b827290c7002c0d844978ec64814a7443a78f7e194a139c0ed1aa64c7465840c990be03b401d92c32626246c67982732631002e00581a1019109ee91f827a8193002c24b8ca70ca657fc431882110ce0e9cce794ad07fa04ac6c180c92111219e0058497194e192c58595f510ce09ec0838605029d219e3aa87632729125e431800b0ca6208431087bf06be068424b8866906f23fc41b487d81da00ec9898cf690cf0d7c3ad847f247e01640d0963501da10e432e865f0cc60f6c1fe88ff10fa66ecaf2826f10cd21f647f86df0ec60f9c02c94ad071231fc433c833090603b401d931290c706ac005484b90963304679400b89061884005448381da120c2428d748017218c00543bf87ea4a1c0348067077d0f5e3aa8763250e0f5c9b848638c42068c3c4485fac925942005c0ed1afe35dc65a800b190909ce07684391a21035607684391b0a58346be8d3d19720574070827301a9214e9f6847901da10e46c2960d1ae632e4a148cd0873f0a441b342d799c233ac63c8ff119f509ee02c80ed0cbe19846bf8cdb1a16351c666848504f60e7c081886905ae54542b796ab1ad9213e32387c528fe1f22425c16302c233a241bccf302ae32f2419c04b009232fa414d633050209e4b0596611a1d09ce13c827319fd205e38f9314902b01ac032852c83af339465e805901da00ecb0d8837112a57f40eb4813902633a40aa8cbc9027054c0af8cc2902337c42b3480dabc22032407c47b090a35aa1a6c4c7069920363c093ef28051fe6006820e8fdf1e742cb87af0b3201549cb8a1a8fdb3fac4e58a21092a010226dc4db10211eee2038b5485a71c4c169459b8b361ece64e85628f630a0c13e907a8ad714e42b5437582aa0dd23d7c7490e9e16623d4d1791e7215448ad478981da32d466d962f1afd0dd61ba89ec8eff5ec401882312d7d1d7e0a68143077d0a56b108295127d1d2e3d5874a8ea71aa45ce474b829a532492d47478cda2ca2397c4890b611c7603b934c8e2b56c414887010ebd1bce24896f28ae315c4bf946e18c3e02b4a3b46d9818a118236bc2230dee0b12360d2cf18811af6a0e93ce86af1dcc1ab46ad832e102a0a3c14718c1039620280e531c90b1e18082c68c4b189462546ab9882091c5b046a58a6a17bc5644691b38630a2343c40d257119fe4c993a7257919d63068b6488a71de43578452875f14d41d746738a6a14cc60246338c662d4a336cb0f080e2c02334c30116a918ce6018407175518c6050860c8c53195c38886128afb1aa42be461d848e101c3878657063e1e3c30e89712d1a22e42bd83848c4f1e5c4f8462596c6101c5dd44678ef2119a30ec713080e0c7ca3798868c33065c8d591968c231a5c0ec460f86022d5a306c6f106020a7416145f9a91e56142d0981c8b1b1e6c354989084e3195c13845418db21b9420b858d2ee2105cba485408b1b105c2c685408bd70a8c20294fa8bd31e3c2fa93d085df0a9c17745e18efa1782236c71708da1aacbef425b8f361ab412d425984b21ab4bbe45e180ea1f222d9c7a90b65177e48c85b08b6709a47a045938f1e1e4c622459188062ec22c7c7d706421dd4a6f458d84665d222c5c76d0ede2dea2bbc76d0ed62f822a7c7010a9d156e3b78a948a9f115c3c297568a8f265c4ca98391a61124e20683332422124c3cf93708a8312fc25e8ca1006114ee2f683ff257114263b8846888ff1d5423f43dd889e0f72279c79b0ef256aa26fd21110bd13663cb8325260d135e6d88c3280bf101402f8974899b4b644c78cf8893719543b88630891f1d9424744998daa491c287425b84b6543a126cbd5186e10145ad41bb83760934840827921b1125e8c8831307fa52b49ef44938ef6571c199848e849b0a04126448fa3b20f9a240c5e10bd111fe3a687630ec24d6223eda19267e15dc296446baec635a414ac2950f950e4e1c98c1088cf264433f44659b025492230c2ab109d116e3cf83d888b3126c9df4455a27e64f488444519512208a224d0630c46415221bc57308fe16c2219d1871f8215e48ba443181be323a217d685287e5c92216d1052202189480e44238e961d4c3e544218eae158a209c16128bd102ec6f963c87e7153ccb043dd8da65d5a1ecc77d2b450f562a8942887a7125c248843685df097c17b41918da60bda03ccc2f181211145fc400f801e1d3436687f93421003e007807903220bbc60b8c23186e4c3c604878f15121c0c61983d317f10bbe007807903220bbcaf9856d2e4e1ba460b8c23186e30bc58f8bf918661e3c3ea85350caa129c385924323e60a744ca8b5b08160f545d98d4517010bbeaf98a890dd2)))) (q (q (ReplayFast.packedGroup 6 0x198cd0287bf27da31f400c833f06be523c1ae95e501a9006614b87bf00166814366819d034e64841fe809110a5002e0f08019067e002c6c787bd0192014c13d805505c201140288059045d006600c81e10016363c3de80c900a609ec02a8051102653cc08482e104f6204c67481d719c1042602a82e101da00ec022805100b2517a064c1e1003203243b1810933ba0d9a084c0c90d9a2a2400582490242006407684390212127407a8819033e14a2084c01929e603243668a89001609246c787bd03c203b44b581d50366049408494e92eee35046ac8d510f6232042a6815f0475075600c8249001653cc6c787bd03c20a5409683a503a90a5607684391ac200ec91f805919ee333416596b884f709ec14182771a2d09ee6a482751a4509260f0801901921d8c36699dd06d62a244b584e68243002c6c785b90c82048211cc04f03a9078600581758f82363a00cc0c90ec6078400c8249243a0d9c07684390cba198ccd0812b047201a46c1401983c203b421c84e30b5a03bc005849d0daa1b7c32e865f02ea1f0c00c827b077601d453b8a6714de31649c786992c56273a13dc00b0f860324afd809884e753a46ad41e183c20dec09982498cba198c11e800b0192363c3de809981da10e432e8d571a6a362c68599d5013108be076803b045d07860058d8f0f821ef4076803b0cba0924139833f19ee34d46c58d4708be2cfc24381e084e703b401d801b247e016467b8d8b199a121cb5c42498192002c3e080ed0ec6197490e96231aae351c1a48cb4845f33dc34f8d4680f303b432e807883c31a7c5228a65088a28f20dbc0ed0cba0d8a0b6c0ed0cba362c6858ff11909048631b88908193197c330800b0026651c076803b19ee35b422f804d08f6363c3e087bd1a8e362c14182f880f358a412440138b72004a005c0ed08721d6c32e800b0192329c42580790242042466a816d036e2f0c23f84e32c2a0b640cf8d83045e020c67b8d77190a210cb5141b78ec601ec1488367096901e60648ca70ec61d6c23f807917860a440b6836704f606c40b6c00b0192329c03c8bc301da10e43668077093e20640d581218192329c03c8bc3052203b46bf8d471a1632d42a886b280f3002cb0a875b08fe01e207cd70929d10326076803b0cbe198c064816d2c6a048407c81a119aa12d41da95e5192a067c8fc80592c3220dc9238025036e04949a2945e836f1efc6c740f9836e06cc3ad847f02420324b1a816d06be48fc09a961901f2491c63e8d8f0f7e009441b80591afe342c6c58ccd1ada26b44349514836f0484064963501da10e432e81ab1b1e1efc6b481b719c2316cd018b20836f197c33180c903561b7c3b183e51b1e1efc0db83b52bca04ac1d28c952c6a4d14076803b0872117c6c58d63082635fa0dbcd570d9a2a24a74412581da197416b412199ee120c0649635001603b401d865d08be363c3df96151afe342c6c5816104fa199c15b40c999ee0484064800b03c206dc42f80c90242363c22f87bf01da00ec3aa87610eb6197432f86630e9a481cb0c924718fa0094139828f07365984b96833f2bca58cc0924273801603240908d8f03c2481cb0c9247004a1efc13981850d9a2a2424b41e181da10e436e86cd034613ac40a929c824b20d442c80ed1afe32d4ab38ccc824306c4092812119ed04963aa874d052a06ba090cd8f0f7e198c092845f33e603b421c865d1afe32d466d8d351b1612142a880fd1052675455395b28193585400599f300f303b421c84e30cba01e2048c6df0ec60fd41b783e680b703f42a8883a80171d8c00583a700b6329c5e1807b0522024425a81a106cd024602d8ca700162f0c034874d0eaa1f2441083a70ec64cec9438091240e33ba048c05b194e002c5e1828b04de188402c96191066491c01280c880b7002c3aa874d08d6002c048816d074e12d41da91f92c32491c012883719aa197c33195e5192a58d431080ed007610e432e819f00b607843df934526260f6a048c0911ad2002a048c00b03c21efc410885f01da10e41d386210cba197c3318091036e0efc1fe83b506ba57941ed934523f203b401d80592c32491c63e82e1262502460f087bf001618ec410885f074e1884076803b0eaa1d843ad865d0cbe198c3a6920700b258649238c7d05c2331c048828f0736598419f95e5194a20d4b668859196604846654091874e002c0d186210a4202421dfc3d7077d194e076865d151a2a742228aba874f002c3aa86630cc21d341d386530f92329c5e1882100d20a443c481ab0f9e04ac01880c721111f3e3ad847f17860a4413d47898ec60d9c2944653801607843ad847f074e194c0d9835f247e586492387bf05c231f441b80590c421e24137887c8f13002c3ad847f074e194c0d9835f02da56445cd465383c2002c31d881f10420e9c6b486df0ec606ac1f286d50cbe198c29483b5025657941d282f7083e079a294c6df0ec60f94273d4e91aad0e9e310878883c3002c3aa865d0cbe1d343e292f327c5009640780ec801703b421c87550dba1d8c32e86cd0e9a002c01287c9194e208434b95f52bfe07841d395f709ce12d41b3821d0a5235dc2638c84896b04243ad847f02690e9e012800b01da10e43b087cf194e1d8c90e96112c7e03b421c865d09c6588a0f0c025194e002c3b1865d0cc60784cca836683c3) (q (ReplayFast.packedGroup 6 0xa45f98001162e2de41f5832100e22fe441085c12592654c3e28bfb07460d62038c00116f20c8458b83eb053e1bc43858371147228fc51e878f0be64af402f8999132a266ccda8b5311362504466882f17f65ce41e795f327de5b641ff817717fa195cc6684a32c7a2fdc14699730862497c03885a90b4e1ac43df86af060e4d0c941945f205900a65e6879f06e21e3c3e98531005210145a9859117f217cc95e89971336244429f91e517ee118c57845918eee0f7c41092c907d20fec5fd8731162e2de432a877115fd00a63cf87770b222fe41ef882125920fec5fd8b1700522de22c8c78f0be665844cb89951222233495381370b5a2c5c1fd85908b5b57cc58b807d0b235ce45bc453f8b4610c20efc6cb0da21b4c535850503be5d82294c9870da62a2a217c17724e90a362179685051a6102277c5f10d79139eb8d946532ed138e206926889b71e743bd8539049110c6494882f12265824316862b08624afa25aca2514fe0fbc4d844998f1e47cc2fa85352515125e10e8070890714843048482892b07f4c00448383fa5032240c6db0da6565caf48609277511fe5e983ef163911eeb9c8bde86df1e44389836e88d71eec5d6445f830a5f7222dc325159511462c88bd2883361640f244138cae22021f2c7bf241d0efe302897f0eca1eac0a68417315e0efa1edc40516b10f66a0d8c1c87af34dc5e843d5880a634439d9264877f459412e83a0875f032c0bb83ff03cd0e9e5d5999d17990e9638b942b2b9211d4cd385451c350e561ca91a2858f1c34163439b8d5262621cac929133665821bdc70b114d0dbe20393d086d71f6437f846686c71bbc37e8b4886bf1bbc37e8b2486bb4994c1a8b6086b31a5c558434f8d2e08b20cfc9cb266a0a5c0cf434d8cae0a8c935400b80161c521a1c00b08b50c5e00583d885f3002cab542ef80162272170c00b12a90b6e0058d2081ef002c07b42d9801633b216bc00b12f10b2e00584ee856f002c8e642958016530a04ec00b0139025600580948527002cae34291801655c213dc00b2add042e005810a84e7002c91a425980161b9a124c00b0ecd08ee3ce85e0847310e4978422fa4b26582093c70b024d085ec978c14842b2d642038bb083c3577c26d41d786560e720eac76f0ed62e320dbc4a70dda1f44c4d8a6928c6262a0dacc4116c25b6461d41a58c1e2c6a0cfc7ed266906762fa83ae82eb1c4c2f540e58e2603920b9c481130905b63b9839482bf4ff4bef4129903a3122092c0cf2d65048629e83588233053416d41098e320bba076c74f042d03ae38c8258811f1df404740d58dde4be2064c773068502660b08a4a81231deca8240078ee6501a001c007000501e63b8934680b71e7c52440598eb20852012c6fb0e6500663b8934080170064076843900b21b34032806b004a002c3218819004a002c02c864300b60064028806b0cba06941bd94230ade355c6668cb533da0cfc1a793731a15016e01280190016004c02c864301221e8202cc02504720062013c3ef0831009600c805500a2002c0768025004e06946bf8d6d199a0f5465a40278ec21d3407684390ac6006436e86cd09d651d402a8051168e194a00cc00b0eaa1b3400c80591512016c32180c900f2009c411407980b6002c02c80f3093a190c36680ed087201e40d2881880f3016c06487bd003201e43b1921d01d60262064c01912d601e4005805b02e60164079849d01021b3454487550ec61d343e38291019101e6005805b00b203cc24e80190d9a2a243e0807500f1016e00c86cd1512002c02c80f301da10e432e865f01aa042402d8ca7093e0e5c40c99a1034a066c08c81c30159016e08480d500321b34544800b00b203cc3aa805b0526208cc10831880b70164005929d02e203cc415801901da197c33180992c6a0a3cb3081b5250657944d284792c6632546bf8cdb196a0c5c0ae805a8213016400587550e9a1f14a3c87c881ab016400587550e9a18f4427407992d609ca02cc07933ba002c02c8079153e035400c876306ce03b421c865d1aae351c6c58d0b33aa14fa03cc01900b203546c787bd01da10e42718763013203ac90e813300f103ae32e8663047903560ba805881930d9c139405980321d54366874d00b21f2465380c933a254ec06a982108a1035602c8ca70e9a1d543e480190192674424a800b0c7e2d0a064c0ed0872138c3ad847f194e002c6ab8d350192069464282bb036d03266a380ed0ec6197490e8cb52c22672cb1140598032002c3ad847f1b1e1efc02c8d7f1aae362c94e80c9036a58d40b640c981da1d8c32e86632e5a069455a8d0b145a32d202cc7bf01da10e4271875b08fe01e200cc00b003205cc00980590c8612742e68091834e0dea02cc0190026002c0d4819d034e22443aa875b01210066005801903524a740d387550dba1b7c33193811b0604648cd8c87038a126200cc00b034e006402c800b01da10e4271875b08fe677432e81a91afe362c6bb8c85196a67542638551189902460e481c5025101664e080198016069c00c87550e9a1f2cd04800b00b206743aa874d0f9603b46bf8d351aee58a466d8cb5190a67dc06c8829137e154407540198016069c04880190ec667d41b540918032002cb0881a700b203b421c84e31a6a351c6858d77190a0d3465a40598352002a00cc4830cbe) (ReplayFast.packedGroup 6 0x1e64c069295070e086caf8832f32066094089d1bf030e044c60f432f869a1bac32a8b6317760c943eb8c2b065e307c3cb853511be2534b9d8c4309662c9a1a6c7710ee630440008b88865f30ac3758b6305461c345dd832514fe1f5c19788d1290663940bb842518861a641a695790baa04dc6278feb0ee23042212c3e908da500494b8475293e095451087bd0f7e483c9418597247e06c2197c6eb0caa1c344a689410c265cec6008c4328f65714a4f42058dda187c38d92ed07fe1e64c0689bb070e1f5caf8832f0e721d0c1908329064a2d3438682a33136262c44d88a51282255c26982050aba10943964205b04a2ec458784ab095a0fbc4ae82051389134ec4d898b128257c430f980d169a1c6c58787e30e4a0762197c387065e187c3cc980d0e364bb41ff86ed04360f9426e432f870e199c30f871b25da0ffc3cc980d0fae57c400084d307ca13344c5898912820cbc4839825237e2c0458c8b1716361c343b693c531aa19f47ee44cd8002656458c43e5853e0fbc26683c8865f1f6caf887990c3e603494a871b25da0ffc26980010efa1bb43eb86a53136262434a802f00560cbc124854b161e2c04a3798a316460fa41f2467d8cfa51bc58746a580021db458c4695abe22c3c30f989b131257c43cc980d0e364bb41ff84d30fae51bc33e86950f2e2b343528c248d2b187c3cc980d2be22c8ca008b1a8cfb0004a348b2289a70004376852f0e6e0b9cc4d80271316260c8f184d3175a14cc5d844d38e821f5c33e8b55180e1c3415184d312a519f62998b1c8ccf1bb430f871b25da0ffc94a8799301a26ec3eb95f117662d6c19289d117020004604876d31460fa4c4d89890cce14bc29982e71845199e4dd8bb328de30c4a348c2f159a1e5c60b83e5a52e0f94a4f4387870e1884370841d07fe086caf8879917ba2ea45a88b130cce2f5c33e8695179a1454163800126411a569d693ab0d2e227c5ec467d8dda2d445d48bcf28d255ec5ec898b114a5f52333c301053a086caf88ba917ba1c6c3b58abf0fc62f622f2c795048e55da1c3c21b070d163e0008bce870f26ec5ea421b8c3e1c6c4eb4113a6ae1794089856f17ba30446008c4716c61f5caf885a3041e2eec19287972f6e30f4a348c430cae091c2c78313274242c41c383e90435163e9ab94e917122f746088b632be22eec63487970b1d179629785e48cc71dd4bd046618c2a5e9232fd0390336387232ec61b0ca705347f5463f8a66129ca04463d9a66184a307c8d113321cfa2ebc5f1124e266439e85d68b87170cc9d460b8f020fe48e897272daa1d643054095812a232a305c1dd0b3714e42cd45eb8b6e083a230c0af08c10676253819c88431d2421045e3a74244222dec01323cd16ee02593da81774bdc05d4587802617320b4c1692d350dfe067837e8b0b1e743e491a12dc115162f88bde8a870854616450581a2213213bc2971af5058e0b1944484eb09d413b912489670a7418080d686b307f41ac8b890a862dec2c58b870dda16145c5870b0b0e16ec32585112ffe2dfca0d989b16fa262c4c198010f3a149447d89412562467c5bc95bb0a0a5f64394978f0966588c050869702ee1d3c2a2867d036606bcaa7816e8b7716ecbff8b7e8b7716145c583591712150c5bd941b0b722df22c3c5851716150c5bd8359171218143008b7d28362dfa2c2cb870bd6207c8fa45438b0e47a45bf85430a722df42c28b8b0bea0d645c4867f170d161e2418b788a87150c5c58585903e182c0fe91f5317e083c5c345438b821dec2b1843923d22dfc5c384b3133223ec282c359171207f4304864b0a2214849788b78896707f4c3c8b7d12fe2db4cce929f16e6117c5a5435990420d642e081fd11110d663f08b7b0a862074c7e85e30c160d6425994250f4a2e0c5bf8b4b07d214145c28b6d0caa1dc43ea853316e61e549a8832523d9150ebff877717162e1c3858b7b16fe14cc3f081fd160e1bc441093870fea4fbc5bc96230a0a2e0c2538b730ee21b2449488fd1216468c66785530bda4daa282c3f907ea2e22217c77d249646641ff842e87771e5430742e5a69646b20b7c0133289025e2c485870a8615142c2875d0b761e742de80970b6e15bc28286e5157a4604884917522c63f040b782e501c22e4401d88ef11e64bec31e826f00c605440aa8f4d22460eecbbb463d8b7a004c2dd80e308aa593c71e463787864ad230bc2cd15f50dfe1bf8c932d0d183e3888247114517ae2dc820e8b5b1bec9e6973f057d164602893888937206c9f7993518121e6440d877727ca17b430b8c2317f2485c61743bf88ae50121bec1e703c6053420f4359903a641a038c5b903fa0efa014cbf500522eac5ff870b00e22fcc58b835917f62a0caf98bcd07d2622a1accbff00022de458b8a39147a1e3c3e9835917f217cc95e8997336a189c5e685350a522fda1accbff00022de458b83df104217041fc8bcd080634b2038cbab0a6201c45fc83df25920fa41fc8bfb162e126c5e640718a622eac5ff878f0fa617cc95e8999132e253448892a723ca118c0388b7907f60d645fd86550ee24c1c18e832506fa2f3493c81852fc664145fe95630db61e6cccb869486b31f4c3c785310be62ffc95e899712224794231807130ba2de2038cbab0eea27c4a5b8bfb282e2ff2014cbf5306e2ffc5e6879f0eee))) (q (ReplayFast.packedGroup 6 0x26c2010c02114de0074067801d306e044c02283ff2532265446689b113ce5ce45124045803a60dc03480032bb613c427d80b71029007653f801d022601a452f89e70ede29dc087985314ad008602a80530e2e5c6200ec04501a20074010811300a6013c1ff867125b50086010870701a2044c53f8a25004a26c2010c0d10226281c010805500a651ca00ec01d140e03440898021896a26c4512934f14dd007600e802101a209a415840d180d2044c02a805327c251b436d86e505520ffc068963d14fe26c44e78a470df61db4abd929b130629bc8cf9719253e281a068c05500d24f8402796f90bda51b41ff82a9022629fc4e78a570e26229c523800114ed033e00197ab102902ee5cb953480d302ec3048068817701a42f681770226061c0c28a2514ae297c0678929133602ea067c9610c36293a05dc055259e491496f8a6f080a281c8ca89ce816f1f64001801d00421c0c12c82cf056101a603481ed033202ec0de8055009e014432f8f1f229a3e848a28e9b010a033c07d81510af653ac05b40bb80d206640cd811300a6013c02881fd030e297c52b85f121963ef47568e391e9202141bf4069830a28940c381772eca0ffc0898069017606a40688a568353044c02a805114ae5bfcc608a4e817702ec410823681774b644ce811301762b1c94c8acf0352658456941a980a617cc94b8ab281774b644ce8053318202ec2f88ab7252e4a6457040bba5b2267446989290bb101a6bb283ff0226295c05d80d10352044c00180690be2297a034c053009e014403490cb1f7a3ab482e81530c725d8c88241a9a8b60fa45cb8a8881a30ffc0688ae524ea06a413d8aac81a3297c92285f1124502ee31082f30226013c0288eb120c23f04068815303e221e498180bb05f50bce089800300aa01443208597149e06a63c7943682272a1c0d4811285c30fc44d841138c3e044a0d4c81f03510b3e029804f00d25d8c17940458f3e011211bcb973241008e02a8053004601a40359921249a2034365956506d1075e37a863e835364cc54340ad80aa01442194003800602b453b41a38eda1dbc523800113cd043e02985f12ba226e4527878d252e29ba056c06500aa014c02780690636442440b836c81570fe41ef40a986024422022c05300a2075a005c29d0c51000e170800300161f84411400b80061f840564003801629dc1708a5f1036000c022404792ca6352022c04700ca01540298021009e0144034877714d62a1c02297ab2e1219140d1952b046e0c640e581ab06da53443e080a8808b011c2f6806500aa014c02780690e160c6c40b836d1d1642bc51f98d512ca467cc9892cf32c20b3c4ec929713a5000e40d8515147e013c02a8a6b05c21ddc02381a90a3614640328053008a014403497090c8a54ac545831906da043c0e581ab083e534478183710f421ef43e080ab0a9a42b441d950b0006396a0d4c5150eee28fc0d1c04f00aa29acb84952b0352068cc4a400b8016208c170c04705c20d9c4108a7714fe17b49678995105a17f452b93c7148e00044f391b713610d9e0238607150d0b86537805500a61c5ca39429187f2289213dca5b149d09a63cd826883af0ed40eb42118f32206ca4840978f32206ca54405d8b721e9c38b97db293e128494b828b012e62cc0b5808102961ee43de84250b6e5d2c2918c59238a55cc129810d09760a4413d824700620ce402e4097a93e128494b828b0f4e1c5cbed814b070202043de84250f86004c2c485390eca1d743a7856f012e3164077921f06ce0b8410843818b124de204bc74f012e141a0a2d49f252e0a2c2c8814517360e921a6c313342e4422187d1bf17a102ce07780b285ab539c0fd82ef2e021bccb4b4255830a474210dc61f326a02b2005c00b188d02b64dd86e107fe02b4005821b2be22f6c5dc8c0f188e0c943b68027164902b6005821b2be22f6c5dc8c47064a095461d9903185202b460e87970a6a2b32056c0ad0c3e0cba12ac0ad2be21094056800b188e086c5ed8c1d13764eac6198b2517fe0fbc37c9903185102b6af8800b177231043ca80ad0d56086c5ed8b6108020a8c1928c470c3e26ec6198255183a0b5497583ef16490b56af88bb9061e118c38884010546187c2bd8579069a02d416a88a1119a20b4a4d8b24869b66e42838ae317fe1444c788c28861f1e54388840105460c943458949129e23344168831117e254ca4d82d524ae0e04069827f061e2154a6c42558e223fac510813708c61792056c61f27721074c0580cb302202b412a864108350cbe23a8a2084cf0e5c23e87ca84ab07f430f95f13042032c13381652a85091e3be9203049100fea00929708ea11b412a803f02864de2102c6990a11044e0278055008e66e440a400b840a0cbc61e83872be226ec61a861f0e364bb41ff8799301a1f6c08984af304a1c0412c8c2b048e083c60f85ef27420c4c88185a3182200049d6800b2371091e5b182a317761f5c2128c433202091c1898b2727421bc4bea895b216a22842e998f6822708141978c3d070e187c3cc980d16c60a8c38695f1177626ec61a871b25da0ffc3eb838f18021bbc0898c2b094e0d3460f84251886195c123895b2db6469418088f511425f5c09282d4884b11d4a0b434d96c61c342f793a101a9044e30f990302250cbe4dd8205186a187c38d92ed07fe) (q (ReplayFast.packedGroup 6 0x4ac4485978f199e06ec04397cd10ba23c442392c3014a09bc110823f0a3a09bc183864b328241dcad7906e808b2e3c00b815f0bda18845c985330cca2e8c37a8445094e27e44fd86550faa02244848927199e154c0dd978f023603f42d0848d02ee5f3442b8861123e027c26488f911d6521c2d884370ae210ac104882503fa020c022864a813f2e4c5c780170112249cbc78909199e19945d181bb2f9a21744788859088a14cc2a9848d0c4227e44fd809f106a1a8c28e409f971e145c5d3408997261bd422284a7267223eca4384c918da09f406d80d101120ad4a89809e81a303445c941bb8a661114667815d0aa5057e37a8b93088a129c4fc89fb23460b24988994d124e249413e848d11f6241c2648c6d199e036c0ae8835110e027c068caa9174d027e10382b50449005e5c98b8f1742027c00b85ed267a2e9a04fcb8f0cca2e8c0eb8211174d005e5c78b93174219945d18445094e168c5cc80170c46345434b949f174a1a645d340178cca2e845c985a317321e74792915f171d003e299829f06420f3c46989290bb90026054809107f25f9412a84150f025b5419d87592ac62a0c9be823d0ada1b4c36886cb255a4a9406897270156027c442815f03621624d0b8313001e05942e287bd0f824674a9081bb002e00240e381df165d08465d08515171d077e6168c4916ca300c61b8c3f0e1a0a7428641c79f0e40642fd96b882bf15b436597270fb2072c16a409f8366072c0e3809f0062142c1e996f282ab17ac108409187f25f94952809102aa02a45b0972717722ffc6148a830f22129c1af8c3b0af62c92048d2a52fca02a4068972726fa1e040488a83255a0954b6a83ff063a1cc43c08b5916962d745a68b0116a61e44410926516b626641ab85150aba23ec15d97d6812302440aac3ff04a9024638592a52fca02a4b93937d0ff61e0454187312daa0c742c8809133860c044738db1060a0c0c7ee89ab135e2c3c58b8b070a2a19543b987912766470c1f993e7048d02463fd87812daa0cec3ac92ad2fca0c4c54187312ac64df411e8255254a5c9c7e990e120e600e40af87bd0b6e1f0400d80910052435c7c5834702aa01240818b95075644143c881cb00464074289946082bf1e04b6a87590ada1b2cbf28a83254a0344b938563193a057c13381de8b23208495645898b6e182c3d985948af719548d440a9981e02a45418c0a8af31c2c25384b30bad15762f8852d8a2a008a28dc3132212035e3348b188153035c054450d8dd619543ea84a72e9e6352054cc131632206c061831301522d5206bcc070a1a17c406b8999255664c45d68c5f1809035e2868c070a362c6434c8c0d0f361c2c37587d9128215745f987030af22d5414e83010e2e14b406b45798552325c20887192b3a014c12c455d928223ec37586550a2a129c30998d50566133a2a5c77707f25c22296c3f9306e5f8c235451b8be21bac296896912ca23ac8cf92bd32c264c43c583ff0a36068c602452d8e1656843958bf30e062c6418084af05b62d52295c4af05b5146e58c949d16f514360558c0889f7159c552856489e31a5c04b44e38a6a17d413844df8ee24ec42a94041852e010218bc7ab062d1376c2f8b5889a700a460144b58c42317463585ef18c902b63be832d015a6412259c4a70a2a522a11ac6b1046a5462250c81b2dad123e9da98d4828b11d43018433028a165a219c60300b910be189910880bb11d402e441d8e2665b220dc3eb00bd10062278030874b0c941e44247891a05845cf40038006091a1cbc003085d01c60018070870f000c27141e18006078211dc00304750e0600185e086ff000ca3c436d800620421b4c0030efd0d9e00186188633000c2474173800605ca03ac00300e9003e001800e85f7000c43542f38006137a170c0030b7d0b3e0019268856f000c5cd42b180062cd2148c003152109ee0018a1684d3000c64c423780064a0a0f8c003056d026e001809a837b000c3c341a9800614320d1c0032495023e001808e8333000c90d415180064702089c0030a5500b6001802c821f000c90540fb80064802073c00323dd034600191d4819f000c8da40bb8006466a05bc00322c902b600190f08127000c8364081800640fa035c003201d01a6001896280cf000c74040658006389202ac0031c35014e0018e0080a3000c6f84031800600c2027c0030101008e38587f6804317ccc9886c0803f1bacc77401d8be2039c3154003803a007c5278605009e000c00e80211d62007c310806900aa01442cb86431fde41840498fc08043190431d8590803f0074001852100a600840348067003e008c05d813514e600740018647046d008e0118113004229fc523941b14ad014e00e80030c7618d40564045816606ba011c01d00d25f0a010ca5b004201a40898a7f14ee293c376870b034600044f382e10f1e5054ae783ff0bda576a010c01d0b822084011401d80420074022800300ca01ac29682912e4d0086089801d008a0084001806500d614b4b9383e9140e26c4c538a76808b007c033801d019e04d401080690226281c523804507fe100c8e88a24808b01a400e81130042281c3c88a5f019e279c18f87d30eea0cc452b97f50bda011449c91d1132a28944669739136101160898021140e007403485ed039624e40d8899507d20fe44668a252e46) (ReplayFast.packedGroup 6 0x5ff42aa43fd819244221f9c3cb18510f4e0008b7287a31c34cb143cb80022dfa0d6c79b0d2505660ac89fd2c9904ae09581ac877b1c3406a43ab91364ce432a829f07d646b4a4e938d0dae1c8c26298cc873f14fc4cd439da35a131436b43978e3e02521c4d1b716410dde301837686eb16e4108435d96ca0dd45a6879106b90dde23a84330a0e165c0e0864a86eb0dd42f6929916be0ddc2f9814b16ad0dde5ad837506ee2d5c2fa84dc86ef4a640a28b5e86eb65845b0407780fe01dc99d804f04d20e7a1b9cc2f17f2653461143698a9a1ab4004436181b20c32097c3bd025e2b62113c227182a17c461043498c3628821a3c09b16a90d062948c22866306140044323894e1454c0385d686371e3455043058cae1c3c3c6837312ad0bbe46785d3079d0bb64c48997283d0b964828907233e2624a0f42db84fe0dd216ac33530c50b26635800f18e10646365819085630e24ab2405580aa0b6a0d9c18503650a86379850e84ef0d849ff4017802e315a133c5112595098634c88a8814f65d405382c484ab100c192879109cd091e3c78535283a260c3f486b50d724fea112c5a30f1e17c48f28499121e1afcc7d422188ea0174b81421183fa4d82104c45905620e72103c3130bc5080e1fe94e9227d07ae5ed82ed189107863eb84d883bf1f5c9a440c9834a307204ec6d30191025604e809483af07f422f40798dea01e20e3c7d9151d06ee02e95c8831f1f541e8415182a20da20afc7d30c39054e299854682531f54198411f8b8a171c0274111822257aa08ec79d00261f2204cc0df0912026206dc7010f0a115caee93ad095e13ac96580ef093e013c2e3993a81a34bec4a840c98db60bba05cc27708c902960008bf28147206c3f884a10ff266fa01fc61b08ea09ecba5803e813f498c29d880081134c4c0b08153257d0116380852a806b0cb41cb402f8f3a6782013c5b90c95006e0c781e0801f009c00d800f00c5006e00b8b8b1652009c60985330faa0c4cd0b972b044619945d19073071608f4ae9823f2b6242cc017802b0406006c86b807f00f6441c22e813521da3c0c01d843d023a0d241a08c4b0caa46dc3f5898b1106226c341938d053a0a841254027804e003e007854b002d003e0078bde804f003c5ef8c4b0faa19946098ba30a662e2cbaa8b29236e26244c59339004e67fc34b8bbd0c4e643a013c3e1296e2f22007cb8b1892005c007972b002e0f043328c13174667ec59483210a66130432a87d5008a478c441973918961bac19087e533fe3494013898b0d2e1a641bb8a1d15ea226ca9b89df13b5003e19083c1182614cc3328ba3002e130432a87d5006a67ec0078c6f16822ba402280271105003e59483210a66199432a87d504460a7c02291e3121a220cb9c83cf02f2003c44c889b11d622d44c5949d235a0f84039835329661a5c63983770aa21c5cbef949f11922f2c2318c6704c215fa007c04523c65ce4299865506421f54441829f04461bac36b89df32ea003c42488d908120ddc6928c4a808b0a7c11186eb064224f444b88b30fd64b9ca4e997506a62be435086a3023e011201ac0351826005c61b86651652088c5798d0d01121a5c34c83a30b42168c6229587319d00d660980170dd60c8429986651746130404f91e316522a045429a1704460fac14f8301060e0c24b9c83cf07fe05ec065828d1cf207ac05c92e3006a214408f84df088620e204fc93d112e1c0c59483eb053e46b436b84390142347a044c09f0e062a242de8089013e00344ea409fa2024ccc8504089847e0c6c839406390460d32013c6eb0fca262445a898b11360c84111829f33fe3494013997506a61a843518062810712ac2568824802f005c6014045853e0fac19082230dee14cc3b98839108a011400782c51132225c45a82bd23c60d44b9c806386ee216a007c00f014d011614f83eb0642088c37b877315564b8c0bd80a6801f0fac04384ad001d00d611186f70ee64b8c162855105c9005e0448c130a66011400b87730caa1f5425386f5088a027c3108b290446238466b8ca9329a006449e8945006a028c2f685a1091a23f448584c9199e06ec28880a501b6020c06880630192247c2ba872e8107144451a8083053e1c844ac40db8d46020a068ccd7128a242c667811d0ee606ec37a84a7088a23f42648533044600642468ca90146327c04380352ab2018c43789030a3a1c9c9ee829f02f90296cfd8bf115f20c840b689430aea511204fc09f168202942e78b3916620f2a052c697293e2d1434c8b48813f1bd41118079186d02266018c130dea005c59488e10446312c03c80ab186d01166018045002e1dcc32a87d5094e304c2998947088a332416492d308d215a406d893d128a145424492b112165e3c66781bb010e0474044809f0ae615d441f888306420c8cc898ae915f202ac51a409f802e01146098533059215a43b984a708d2145424492d3128a242c0dd85b1122a24b42fb4089888a1bac470995f2c8e032442285750bbd01166098c030a66005c3b986550faa129c66482c925a615a4234893d128a122431192b112165e3c66781bb010e0474022891b10ea16c42ba99eb02f9020e0948648808b036c478851c802f19945c789fb13f22e4c2538445174614cc00b862102be17b40228cc925a615a423480db127a25142d084890a22))))) (q (q (q (ReplayFast.packedGroup 6 0x14540398b23259e49b400f40738a2a1c2c02b899911f62504c6a95a1050201cc15282a306165f5c1aa40738c260d5202bd93125be107458d8b0f255e2c0200ac321019a010c2f6829f07d600545fd8c3b314e03945da8b5d068a1bf4967899906be617c612401587d60a7c19080cd0bda1dcc37b8223002a1a043c6818d083600dcae1893d112e22cca4e86d7271a65d403983530d361a741b0815b115a015c41c85bb0806012497540378f1a0f849b792bc802b033402181530bda004430d84d28023088c3b9865507d60a7c19087d300221c2c389803708061ff400a88b711be01cc1a9810102b6015c44c88eb293a521c14181232ac20eb202bc2230dee4e34cba9230802b088c37b933911360054a4e403784461bdc1f5829f30d25ce44689339113600568d6938d32ea1104140830d11621a9a008c6f70caa0fac14f87d300225ce4468933911360e744ab40118dee19541f5829f06421f4c201840506e6478c4ac83cf0952129c252801101fa05fc43988c5002a2bcc558827f006d005619083eb053e478c1e780fd02fe21cc4628223002a3434141803782b60eb200ac0fd02fe21cc4498875006e0a041278427107a015c00a401184461bdc3b9835325c622dc2628010884f467c01b80fd02fe21cc43b8875112622bc127830d107a64c400a8a4d237e29521b9c2230dee24f444b88b3126252748d686d7271a65d40398281098e109c31741538bda005c52e8a59163e30bc11180a917aa66d430d8c33325e305a054c0170a5206142a583730011010e30d8043019a0cfc00b985f279603dc0548bd9184e3104618854b0af200a207bc017182e305460e8bd10af2152c26940a9819a1c3c3c6985f008617b400b80a909a6152c06d8bd517a619cc5e791f30eea168c4cd93c9086102a6054801715062f542bc8bda808703342f6833f002e0c84021861b02a60a7c9e5843d1866305c61886f10a6a195c07b959b005110f619f80430c364f2c2f680cd0642054c1f583510cae1e341ef8c1d257a15e44cb84d31a62036c60243df8e1e195c1908153053e1f4c29a80f70052129c37e93f481ef1e3420d83eb06421bfc3bb833f0fb24f94bd880db074609c43ba8bad16aa1e7c20b871f051a03dc3df925e86a3306c620878f326215e4c53899b09a614fc06d8c0c82a72c6c3c783511632054c95e8b2486a3005c58f80db005215e459240438c360d4419080cd0fa617b43bb833f002e134cb8483e901ca617c6148c23182a2d64c9880db0086265c6038663184d0ef635486932d0a497a1a8c35106ab617c58e4351867e033419083eb055617b413342b9b2624b3c60d4267802e0e8c072985f18462ec45ac85b3082e309c967899912820d54ad040cd823e0cfc066801704ce31241d58a8317be57cc1f4854d165230dc2f680d581aa036c60140d58a2a1bc414f83210966035492a88b711a2249c49b830905720f3c9b2862f0e6e157c1a94267802e2ca461b85ed30be30b41338bdf07f20614bf2854b16ca685c6018c49053a0ef2133cc1330be30b406686ff0bda0cfc190861b18424f2c124c017186e168c29987d50eea31142c986570cc64f9c441893518062414497843904ce18aa066c33f019a003c08fd85f185903362a680cd0a520cc2066cc49165230fc11186f70ee61954542833f17be0c841f582490a5e14e46108007188a0b1447588b503c252748d6835306a22ef435086a30872046c42d825b0aca033408f42c58eae1d9414f8899119e0afc16283cf342e02840bb8ac111960142124cb2918922f7cc2f8c2d07d60a7c19082230dee1dcc3bb833f0fb2084c44c88cf057e5ce41e782ff342e0ffc0bb861b3082308429a8007188a1e6c23680eb0b66092411b811131b10ebe15e8b2080b3016434743ab8e0e1c249c28c448747100cb9191b112710d7e32b870f0c250d5e34c92d32b26007a1aac697051a497a1a2c5b318710b563e9919f28a6220a029c7810fb20d441a983a302362bdc2b582d504e6134c029870309d5084e11188eb116a0d520fac655132e25cc1ab4117830a4d6a055c0170ff2001495640a995062f4a038cb1306022d4200cc44b3285005e4dd80172e5620842e092c90eee13ec00c86090425006641081a72559005e964972b075610f400c801710420dd40144019887a0eac2e792c91042003c00c80a916f629045228c0b179e2c6460799b5333a61e428d8bad00e2301200cd2c9075610f400784a70faa20843108533003229845328b8307be02ac3ba835f164262d41f48bd7053e1c2c190892b02f605e41ba81fd18321e3c0fa95bc80330eac964843d001e02ac22286f50756129c3bb843d10420d641d785ed0bea0d1447c84c90a2200642d081fd0ca100661d585330ad2006434b8223022e2c6a1a2c4450ee214cc3ea88eb120e4b4ca438ccf0aa61a5c1a285a11a3a1e2c3e243af8a661ddc3ea91a3242e6534492878b0f3e088c4f882bd1619003e0078c3e875702ac410878306b2110c0fe92c910422f4c1908c25163a0a7c1f58609185219349e985c117ee301c1d593dd11a2670c1e483af079d110e41093bc887b20843c1443786261a44884442b818a118220ac5b31835102637883e91136250424b82be8557617c61440f785aa09cc07b82ab006100ce25385330eda00cc3f281771316262447d8907099e) (ReplayFast.packedGroup 6 0x301401b83df181501fe00f800906420f0400a80170eea14cc03f8b1f18660a7c1f586f10e16622c5d980a91862052c2d98c17049a1b12054c7d70cae1e345628271260e0bba03fc0150012007c03f80a907d617c4299877506420e8c13880cd188101fe05483eb0be214cc3ba8321314e01fc13880e5019a2d7c5db809b1835033619085f107d6039419f93cb02160334091827b169903360a585b302fd02a62f885330eea0c84592807f310209c458d8b0f02962c8a021c1b51771007e00b8b29186e00241e080150eee0cfc3ec8c49003e010c61f80a9177a033417f9a170e3e032c0678c211fd6136c0a481110a05033e00b8b29189230fc11187730caa1bc41f58c3706421f5c19f85350f2e2ddc003862702da300c62282c5087212bcca140cd8ee60fac14f83210fae2bcc9c686970d3222646228213293e14bc3138c2081532ca461f82231892173c19f86531842089c29a8007188a16cc12d9a17062608fc83a4043803e005c61b80090782005419f80431fd605340154043803e0cfc00b8c49075615340048b2907d630dc2e7822701a900aeaf98777002e1f640098a211fd614e426d8a7b280a684c08381110342115c1b2833d25a2540c27b821905ee0df200fc01718920024594829f186e173c19087d7002a1ddc19f8c13001e1dd429986ff07564f2c6228657003e300c9f29709015200ac5de8795296e237c46784092e720bfcd0b83ff0e3e032c146988524bd00ae25784530eee5c24021802a8153005c61b85cf1842089c12440438f3e053404d8013342e0c4ca65842d03f207ec104808102dd00ae3cf86ff0eee1f6426a9813019e119c19a968512f9007e00b833f001e00249e58c450cae0eac6098533186e1dd459486f1053e0c843eb84a70a2a184c20996db2b7a23445de88f50f265ce42648c2107fe10e444640098eee0cfc00f8b2917be14a41fc9837030a045cbf2854b185a2ef4004836916ca300c62487d5063e1dd4299800f053a1c341b184a709aa104cb5394171889007e00b802b003e30bc5418bd4803f005401580430be2007c541802b002a010c2f8801f0b9e2c4c5ed870b0af22f3406d8bcf0eea14cc03f93c901ee2ea404d8b5106260c04882407fb262266c29a878f0e1617c43ba93c90a7d010e021807317a65e948df818717b62f345e8969327ae2f3a039c52907f260dc0c297e50a9630a45d882150d222fdc3858791091d00ae015804300e601ec2949837163a071c5d8407bb0be2f4a039c02b008617cc039830f17a501ce3b986650a520fe4c1b8185022e5f943f98c29044e2ec4a008b591276309a021c01706822f52015c665002a005c01585f10bea2c7c5ea8c1707f260dc0c281172fca2ecca008b5b09ae30cc6189665053a101c1dd402b8cca005c0218223005602a45ea402b8086088c3328777067e1f64039802b179e2f6c385807b07d203e45e684a7214a4fec9ce84db17a101ee039804300562f3c5ed803717b2088c3b987d30eee01ec080831f0f22083203dc07b133264c43298bd080f7088c99c889b293a271434b953716a100ae00b8a1f1446088c3b986650eee0cfc2a68533329a2f34b8490a517b608f411f95b12666574c385802b00fe01ec137918b220a05bc88f93c9026a17343508309142248ea039c0430446173c3b99837030a0404004831f0f2204a2021c5cf002e2c7c58981850a9607d200ac5ed019a010c0a98015003e01cc5898529030a152c58e81f580122c5c99e8b2480e70334021801500e660dc5ed80cd00860054039983702a617b400f985f17a61ddc385803717b216cc5a8829d060214345e6970907d2277c44b919f3262093a039c5ed003e054c03981c7175214a45d841c7838e07d4294854b17ed07d63c887d3179a2f4c8df91c917a214bc5ed94993261071e3c8831f0dee1dcc3e98777038e2f4c8df818717a22f6c9eb9931179e07d41f4840a838f14a41fc81852fca30a4348852c80e717b400f82230ee619540a985cf02020c7c3c88073025209140e38b770662093e30d8bd0848b1e4418f87730fa61ddc2a59709179e0fa45ed820d83ea4aaa0e3cbcd30fa2d4a080c5cf175206142a58009329a2eaa039c713053a088c37b86550fa60c7c3c8840710121b0c4cc8997133a4ce43098957117627c4973949d235a10a4bf38537090e111c4718083048a083200fcbd70a520fe4c1b81852fca152c6128bb500122d741b78bfa802b03340218015003e01cc08085ed0eee5c241f483a3064203940a9861b0216048c0bf85b3031a310453699b5057105fe5ab89c916c227340add9b530f1048e5008bb9140a4e6c5d7410b96ba0d145da41018bda1ddcb8483e907460c84072870302a60cfc3ec86810cae1e34967818d1332265c4ca899b129a34c446699572e7266d41ff8b5d176a302c3cf861b0e3e0a3404a850118325d24218805105c2168408592a880e717b40668777002a5c241f4801f053e0c8402180730d024b3c0c68999132a25344669957079e66d40bb9853184901ce2f680cd0eee0054b8483e9003e0e8c19080e530be309c5d885b316b1007e1aa804316421dcc19080cd003e138c30d8b1a803f033400a8b2500860c843bb970907d217b40728b0102a62c8c02b8995119a16cc58792510536071a00ac0cd0086054c2f6801516422c5c59286f50caa)) (q (ReplayFast.packedGroup 6 0x234417f9a1711ea425c26783ff05760e9200ac5150dfa129c3ea8709040a0054396829b053e0a744b3928511ee5e3c26784c902ee028421c80b307ee51c2059c7d917da2d44c09810d119608cc05b80028157025440d8782814f00a461040a3806a020c04a80970052028c6108029006a020c04a80a3012e1df42a680ab1892029c61f40ab8dfe0e6a053c515094e603c28440a38f361df440d9867284a1bfc2f6921704da306204bc029012e029c29998bb1252266c2f892490d821e6c05140a78a6662ec494899b0be24cf49558bb4814730741ff87fb034607aa04bc533317624a44cd85f10efa153437f8579259e16346204095800e020c0478035249201e45c1857915062dc203cc53331762494483892711f617c43b8933d088a01e4be482b513ee1342047c0290152001c9708b7c8107033400b80350052305c9708017176630cc2538c370e16014c5ea8083319a2664cce4083802e195432b8c2f084a30c2029c1850331013637f808e806b005c5fc804d180600d40038029002e2fd43ea854d0fb22de45e683fb053e2ffc378870b0c36014c37f805b17560e9c2128403310226044cc8bfd0e6a05dc45289572faa128c5a980cb072e1c7c95998f501660a84238812b0351016e30d814d0136052c02d405397fe2fec32a8771031e2eac0a6807c809b00a49708bf4806b00a400b8bf50f3a001c1fc8bf916f200d49708c02803312c429e80188053617c00b802918460334bd58bf9094e30cc0269939186d01360148017019a30cc000849a8053001cc2f8029009a2c1c5bd8b7f0bde014c38193e51036152c5448b8717162dcc1f4878f32620e8c1cf4053b0be001c0268b7f0bde00a45bd85a30ade2de41d49311124e2e0c47d8007160e2de437e985f16fe129c5c380530a2a1e64264843906d50136014804d2f5615bc3c1881b09a64edc494899b0106303cc988c1281074edc95889311252266c2f785a3262218ac28a8c4918761e3c11288ab00421aa423187072fbd0136bd583fb0ade617c6038bf70b4614c461493d7185a083c02691f1184a13c42b4404db0be4f5c40d8c2c8053001cc2f83f3000e00a402680a9170e02ac041881b2bc1020e0038017170e1e043cc87f110360554051809706b64fbc18882970e3611f427a849f05610136000990910363122014c78f0bde1e04003856f012a19bc49493b700525c24bd580db07d20fe458389e117062dcc40286f7053e0e8c307899516da226c46683c9079a0ca4193817b009a05d4c238b4b0b662e12026c5ef0a6a244c0268929276e20bc2558083104e10c4cb988410b52169cb5080a7106a09e41614095800e02540808b4b080a101c5b9983716d904061ff80012456074a04ac3ff0f1e1fec2f7856f012a134c9db892913364af408083fb026648aca4a81ea82031e3c2f7899b257a03da04ac71f000e1f6438197ab095e14ac04a8b7304b2100c1538b6d00a200640188181025a051a07cc71704b611b4678804e80171bf4005404d809a01242c140f7800e2e1a06ad8511815033e0038b72819b005c0038b808153001c5c5407f862663a4884405f82d60be2029c01717022e2c5be83b116f500f61ff87a3029a06e48dd8053300a015c0fe81a7038a44fc8c68fef0786151401e405788a230b2029c1fb038a05240a1819f0269011e16b8337066a0bea01bc78d04c1007e14e889b0986183200ac7092db6011a003c21b000d002637f83bd2d4e1d4a003c007023e001c1aa8015003e551c00a8009000e00441f5801f006e0c8419f8a5514a230541138c290f1e629cc988315176266d45ac879f184a105c13380292372115c2a7823103fe0e6201bd1bf0ca630a4015d8a71761007e003801f237e00241f580151852629c5d8814d013608845ac88d5184d007e003801f30be305200fc015000e00442f98d870056007c38582aa805714bc29893a5180d007e00a8009000e00442f9878f06421f5c00f84d330be0f1200fd7a5180e20043ba93ea8023005cc2f8c22800f002400a8017003e01fc0088b1f18660fac385802b1862001c60b865331162eca003c657002e2c7c61986f1053e14d40038c2f2b36036c5fc402b802e2c7c6198a5914ba0cfc1978c170f1e17d420d8b5b0e324e140ad8c2e802301fc00f8009002a17c40088b2500562c8c02b8997065e2c9458d80cf0f1e14d41d7402b803e01fc0088b250be200241e08015067e1e349678999132e26544a6928500562c6c29a93b7057a2c5c06d8b20805728843298463005625b434c8b208023007c2f8807f001200541f580370022310405485f1183a14d40298c1d0be20f7c61d405386421dcc1384011806e00241f5829f003e17c403f83210fae005419f8681015230743c7853500be2d8438c9385187619543b98223002234740b68d4b1106226421c8bb911661b5c20b80a100a502a632983a3177100de00483eb003e0054c538037019a02a2067c579275600a2054c03700120fac00f98a70be201fc00a818d14da2edc32982b9336a0d4461c4037803e002419085f107d60394c53870b0de20a7c03f83c1002a0cfc34086570f1a00dc967899913360d7cc6684a30152194c0158bb4815317c401480db16ba306479784310b42048203fc01f0b9e0024190801700fe2c646048c0f31c20facc5380e5175a2d542d9809b181a) (q (ReplayFast.packedGroup 6 0x35401e41199866025410d81191892617c61483d9012a317c04d814517b6074c5b5802516490466c2f81fd012a1db46148c491772046430481d7028e2d8460e84070056310494d86fb1649051ea0d809482332ee46248791185202545ed81eb08b502fe3bc86a92a325de436597de810718140fe8417065604640a687ab0b3a020c14483b303d2167c2cc80bf2501050ec5881ae827f024c0618223019d01960c2841100c904f6299878f0b4613ba09ac18700b504ce37683e9002604743e687690d2e666493782f48253023c00893d700e5044608880a282470a3c13b411f8876154a08bc807114e499c5f940f383fa06141fa81b081e3000400b407780ee07da074c1892e89039e117995881c307f401540dd8a3e5fa2069c6ef087d0346b5c8382819317d412340998eda0b942aa408b8e6a519a042ca97132a0fb439f92d5236500f6031803b086e0c4c88484d7019200f4c74401f8fa60a7438683010de246dc3b79741131650542d6889b114a250439d878d043e183416981d90e5a007cb6080d105e101a615184050e26200a030c5d100e5012e2078060808f061c023402f802600bc8c34049a57602da01ec76f2ba100ee07b842e805f00ec0f6802e807700ec8308039026e00f4078861b0fdd00f601c81570ade442401e837f2302188c070918d039206fc0e58eb11fde454416698c5027900f601c81370ade4e0c89181cb05b6454201dc039026e1e742b787cd0f8a1d443be8a630f5e1de48d09061039206fc0e5803d02ae01248c791631d623fbc884848d0076034c0818281278500f60b88157026e01a49ef847909220dc41d09151027e0e2c432886910da21c448f85af007a463c8b18eb1215209f4648403d8f523f9475381a7011618dc8994039810a00f41088fc1028605248c3906102c200e499a8135009607440ed8fef05d63ac2025d33506b61614c1e8c08807300f4830918702c202147e0814d02861564b4c93df2bf21d7c85490cf2212463c137803900960374246945e810b00f43ce8fc1029a050c3be87c5230e41840b08099022e039c07780e9221238f4758808501e63fbc30b915103ba0d6c28240f39f8200f43ce877d0132053408b80e91d6203bc71e80850f8a050c073910920c2461c0b081cf0c2e454204cd061230e15bccdf8099230100f67e08149028605340e281b903860704079856f230e46347f791511d624604311973710a200f448c8f4d02ba1cba079c79d0ade03cc0cf8117026a047c3a787790b2a57a48c38fef1e9a03f48b1983d090a245a08fc7c906fe1f1208bc77d07024fe43e4402f8c360d6a003c007005d018e00380628223001c985410d800e1892085c00729d1041e00384fe8203001c1c740f7800e4e82072c00718c5036600392fc81ab001c41140cf800e30f2066c00714f1030e0038b26816f001c60040b3800e29f2055c007177502a60038b62814f001c62140a3800e2f7204bc007189502560038c468127001c5c44091800e1c12047c007182101fe06c931680cb01942ed817307ce12f425f807d867600c203cc09303c501ce0038c3480b7001c615404d86421f444cb8995260e20b435b402b844210cc94b949f0286192c14582b68053001c1c94019800e66246254017800e080a008c007183d00260038823040d001e004881b000d002600393a3001200a458d4007801200a458d80090022001c58c8beb160d0046008800930be005c0038b1f163a2c1c2f897ab162e2c942bc933d1641004659480098022002400c821b1825006600880150002023a00ac21b1891004600480290022303c07b8beb18390046004802900561c2c37887d330be0044bd58001180e2fcc25385790a2a175c47d89412fae635415980d48023005406780070de20a7c5be8b7b0f0214e400885f10e161f6453d84db0b6e0c74a1c843906462de4b93801907d206840d595c101ca2db45a586d903e100ae0048017181200040664015b0be06140484009805200243bb802b2f56152cb8483e9009a016c067870b053e570400380cd00222df45b685f10c36026c189801480b70024bd580f6809b5eac40d80a880574f940044015b1d24412008d85f000e2dfa004c00930be30a40048015002200a4c2f805b0d2230545fb8bd30a2a617c0038b7f0fb24b84616804d133223ec4a095a10d2e527c6138357184a1bfc92f93c1072e08cc21c80b709960c5c15d802a809b617c9708c2d000e01345bf405b80120054008802930be00d40038c1517a62dfc9708c2d0e1663544b2919f009b667402d8bb0806b617c5fb401580120054061985f103610da00ac00930be005c61180731859002600498370029002600a803500fa01fc026879f0a6662ec49386fd0a9a001c5b98079053e2e0c1af80091709013603f804d0151020e20b859d04ba02dc0c180c523b501fe03e804d002a00d403f8bdf24920fec1ff948d2a722f6c2bc921e80ff01f40268015006a1bf42998029053e01fc6109249317610144938b5706be105203fc05b002901f600a802900fa016c066407d802e305a026c01500521f643bb881b12ee0134003807f062e0ed4c33811d12f61bfc03e404d903625dc18983fc802b028c01a86fd0106025404b854d094e1f5405580a70f3a31146248bbd0cae1c2428a8205187e1bfc026823517be0a7cc6680152db6) (ReplayFast.packedGroup 6 0xde3ce80ad014500c610d83ff01ae00dc06a8009082e01a488482e30062025c28883c101e20404b8797e90c8a186c2318073011e016c11280108063035488480090efa025c38580d1161e1e44aea83251332250439680bd0d761ba408387312e361a5c4c086790cee08d41f481772e6208cc2269941025610ac01840d18e161bc43968965233e575405540698782086c01b80d501ae002420b80f107fe01a4068818701d903e6084803081db032c38f86152bce0b9c25c8af124e61bcc99f8549029e078a068c073012e023c02d9249016d01a61e0821b006e035406b8009082e03c41ff80cb2e52030c33080d5067e0c241838073012e033404780ab00b61c2c3c895d5064a17c43379881003a265c41789130ee222ec0ac80cf01a2004438084530c5a470c30d8235046e1444224403781ae086c1ff815b006e03dc1838301082e5e1c04b80ab2baa265c45d89990e161bc405b81fd012e0a7c055898102ee0c943c880cd07821824c2f916900b604dc16e861302f605e41c286590cb6092a01bc0d70436025c0ad80d704360ffcc2f805b0e16182401b80b705ba029c00081fd0056023c2f48010806f18241e083ff2f0e148420f80a900d20fa40ae8adf019e03e401b80a680d30a7c3788069112e259416182bf03b2028410e869709da13a4bf880ed06850576380823503fa0ed4a468adf15ae62ac11981130379056e06180d787fe086c0ad815d0e16009406b8b0f2baa265441684cc81af00040ae83ff082e035c3b6815f1b6226dc07381a505b2239a0afc001082e035c0ae83ff03fa1c2c01286ed02c105761ff99e9082e00045948c1330fe2ef20adc21b02b62ca410d815b078200641ff815d069a105c1f283251779057606a81fd07fe0e444b3829f00021bb4a6283e5131626244c187450e720c9444d890723c60b0c1e680a102ee06bc08d8c130aaa2ef42d084172fe218445b2415b8e160ffc01286ed043600040ad8b1f03fa0574587841702be0586580816130b6271c4ca41618f1e1e3458d8b230c3600aa0afc3c1005227a4581415d8e16009458c95d5132a20b419287910e1600941e0876d15964fdcc508b172f4e11fa0adc6ed07fe188406a91090626105c58795d5132a20b4abd8b18803b14cc2d585190039034634f80d082b317cca1d91df254e1464b5c412d8b6a5014096864a82af1db4cac940f298104b6288823880a30db4028812d0802158a0aac5110aad054e3c785f50ede353a0a4cc2d17a64dd45d840c7829260140a480c7059e2d62063c21b16ca00540548b4b030a052458091b71306467c4c483f10e16176cc3c8b5718be2d343c8831f100246bc2f68b5b03fa5004c5681e716be031c32b80311a6211c45108b548293086c00a83ff01520d744ca882d029227745a5414981521bb4000957b16a9051e62f846a80fb0ce403e414589fa148c28f820105f904be16f920d2df900de3758036809b1dbc02640598eb2016208ec81f187d03a63c283be813b0fd4074403f8dde0f42016c02d007d02561fa812e81171b8c04e402f8bde14fa010c82d0fa235141c44015805e303c0108bb905220052010c21b00423122021c6d30a4206f4acb81b10c96158424040218042005401781fd030a010c1fa91c7181d010e00a802103ae010c01082ab005e02543e88c0f16c20d646208713080e60ac60e85350bea65a44cb89950c4e4a1461d937701b62ffa021c0150042075c1558095008630745b083590a6a1dbc0af4043805e303c010801503ae18243ef85390f3a136c18e979f16c100565ed804301160084c938095318600545dc937506b1010e5ed802f181e0254010821b03fa0aac2e086090c9614846248c1d17fe17d4c968d3724ce1dac387871325be010a08cc1fd004d03fe1f883588043086c010808a81bf186c0dd402180422fac01080df01aa4cd206fc02101aa272c14b875f0c363faa010c21b183a035461982ab0b9e12d404a853501be66349d392672752243c3b4876b1876312469b80210e0e15f206fc095005e03fc3b58c0f01be2ffa07fc2ab012a664c62440df81b630ea045c02f181d01962d194bd01fe4a9cb54891101be569a020c2ed0fa20b549838983011500be0208c290436046404a876d005e3124ae88c1c805f14cc08c86210436010401780950eda3124c4098e306362ee49e38c41132a4abc20e8b60808346fc60e80150232168c298802f012a18843b687fb0be6320c3c7809901aa508417691d31222037c2c086151b2607840ac402f805e0fa45ed804101f630a2020c095043631245ed81190eda14ccae88aa1183a1e4462f8bb8805f086c0178177012a0464310876d01aa1f9c89f8989130601945ed80410232188406a8063012a0464310876d086e012c115404182321884a5681450bda12d4bf097510ea21d643b298e30232188406a80950eda1f446358bc9174e14cca5b8013023a31042cc87c508de1c740204145a95a467c04a876d0a9a1f44bf0814518d62f245d382c90a6652dc1284145992e1044a5692cf1882497450c827b050e4644ca0814f31b101965f28bdb012a1db43f38983233e01940a282cf070e0ffca4b8939169d00be08c8621005e086c06a8bdb032e3fba0a2c1190c42018a017cc29012a0464310876d0fce260c95894890436035425a802f227d012e62f804b2dba)))) (q (q (ReplayFast.packedGroup 6 0x5e7c27c809d015101461208169129501363bd821b0d2e16dca0280070f3a0004067859b193a1a640b481ad014d01260008093293a030a023c62101aa463201ec047000200f2023c621043603542e7831300c6146c88485f101ce031c02583010cd900f631085cf0ef60614249821b01aa00f499a89cb0b6e14e4d0c871d04d2159a020c3ff08f500e600d85150c4200e48c081372e06186c379835a806b196c32c8cd9311e33d200fc011276e016a00dc21b18060054c2f80b700360144385801f006a0ffc0208bf6806b00d4024801f030a02dc00d80510dda1c2c3fd946d01d6011cae7878f17ea317c302806d0c6501263fd80d500921fec06a801f016e006c02886ed0e1600d4baa97e32f2a0fa4ae7804d0f1e0bfc8c893df02662fd200fc035030a006c3fd801f01aa01941ff85db0122012464b8054803f00d400d85ed03fa01b401a8185016e1fec021801f081a0a44bd140438782010cc02401f806a031c05b801b00a21fec07599991306467c94f863316de007c587406d83fa06143ef97550552104464b97950122079c0f294e72fda06bc325923f02ca0b2c510404986260122028c76d014a0752020c11704520004075401b806a01041ff80b70e166014075801b17e61db4ccc8983233e014462f8bf50f1e506c04f8bf680a300d403681d7009a00d4020818507fe01b4ba887590ea202dcc0280eb00362fcc3b69999131625042ed86ed05fe5c4c17a86972ef2504c23b8a18803702dc02083ff006a601407581850f0a0c64149806d0036013417f80510d2e049a028c1850bb66014b899751055261b409d86cb0da201f40c980c5323224fa00dc1fd006a01041ff801b030a0c643c285db00da17045098051315e0314433806e80db01043fd863280371e140c285db300a006a020c04117e61e14032800130be2fdc0fe8035030a02dc075806d045260ccc5085ed0bea1e2c3c68bf505e600ac5e0406d816e1dbc1ac401b80360f741f140658ff6035401a804d00da4542026c7fb01aa00d4884925d31d50126c759108808f02dc0758228808301042f680b70eda00d40238bf70d0e0d9c1f498a11755011e2f680b70eda00d42f885f517ea620c6698c5f177e03845e04041816e1db401a837b04520fa407d8bf6806b00d45e680b716a6517458b4035806a617c0238bf50bea2fda01ac03501da01045e680b7013600545fa992f28361e3c29a8bf3009a00041ac4047813603b2020c08507fe03b41b880b7008e2fcc024833f06560ed492d8bf50f1e14c45fc85a3190617cc0208065013101260238bf3179a021420280ed016e2de45fc8b530642010404d8bf480831db43c785310be60102023c0ed010a0ffc0798049008e19745fa404781da011c05b80c917ed03ce02380b706560ed4a26925b17ee0fa40648bf4810b03cc04280f90002005207cc0b717e6039c00a4085816e2f34079808516f103ce2f680f317ea03b45fc85f10ca62fcc07c814b237e314a07cc0b70eda334c5ff40f381e617b42fa85f306f23142079cbcd016e1e3c402899507222c5a076cbab179a02dc58b83ef04a903ae5bc8685016d039600882991835035eaa084e481a3035489f409d83221c7cc3697912c05022e5fa84451831020e06a801680f327c40674005800a170406a40758006005a038c5871d6238f422a812480d30ee41db82b701a900ee292852700e900de01d80372eaa005a01bc03b2eaa000c078808f007625dc04b870b013616cc00880e50a6200dc4008997122217e201bc5f30bea01cc01b805a80bf1814013403380662f3c6098b1928922eb2019c033010600dc60380291826032460240378c0246f40c385e70a921502019c58f0dda0004018cb55005227a46094003843600c401b80030086107c5a880330b1e2f7c3b683b50e1a1df402f89a717be0ed43be800717a2506cc2f847e80bf1bb41ff983333321e3c4c5894105ea1a5c0038bd08087017c20681fd320a0fd40c280f3036602740cc81650085017e18986ed07fe0354031910900be031c2068301161e57544ca882d2af6000428d405f862601c4884403386022c4a001c0370062086c1ff8411082e000c06a80f117be2ea45068bce8007617c10d8031006e00cc208806903fa105c3be86092f0e032c38f80030a4a149c320807500be45a40b281af298e202c04598f501d61e6c27997630f961a3417b405f8a221c7c065841100022f7c20b86ed07fe05dc0c0818300be094cb4b8195096e043c21a81a90f6a17fc116405f80be03ac239976301f1017e2888bdf0dda0ffc1a78bd90e125a9c5e683ff0efa1f2c211878b00be01e41658677053615dc0db847f306630b203cc09103225c54335405f85d247fc16597790121000e06586090efa192c85d850725661ef43d685c9097612dc0b3952500be000c12f8078806707f4c2f80330a22632a019c031043600dc0348001082207f430497870c9a2f342d086ed00661c2c1eb8bd2806700645f1803317d101a620883ff0c0a46fc05e80692f0e09ec2928527179a2f641ba87090dda1df43238075000e1a5c394896712ca23dc416919f27ee4a645f1812d17d102f628880698c0a046201bc031006e10440514037843600c4004803703fa01a4206990507ea025404e81b3029e010e30482af055a06140fe81e30086539a034c0310145) (q (ReplayFast.packedGroup 6 0x46dc4c191e32562262c25393b7136630dc0bb81fd006a075c0209758806b001c59486ed16ca0c4ccf4870d053a18f2011c5390f56649c0a680d1001a472a00fcb811766156c5ad401d96f62f3c60293750cf60d1c5d64011803e008c00e80070eda004462f89212eaa0fa406382c71652664c58d4011802207f400f801b000e1bb4abd89832562008cbc78177094e51044c588fb003a5f3c8cf86210eda5ea401b8a8517be2d9401a81de806f07f4bd48941000e1bb4cc998d30d2e00dc1ff87ff2f662f44c2d8b56806f001c376835d19a60f545ec949f17a1007e00d80070dda55ec4c588fb003a008c9788439094e034c4c192b12f1e5f64299801f002202840bb80070dda55ec4c1919f13162504452854d03fa00dc01c803b0196000c0a1403b800e1bb4abd898b114a25044c1919f0a9a05dc0508037007207f404388fb2f9e262448386210eda0d7420f870d007e0f04394872d05020c046b3884125f621bc43d817d245a07cc07e810300fe15542d085a502c6192c573902d007648fc7b4403983fa05dc31080070dda079cbac80b506ba1c34b6f872d1ace4bec43d81f3207100de0fe83ff2eb209acc0280c708321d1c1f482c68047007c00e80070dda55ec4c1919f13162504008985f185a1c2c39682ff004630543c7926503fa0ffcce181d730826194c37845104ae050415b402f8f3e01a44614023800e1bb4abd898b003a617c616801f00221db40118c2725360ffc01681fd029a4e2a016c5b907fe30b42288543030a646c0fe81e7244e13e402f40239282001c376985f185a603cc69401f800e1bb400d957b1306467c008985f0bda51040118c2c803b001c376957b1306467c008985f003a30b400f85ed0047180c10b401fb0be007400d8511000e00442a6801f06ee1c5c60a81fd0c9616840e6997d184a1c5c05f977f0ea60a14b8080c100d5007ec2f801d0a22001c376801b2af626244838011184e046460a81fd2fee192c18e85a10b9265f4a1e864f184a10e43db87bd0f5a2e7436586cf0da2676200ec01b0a22001c376957b13064ac44c480110fa25104bc784a70fba14cc2f68177003a007c62296db0232023454285ed0a66241c008800700361db461081fd2fee192c08283c70416168408f9912803f17b400386ed003655ec4c4890700221db42a6837708da1c5c61096cb03fa192c2d085cb0c9e65f42aa811d023602fcbbf8753035e0a140719700803b006c00386ed2af6260c958978f02ee51042f685330a22262448380110eda664c0fe864b0b42154c2aa811b0872009c045864f035e1de43de867729ce5c02008c00700361db4c2f86ed0fa20354abd8d8d131626244c188fb12824ac40088c23186e506cbc784a70a661c2c60b817712ae0a6c00e8511005a30c43c6830525364c1c5ea83ff2f89007638580070dda5f6439682b3163d004600386ed003655ec4c6882f0a9a617c06a8515136a4cfc00880390696127413280ef01ea01c2008c2272882474c60a4009983213cc60d40078436025c0038011001201ccc988995250a007400d8129321a007a00ec0070022086c04b800900e664c44cb878f0fa6198402d8535003a000406d8093019e27c402480aa803b016c00380110436025c004807332622654942899712222664452899b0be61e3c38580cd0166023c112802f12be4a9c09e91df003a118c1b881390d8e128c28890a3021a5184054830304860b42004c04d03fa086c04b8007002201543c7870b23e6265494288cd001200dc00d86ef18f606740478177000217040498155004607f406180f72e725f7405140378c12002410d8097000e004438591f3132e24444cc8941114a07f402a86210f1e033405985212f0e030c327864b015203dc18986f10f821ef40ec895d0046407c447827509160222004c3ff0436025c00380110e1647cc4cc889b03fa015430480650f3e002400d8521095e5e1c06180370c96503406b80a901ee0c4c08885cb0b921f043db87bd014202c4057829d1a725b74027827302a204fc37882c08013086c03283ff012e001c008870b23e6265494281fd18f60674047817705225d6408840078436025c06186f1000e17b400480730b72617c02d81fd0056192c05398010a4e149400d805107fe0194040874a80cb025c06c81d702190146253878d0cae0b748d480a303ae02a2004c0070436025c2f88050800f086c04b8007237e016c032807301aa0124cb080ab1332002403a861b22a501968df805b000e16e40fe86050c96144403298010035012610d80d5006d002610d80970092023c93a86c302ee0664049400780a2086c04b870b000e20049678791014e02ac9578c5f0221001e4cc899512824a1400480730b7201b406186f10436025c00380bd31a501b604791a3092a006a004c995250a265c4cc83ff0436025c3e9862100920354004808f006e14cc8d180ab01b2006c3c88045290a01e404940658dde086c04b870b32c20e544cc808f1282001c3944049800e16dc10d809726722504ad0801b01d2012406740558bea0132028c05b026a46ea026d85f00b5001e10d86971396035400393ad019e51f434c80a6800f1a5c3bd85b70436272ca0280d5000e025c000804d089e60ac29c879d0b6e029c028877b289e04c4a0280930c06661cc9381fd01564f7c091805f063e) (ReplayFast.packedGroup 5 0x54c5c04019800e006c008800d0002006460b941b1811006600484af000e148400c401b80220024257821b001a001c61b8521001e006610d92b30085003e10d8009001a30dc5948521000e2e2c8db898b1136120c10d8009000e003c5c58701008a0fc4a95863116c9004610d800d000e182458f8c37182e1c2ca0d91f318122654000882d236e2e02006c009000e00340c2803d295a10ac92e8a1901961c7c154991b192e10442579191050e65040f38bc500b2051430d812e801b0014003800b04362f7c2f895d1049e011a005c0070eda1dbc1e98bce800b0f0400480070dda086c00586090a425e1c0fe864b0c9e00140188009095e002c304852103fa192c327800501ae028402f978704360f0400386ed2af6262c44d800d28362c6c5ab83ef0c19003659480190ce9002e10d83c10b9e001c37680d5002e0cfc008801b32b2002c4c58983131a2ca400c806311364ac4417829f01a20034610822702ae4b5cb04997332b9003638f80cb04360354004861b001a0374678823a8037173c10d80d501e2001c0148c1331c20324023861b1809004610d80d5078203c4604821b186e0f0400386ed2af6506c4c18c17233e186ccce8bb30136052c12692991861002e00399591306467c3b6821b283617c4c40841d248a045402383c30c3603945d785b316ad002610d985f0036001c008800b0012301c33f84a732726384602879d003a02b4019401d80120044c2f80070016006c603867f31c217b40fe84a7327230140158c0d0dda162c00e8cd303ae051a004c0070016617c00d800100122c74583867f094e64e42f889dd0bda2c6c58f898b03fa23ec3bd812c80130004003800b30be006c011801f005a0d640fe91b71316260c47d8941233e00d4003867f0bda129cc9c870b0dda1dec2e0864d0c961444292852725e25f64c69872d08720acc34b8ac30b86158c2108d2f005e306c004853d01724a3c60c403583fa001c38586ed182a64bc2f68035000a1dec325851131a61cb434b82ff005e052492e99c2806b03c40eb8436805b1c2cc2f801b000e1bb401a83cb0ede00b201ac0070cfe129cc9c85f1182d00b66118a151829007e0008023003e0a54c938082803f1dec00080070016617c00d8cf9131623ec4a0801f06b207f4302876f025a2ec40169882803f0004003800b003603544e5933501e21a5cafc95a12322497400f40238016617c00d800703de0fc407f867f0be22e02005c01b30be30b40088c13165200d4610800700022e2c1f88023177a14e48db898b129a129c06f8349188a118c32b87090f2a002c34598cd16ca090450c8bde806b001c59480011716))) (q (ReplayFast.packedGroup 4 0x30b400580d5163a5174cb8400b843600040028007001600340078995105a2a5c1e59959180d003e0008c2d32c2499494c85ed0f1e309c02e8c14801b086c0008c2d0e16001400480070dda0ffc02b83db001a003c967992f184e4abc60a400f933226544a6882d2b062dfcac29539071a053412082630d2e30543448c26801b026c11397871845002e10d80010016015ca47801680170004002821b185a00043858007004a2c72002c07b00030014007800104362f7a000c011000e1c2c002800f00161bb40068bd10f1e506cae78bcf0002042a006c00d000a003c5ea81fd001216e4c00401180120034002800f17aa17b42fa8bd103fa1484013400f8022003c00487df0b6e048426d807d031602bc03382af26fd003e0048011001a003c00d8c08801f004462f81850032001c2c5879d001e003400499591306467c00e9883253e0ffc06385db2fc610ac00980ba803b2ecc00dc5b9092900660298010801f086c007800107ea0cb4004800d186e00443ce8199012a16e403b8113095e6004301819b01ad00460048007095e004400d8019003a148400f8b1b16fa46dc1f8898b11364acc0fe80c7281a183405080d6803f001c385941b23e614d44ca8359105a1e3c0038009236e138458c83e924ee00844908b0e803b001c0068c1700c2) (q (ReplayFast.packedGroup 2 0x4ce4215991b192e1d4403e97b1184a0f84a4e8c270d2e1c6402c400380066012005c00504360004616870b163a06143ef8009000e1bb462f83332dba5d6cbaa804b182a0d640f7829b0db62d64ce1878f0ede5d042d695cf184a124c3cf821d0bda1de422980bf273e4eea002d85f043600140008009000e) (ReplayFast.packedGroup 1 0xa985f000a000c0c2821b0002002400386ed185a2c74385800b17621e440f78b7f0ede46dca0a898b0a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37599 : (runProg 6 (evenMask 217) (s37599,get4 s37599 0) p37599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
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
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3232 u64 64),Z7406,(R u1 Z4 1)⟩,⟨(R u78 Z799 78),(R (R Z4317 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1564,(R (R Z5596 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u79 Z2431 79),Z6820,(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u68 Z174 68),Z3477,Z7520,(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R (R Z4465 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z5990,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2613,(R (R Z6967 u46 46) u110 110),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z3692,(R (R Z7678 u46 46) u110 110),(R u1 Z396 1)⟩,⟨Z1186,(R (R (R Z5060 u32 32) u86 86) u96 96),Z1186,Z1186⟩,⟨(R u103 Z2014 103),Z6354,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2785 117),Z7113,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3868,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1363,(R (R Z5345 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2212,Z6678,Z2212,Z2212⟩,⟨(R u121 Z2978 121),Z7227,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3302 124),Z7432,(R u65 Z26 65)⟩,⟨Z877,(R (R Z4370 u32 32) u96 96),Z877,Z877⟩,⟨Z1659,(R (R Z5624 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2454,Z6857,Z2454,Z2454⟩⟩,⟨⟨Z228,Z3538,(R (R Z7557 u46 46) u110 110),Z228⟩,⟨(R u53 Z1033 53),Z4562,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1864 68),Z6082,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,Z7016,Z2678,Z2678⟩⟩,⟨⟨(R Z461 u14 14),Z3733,(R (R Z7728 u46 46) u110 110),(R Z461 u14 14)⟩,⟨(R u57 Z1242 57),(R (R (R Z5121 u32 32) u86 86) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2058 103),(R (R Z6434 u46 46) u110 110),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2865,(R Z7144 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z3922 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1393,Z5402,Z1393,Z1393⟩,⟨Z2242,Z6720,Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R (R Z7261 u46 46) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3372,Z7466,(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R (R Z4429 u32 32) u96 96),Z917,Z917⟩,⟨Z1724,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1724,Z1724⟩,⟨Z2497,Z6884,Z2497,Z2497⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3581,Z7616,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1099,Z4614,Z1099,Z1099⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z7048,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3778,(R Z7768 u64 64),(R u79 Z525 79)⟩,⟨Z1291,(R Z5177 u86 86),Z1291,Z1291⟩,⟨(R u121 Z2121 121),Z6494,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R (R Z7163 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4186 u86 86),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨(R u124 Z2280 124),Z6749,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3097 124),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3420,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u4 Z157 4)⟩,⟨Z958,(R (R Z4445 u32 32) u96 96),Z958,Z958⟩,⟨Z1764,Z5802,Z1764,Z1764⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6913 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z353 4),Z3629,(R (R Z7648 u46 46) u110 110),(R u4 Z353 4)⟩,⟨Z1162,Z4656,Z1162,Z1162⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u117 Z2749 117),Z7079,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3808,(R (R Z7813 u46 46) u110 110),(R u4 Z564 4)⟩,⟨Z1328,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1328,Z1328⟩,⟨Z2177,Z6606,Z2177,Z2177⟩,⟨(R u121 Z2942 121),Z7194,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4261 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1496,Z5545,Z1496,Z1496⟩,⟨Z2334,Z6785,Z2334,Z2334⟩,⟨Z3158,Z7371,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3237,Z7411,(R u1 Z11 1)⟩,⟨(R u1 Z819 1),Z4322,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5610 u32 32) u96 96),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6824,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩⟩,⟨⟨(R u1 Z181 1),Z3491,(R Z7530 u64 64),(R u1 Z181 1)⟩,⟨(R u68 Z1004 68),Z4474,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6022,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6975,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z3712,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u65 Z418 65)⟩,⟨Z1198,(R Z5076 u86 86),Z1198,Z1198⟩,⟨(R u103 Z2026 103),Z6382,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2807 53),(R Z7117 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3876,(R Z7848 u64 64),(R u78 Z631 78)⟩,⟨Z1372,(R (R Z5350 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2219,(R (R Z6690 u46 46) u110 110),Z2219,Z2219⟩,⟨(R u121 Z2982 121),Z7233,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,Z7438,(R u65 Z30 65)⟩,⟨Z888,Z4382,Z888,Z888⟩,⟨(R u1 Z1677 1),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2472,Z6867,Z2472,Z2472⟩⟩,⟨⟨(R Z253 u14 14),Z3545,(R (R (R Z7563 u46 46) u64 64) u110 110),(R Z253 u14 14)⟩,⟨(R u117 Z1064 117),Z4570,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1881 53),Z6110,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u124 Z2694 124),Z7025,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z466 u14 14),Z3739,Z7742,(R Z466 u14 14)⟩,⟨(R u57 Z1254 57),(R (R (R Z5126 u32 32) u86 86) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,Z6450,Z2067,Z2067⟩,⟨(R Z2880 u64 64),(R Z7151 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4134 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1415 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2249,Z6731,Z2249,Z2249⟩,⟨(R u121 Z3040 121),Z7270,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3378,Z7472,(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R (R Z4433 u32 32) u96 96),Z938,Z938⟩,⟨Z1738,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1738,Z1738⟩,⟨(R Z2501 u110 110),Z6890,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u103 Z323 103),Z3586,Z7625,(R u103 Z323 103)⟩,⟨Z1134,Z4626,Z1134,Z1134⟩,⟨(R Z1945 u46 46),Z6210,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2736 53),Z7053,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3786,Z7785,(R u79 Z532 79)⟩,⟨Z1300,(R (R Z5189 u86 86) u120 120),Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6526,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2930 121),(R (R Z7167 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4201 u32 32) u96 96),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1469,(R Z5505 u120 120),Z1469,Z1469⟩,⟨(R u124 Z2285 124),Z6758,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3101 124),Z7312,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3427,Z7501,(R u68 Z162 68)⟩,⟨Z967,(R (R Z4449 u32 32) u96 96),Z967,Z967⟩,⟨Z1789,(R Z5819 u120 120),Z1789,Z1789⟩,⟨Z2581,Z6938,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z367 68),Z3637,Z7660,(R u68 Z367 68)⟩,⟨Z1166,Z4671,Z1166,Z1166⟩,⟨(R Z1974 u110 110),Z6306,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2753,Z7084,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3828,(R (R Z7819 u46 46) u110 110),(R u68 Z580 68)⟩,⟨Z1337,(R Z5288 u120 120),Z1337,Z1337⟩,⟨Z2186,(R Z6626 u64 64),Z2186,Z2186⟩,⟨Z2946,(R (R Z7198 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z756 79),Z4266,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1500,Z5565,Z1500,Z1500⟩,⟨(R Z2346 u110 110),(R (R Z6789 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7386,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3247,(R Z7422 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4340,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1593 79),(R (R Z5615 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u79 Z2440 79),(R Z6828 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u65 Z206 65),Z3500,(R Z7545 u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),Z4486,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6042,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z427 65),Z3719,Z7706,(R u65 Z427 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5101 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2030,(R Z6398 u64 64),Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z7126,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z638 79),Z3880,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨Z2224,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z7238,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,(R Z7443 u64 64),(R u65 Z34 65)⟩,⟨Z894,(R Z4406 u120 120),Z894,Z894⟩,⟨(R u65 Z1694 65),(R (R Z5633 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2479 u64 64),Z6872,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z3551,Z7573,(R u78 Z269 78)⟩,⟨(R Z1070 u86 86),Z4590,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1903 117),Z6130,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2707 124),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z479 78),Z3758,Z7754,(R u78 Z479 78)⟩,⟨(R u121 Z1271 121),(R Z5157 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2885 u64 64),Z7155,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4140 u32 32) u86 86) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1422,(R (R Z5435 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2267 u60 60),Z6737,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3087 124),(R (R Z7279 u46 46) u110 110),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3385,Z7476,(R u68 (R u65 Z116 65) 68)⟩,⟨Z944,(R (R Z4437 u32 32) u96 96),Z944,Z944⟩,⟨Z1749,Z5680,Z1749,Z1749⟩,⟨Z2505,Z6898,Z2505,Z2505⟩⟩,⟨⟨(R u4 Z339 4),Z3594,(R Z7632 u64 64),(R u4 Z339 4)⟩,⟨Z1151,(R Z4634 u120 120),Z1151,Z1151⟩,⟨(R Z1949 u46 46),(R Z6230 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),Z7068,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3794,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z548 4)⟩,⟨Z1310,(R (R Z5222 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨(R u121 Z2934 121),(R Z7172 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4214,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1473,(R (R Z5512 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2308,Z6767,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7337,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3443,Z7506,(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),(R Z5859 u120 120),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2598,Z6944,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z377 68),Z3647,(R Z7666 u64 64),(R u68 Z377 68)⟩,⟨Z1175,(R Z4694 u120 120),Z1175,Z1175⟩,⟨(R u103 Z2005 103),Z6326,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2757 53),(R Z7094 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3835,Z7825,(R u68 Z589 68)⟩,⟨Z1341,(R Z5323 u120 120),Z1341,Z1341⟩,⟨Z2190,Z6646,Z2190,Z2190⟩,⟨(R u57 Z2954 57),Z7204,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4290,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1518,Z5586,Z1518,Z1518⟩,⟨Z2404,Z6794,Z2404,Z2404⟩,⟨(R Z3205 u110 110),(R Z7397 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,Z7428,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4354 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1597,(R (R Z5619 u32 32) u96 96),Z1597,Z1597⟩,⟨(R u103 Z2444 103),Z6846,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u65 Z213 65),Z3530,Z7552,(R u65 Z213 65)⟩,⟨Z1018,Z4506,Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z6058,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R Z6991 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z436,Z3727,(R (R Z7719 u46 46) u110 110),Z436⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5117 u32 32) u86 86) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2047,Z6410,Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R (R Z7133 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3884,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1389,Z5389,Z1389,Z1389⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7246,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,(R (R Z7457 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z913 u86 86),(R (R Z4421 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1712,(R (R Z5638 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2487,(R (R Z6878 u46 46) u110 110),Z2487,Z2487⟩⟩,⟨⟨(R Z304 u39 39),Z3574,(R Z7577 u64 64),(R Z304 u39 39)⟩,⟨Z1088,Z4598,Z1088,Z1088⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6166 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),Z7041,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z503,Z3762,(R (R Z7759 u46 46) u110 110),Z503⟩,⟨(R u121 Z1279 121),(R Z5164 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6484,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2918 57),(R (R Z7159 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4158 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u124 Z1430 124),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2274 124),Z6743,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3092 124),Z7285,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,Z7481,(R u4 Z152 4)⟩,⟨Z950,(R (R Z4441 u32 32) u96 96),Z950,Z950⟩,⟨Z1760,Z5778,Z1760,Z1760⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6904,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z3611,Z7641,(R u4 Z346 4)⟩,⟨Z1157,Z4650,Z1157,Z1157⟩,⟨Z1957,(R (R Z6277 u46 46) u110 110),Z1957,Z1957⟩,⟨(R u117 Z2744 117),Z7075,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3801,Z7801,(R u4 Z557 4)⟩,⟨Z1319,(R (R Z5239 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2161 u46 46),Z6562,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2938 121),Z7188,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4236,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1479,(R (R Z5516 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2318 u46 46),Z6780,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7345,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3469,(R Z7511 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R (R Z4461 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,⟨Z2608,(R (R Z6955 u46 46) u110 110),Z2608,Z2608⟩⟩,⟨⟨Z387,Z3674,(R (R Z7674 u46 46) u110 110),Z387⟩,⟨Z1179,Z4731,Z1179,Z1179⟩,⟨(R u103 Z2010 103),Z6338,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2761 53),Z7107,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z618,Z3841,(R (R Z7833 u46 46) u110 110),Z618⟩,⟨Z1349,(R (R Z5340 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2198,Z6662,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7211 u46 46) u110 110),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4309,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u78 Z1536 78),(R (R Z5591 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2427 u15 15) u39 39),Z6806,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨(R Z3209 u110 110),Z7401,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3233 u64 64),(R (R Z7407 u46 46) u110 110),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4318 u32 32) u96 96),Z811,Z811⟩,⟨Z1566,(R (R Z5597 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u103 Z2432 103),Z6821,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨Z175,Z3486,Z7523,Z175⟩,⟨(R u4 Z990 4),(R (R Z4466 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6002,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2622,Z6971,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z398 1),Z3696,Z7679,(R u1 Z398 1)⟩,⟨Z1189,(R Z5063 u86 86),Z1189,Z1189⟩,⟨(R u103 Z2021 103),Z6358,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2787 117),(R (R Z7114 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3873,(R (R Z7843 u46 46) u110 110),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1364,(R (R Z5346 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2215,Z6682,Z2215,Z2215⟩,⟨(R u121 Z2979 121),Z7228,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3314 u96 96) u120 120),(R Z7433 u64 64),(R u65 Z27 65)⟩,⟨Z882,(R (R Z4371 u32 32) u96 96),Z882,Z882⟩,⟨(R u1 Z1663 1),(R (R Z5625 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R (R Z6859 u46 46) u110 110),Z2459,Z2459⟩⟩,⟨⟨Z244,Z3539,(R Z7560 u64 64),Z244⟩,⟨(R u53 Z1038 53),Z4564,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R (R Z6086 u46 46) u110 110),Z1871,Z1871⟩,⟨Z2679,(R (R Z7018 u46 46) u110 110),Z2679,Z2679⟩⟩,⟨⟨(R Z462 u14 14),Z3735,(R (R (R Z7729 u46 46) u64 64) u110 110),(R Z462 u14 14)⟩,⟨(R u57 Z1244 57),(R (R (R Z5122 u32 32) u86 86) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2060 103),Z6442,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2866,Z7146,Z2866,Z2866⟩⟩,⟨⟨(R u78 Z686 78),(R Z4126 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1394,Z5407,Z1394,Z1394⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z7265,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,Z7468,(R u68 (R u65 Z65 65) 68)⟩,⟨Z922,(R (R Z4430 u32 32) u96 96),Z922,Z922⟩,⟨Z1726,(R (R Z5645 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2498,Z6886,Z2498,Z2498⟩⟩,⟨⟨(R u103 Z317 103),Z3582,Z7620,(R u103 Z317 103)⟩,⟨Z1100,Z4618,Z1100,Z1100⟩,⟨Z1928,Z6190,Z1928,Z1928⟩,⟨(R u53 Z2731 53),(R (R Z7049 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3780,Z7770,(R u79 Z526 79)⟩,⟨Z1294,(R (R Z5179 u86 86) u120 120),Z1294,Z1294⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),Z7164,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4188 u86 86),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1450,Z5475,Z1450,Z1450⟩,⟨Z2281,Z6752,Z2281,Z2281⟩,⟨(R u124 Z3098 124),(R Z7292 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3422,(R Z7487 u64 64),(R u4 Z158 4)⟩,⟨Z961,(R (R Z4446 u32 32) u96 96),Z961,Z961⟩,⟨Z1765,Z5809,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6920,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z361 68),Z3632,Z7650,(R u68 Z361 68)⟩,⟨Z1163,(R Z4658 u120 120),Z1163,Z1163⟩,⟨(R Z1971 u110 110),Z6295,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2750 117),Z7080,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3823,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u4 Z566 4)⟩,⟨Z1331,(R (R Z5245 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2183 u110 110),Z6610,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2943 121),Z7195,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4262 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1497,Z5550,Z1497,Z1497⟩,⟨(R Z2342 u110 110),Z6786,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7383,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3243,Z7415,(R u1 Z12 1)⟩,⟨(R u1 Z828 1),Z4330,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1590,(R (R Z5611 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u79 Z2437 79),(R (R Z6825 u46 46) u110 110),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u1 Z186 1),Z3493,Z7531,(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z4478,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),(R Z6026 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z6976,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3713,(R Z7686 u64 64),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5079 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2027 103),(R (R Z6386 u46 46) u110 110),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2808 53),Z7120,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3877,(R (R Z7849 u46 46) u110 110),(R u78 Z633 78)⟩,⟨Z1373,(R (R Z5351 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2220,(R (R Z6694 u46 46) u110 110),Z2220,Z2220⟩,⟨Z2999,(R (R Z7234 u46 46) u110 110),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7439,(R u65 Z31 65)⟩,⟨Z889,Z4386,Z889,Z889⟩,⟨Z1680,(R (R Z5630 u32 32) u96 96),Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6868 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z254 u14 14),Z3546,(R Z7566 u64 64),(R Z254 u14 14)⟩,⟨(R u117 Z1065 117),Z4582,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z6114,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2700 124),(R Z7026 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3741,(R (R Z7744 u46 46) u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),(R Z5131 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,Z6454,Z2071,Z2071⟩,⟨(R Z2881 u64 64),Z7152,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1418 u60 60),(R (R Z5431 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2253,Z6733,Z2253,Z2253⟩,⟨(R u121 Z3041 121),Z7272,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3380,(R Z7473 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z4434 u32 32) u96 96),Z940,Z940⟩,⟨Z1743,(R (R Z5652 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2502 u110 110),Z6895,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3589,(R (R Z7627 u46 46) u110 110),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1135,Z4628,Z1135,Z1135⟩,⟨(R Z1946 u46 46),Z6214,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2737 117),Z7062,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z535,Z3787,(R Z7786 u64 64),Z535⟩,⟨Z1301,(R (R Z5195 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2131,(R Z6530 u64 64),Z2131,Z2131⟩,⟨(R u121 Z2931 121),(R (R Z7168 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4202 u32 32) u96 96),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1470,Z5508,Z1470,Z1470⟩,⟨(R u124 Z2287 124),Z6762,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3102 124),Z7318,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3428,Z7502,(R u68 Z163 68)⟩,⟨Z968,(R (R Z4450 u32 32) u96 96),Z968,Z968⟩,⟨(R u103 Z1796 103),(R Z5834 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2582,Z6940,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z371 68),Z3641,Z7661,(R u68 Z371 68)⟩,⟨Z1167,Z4676,Z1167,Z1167⟩,⟨(R Z1975 u110 110),Z6310,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2754 53),Z7087,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3829,Z7820,(R u68 Z581 68)⟩,⟨Z1338,(R Z5303 u120 120),Z1338,Z1338⟩,⟨(R Z2187 u110 110),Z6634,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2951 57),Z7200,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4274,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1505,(R Z5568 u120 120),Z1505,Z1505⟩,⟨Z2347,Z6790,Z2347,Z2347⟩,⟨(R Z3183 u46 46),(R Z7387 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3258,Z7423,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4342,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,(R (R Z5616 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u103 Z2441 103),Z6831,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨(R u65 Z207 65),Z3501,Z7546,(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),Z4488,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6046,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z6984,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z428 65),Z3722,Z7710,(R u65 Z428 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z5102 u32 32) u86 86) u96 96),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2042,(R Z6400 u64 64),Z2042,Z2042⟩,⟨(R u53 Z2821 53),(R Z7127 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z639 79),Z3881,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1379,Z5381,Z1379,Z1379⟩,⟨Z2225,(R Z6705 u64 64),Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z7240,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z7445,Z35⟩,⟨Z899,Z4414,Z899,Z899⟩,⟨(R u65 Z1700 65),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6873 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R Z277 u86 86),Z3563,(R (R Z7574 u46 46) u110 110),(R Z277 u86 86)⟩,⟨Z1079,Z4592,Z1079,Z1079⟩,⟨(R u117 Z1905 117),Z6150,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u120 120),Z7037,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u78 Z485 78),Z3759,(R (R Z7755 u46 46) u110 110),(R u78 Z485 78)⟩,⟨(R u121 Z1274 121),(R Z5158 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R (R Z6477 u46 46) u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),Z7156,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4142 u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1423,(R (R Z5436 u32 32) u96 96),Z1423,Z1423⟩,⟨(R Z2268 u60 60),Z6740,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3088 124),Z7280,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3386,Z7477,(R u68 (R u65 Z117 65) 68)⟩,⟨Z945,(R (R Z4438 u32 32) u96 96),Z945,Z945⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨(R Z2506 u110 110),Z6899,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u4 Z340 4),Z3595,Z7635,(R u4 Z340 4)⟩,⟨Z1153,(R Z4636 u120 120),Z1153,Z1153⟩,⟨(R Z1950 u46 46),Z6238,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),Z7070,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3797,(R Z7795 u64 64),(R u4 Z551 4)⟩,⟨Z1313,(R (R Z5235 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2157 u46 46),Z6550,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2935 121),Z7176,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4220,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1474,(R (R Z5513 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2310,Z6768,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7339 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3445,(R (R Z7508 u46 46) u110 110),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),Z5862,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2602,(R Z6945 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z378 68),Z3651,(R (R Z7669 u46 46) u110 110),(R u68 Z378 68)⟩,⟨Z1176,Z4706,Z1176,Z1176⟩,⟨(R u103 Z2007 103),Z6330,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2758 53),Z7101,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3837,(R (R Z7828 u46 46) u110 110),(R u68 Z590 68)⟩,⟨Z1346,(R (R Z5327 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2194,(R Z6650 u64 64),Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z7205,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4291,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5588 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2407,Z6798,Z2407,Z2407⟩,⟨Z3206,Z7398,Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3291 124),Z7429,(R u65 Z23 65)⟩,⟨Z859,Z4362,Z859,Z859⟩,⟨(R u79 Z1598 79),(R (R Z5620 u32 32) u96 96),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6847 u64 64),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩⟩,⟨⟨(R u65 Z218 65),Z3531,(R (R Z7553 u46 46) u110 110),(R u65 Z218 65)⟩,⟨Z1023,Z4510,Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z6062,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,(R (R Z7005 u46 46) u110 110),Z2669,Z2669⟩⟩,⟨⟨Z440,Z3729,Z7720,Z440⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z5118 u32 32) u86 86) u96 96),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7135,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3885,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1390,Z5390,Z1390,Z1390⟩,⟨Z2239,Z6714,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7249,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,Z7461,(R u4 (R u1 Z39 1) 4)⟩,⟨Z914,(R (R Z4422 u32 32) u96 96),Z914,Z914⟩,⟨Z1717,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1717,Z1717⟩,⟨Z2488,(R (R Z6879 u46 46) u110 110),Z2488,Z2488⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3575,Z7586,(R (R Z306 u15 15) u39 39)⟩,⟨Z1090,Z4600,Z1090,Z1090⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6168 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),Z7042,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3763,Z7761,(R Z514 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5165 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6486,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2920 57),Z7160,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4166 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u124 Z1435 124),(R (R Z5441 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2276 124),(R (R Z6744 u46 46) u110 110),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3094 124),(R Z7286 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,(R Z7482 u64 64),(R u4 Z153 4)⟩,⟨Z952,(R (R Z4442 u32 32) u96 96),Z952,Z952⟩,⟨Z1761,Z5788,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6905,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),Z3613,(R Z7642 u64 64),(R u4 Z347 4)⟩,⟨Z1158,Z4651,Z1158,Z1158⟩,⟨Z1962,(R (R Z6278 u46 46) u110 110),Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z7076,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3803,(R (R Z7804 u46 46) u110 110),(R u4 Z560 4)⟩,⟨Z1320,(R (R Z5240 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2164,(R Z6566 u64 64),Z2164,Z2164⟩,⟨(R u121 Z2939 121),Z7190,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4251,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1484,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1484,Z1484⟩,⟨(R Z2319 u46 46),Z6781,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7351,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3470,Z7512,(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z4462 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z5974,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2609,Z6957,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z389 1),Z3675,Z7675,(R u1 Z389 1)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨(R u103 Z2011 103),Z6342,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2762 53),Z7108,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z619,Z3854,Z7835,Z619⟩,⟨Z1351,(R (R Z5342 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7213,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4311,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u78 Z1545 78),(R (R Z5592 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2428,Z6810,Z2428,Z2428⟩,⟨Z3211,Z7403,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),Z7409,(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R (R Z4319 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,(R (R Z5608 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u79 Z2434 79),Z6822,(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u1 Z176 1),Z3488,(R (R Z7527 u46 46) u110 110),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R (R Z4467 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R (R Z6014 u46 46) u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6972,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z404 1),Z3707,(R (R Z7682 u46 46) u110 110),(R u1 Z404 1)⟩,⟨Z1192,(R Z5072 u86 86),Z1192,Z1192⟩,⟨(R u103 Z2024 103),Z6362,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7115,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3874,(R (R Z7844 u46 46) u110 110),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1367,(R (R Z5347 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2216,(R Z6686 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2980 121),Z7230,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z7434,(R u65 Z28 65)⟩,⟨Z885,(R (R Z4372 u32 32) u96 96),Z885,Z885⟩,⟨(R u1 Z1666 1),(R (R Z5626 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6860,Z2461,Z2461⟩⟩,⟨⟨(R Z249 u14 14),Z3540,(R (R Z7561 u46 46) u110 110),(R Z249 u14 14)⟩,⟨(R u53 Z1043 53),Z4566,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z6094,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2690 u60 60),Z7022,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z464,Z3737,Z7730,Z464⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5123 u32 32) u86 86) u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2061 103),(R Z6446 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2872,(R (R Z7148 u46 46) u110 110),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z689 78),(R Z4127 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1396,Z5411,Z1396,Z1396⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,⟨(R u121 Z3038 121),Z7266,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨Z88,Z3375,Z7469,Z88⟩,⟨Z928,(R (R Z4431 u32 32) u96 96),Z928,Z928⟩,⟨Z1729,(R (R Z5646 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2499,Z6887,Z2499,Z2499⟩⟩,⟨⟨(R u79 Z321 79),Z3583,Z7621,(R u79 Z321 79)⟩,⟨Z1101,Z4622,Z1101,Z1101⟩,⟨Z1931,Z6194,Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z7051,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z529,Z3782,(R (R Z7778 u46 46) u110 110),Z529⟩,⟨Z1296,(R Z5186 u86 86),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z6514,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2928 57),Z7165,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4190,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1453,Z5476,Z1453,Z1453⟩,⟨(R u124 Z2282 124),Z6753,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3099 124),Z7301,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3424,(R Z7488 u64 64),(R u68 Z160 68)⟩,⟨Z964,(R (R Z4447 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1787 u39 39),(R Z5813 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2560,Z6932,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z365 68),Z3633,(R (R Z7656 u46 46) u110 110),(R u68 Z365 68)⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨(R Z1972 u110 110),Z6298,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2751 117),(R Z7081 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3826,(R Z7816 u64 64),(R u68 Z574 68)⟩,⟨Z1335,(R (R Z5246 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2184 u110 110),(R (R Z6614 u46 46) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z2944 121),Z7196,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4263 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1498,(R Z5555 u120 120),Z1498,Z1498⟩,⟨(R Z2344 u110 110),Z6787,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3180 u64 64),(R (R Z7384 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3244,Z7417,(R u1 Z13 1)⟩,⟨Z833,Z4334,Z833,Z833⟩,⟨(R u79 Z1591 79),(R (R Z5612 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u103 Z2438 103),Z6826,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨(R u1 Z192 1),Z3495,Z7540,(R u1 Z192 1)⟩,⟨(R u68 Z1008 68),Z4480,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z6028 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,Z6977,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z422 65),Z3716,(R Z7687 u64 64),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R Z5088 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2028 103),Z6390,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2810 53),Z7122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3878,(R (R (R Z7850 u46 46) u64 64) u110 110),(R u78 Z635 78)⟩,⟨Z1374,Z5357,Z1374,Z1374⟩,⟨Z2222,(R (R (R Z6697 u46 46) u64 64) u110 110),Z2222,Z2222⟩,⟨(R u57 Z3010 57),Z7236,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,(R (R Z7440 u46 46) u110 110),(R u65 Z32 65)⟩,⟨Z890,Z4394,Z890,Z890⟩,⟨(R u65 Z1689 65),(R (R Z5631 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6869,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z256 78),Z3547,Z7567,(R u78 Z256 78)⟩,⟨(R u117 Z1067 117),Z4584,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),Z6122,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2701 124),(R (R Z7031 u46 46) u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z473 78),Z3750,Z7746,(R u78 Z473 78)⟩,⟨(R u121 Z1268 121),(R Z5136 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),Z6466,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2883 u64 64),Z7153,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5433 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2264,Z6734,Z2264,Z2264⟩,⟨(R u124 Z3084 124),(R (R Z7274 u46 46) u110 110),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3382,Z7474,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R (R Z4435 u32 32) u96 96),Z941,Z941⟩,⟨Z1744,Z5666,Z1744,Z1744⟩,⟨(R Z2503 u110 110),Z6896,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z334,Z3591,(R (R Z7628 u46 46) u110 110),Z334⟩,⟨Z1137,Z4630,Z1137,Z1137⟩,⟨Z1947,(R (R Z6218 u46 46) u110 110),Z1947,Z1947⟩,⟨(R u117 Z2738 117),Z7066,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z538 79),Z3789,(R (R Z7791 u46 46) u110 110),(R u79 Z538 79)⟩,⟨Z1302,(R (R Z5209 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨(R u121 Z2932 121),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4203 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1471,(R (R Z5509 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2290,(R Z6763 u64 64),Z2290,Z2290⟩,⟨(R u124 Z3103 124),(R Z7319 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3430,Z7503,(R u68 Z164 68)⟩,⟨Z969,(R (R Z4451 u32 32) u96 96),Z969,Z969⟩,⟨(R u103 Z1797 103),(R Z5839 u120 120),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2583,Z6941,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z372 68),Z3642,(R (R Z7663 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1169,(R Z4678 u120 120),Z1169,Z1169⟩,⟨(R Z1976 u110 110),Z6318,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2755 53),Z7089,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3830,Z7821,(R u68 Z586 68)⟩,⟨Z1339,(R (R Z5314 u32 32) u96 96),Z1339,Z1339⟩,⟨(R Z2188 u110 110),(R (R Z6638 u46 46) u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2952 57),(R Z7201 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4278,Z758,Z758⟩,⟨Z1507,Z5576,Z1507,Z1507⟩,⟨Z2401,Z6791,Z2401,Z2401⟩,⟨Z3197,Z7390,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3259,Z7426,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4346,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1595 79),(R (R Z5617 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R Z6835 u46 46) u110 110),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩⟩,⟨⟨(R u65 Z208 65),Z3505,Z7550,(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),Z4490,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6050,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,(R (R Z6988 u46 46) u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3725,(R (R Z7714 u46 46) u110 110),(R u65 Z430 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5114 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2044,Z6402,Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z7129,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3882,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨Z2236,(R Z6706 u64 64),Z2236,Z2236⟩,⟨(R u57 Z3014 57),Z7242,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z7447,(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,Z4419,Z905,Z905⟩,⟨(R u65 Z1703 65),(R (R Z5636 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2485,Z6876,Z2485,Z2485⟩⟩,⟨⟨Z281,Z3566,Z7575,Z281⟩,⟨Z1082,Z4594,Z1082,Z1082⟩,⟨(R u117 Z1907 117),(R (R Z6154 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z7038,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z490,Z3760,Z7757,Z490⟩,⟨(R u121 Z1276 121),(R Z5159 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R (R Z6478 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2916 57),(R Z7157 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4150 u86 86),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u124 Z1424 124),(R (R Z5437 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2269,Z6741,Z2269,Z2269⟩,⟨(R u124 Z3089 124),Z7281,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3388,(R Z7478 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z947,(R (R Z4439 u32 32) u96 96),Z947,Z947⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3596,Z7637,(R u4 Z341 4)⟩,⟨Z1155,Z4642,Z1155,Z1155⟩,⟨Z1951,Z6254,Z1951,Z1951⟩,⟨(R u117 Z2742 117),Z7071,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3799,Z7797,(R u4 Z554 4)⟩,⟨Z1315,(R (R Z5237 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2159 u46 46),(R (R Z6553 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2936 121),Z7182,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4224,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1475,(R (R Z5514 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2313,Z6777,Z2313,Z2313⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7341,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3446,Z7509,(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1808 103),Z5868,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2605,Z6947,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z379 68),Z3671,Z7671,(R u68 Z379 68)⟩,⟨Z1177,Z4707,Z1177,Z1177⟩,⟨(R u103 Z2008 103),(R (R Z6333 u46 46) u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2759 53),(R (R Z7103 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3839,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z592 68)⟩,⟨Z1347,Z5331,Z1347,Z1347⟩,⟨Z2195,Z6654,Z2195,Z2195⟩,⟨(R u57 Z2956 57),Z7207,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R Z4298 u120 120),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1532 78),(R (R Z5589 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,Z6804,Z2413,Z2413⟩,⟨(R Z3207 u110 110),Z7399,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3293,(R (R Z7430 u46 46) u110 110),(R u65 Z24 65)⟩,⟨Z864,Z4367,Z864,Z864⟩,⟨(R u79 Z1599 79),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u79 Z2446 79),(R (R Z6852 u46 46) u110 110),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u65 Z219 65),Z3534,Z7555,(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),Z4556,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z6074,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2670,Z7010,Z2670,Z2670⟩⟩,⟨⟨Z450,Z3730,Z7721,Z450⟩,⟨Z1235,(R (R (R Z5119 u32 32) u86 86) u96 96),Z1235,Z1235⟩,⟨(R Z2055 u39 39),Z6422,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2847 117),Z7139,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3886,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1391,Z5396,Z1391,Z1391⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7251,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z7462,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z915 u86 86),(R (R Z4423 u32 32) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1720,(R (R Z5641 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2489,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2489,Z2489⟩⟩,⟨⟨Z310,Z3577,(R (R Z7601 u46 46) u110 110),Z310⟩,⟨Z1093,Z4602,Z1093,Z1093⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z7046,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3775,(R (R Z7764 u46 46) u110 110),(R Z515 u15 15)⟩,⟨Z1282,(R Z5171 u86 86),Z1282,Z1282⟩,⟨(R u121 Z2117 121),(R Z6490 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2921 57),Z7161,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4174 u86 86) u120 120),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u124 Z1436 124),(R (R Z5442 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u124 Z2278 124),Z6746,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3095 124),(R (R Z7287 u46 46) u110 110),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,(R (R Z7483 u46 46) u110 110),(R u4 Z154 4)⟩,⟨Z954,(R (R Z4443 u32 32) u96 96),Z954,Z954⟩,⟨Z1762,(R Z5792 u120 120),Z1762,Z1762⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6907,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3620,Z7644,(R u4 Z351 4)⟩,⟨Z1160,Z4652,Z1160,Z1160⟩,⟨Z1963,(R Z6292 u64 64),Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z7077,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3805,Z7806,(R u4 Z561 4)⟩,⟨Z1325,(R (R Z5241 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2166,Z6578,Z2166,Z2166⟩,⟨(R u121 Z2940 121),Z7191,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4254,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1487,(R (R Z5519 u32 32) u96 96),Z1487,Z1487⟩,⟨(R Z2320 u46 46),Z6782,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3471,Z7514,(R u68 Z172 68)⟩,⟨(R u4 Z986 4),(R (R Z4463 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z5982,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2610,(R Z6958 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z392 1),Z3677,Z7676,(R u1 Z392 1)⟩,⟨Z1181,(R Z5058 u86 86),Z1181,Z1181⟩,⟨(R u103 Z2012 103),(R Z6346 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2763 53),Z7110,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3861,(R (R Z7837 u46 46) u110 110),(R (R Z620 u14 14) u15 15)⟩,⟨Z1355,(R (R Z5343 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2210,(R Z6670 u64 64),Z2210,Z2210⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7214 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4312,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u103 Z2429 103),Z6816,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3229,Z7404,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3235 u64 64),(R Z7410 u64 64),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),(R (R Z4320 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1571,(R (R Z5609 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u103 Z2435 103),Z6823,(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨(R u1 Z180 1),Z3489,Z7529,(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),(R (R Z4468 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6018,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6973,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z3710,(R (R Z7683 u46 46) u110 110),(R u65 Z415 65)⟩,⟨Z1195,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1195,Z1195⟩,⟨(R u103 Z2025 103),Z6374,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2806,Z7116,Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3875,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1368,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1368,Z1368⟩,⟨Z2217,(R (R Z6689 u46 46) u110 110),Z2217,Z2217⟩,⟨(R u121 Z2981 121),Z7232,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z7436,(R u65 Z29 65)⟩,⟨Z887,Z4374,Z887,Z887⟩,⟨(R u1 Z1668 1),(R (R Z5627 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z6861,Z2463,Z2463⟩⟩,⟨⟨(R Z250 u14 14),Z3543,(R (R Z7562 u46 46) u110 110),(R Z250 u14 14)⟩,⟨(R u117 Z1062 117),Z4567,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R Z6098 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2691 u60 60),(R (R Z7023 u46 46) u110 110),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z465 u14 14),Z3738,Z7733,(R Z465 u14 14)⟩,⟨(R u57 Z1253 57),(R (R (R Z5125 u32 32) u86 86) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2065 103),(R Z6448 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2878,Z7150,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z690 78),(R Z4130 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1397,(R Z5414 u120 120),Z1397,Z1397⟩,⟨Z2247,Z6729,Z2247,Z2247⟩,⟨(R u121 Z3039 121),(R (R Z7268 u46 46) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3376,(R (R Z7470 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R (R Z4432 u32 32) u96 96),Z935,Z935⟩,⟨Z1734,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1734,Z1734⟩,⟨Z2500,Z6889,Z2500,Z2500⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3585,(R Z7622 u64 64),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1129,Z4624,Z1129,Z1129⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R Z7052 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3783,Z7782,(R u79 Z531 79)⟩,⟨Z1299,(R (R Z5188 u86 86) u120 120),Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R (R Z6518 u46 46) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),(R Z7166 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4198,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1464,(R Z5484 u120 120),Z1464,Z1464⟩,⟨(R u124 Z2284 124),Z6756,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3100 124),Z7305,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3425,Z7499,(R u68 Z161 68)⟩,⟨Z966,(R (R Z4448 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1788 u39 39),Z5816,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2576,Z6934,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z366 68),Z3635,(R Z7659 u64 64),(R u68 Z366 68)⟩,⟨Z1165,Z4670,Z1165,Z1165⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3827,Z7818,(R u68 Z577 68)⟩,⟨Z1336,(R Z5281 u120 120),Z1336,Z1336⟩,⟨(R Z2185 u110 110),Z6622,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2945 121),Z7197,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4264 u32 32) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1499,Z5564,Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6788,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7385,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3246,Z7421,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4338,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1592,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1592,Z1592⟩,⟨Z2439,Z6827,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z202 65),Z3498,Z7544,(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),Z4482,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,(R (R Z6978 u46 46) u110 110),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z424 65),Z3718,Z7689,(R u65 Z424 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5089 u32 32) u86 86) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2029 103),Z6394,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2817 53),(R (R Z7124 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z637 79),Z3879,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u79 Z637 79)⟩,⟨Z1375,Z5362,Z1375,Z1375⟩,⟨Z2223,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7237 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,Z7442,(R u65 Z33 65)⟩,⟨Z892,Z4398,Z892,Z892⟩,⟨(R u65 Z1692 65),(R (R Z5632 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6870 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z3550,Z7572,(R u78 Z263 78)⟩,⟨(R u117 Z1069 117),Z4586,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6126,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2706 124),(R (R Z7032 u46 46) u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3756,Z7752,(R u78 Z478 78)⟩,⟨(R u121 Z1270 121),(R Z5137 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6470,Z2083,Z2083⟩,⟨(R Z2884 u64 64),(R (R Z7154 u46 46) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z4139 u32 32) u86 86) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5434 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2266 u60 60),Z6736,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3086 124),Z7278,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3384,(R (R Z7475 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z942,(R (R Z4436 u32 32) u96 96),Z942,Z942⟩,⟨Z1746,Z5675,Z1746,Z1746⟩,⟨(R Z2504 u110 110),(R (R Z6897 u46 46) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u4 Z335 4),Z3593,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 Z335 4)⟩,⟨Z1146,Z4632,Z1146,Z1146⟩,⟨(R Z1948 u46 46),Z6222,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2739 117),(R Z7067 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z543,Z3792,(R (R Z7792 u46 46) u110 110),Z543⟩,⟨Z1305,(R Z5218 u120 120),Z1305,Z1305⟩,⟨Z2145,Z6542,Z2145,Z2145⟩,⟨(R u121 Z2933 121),Z7170,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4204 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1472,(R (R Z5511 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨(R u124 Z3104 124),Z7335,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3441,Z7504,(R u68 Z165 68)⟩,⟨Z970,(R (R Z4452 u32 32) u96 96),Z970,Z970⟩,⟨Z1799,Z5852,Z1799,Z1799⟩,⟨Z2585,(R (R Z6942 u46 46) u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z373 68),Z3644,Z7665,(R u68 Z373 68)⟩,⟨Z1172,Z4690,Z1172,Z1172⟩,⟨(R u103 Z2004 103),Z6322,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2756 53),Z7093,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3833,(R Z7822 u64 64),(R u68 Z587 68)⟩,⟨Z1340,Z5315,Z1340,Z1340⟩,⟨Z2189,Z6642,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z7203,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4286,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1509,(R Z5583 u120 120),Z1509,Z1509⟩,⟨Z2402,(R Z6792 u64 64),Z2402,Z2402⟩,⟨Z3199,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3260,Z7427,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4350,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1596 79),(R (R Z5618 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u79 Z2443 79),Z6837,(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3527,(R Z7551 u64 64),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),(R Z4498 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,Z6990,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z431 65),Z3726,Z7716,(R u65 Z431 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z5115 u32 32) u86 86) u96 96),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2046,Z6406,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7131,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3883,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1388,Z5383,Z1388,Z1388⟩,⟨Z2237,(R Z6710 u64 64),Z2237,Z2237⟩,⟨(R u57 Z3015 57),(R (R Z7244 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,Z7451,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z911 u86 86),Z4420,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1706,(R (R Z5637 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2486,(R Z6877 u64 64),Z2486,Z2486⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3568,Z7576,(R (R Z303 u15 15) u39 39)⟩,⟨Z1087,Z4596,Z1087,Z1087⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6158,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2722 53),Z7039,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z493,Z3761,(R Z7758 u64 64),Z493⟩,⟨(R u121 Z1277 121),(R Z5163 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6482,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2917 57),Z7158,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4154 u86 86),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u124 Z1429 124),(R (R Z5438 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2271 124),Z6742,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3090 124),(R Z7282 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3412,(R (R Z7479 u46 46) u110 110),(R u4 Z144 4)⟩,⟨Z948,(R (R Z4440 u32 32) u96 96),Z948,Z948⟩,⟨Z1755,Z5697,Z1755,Z1755⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6902,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3603,(R (R Z7639 u46 46) u110 110),(R u4 Z345 4)⟩,⟨Z1156,Z4646,Z1156,Z1156⟩,⟨Z1954,Z6270,Z1954,Z1954⟩,⟨(R u117 Z2743 117),Z7072,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3800,(R (R Z7799 u46 46) u110 110),(R u4 Z555 4)⟩,⟨Z1316,(R (R Z5238 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2160,(R (R Z6554 u46 46) u110 110),Z2160,Z2160⟩,⟨(R u121 Z2937 121),Z7186,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z747 79),Z4230,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1476,(R (R Z5515 u32 32) u96 96),Z1476,Z1476⟩,⟨(R Z2316 u46 46),Z6779,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3447,Z7510,(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨Z2607,Z6951,Z2607,Z2607⟩⟩,⟨⟨Z384,Z3672,(R Z7672 u64 64),Z384⟩,⟨Z1178,(R Z4718 u120 120),Z1178,Z1178⟩,⟨(R u103 Z2009 103),(R (R Z6334 u46 46) u110 110),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2760 53),Z7105,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z599,Z3840,(R Z7832 u64 64),Z599⟩,⟨Z1348,(R Z5336 u120 120),Z1348,Z1348⟩,⟨Z2196,(R (R Z6658 u46 46) u110 110),Z2196,Z2196⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7209,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4299 u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1533,(R (R Z5590 u32 32) u96 96),Z1533,Z1533⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6805 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R Z3208 u110 110),Z7400,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3296 124),Z7431,(R u65 Z25 65)⟩,⟨Z875,(R (R Z4369 u32 32) u96 96),Z875,Z875⟩,⟨(R Z1601 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6854,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩⟩,⟨⟨Z225,Z3536,(R Z7556 u64 64),Z225⟩,⟨(R u53 Z1032 53),Z4558,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z6078,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,(R (R Z7012 u46 46) u110 110),Z2672,Z2672⟩⟩,⟨⟨Z456,Z3732,(R (R Z7727 u46 46) u110 110),Z456⟩,⟨(R u57 Z1239 57),(R (R (R Z5120 u32 32) u86 86) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2057 103),Z6426,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7141 u46 46) u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3907,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1392,(R Z5399 u120 120),Z1392,Z1392⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7255,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,(R (R Z7464 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z916 u86 86),(R (R Z4424 u32 32) u96 96),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1723,(R (R Z5642 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2490,(R Z6883 u64 64),Z2490,Z2490⟩⟩,⟨⟨(R u79 Z315 79),Z3579,Z7606,(R u79 Z315 79)⟩,⟨Z1098,(R Z4606 u120 120),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z6182,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z7047,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3776,(R (R (R Z7765 u46 46) u64 64) u110 110),(R Z518 u15 15)⟩,⟨Z1288,(R (R Z5174 u86 86) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2119 121),(R Z6492 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2922 57),(R Z7162 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4175 u86 86) u120 120),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1441 u96 96),Z5447,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2279,(R Z6747 u64 64),Z2279,Z2279⟩,⟨(R u124 Z3096 124),(R (R Z7288 u46 46) u110 110),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3418,(R (R Z7484 u46 46) u110 110),(R u4 Z156 4)⟩,⟨Z956,(R (R Z4444 u32 32) u96 96),Z956,Z956⟩,⟨Z1763,(R Z5798 u120 120),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6909,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3625,Z7646,(R u4 Z352 4)⟩,⟨Z1161,Z4654,Z1161,Z1161⟩,⟨Z1966,Z6293,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R (R Z7078 u46 46) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3806,(R (R Z7812 u46 46) u110 110),(R u4 Z563 4)⟩,⟨Z1326,(R (R Z5242 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2176,Z6602,Z2176,Z2176⟩,⟨(R u121 Z2941 121),Z7192,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4258,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1495,(R (R Z5520 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2321,Z6783,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7354,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3472,(R (R Z7518 u46 46) u110 110),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z4464 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z5986,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2611,Z6959,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z395 1),Z3691,(R Z7677 u64 64),(R u1 Z395 1)⟩,⟨Z1182,(R Z5059 u86 86),Z1182,Z1182⟩,⟨(R u103 Z2013 103),Z6350,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2784 117),Z7112,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3866,(R (R Z7838 u46 46) u110 110),(R (R Z621 u14 14) u15 15)⟩,⟨Z1358,(R (R Z5344 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2211,(R (R Z6674 u46 46) u110 110),Z2211,Z2211⟩,⟨(R u121 Z2977 121),Z7215,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4314,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1553,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1553,Z1553⟩,⟨Z2430,Z6818,Z2430,Z2430⟩,⟨Z3230,Z7405,Z3230,Z3230⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37599 ok37599)
