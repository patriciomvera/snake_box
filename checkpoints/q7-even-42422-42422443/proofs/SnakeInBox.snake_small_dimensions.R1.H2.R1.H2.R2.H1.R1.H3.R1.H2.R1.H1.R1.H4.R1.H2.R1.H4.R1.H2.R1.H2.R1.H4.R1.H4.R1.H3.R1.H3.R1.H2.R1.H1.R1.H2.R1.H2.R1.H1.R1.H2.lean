import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s35818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 1044938474623041596) (lf 90117)) (node (lf 1351717) (lf 1089636) (lf 1351717) (lf 1351717)) (node (lf 1423205656064065580) (lf 13691191372) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12986944727638820388896) (lf 5682272792713718054926) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1138699) (lf 3244349) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 1135033558256893959) (lf 12550774955) (lf 12550774955)) (node (lf 14430036163) (lf 1035945568885309526) (lf 14430036163) (lf 14430036163)) (node (lf 1958115) (lf 828759092217905172) (lf 1958115) (lf 1958115))) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 1712331) (lf 124806918242324) (lf 1712331) (lf 1712331)) (node (lf 9445818464107209818288) (lf 720660608948895770) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102815008776331) (lf 981880385338818606) (lf 102815008776331) (lf 102815008776331)) (node (lf 65425170178103) (lf 12080578612) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564384919) (lf 124807186972732) (lf 14564384919) (lf 14564384919)) (node (lf 13872496543863466164312) (lf 1044925280483508260) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1335431) (lf 3293463) (lf 1153040265016705092) (lf 1335431)) (node (lf 810742502202318980) (lf 17046683653) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216705583) (lf 138553095848026) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 7010483402019495477262) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 7527082316872943042590) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 1135026961187274842) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 140751447654420) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 7896017207143898185774) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192777) (lf 1022407285701640218) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 738678305993293856) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121435) (lf 918833289090400308) (lf 34636831121435) (lf 34636831121435)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 124807858061382) (lf 8120967257) (lf 8120967257)) (node (lf 68726792364093) (lf 6936804530807277813808) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1613957) (lf 3309861) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 117654455762951) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 860289795624386718) (lf 139653412798566) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 66528037642341) (lf 1153022669206519822) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8707655931444491223180) (lf 10604183582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 1144040757646000230) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 720658409925640214) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893719) (lf 10604290078) (lf 5972893719) (lf 5972893719)) (node (lf 12148170899) (lf 126455514972206) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1022420480512458788) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 7969849211738563002400) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282383) (lf 1080963975053443126) (lf 105014166282383) (lf 105014166282383)) (node (lf 833265998702641304) (lf 1135007169977778230) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765696388745191309338) (lf 140753059471464) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1720444884832141374) (lf 1153040263674527792) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 79791760605869320014184452) (lf 3473717) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 126452897726560) (lf 11879653543) (lf 11879653543)) (node (lf 6778593349) (lf 1135019264605683788) (lf 6778593349) (lf 6778593349)) (node (lf 893027) (lf 1153049057485979662) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3457381) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510351) (lf 9372026940224896368670) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 1022408384407977998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192074417) (lf 7674701301061115166742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 32437673615371) (lf 963864887317676076) (lf 32437673615371) (lf 32437673615371)) (node (lf 93091568025198314593337364) (lf 9298239972726016966702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262711205956) (lf 124806381666352) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8523800679) (lf 6936768495413189017636) (lf 8523800679) (lf 8523800679))) (node (node (lf 1297054836638023696) (lf 13691297868) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105016045559963) (lf 131953878499386) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794263) (lf 7674638245168773726220) (lf 1794263) (lf 1794263)) (node (lf 3162371) (lf 8560262128882793775160) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3260687) (lf 936853182272372798) (lf 155659)) (node (lf 55528894308389) (lf 15435874311) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107373) (lf 14362083414) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 7231799294908138962958) (lf 1859683) (lf 1859683))) (node (node (lf 1812062219) (lf 3309887) (lf 1812062219) (lf 1812062219)) (node (lf 11745452171) (lf 131950456012912) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859787) (lf 882806686598234132) (lf 1859787) (lf 1859787))) (node (node (lf 12013723795) (lf 3506547) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 8043699245025388494892) (lf 62125695672361) (lf 62125695672361)) (node (lf 1958097) (lf 124808529051668) (lf 1958097) (lf 1958097)) (node (lf 958563) (lf 1153018271965249562) (lf 958563) (lf 958563))) (node (node (lf 12684894363) (lf 95666572296238) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123407855638) (lf 918833286473154612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 1022424880303865918) (lf 14430134423) (lf 14430134423)) (node (lf 13872496543862660726840) (lf 828753597075750950) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597579) (lf 3244315) (lf 1153040265150922822) (lf 1597579)) (node (lf 56628540203047) (lf 963882479503720524) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 16107044960) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777063) (lf 8560009904213916385294) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119232770189) (lf 7527091324072197799966) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 1080990361923141728) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 17180622868) (lf 16980517101) (lf 16980517101))) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026295952) (lf 8043600166933097791534) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12396716473473078722576) (lf 1022407286104293408) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023651) (lf 7674638256163890004000) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 1144013270325116980) (lf 17044242358287) (lf 17044242358287)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1044959922079203408) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050138345532) (lf 7969840213335401267248) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1080981567373705302) (lf 1384489) (lf 1384489)) (node (lf 1144019320927797406) (lf 16912449656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 66527500738601) (lf 7969849201842958352398) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671480971) (lf 3473755) (lf 10671480971) (lf 10671480971)) (node (lf 1433647) (lf 918821191845249054) (lf 1433647) (lf 1433647)) (node (lf 1794251) (lf 124807724097604) (lf 1794251) (lf 1794251)) (node (lf 16175194287) (lf 7010510428015306260502) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825475609) (lf 1080950781048127518) (lf 3825475609) (lf 3825475609)) (node (lf 12550824099) (lf 139649654702126) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 124805576359972) (lf 14698569875) (lf 14698569875)) (node (lf 1024117) (lf 7969876233336327274528) (lf 1024117) (lf 1024117))) (node (node (lf 10671579287) (lf 12482723845) (lf 10671579287) (lf 10671579287)) (node (lf 101717040758936) (lf 9298194941127789690934) (lf 101717040758936) (lf 101717040758936)) (node (lf 14698504347) (lf 1152999579327774732) (lf 14698504347) (lf 14698504347)) (node (lf 141304358953151) (lf 7674692312553558081592) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1646727) (lf 3178809) (lf 1646727) (lf 1646727)) (node (lf 12416524453) (lf 139646433230855) (lf 12416524453) (lf 12416524453)) (node (lf 109964384813188) (lf 8855473095452583051340) (lf 109964384813188) (lf 109964384813188)) (node (lf 1007727) (lf 720660604922314772) (lf 1007727) (lf 1007727))) (node (node (lf 11879456911) (lf 3424615) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 8043591158634331406380) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 1022425976594284558) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 141303419347177) (lf 1153025968278323222) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10404224882845061103626) (lf 1135001673158066220) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846777897163571364) (lf 819754094939258932) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12544308438262711091220) (lf 855785090914435128) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7986798647) (lf 8560081973902582349860) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805829785) (lf 14362386518) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029098) (lf 9298122885732774887482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794207) (lf 7969840193544191967244) (lf 1794207) (lf 1794207)) (node (lf 3514795) (lf 855787289467928636) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 1153040264614051902) (lf 548883)) (node (lf 95119098552483) (lf 983045) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 14362280022) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1153003977508569102) (lf 1892579) (lf 1892579))) (node (node (lf 11476770955) (lf 3227973) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 1144052852743716988) (lf 1417261) (lf 1417261)) (node (lf 5973286983) (lf 1035947767908532314) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 140749836845076) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 945853788618670227) (lf 3408249) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11216124826914795126800) (lf 963864884968865836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1630351) (lf 1022405086409916438) (lf 1630351) (lf 1630351)) (node (lf 974931) (lf 1153025968546758682) (lf 974931) (lf 974931))) (node (node (lf 10738679948) (lf 837768495663366196) (lf 10738679948) (lf 10738679948)) (node (lf 105015777091751) (lf 9371909858729212428340) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 140754334236734) (lf 16577650839) (lf 16577650839)) (node (lf 1007707) (lf 1153024869840420902) (lf 1007707) (lf 1007707)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 1153040265822011472) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 1035940073407561804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 105015911309471) (lf 15435874404) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076843046387410583718) (lf 1153011674090078222) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758505101) (lf 3375445) (lf 13758505101) (lf 13758505101)) (node (lf 103915728511117) (lf 837756400163045406) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 1144052852273938528) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 7231817313704694988822) (lf 16980484269) (lf 16980484269))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 102266258800686) (lf 3959857203) (lf 3959857203)) (node (lf 16174948553) (lf 1022425977802244128) (lf 16174948553) (lf 16174948553)) (node (lf 2056403) (lf 6936804522011184791584) (lf 2056403) (lf 2056403))) (node (node (lf 10551816850933027127318) (lf 12214902838) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 66524279136281) (lf 139650191573046) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564376728) (lf 118755510943832) (lf 14564376728) (lf 14564376728)) (node (lf 1153060609606975724) (lf 855780692398161968) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1135024762163740679) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 9298122895628379537484) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 8560181040999756775438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140973581) (lf 3375457) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 9371909846634584522782) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 6789194535126662774806) (lf 2089199) (lf 2089199))) (node (node (lf 12416393367) (lf 810742499852582956) (lf 12416393367) (lf 12416393367)) (node (lf 31339638579237) (lf 963865985822670894) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973368853) (lf 1022424878693253158) (lf 5973368853) (lf 5973368853)) (node (lf 958517) (lf 972865486616985632) (lf 958517) (lf 958517))) (node (node (lf 105014031999119) (lf 918836587491065914) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399003) (lf 1144014369366933558) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057755) (lf 6493974566855176880140) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445881521099734106302) (lf 7969849224932702535736) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646725) (lf 3309881) (lf 1646725) (lf 1646725)) (node (lf 15637881001) (lf 8926462052) (lf 15637881001) (lf 15637881001)) (node (lf 56630687899719) (lf 1080976068808933452) (lf 56630687899719) (lf 56630687899719)) (node (lf 811051) (lf 87967104499732) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3391851) (lf 14026940557) (lf 14026940557)) (node (lf 105015105904783) (lf 9371765739143089799212) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306155323533) (lf 1044959917650018318) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 972859989058846742) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550660251) (lf 837765197262700590) (lf 12550660251) (lf 12550660251)) (node (lf 1098981675319574692) (lf 9297996781644673400884) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104419557713788950) (lf 1022435875017654328) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114783927) (lf 7969822192339821985828) (lf 17114783927) (lf 17114783927))) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 9298239979323086733370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114521759) (lf 1153040261258608652) (lf 17114521759) (lf 17114521759)) (node (lf 3227913) (lf 1153029269363392572) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 8560181070686570725444) (lf 1204357)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 14630551642) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 693632414114856974) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 7527055295275178770462) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 119854821310554) (lf 5973352521) (lf 5973352521)) (node (lf 7584194637) (lf 103360267517972) (lf 7584194637) (lf 7584194637))) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 1080958476085919788) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750395977) (lf 124804636835862) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 140747823874074) (lf 679987) (lf 679987))) (node (node (lf 12617777292) (lf 12080701492) (lf 12617777292) (lf 12617777292)) (node (lf 135802102669463) (lf 9372026952319524274228) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 124807723843652) (lf 6510288983) (lf 6510288983)) (node (lf 2056411) (lf 936839988132839462) (lf 2056411) (lf 2056411)))) (node (node (node (lf 303109) (lf 3359011) (lf 1044953867785830488) (lf 303109)) (node (lf 127005338427555) (lf 1144026464464650316) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866527) (lf 17046683748) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 792711605917188110) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 25840603750411) (lf 3490133) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 10603986974) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107521091) (lf 138546787582052) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 6125039690877872898070) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 117659421818926) (lf 3959840787) (lf 3959840787)) (node (lf 712787) (lf 1044959918857977888) (lf 712787) (lf 712787)) (node (lf 1728691) (lf 7674692299359418548256) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 963870384741597238) (lf 10805829787) (lf 10805829787)) (node (lf 11511308765289750265880) (lf 9298122883533751631926) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 127558583386204) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 7969930285327948841008) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 598033) (lf 3260721) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 1035947769988956250) (lf 3825606697) (lf 3825606697)) (node (lf 8338874188302428700867) (lf 981896877006602316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 1153035863346249742) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2214731789) (lf 3514795) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 1144001175227203614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 124804099375118) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 828744800982728726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14564139161) (lf 11543814188) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286613) (lf 981880384332185646) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853509) (lf 1044959919260631078) (lf 6241853509) (lf 6241853509)) (node (lf 8523817079) (lf 140748226527264) (lf 8523817079) (lf 8523817079))) (node (node (lf 7010483411371519295630) (lf 102263507681338) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 94905178124558541550600218) (lf 119859250413626) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321741) (lf 6789140486433576091660) (lf 6510321741) (lf 6510321741)) (node (lf 17249059068) (lf 882806688208945208) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384601) (lf 3440955) (lf 1384601) (lf 1384601)) (node (lf 3154468899) (lf 1080990363466727526) (lf 3154468899) (lf 3154468899)) (node (lf 98531217821732469624815622) (lf 9298140915524447191126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 972867685371379732) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 119858310889516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 124805307432980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419117745) (lf 1153049058022850582) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 918829990555516974) (lf 12550627467) (lf 12550627467)) (node (lf 31339772796967) (lf 12080382004) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384979) (lf 1044959920468590648) (lf 14564384979) (lf 14564384979)) (node (lf 66528440295513) (lf 7969840206738331500580) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013838499) (lf 1089632) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 13690994764) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 693632409685622798) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 936852082760745020) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 140750105575484) (lf 155653)) (node (lf 55528894275619) (lf 819207) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665325) (lf 138552156323916) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401323098144) (lf 5903633721598635327502) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1006739467) (lf 3277117) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 1135033558995271782) (lf 11611234443) (lf 11611234443)) (node (lf 15503777987) (lf 1080981565830103126) (lf 15503777987) (lf 15503777987)) (node (lf 2056431) (lf 846773490995822612) (lf 2056431) (lf 2056431))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688749) (lf 11543707692) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027415695) (lf 124807186710548) (lf 14027415695) (lf 14027415695)) (node (lf 9445818464106941382832) (lf 1153009475872096282) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073901723) (lf 95666572099630) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772698647) (lf 138550545711156) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1044959920737026108) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 1153018272770555942) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597575) (lf 3326231) (lf 140750642446404) (lf 1597575)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 139652607492186) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273252903) (lf 7231844330904412749838) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3375437) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 8043591150937750011934) (lf 103915728511147) (lf 103915728511147)) (node (lf 14564270279) (lf 126450683117664) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 118753430536212) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1080961229026328744) (lf 810743597149618222) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192721) (lf 1022424877887946778) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 6789149504627947126816) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 98964972798004) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076653869361651925142) (lf 119858981978166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 1044959921408114758) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347548) (lf 7231952435987167510576) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 117656804687958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019321196298414) (lf 16107110512) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454227529) (lf 7674692289463813898254) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10671497359) (lf 3359067) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488486540) (lf 138549069316126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698520779) (lf 9372081023002843512934) (lf 14698520779) (lf 14698520779)) (node (lf 16175194343) (lf 8560009908611962896406) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 10603446279) (lf 2214797333) (lf 2214797333)) (node (lf 12550856883) (lf 131953073193006) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 1022424878559035428) (lf 14430134467) (lf 14430134467)) (node (lf 991349) (lf 855771896305139744) (lf 991349) (lf 991349))) (node (node (lf 10805829775) (lf 1135007170581987382) (lf 10805829775) (lf 10805829775)) (node (lf 101717040857256) (lf 1144014369366736950) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584816600607743361050) (lf 140754334580840) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1720444884832075838) (lf 1044931877553274928) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1187975) (lf 3522869) (lf 1187975) (lf 1187975)) (node (lf 12416524455) (lf 131950455947360) (lf 12416524455) (lf 12416524455)) (node (lf 6778626117) (lf 1035940071327170636) (lf 6778626117) (lf 6778626117)) (node (lf 893003) (lf 693636807732150292) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3506533) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 1022413881966198798) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 141303419363537) (lf 7969849206241004863510) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50031738740763) (lf 1035922481221517356) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025196665124454420) (lf 9372026949020989390894) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262711205908) (lf 1044959919931719728) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8523800663) (lf 7231916400593078714404) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756950164884619280) (lf 13690830855) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276715) (lf 12483231802) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114554583) (lf 7969786150348663422988) (lf 17114554583) (lf 17114554583)) (node (lf 3195139) (lf 1153040264211398712) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 1153035866567475262) (lf 286731)) (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 14362116182) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 7305586271203111387150) (lf 827491) (lf 827491))) (node (node (lf 5033385995) (lf 3350935) (lf 5033385995) (lf 5033385995)) (node (lf 12550758563) (lf 1135039056553410672) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 9372026971011221946454) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 936849882931986452) (lf 1859755) (lf 1859755))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 918828888426643500) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712271) (lf 124809065988116) (lf 1712271) (lf 1712271)) (node (lf 958547) (lf 1153022670011826202) (lf 958547) (lf 958547))) (node (node (lf 12684845197) (lf 1135002772535476270) (lf 12684845197) (lf 12684845197)) (node (lf 93696104730989123407757334) (lf 9298077846437966217268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 972881979761164350) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 8560118003799113007142) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335443) (lf 3490079) (lf 140750776664134) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 981896874993221639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 983136) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1153009475066789902) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11610988683) (lf 3244369) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511141) (lf 8043600158137004769310) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 1135033558256894048) (lf 15638012101) (lf 15638012101)) (node (lf 16175177933) (lf 140753058463764) (lf 16175177933) (lf 16175177933))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961228892078224) (lf 819750796135940142) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432137) (lf 1022408385615937568) (lf 14027432137) (lf 14027432137)) (node (lf 2023635) (lf 7969786161343779700768) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870935) (lf 837769590141796357) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 140752723771472) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852565098911132447113276) (lf 846773493143404592) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 581639) (lf 3375405) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 117656804851798) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 17046683768) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 855762000700489742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745353871) (lf 3490139) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349415) (lf 9298077834343338311710) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 1022395190134030348) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 7674593214670058078230) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 1134993976576671774) (lf 5972959257) (lf 5972959257)) (node (lf 12550824083) (lf 8043699246124900122670) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 1044959919126413348) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566517) (lf 882793494069411872) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014032031887) (lf 12483338298) (lf 105014032031887) (lf 105014032031887)) (node (lf 101716906541208) (lf 9298239977124063477814) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020317460381850) (lf 738667307118788620) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358887615) (lf 846777891189915704) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1187973) (lf 3211577) (lf 1187973) (lf 1187973)) (node (lf 15637749925) (lf 126452763508836) (lf 15637749925) (lf 15637749925)) (node (lf 112163408068740) (lf 1035940072535146572) (lf 112163408068740) (lf 112163408068740)) (node (lf 909387) (lf 738678302235164692) (lf 909387) (lf 909387))) (node (node (lf 14026940559) (lf 3457383) (lf 14026940559) (lf 14026940559)) (node (lf 131404458762415) (lf 810742497637990444) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082829) (lf 1022431474152505358) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856689) (lf 1153030366324899862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10404368998033136959498) (lf 810743599498428462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9002857885867424759972) (lf 819754096281436212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 882806688678707256) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1153018272636338212) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829777) (lf 14362001415) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150620029082) (lf 9371909862027747311674) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114554527) (lf 1153024868095590412) (lf 17114554527) (lf 17114554527)) (node (lf 3383707) (lf 1153025970828460092) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 140750239793214) (lf 548899)) (node (lf 99517145063587) (lf 1089656) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091061) (lf 138552827412566) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 5903651735997144842254) (lf 1859779) (lf 1859779))) (node (node (lf 13624254603) (lf 3260741) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 1144052852273938439) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 1135026961187078234) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 882808885621522452) (lf 1941613) (lf 1941613))) (node (node (lf 3556974613) (lf 3424633) (lf 3556974613) (lf 3556974613)) (node (lf 11216124826914795094032) (lf 981879283209945132) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1958031) (lf 1022407285433204758) (lf 1958031) (lf 1958031)) (node (lf 974899) (lf 1153035864151556122) (lf 974899) (lf 974899))) (node (node (lf 12617777306) (lf 12080021509) (lf 12617777306) (lf 12617777306)) (node (lf 105015777091735) (lf 981883681256456244) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1022425980218163268) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 7674701309857208188966) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1089541) (lf 3244321) (lf 1044949469739319376) (lf 1089541)) (node (lf 100617059377319) (lf 1035940073541779532) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866551) (lf 16107044964) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 1153012773601722382) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758734477) (lf 3391829) (lf 13758734477) (lf 13758734477)) (node (lf 130304812916909) (lf 112160789856286) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 1135033558256894052) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 7969687076654419230742) (lf 15906480301) (lf 15906480301))) (node (node (lf 7896026202252887867526) (lf 3441023) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3557187619) (lf 7896044228741662457902) (lf 3557187619) (lf 3557187619)) (node (lf 16174948497) (lf 1022431475360464928) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 7010591498306157215776) (lf 2056371) (lf 2056371))) (node (node (lf 10551816850382935736334) (lf 12214255623) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 66524279119897) (lf 918834387595395126) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311374549144) (lf 1044959922616074328) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131196) (lf 1153025970023153712) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1630343) (lf 3457327) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 981896875395989580) (lf 14161584323) (lf 14161584323)) (node (lf 131957033582792) (lf 1153030365788028942) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 2214731791) (lf 3408225) (lf 2214731791) (lf 2214731791)) (node (lf 61026184060967) (lf 981871586628550686) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 124803965747212) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 1153018271696814102) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 810742494416699399) (lf 14563877015) (lf 14563877015)) (node (lf 31339638579221) (lf 9298122879135705120814) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241804357) (lf 1022431475763118118) (lf 6241804357) (lf 6241804357)) (node (lf 16980549813) (lf 8560262115688654241824) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 918836583665713159) (lf 10671546511) (lf 10671546511)) (node (lf 33539064487963) (lf 9372080996614564446262) (lf 33539064487963) (lf 33539064487963)) (node (lf 6241869901) (lf 7674566187574735667212) (lf 6241869901) (lf 6241869901)) (node (lf 141304359002353) (lf 855785090444673080) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1253521) (lf 3326265) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 138547525812324) (lf 1400875) (lf 1400875)) (node (lf 56630687883331) (lf 9372026965513663807564) (lf 56630687883331) (lf 56630687883331)) (node (lf 614443) (lf 792723697592205332) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3457387) (lf 11879587985) (lf 11879587985)) (node (lf 105015105872015) (lf 102266124582956) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 140752723230734) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314385) (lf 8560262110191096102934) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698143899) (lf 11678031918) (lf 14698143899) (lf 14698143899)) (node (lf 1098981675520925860) (lf 112162266251316) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511405016791359471638) (lf 101161714286648) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 828752497564123172) (lf 16577781975) (lf 16577781975))) (node (node (lf 87650737709102135901454371) (lf 14630469639) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548349) (lf 9372026955618059157562) (lf 1548349) (lf 1548349)) (node (lf 2089119) (lf 140746884349964) (lf 2089119) (lf 2089119)) (node (lf 3260681) (lf 891816086486958140) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3211543) (lf 1153035866970128452) (lf 1335429)) (node (lf 774711505958748292) (lf 16912523388) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148511) (lf 126458467762266) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 1153006176531857422) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3260743) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 8043564129339985739806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 1135026961187111002) (lf 7047094345) (lf 7047094345)) (node (lf 7584194605) (lf 140750105313300) (lf 7584194605) (lf 7584194605))) (node (node (lf 47830836371475) (lf 3187075) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030849681) (lf 9372026947921477763116) (lf 132503030849681) (lf 132503030849681)) (node (lf 62128917192781) (lf 1044959918186889238) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1153049058291286042) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302559) (lf 918833285130780677) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901719) (lf 1044959921273897028) (lf 8120901719) (lf 8120901719)) (node (lf 2056379) (lf 1153040263003439142) (lf 2056379) (lf 2056379)))) (node (node (node (lf 565253) (lf 3522851) (lf 140751984623704) (lf 565253)) (node (lf 127005875298467) (lf 981902375571374166) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015642808479) (lf 131956831289446) (lf 105015642808479) (lf 105015642808479)) (node (lf 66528037642343) (lf 1153018271159943182) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81604190059559036492267526) (lf 3359063) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 10604019742) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107521035) (lf 1144052852273938532) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 6789122477532624715798) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677910037) (lf 100064484048903) (lf 1677910037) (lf 1677910037)) (node (lf 12282405043) (lf 119858445107246) (lf 12282405043) (lf 12282405043)) (node (lf 745555) (lf 140754333990944) (lf 745555) (lf 745555)) (node (lf 9224480056518695862450) (lf 7969840204539308245024) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521357582479) (lf 100064484425782) (lf 88521357582479) (lf 88521357582479)) (node (lf 11511308765289616048152) (lf 9371909859828724056118) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398212635) (lf 17180680284) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 936845485690978352) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3309873) (lf 335897) (lf 335897)) (node (lf 7046832169) (lf 1035947770123173978) (lf 7046832169) (lf 7046832169)) (node (lf 1613893) (lf 9298140910026889052236) (lf 1613893) (lf 1613893)) (node (lf 1080992019110232232) (lf 972855591012335630) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288473613) (lf 3375461) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 1035914782559731742) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 1022399588314824718) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992464) (lf 1153022669743390742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 972878685320454294) (lf 11543085063) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 31339638464533) (lf 9298140893534214635566) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241853461) (lf 1022424879364341808) (lf 6241853461) (lf 6241853461)) (node (lf 8121147495) (lf 1153049058693939232) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1080966174076698682) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 12483035194) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402717) (lf 7969732107153134878732) (lf 8389402717) (lf 8389402717)) (node (lf 141304291885296) (lf 1153030368606601272) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646745) (lf 3473723) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 126452897874022) (lf 3959808043) (lf 3959808043)) (node (lf 12027736550504451858438) (lf 9371927891819419615318) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056429) (lf 90166127788052) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 11543511084) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027697804) (lf 124805575901204) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9445818464107210014928) (lf 6051252716781923729434) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14698111115) (lf 963865986829303854) (lf 14698111115) (lf 14698111115)) (node (lf 31339772796951) (lf 12080414772) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 140749837197368) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295481) (lf 846766896073637924) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11476983971) (lf 786439) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 13691027532) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 720654007852498958) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 1153035866433257532) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 1153049060572987452) (lf 286725)) (node (lf 29140078370853) (lf 1106020) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107381) (lf 139651667968076) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401323032608) (lf 6789077437138304417806) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 1812045835) (lf 3309885) (lf 1812045835) (lf 1812045835)) (node (lf 11745452195) (lf 1144040757645852677) (lf 11745452195) (lf 11745452195)) (node (lf 127008023044291) (lf 117655798054998) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 96763197653012) (lf 1958091) (lf 1958091))) (node (node (lf 3422773267) (lf 3424627) (lf 3422773267) (lf 3422773267)) (node (lf 62125695688745) (lf 138550008840236) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712327) (lf 124807723646996) (lf 1712327) (lf 1712327)) (node (lf 9445818463007429755056) (lf 6789140494130157486106) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8043618172539877081226) (lf 1035923580867362862) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638307581975) (lf 139650057355316) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 140752723607612) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 7231952430489609371686) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3162395) (lf 1153049061109858372) (lf 1204363)) (node (lf 56628003282983) (lf 17046683655) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638307647519) (lf 819296) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798918) (lf 7674566188674247294990) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 810734801056595998) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 131948912345184) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 1044953867785797652) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855234388183685070992) (lf 100067235512366) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396644407632368042000) (lf 124804905271322) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007219) (lf 7010510433512864399392) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121431) (lf 1035926879268028468) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076626847213796245654) (lf 12214599734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901705) (lf 1022435876628267088) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050675347516) (lf 828759094633889840) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 122887) (lf 3211559) (lf 122887) (lf 122887)) (node (lf 8486322024707362447494) (lf 1035945570965700694) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298398) (lf 138554572243056) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454227497) (lf 846754801445732366) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11745239183) (lf 3391835) (lf 11745239183) (lf 11745239183)) (node (lf 8707709974640019669132) (lf 139648580960286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9372081028500401651824) (lf 13758980235) (lf 13758980235)) (node (lf 17114734831) (lf 1153009475603660822) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 10604306462) (lf 3825410069) (lf 3825410069)) (node (lf 12282388643) (lf 11677925422) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1022431475628900388) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8560145022098342395936) (lf 8121131061) (lf 8121131061))) (node (node (lf 12819112095) (lf 1144014369366392839) (lf 12819112095) (lf 12819112095)) (node (lf 101717040857240) (lf 1035927976699265078) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765696388194831515674) (lf 6051171644292049518604) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 140749300269104) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3408183) (lf 1253511) (lf 1253511)) (node (lf 15637749927) (lf 9060679776) (lf 15637749927) (lf 15637749927)) (node (lf 97926681079912863791333380) (lf 1080976068271964236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 720658405899026452) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3539301) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 98967589650476) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1022418280012775438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 141303419363505) (lf 855766398747000854) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 50031738707987) (lf 1080958477495304236) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 1135002771931463726) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063285182484) (lf 140754334122032) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8523800631) (lf 7969786163542802956324) (lf 8523800631) (lf 8523800631))) (node (node (lf 10625756950164884619280) (lf 13691314252) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276699) (lf 138550948364346) (lf 105015911276699) (lf 105015911276699)) (node (lf 14698602655) (lf 1153018271025725452) (lf 14698602655) (lf 14698602655)) (node (lf 3227907) (lf 1044936275599786040) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 972881979291402302) (lf 548875)) (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091067) (lf 126458199326806) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 675618015605342222) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3547567) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 1144046255204073479) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 1135024762164019286) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 972878680487821332) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 918828888695078956) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1663175) (lf 15234465812) (lf 1663175) (lf 1663175)) (node (lf 958515) (lf 1153024869035114522) (lf 958515) (lf 958515))) (node (node (lf 12684894349) (lf 1135002772669693998) (lf 12684894349) (lf 12684894349)) (node (lf 105015777091763) (lf 9371864822732938641460) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577650887) (lf 1044959920871243838) (lf 16577650887) (lf 16577650887)) (node (lf 1024123) (lf 1153022670817132582) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597587) (lf 3522847) (lf 1153049061244076102) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 981896878013235276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11732696719070564040734) (lf 16912449632) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076870068535266394310) (lf 6789140487533087719438) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758472331) (lf 3260753) (lf 13758472331) (lf 13758472331)) (node (lf 97318390243469) (lf 819742001653530654) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 1144046255204073568) (lf 14564335817) (lf 14564335817)) (node (lf 16175177901) (lf 5903651740395191353366) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466419) (lf 819750797746552878) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 1022421579755667488) (lf 16174948557) (lf 16174948557)) (node (lf 2023603) (lf 792721501521838112) (lf 2023603) (lf 2023603))) (node (node (lf 34636696870927) (lf 837769595174993974) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279136309) (lf 12214796342) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564376776) (lf 118753900331096) (lf 14564376776) (lf 14564376776)) (node (lf 141304224719037) (lf 1153024870511509552) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1171591) (lf 3440941) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 1135024762163740677) (lf 3288670247) (lf 3288670247)) (node (lf 5033746499) (lf 139654889193596) (lf 5033746499) (lf 5033746499)) (node (lf 108807456308923179341512744) (lf 1153025967741452302) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6420178585566483398790) (lf 3539291) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189349391) (lf 963857188387471390) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698504387) (lf 124803965157388) (lf 14698504387) (lf 14698504387)) (node (lf 1958119) (lf 747680007689912342) (lf 1958119) (lf 1958119))) (node (node (lf 5973155865) (lf 783720902088310828) (lf 5973155865) (lf 5973155865)) (node (lf 1482805) (lf 918829987938271278) (lf 1482805) (lf 1482805)) (node (lf 6241853523) (lf 140752723410980) (lf 6241853523) (lf 6241853523)) (node (lf 958565) (lf 1153030366995988512) (lf 958565) (lf 958565))) (node (node (lf 10671579279) (lf 12482723847) (lf 10671579279) (lf 10671579279)) (node (lf 1531963) (lf 9372026953419035902006) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 140746883760140) (lf 6510321755) (lf 6510321755)) (node (lf 17249067199) (lf 1153024871048380472) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1253509) (lf 3227961) (lf 1253509) (lf 1253509)) (node (lf 12416589993) (lf 126452897726564) (lf 12416589993) (lf 12416589993)) (node (lf 112163609419908) (lf 9298194953222417596492) (lf 112163609419908) (lf 112163609419908)) (node (lf 909355) (lf 828750296124751892) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 3342697) (lf 10805715085) (lf 10805715085)) (node (lf 131403519221903) (lf 8486313016404165951532) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1022435872199081998) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347153) (lf 936831192039817238) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671579283) (lf 819750798618968110) (lf 10671579283) (lf 10671579283)) (node (lf 1098981675520925874) (lf 102266661453876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 7231952429390097743908) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521290481808) (lf 14362402902) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224227824150619963546) (lf 981886981401952314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089175) (lf 1153029266142167052) (lf 2089175) (lf 2089175)) (node (lf 3178761) (lf 7969876248729490063420) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 1153049060707205182) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 983047) (lf 99517413499043) (lf 99517413499043)) (node (lf 16980091053) (lf 139652339056726) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 7010456380421731205134) (lf 1859747) (lf 1859747))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 94568603549726) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1035947767908565082) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 936852081955274772) (lf 7584194661) (lf 7584194661))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124826914660876304) (lf 1135001672419639340) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071971074081079438) (lf 1022424877619511318) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 811091) (lf 972862188082102298) (lf 811091) (lf 811091))) (node (node (lf 103364831690892) (lf 12080685108) (lf 103364831690892) (lf 103364831690892)) (node (lf 135802505339063) (lf 1144013269855141940) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 1022431477776384068) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 855775194840023078) (lf 2072827) (lf 2072827)))) (node (node (node (lf 106501) (lf 3277089) (lf 140751447752784) (lf 106501)) (node (lf 127005875314855) (lf 1135019265209892940) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911243935) (lf 983140) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 6789194530728616263694) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 117658348077086) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 1144040757645852772) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 693636812161368086) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551489900678) (lf 3473791) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 8486340039101441851438) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 1022435873407041568) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 828750298540867616) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615255) (lf 12214919222) (lf 88521357615255) (lf 88521357615255)) (node (lf 11511025036863824265240) (lf 9298077847537477845046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374549144) (lf 140751984681048) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606975676) (lf 1153029268558086192) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 204817) (lf 3211569) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 1144031961552699399) (lf 3825541157) (lf 3825541157)) (node (lf 14161600707) (lf 981896875664425036) (lf 14161600707) (lf 14161600707)) (node (lf 131957033582760) (lf 7969930266636251168782) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 3288473615) (lf 3440993) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994319) (lf 9298140884738121613342) (lf 34637904994319) (lf 34637904994319)) (node (lf 42336231399437) (lf 1044959917515800588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 7010591492808599076886) (lf 1958063) (lf 1958063))) (node (node (lf 12416458905) (lf 810742499986800684) (lf 12416458905) (lf 12416458905)) (node (lf 33538661834773) (lf 9371909855430677545006) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804309) (lf 1022435873809694758) (lf 6241804309) (lf 6241804309)) (node (lf 16913440948) (lf 1153040262600785952) (lf 16913440948) (lf 16913440948))) (node (node (lf 12819095703) (lf 918836587625283642) (lf 12819095703) (lf 12819095703)) (node (lf 94905178124558541550665770) (lf 112162668904506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369947) (lf 1153009474932572172) (lf 8389369947) (lf 8389369947)) (node (lf 141304291885296) (lf 1153025970560024632) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1384593) (lf 3359035) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 139646903238756) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 1135019264605880396) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 109412288176133264657432618) (lf 882795691481792532) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3285391) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 112161729380396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1062963875027697860) (lf 140754333843470) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419314353) (lf 1153040261929697302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 11677319175) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713690646) (lf 124806918537272) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781943) (lf 1153022670682914852) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 14630838362) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 117661435084876) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652608213150) (lf 1153049057351761932) (lf 139652608213150) (lf 139652608213150)) (node (lf 3293449) (lf 1153030368875036732) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3227927) (lf 972885277826285636) (lf 1138823)) (node (lf 810740302977712260) (lf 16912449543) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216705591) (lf 131956025983066) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3293511) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 783713204634501150) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047159881) (lf 9298194960918998990938) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 140750239547412) (lf 8389501029) (lf 8389501029))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 1144008871808794668) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750395921) (lf 140747555495958) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 6789140497428692369440) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454295) (lf 918833288956182580) (lf 18144022454295) (lf 18144022454295)) (node (lf 135802505322647) (lf 7896044233139708969014) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 140752723673156) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 140748629180454) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3195173) (lf 1153049062452035672) (lf 1155205)) (node (lf 127005875364007) (lf 117656804655190) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 15436021862) (lf 140200551833775) (lf 140200551833775)) (node (lf 66527500755017) (lf 7010591488410552565774) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9961376916589078724614) (lf 3408215) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 6936768500368374268044) (lf 126454441230366) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12175256454401242972170) (lf 9372026979807314968678) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8523735143) (lf 7010483406417541988374) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797335) (lf 138547525812229) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 11677728814) (lf 12550840499) (lf 12550840499)) (node (lf 679955) (lf 1022408385884373028) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 846764697050382368) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282391) (lf 1035927978779656246) (lf 105014166282391) (lf 105014166282391)) (node (lf 101717107974313) (lf 981884782378696758) (lf 101717107974313) (lf 101717107974313)) (node (lf 12765696388745191374922) (lf 17181728860) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1720444884832141422) (lf 1153035865627951152) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 598041) (lf 3375413) (lf 598041) (lf 598041)) (node (lf 7046897705) (lf 1135026961925505114) (lf 7046897705) (lf 7046897705)) (node (lf 6778560579) (lf 9371927886321861476428) (lf 6778560579) (lf 6778560579)) (node (lf 131957033337000) (lf 1153040261392826382) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 5435957261) (lf 3391845) (lf 5435957261) (lf 5435957261)) (node (lf 97318524510375) (lf 86869472477214) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132458639373) (lf 1022405085873045518) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992432) (lf 846759199492243478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269787) (lf 11543830572) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 1135002771931267118) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973254165) (lf 1022431476434206768) (lf 5973254165) (lf 5973254165)) (node (lf 8121147479) (lf 6789149506826970382372) (lf 8121147479) (lf 8121147479))) (node (node (lf 53328528793625) (lf 102263642062906) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 12483067962) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 1153011673955860492) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249059056) (lf 1153035866164822072) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1646761) (lf 3506491) (lf 1646761) (lf 1646761)) (node (lf 11745468587) (lf 1135033558256893957) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 117654455844950) (lf 15503794375) (lf 15503794375)) (node (lf 1941707) (lf 140748494503956) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 11543543852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062962225558880396) (lf 124805710135316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9445818464107210014896) (lf 7010483408616565243930) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698373275) (lf 981880385204600878) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930791) (lf 126455917625396) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384967) (lf 1022424880169648188) (lf 14564384967) (lf 14564384967)) (node (lf 66528305946681) (lf 1153024869706203172) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013854883) (lf 1106016) (lf 12013854883) (lf 12013854883)) (node (lf 1423171021246464044) (lf 126457528238156) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332287299617) (lf 78071499751438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 972880879779774524) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 7969930293024530235454) (lf 155655)) (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 119861129461846) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944727638820388896) (lf 7010438366023221690382) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 2885787659) (lf 3162431) (lf 2885787659) (lf 2885787659)) (node (lf 12550791339) (lf 1144040757645852679) (lf 12550791339) (lf 12550791339)) (node (lf 15503909063) (lf 9298194958719975735382) (lf 15503909063) (lf 15503909063)) (node (lf 1958059) (lf 140749299908628) (lf 1958059) (lf 1958059))) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688721) (lf 139649520484396) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027382927) (lf 124807857881108) (lf 14027382927) (lf 14027382927)) (node (lf 974965) (lf 6789194537325686030362) (lf 974965) (lf 974965))) (node (node (lf 10805797005) (lf 1080959577141149742) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855654) (lf 8043699249423435006004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 140754334220348) (lf 14430134471) (lf 14430134471)) (node (lf 113643491687329514818043960) (lf 7674674288259443916838) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335435) (lf 3195163) (lf 936857580318883910) (lf 1335435)) (node (lf 56628003266595) (lf 17046757502) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823216672815) (lf 15435874400) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 720654011879129102) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270128132100) (lf 3490125) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915460059301) (lf 100066161770526) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399365) (lf 138546787418208) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 140751984590868) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328720) (lf 7527091332868290822190) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716465226405969936) (lf 1044959918455324698) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056439) (lf 1153012774809681952) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121423) (lf 98964972961844) (lf 34636831121423) (lf 34636831121423)) (node (lf 9076653869361651826838) (lf 12214632502) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 124808529150032) (lf 8120901657) (lf 8120901657)) (node (lf 14020088513050675216444) (lf 1153022671488221232) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1035945571099918422) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1144019321196232862) (lf 139654083887216) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 1153024868229808142) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 96217938911371) (lf 3440987) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488437388) (lf 8043699237328807100446) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663171) (lf 1144052852273938552) (lf 1663171) (lf 1663171)) (node (lf 1974511) (lf 6789140491931134230550) (lf 1974511) (lf 1974511))) (node (node (lf 5972893717) (lf 963857190736281630) (lf 5972893717) (lf 5972893717)) (node (lf 12282388627) (lf 138550143057966) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1022435873675477028) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 1153025968949411872) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421577519247) (lf 1144014369970962486) (lf 87421577519247) (lf 87421577519247)) (node (lf 833265998702641304) (lf 1080963973644058678) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14698569883) (lf 6789041407241773760524) (lf 14698569883) (lf 14698569883)) (node (lf 17249067255) (lf 1153049059767681072) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 1384583) (lf 3424567) (lf 1384583) (lf 1384583)) (node (lf 11879653541) (lf 138547525812320) (lf 11879653541) (lf 11879653541)) (node (lf 918844288368394372) (lf 1144026463994675276) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909411) (lf 828744798566531092) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3359079) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221927) (lf 7527082324569524437036) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 1022424877082640398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507191877809) (lf 8560145016600784257046) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738707979) (lf 94566926450732) (lf 50031738707979) (lf 50031738707979)) (node (lf 134702859493557) (lf 100067638165556) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262308438036) (lf 1022420481854636088) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7986798679) (lf 792723700545093668) (lf 7986798679) (lf 7986798679))) (node (node (lf 1297089471455625232) (lf 14362001413) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089179) (lf 7231952416195958210572) (lf 2089179) (lf 2089179)) (node (lf 3416479) (lf 140749837140024) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 8560262132181328658494) (lf 286739)) (node (lf 88255274414891845003001860) (lf 16107233392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 131955757547606) (lf 12685058221) (lf 12685058221)) (node (lf 811043) (lf 8559964868217642598414) (lf 811043) (lf 811043))) (node (node (lf 10403029131) (lf 3195205) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 138547525812344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436416071) (lf 1144031961552978006) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 101161244229652) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 9298077842039919706156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1663119) (lf 127558583386132) (lf 1663119) (lf 1663119)) (node (lf 974947) (lf 7969849208440028119066) (lf 974947) (lf 974947))) (node (node (lf 103364831690892) (lf 819754097153851444) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107957911) (lf 963869284357554228) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 140750239850558) (lf 14430036119) (lf 14430036119)) (node (lf 1040507) (lf 846767995585265702) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597603) (lf 3178785) (lf 972891874896052304) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 112159246516300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309487) (lf 17046683744) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266394278) (lf 738668410388643854) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11611021453) (lf 3342673) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577765) (lf 102265185058846) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 139646433427552) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 7010456384819777716246) (lf 16980484301) (lf 16980484301))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 9297978763947629002798) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1022424878290599968) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 1153018272367902752) (lf 2056419) (lf 2056419))) (node (node (lf 34636696838159) (lf 12214255621) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524279136297) (lf 138550679928886) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311374549144) (lf 124809066020952) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224653501) (lf 7969849220534656024624) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1237127) (lf 3457325) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1135024762768031830) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 963882477154910284) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1153029266276384782) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 963857189729648670) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1153012774138593302) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 783720902222528556) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286643) (lf 9298077843139431333934) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973368901) (lf 1022413883576811558) (lf 5973368901) (lf 5973368901)) (node (lf 7852564533) (lf 1153035864554209312) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819095707) (lf 12483354682) (lf 12819095707) (lf 12819095707)) (node (lf 34638710399027) (lf 1135007169977974838) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555817037) (lf 1153003977374351372) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783935) (lf 7674701319752812838968) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1384581) (lf 3277113) (lf 1384581) (lf 1384581)) (node (lf 15637815465) (lf 131950455947364) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 9371981929517390020684) (lf 1630279) (lf 1630279)) (node (lf 811083) (lf 846764694902669332) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 3359083) (lf 11879456909) (lf 11879456909)) (node (lf 96218744414351) (lf 100067101294636) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 124804099964942) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347121) (lf 1153035863883120662) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579275) (lf 837765197128482862) (lf 10671579275) (lf 10671579275)) (node (lf 1098979476296319140) (lf 7896044232040197341236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104419557713788998) (lf 972878681226281016) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783959) (lf 7674674287159932289060) (lf 17114783959) (lf 17114783959))) (node (node (lf 1335331) (lf 14630469637) (lf 1335331) (lf 1335331)) (node (lf 9224218816401005428890) (lf 9298140900131284402234) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1761439) (lf 1153035863212032012) (lf 1761439) (lf 1761439)) (node (lf 3211529) (lf 882808887232200764) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 7674737355146901635140) (lf 1138821)) (node (lf 99517413531813) (lf 1106040) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 14630518874) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 59930430971941) (lf 7231817309306648477710) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 95668115193886) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028805) (lf 1080983764853358682) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 972880879511109652) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 1144008871808598060) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 1022435872735952918) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1153040262198132762) (lf 811059) (lf 811059))) (node (node (lf 12617728140) (lf 12080021511) (lf 12617728140) (lf 12617728140)) (node (lf 101717107859607) (lf 8855473082258443518004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1022435875822960708) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1153025969352065062) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3293473) (lf 1153049061915164752) (lf 172037)) (node (lf 100617059360931) (lf 1135019265344110668) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866543) (lf 16912449636) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243941) (lf 7674638246268285353998) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 25840603766799) (lf 3473749) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 119857371365406) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107537483) (lf 1144046255204073572) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 1153006177068728342) (lf 7584211047) (lf 7584211047))) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 112161863598126) (lf 3959840803) (lf 3959840803)) (node (lf 1728595) (lf 124805307924512) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1153022670414479392) (lf 1859763) (lf 1859763))) (node (node (lf 88521357615247) (lf 918834388467810358) (lf 88521357615247) (lf 88521357615247)) (node (lf 94300641405253634983526424) (lf 963870383869182006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564262040) (lf 140754334449752) (lf 14564262040) (lf 14564262040)) (node (lf 1153060609606910140) (lf 1153030368069730352) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 335889) (lf 3244337) (lf 335889) (lf 335889)) (node (lf 7046766629) (lf 119855827910746) (lf 7046766629) (lf 7046766629)) (node (lf 14161633475) (lf 8486484170782192386124) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110232232) (lf 936826793993306126) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957263) (lf 3490145) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 1134993975838244894) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140421) (lf 140754333827084) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 7674674279463350894614) (lf 1974385) (lf 1974385))) (node (node (lf 14563942553) (lf 11543085061) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286629) (lf 981880382721572910) (lf 33538930286629) (lf 33538930286629)) (node (lf 5570600981) (lf 124805710577702) (lf 5570600981) (lf 5570600981)) (node (lf 2023543) (lf 1044923081460252704) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 102263641866298) (lf 12819095695) (lf 12819095695)) (node (lf 94905178124558541550665754) (lf 117660227125306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 6493992581253686394892) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304291885296) (lf 7969876246530466807864) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1646737) (lf 3391803) (lf 1646737) (lf 1646737)) (node (lf 3959791659) (lf 1080990363332509798) (lf 3959791659) (lf 3959791659)) (node (lf 12027736542807803314182) (lf 9372081008709192351820) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958125) (lf 936838887815544852) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3375473) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 124804636262420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 140747555438614) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 11678048302) (lf 14698111123) (lf 14698111123)) (node (lf 34638441930803) (lf 119858847760436) (lf 34638441930803) (lf 34638441930803)) (node (lf 12618104419007622332438) (lf 101163324899384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577650871) (lf 7674692301558441803812) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 786437) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 119860458373196) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 675618010907705358) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 7969930291925018607676) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3277079) (lf 8560262135479863541828) (lf 1204359)) (node (lf 810742502000967812) (lf 16912539772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 34638576082975) (lf 14630715482) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 6789122473134578204686) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 98966650126366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512069) (lf 9371981937213971415130) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 140750642249748) (lf 7315693645) (lf 7315693645))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833297) (lf 98967723868206) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 140754333909014) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056437) (lf 6936714450018637217824) (lf 2056437) (lf 2056437))) (node (node (lf 18144022454287) (lf 918833285130780679) (lf 18144022454287) (lf 18144022454287)) (node (lf 7010591510958326464662) (lf 112162400469046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1022435875957178438) (lf 6510288969) (lf 6510288969)) (node (lf 68727329366109) (lf 1153049059096592422) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1351813) (lf 3260709) (lf 140753058463836) (lf 1351813)) (node (lf 6715398561535624495238) (lf 117656670470230) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 138553901154406) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500754985) (lf 828740402936217614) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961448981879765196806) (lf 3424599) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8707709976289488486564) (lf 131951999451166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679563) (lf 1135033558257041510) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 7231844335302459260950) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 10603446277) (lf 3825410071) (lf 3825410071)) (node (lf 12148170915) (lf 11677761582) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1022418281489170468) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 1153024869437767712) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829783) (lf 1035927978913873974) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 9298140897932261146678) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388745191374874) (lf 17181925468) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14093884496544902529086) (lf 972874282710007856) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598057) (lf 3424565) (lf 598057) (lf 598057)) (node (lf 11342766245) (lf 9060515936) (lf 11342766245) (lf 11342766245)) (node (lf 55530505183301) (lf 1035940071327137868) (lf 55530505183301) (lf 55530505183301)) (node (lf 909421) (lf 140747018567694) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3424613) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155307) (lf 1035914783767707678) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947140) (lf 1022407284896333838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510795824) (lf 1153024868766679062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 32437673615379) (lf 918828890909671468) (lf 32437673615379) (lf 32437673615379)) (node (lf 93091568025198314593337380) (lf 9298194936729743179822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241689621) (lf 1022435874480783408) (lf 6241689621) (lf 6241689621)) (node (lf 8121147447) (lf 6789194542823244169252) (lf 8121147447) (lf 8121147447))) (node (node (lf 53328528793617) (lf 13690830853) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369933) (lf 6789149493632830849036) (lf 8389369933) (lf 8389369933)) (node (lf 17249042672) (lf 972878680756518968) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 7379454317793767374980) (lf 3522875) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 127008023060679) (lf 1135024762163822678) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 91265639432212) (lf 1941675) (lf 1941675))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959233624260750) (lf 126455380754476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027648652) (lf 124806381305876) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8892402629997261095088) (lf 7231844337501482516506) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 102815008776339) (lf 981880382318559239) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 131953475846196) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577667287) (lf 1022431477239513148) (lf 16577667287) (lf 16577667287)) (node (lf 66527500640313) (lf 882795693092667428) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 819205) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1423205656064114732) (lf 131955086458956) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1585320401323098192) (lf 140747017977870) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260685) (lf 1153040264479834172) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p35818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46d60d391b3952e1084557518980c2462410651b18e8e1a74305836f06da08041f9861d0f4a46be46f8915124946b60a8807ea3570b8c120481992362062481c92312061c6a8d4d1a915e60fdc57251a987f20fec5b651a783c646468c8881c901f247440751a58ff61fba8d1c83303cd46862eb85d1145d314e2ef8c5298c303ec0904c5b98b617342e98c6098b7324c2ec8c5aa33f054c097519d989a10845a3519ba31e3132433c91510cd46662998700a32f1d3c482c915120a1c6a8cac82f2327246c4015191921a20ca8c7cbe5083a2eba3fdc91d0ff546360ab80f300fd462e07a807ea31320f43f751878fe224344555185863e01fa8c1c04d05fd4606075807ea2ff056403f517d986e1a9457e517b84ee0fe41ec5179862e45de36482faa2eb04fc0a68570a2e741343a486630f4545c61ec91670b8945be1d483a1020e0544098516da29a172c34885490a8e0a0c13f8030a2d705c4829c40920a545a61a5834921ed440e3cb86d32205459e43f888d119945963cb876d0d961f428b1c793083a447a83dd07b1185458607981eca26b44d43e848bf922a22fa862c88d10fd23ae47f88ea925b1e4c20e90c490eb1e4c19a841b07a91efe49688750f1e1efc38983d4a2bf234c301515da0fe247a8adc6dd06020bda8acc53f0b79455e3c981630b81455603e832aa2a7234430251519246234a8a7c7610d7a1ef28a6c6890e6a172a875c8d721d5452e13683caa29314b428a5147897e13d28a2c4ab00fd43e63cd904307de411c1a4834b21f1450e35487dca0e71e6c3da87b70e4a41ca412c91b1049450641a87f38fe60182821c79b0d1e0a2c1469042a27f20cc436c90d10d921c64678870a27b14fc2b8513b8c56196289cc6ab0df544de35c87eaa26b1cb41f448f38d721ef233ac8f30ce944ce356913189924442897c6c905ed1f9e3f38920a25b0d0c86750d98f2212dc35190d8a2570a1c34847eb8f22235c3f590ea8b6305c42d851278d66449a894c2810812449e05982c28fd7230c3de87eb0e0e247c3d15125925e230a875c7910b8216fc33590ea8f871e3c3e15123890e4102836c79b20d9448636390a6a23f1d943e048d78f1a24b449887eb0fce247c462911e8fd31fa446b511f8b8216fc331870b0f4544760838136a2371ae43b287bca1931e6c1a190c8a23316642b845b18f360d0c21883ea8b5b16b403d85b0864f09bc1904323864e01d41914ec9823a10941148ec8a22f1ddc09683a8a22b1ddc1d451138d821e3c3b284270f7d44463638690a21f132c2638030a21b1e3c3d190cd22171e3c3b086bd0f7d442630886cd090e1dcc3195107897e437a882c7d30fa1440e21b87d0a20310f43e850ff8c22185412043c5878a1ef2477c7eb11de19d287ec675123e24bc47748cb8fd2232a86dc79b21b543ee49188c4a1f3133c2668030a1ef13142608030a1eb1ef483cd079118943ce39d90f1813a115c0878030a1df102c35882bea1db18dc31348e991d224ca875c7110f7943a630986150061229647f88a4a1cf1abc3db50e58dba438e490892311f1438682488f6a1bf1acc85350dd8a76174c2de50db881a1ee286cc9310fce231449687eb123e175c3d1870b0b79435e35c90d58f1e1efa869c0cb050e10d417d50d1850e0bea867c777025a0e8a866d0bf125923a648a88e8a19719d446488ff11e5432621883e8a18f02cc16250c5866a0f523dec78f0f79430e461892f1145430646190bf925e247a429c8ff10a50b6e3c7827b08420b6c3e2885311fe24d285ec23f0d9e090a85dc3b900c221bc3f9c8f50fe518a61a3873b02160e8a173c0510c520b9c12050b9807e097c0fa821c86e70e4c1e0436986d21c941b950b780a20984171823ea16b03640f050b3867a0fa2858c33b074541063ba90408af315e42bf873aa12f18ac2529096a15f07d410d50ad84c2097c15f50ab83f60a3a854c50d21521224282844f09e942a624f84a109e9429e3cd82810d2142960ac84b12141428e36684bf0d21425e0289096a1430144131807ea13f09641da509d8b921a4284dc27d0d6642662618690a12f090c0178488a12b3d6c36c8f4ea12718443cb876d0e7542460c48370a11f12bc379865a907b247441e508b84be422a846c15503d9422e02881f50485225e48d8896a1131e3443a887d0fd61fa448f88cb0b7e170438586630f55421e3c7876508521f12842c4af00fd420e482891510f1420629c85990add41fe4978874a0fb41842ff507b925e234283cc7e7126141de06582faa0eb1e3c21086c104f61f0c82d83d8a0af182c3a786a120ad41ce33f83e8a0e30cf41b8506f8b3217fa836c3eb07da1c9433f87b8a0d720744868806a0d30c0414e50678f32130c2e550658f2a1abc26187b90e46172a831c16307b9418682488d0836304740d8505f8e961a941fd87a4a0bb1e3c3e087c30e0e197c3d2505b926221de4918876a0b30cc41ea50578416187a82ac78f118623143f587e7123e24c43d1865f0f79414e14083eca09f058c13d904f0b7d41462d083ad0f09413e38c83dc91e30d0c22443c58cea24c449188f087870f1403c83c2a09b1e4429d85d50b79412e3c8816307b14126497892ca08f172c39c83eea08b17642b050438b96151c2a48030a0831844367823d0c65195603980790655194e329807d0ca9) (ReplayFast.packedGroup 6 0x4716083812ea36f1d0c2d08780a36312dc2e051ab88c6186a8bdc69d0f5545ce3588322a2e316743c0516f84f60f728b6c26f0cb5456645f856ea26b17547c25101816e44027cdcf9b0c4640a288fc44f0911441631c8780a2031f843f250dd8b361e0246ec4b711b9431e01a91c4a17f1e348d850a98f3245b2831c79322e1413e20f904ea0b309dc90a4099809a0262823cebf22dd3e163c6917298c31e5c89a42db8d820b6a497c0532151248e3cd9046923b1e4c831491b8f1e48423e2c78f0f8924563cb8f8492271e5c880490d8f264162485c04718c1242630691b6920f01448d549018f1e42fa47fc79322f523f63c8915886e705441b948f58d66431a476c7972209239e3c7911e91bb1e4486e43d98f260f6230dc60b0c35045601b81148c4b1834312420f8072083a106c0390419119601d8464814f00d405340a3806a028a052c035014902a601a80a88247011c0914121808e048208fc047023d02ee02280ba817b011405e40c1808a030205fc045017d08b6024822c845f0124117422b809208aa118c049046111de025847688f3012c23c4475809611d223dc04b08f51f063c787c08c4f183431348b3924622ca46cc92311b91fde49787f68feb24bc3fa48bb925e239a456c92f1175224e47a8892907f23d441f47ff91ea1ffa42cc8f510b1202647a8808913723d4456489191ea226a00ac90d002922364868890908f2434423481d921a2072408c90d102107ce44681f290c722344314851911a2142416c88d1059230646c88c09173236445c48a791b2229a415c8d9105519d647f867491bf23fc47e48cf922a244a42fc91510bd22d648a88b4912b245446f488b91162252457c88b11d9228644588ae913f222c44f4889919e2222442c8cf1109216e467885a9093233c4244841919e21023f1c91d0fc5223e48e888e904f247441347e192361f82443c91b110d210e48d88428e37242c38d483b92121c6a41cc9070e351fde480871a897b228425e41f3907607ca3fac83903e501863fb80608fdf1fd403047ed8fde01823f2c7ed00c100563f280148fc71f8c00a521788c61a7c3a684e701420b14100861e90ff21fc446893921a943b635b860d21d92316211816307ae1c643c783d90ce61c4c33690d51262248c46285c487ab1e4c1ea43dd8f260f721ebc79307ad0f6e3c983da8f471e343d147ab8f1a1eaa3d4c78d0f5117063c885c08b8b1e442e245bd8f2216f22dfc7910b7d170e3c885c28c3b182c30e461f8c16187a7a5c6ad1e95467e027919ea38718448e151ef8d5647ba894c6b32251414e3cd9052a2d71e6c8b5517984fa45e2173c26105cd42f602890bca1df0a0487750d38daa434a88ec04f2239439e3ca90e6a1671e6c85950af84be42ba84bc265212d423e138908e847f014411f424180a20902121c0510485091e02882468913014c24447d18f2e1f42122c0510489086e01f821a87e31e6c1f845cb8f32172a3dac7950f6907fe30a81fe88b3184c22c46338c2218ca098c04f026104ce0278132826f013c09b4135809e04d2066c04d019902d601e80b4825f013c09746318c2218c2317c6110c5d18b6308862c843300fc10c4221807e088210ec03f0439087e01f821e88cf0104233446b808211aa234c04108d111b6020846c87d31e6c1f443eb8f360faa1f6c79b07d90fbe3cd83eea0bf1e3482f47b98f2a1ee23dbc7950f6d1ece3ca87b28f631e543d851f78f1a47da77fc03f1dfd474635691d0a29b1e648a650ff80a243fa90ac3f902c642248254ddd852e0a4c6ee5213833a180a908c42b0f891f863f080148133033404b80990d21483e0308115101e1fba906ce61033e3c6a905c59d1de948267e38fc10efe3e9a903cc45168e0c0c58252058912184c22a873aa3ff1cec08891fea4071a2c146828b0e7648062a18545006147fe3458689013e43a28fec3a103aa0e928fdc1990326023c05a51f985be0b741d051f78f221e4c5f751f58d42082c14d5117868610c488b47c58d7e1d843e251f38c2a1a2c10e82c09e970c7c8cc4c878ec21d8c6434f219e96186479044cb89960326064809ea3e305641e04eff80ce008410e4ebf809e01441d44e239c463afc0d48efe9e033c0476081a91c4d47be363852d0e0146663639198a3af21fc44691d6a3db183435f876923d947ae13d9151884247aa490d151124147b61148626a3d71b043dfc78d0f7d42ee0a290baa3d3177c4e851e78e8e1a74305878d11b6217448f861f06c6157c3d551e58e8e1a743d2c78d0f49478e14082c090c32184427c8ff109d47867be8e9b06b63f328efc2810589209641281688f4f1e343d3505984f641628eec2a30d210b66111830105b1476e36186fc9f0b10cc7c250bf8a7e16fa3dfc7a5217e1efa8ecc4fd13c1475e49c910aa3ab00fc19e840506e1474e1af88e191c223fc43051d1807a00fc18b827d0581473e46f8915109947363438700a39712648d25083a1061c6a8e4c20b1a81471e1258d58a34b469403051c580c246940544f8b80d601bc1904f858d8a1f427aec03f00823d747c586191f09470e361862e9187230c49788d10bfd430e86184dea3830d0c1d051bf91fe2382401c0451236200c05e51bd8f2e1e6c1748446a3772abc8dcc429173546de35e86248fe324343f880608a5314a48c3d18700c1)) (q (ReplayFast.packedGroup 6 0x14a624c85fd01c214a29fbc79b0f2a4fd68d48b83160a0fd45f253f3811a02d29f8c4bf25554fbe61f85db0baa32429f6c8cf0f054fae4608918a7d32c0c1fc8be2a7cf1d742ce856ea7cb197c86a53e3a10624329f0c7f7121d4f7e8d7861aa7bb1c4c1ea53db8206047a9ecc0d501a63ca29ebc0890179387607080d71c394f5640e811e9ceb00dc01d80391ce94f4e1268230a7a31b0413d87be9b3f367c6aa86231b654f3e07482e9237a02629e6c39302694f2e1c9815107914f2635287490f4924267968fbf0bfa3eea474c761221623a448453c7822200c288fd11f09e94f1603d83c8a23f127c88f53c3919e24ca9e0c1f104194efe156821aa77b0ba4074832096231a743528b10a7770e4417190f2a7731f0c8308604a7170a049da938aa76f0a041f653b58e4a0fba9cac34327294ece29c8562a763053c09a53af8d9a08ec31953ad822a4eae407881aa7531b0486a4e21835238829d3c753080e0cf43d993a58cfe0fba3b4c32f0ed14e8e1a183a2a70716649c19118a7430a1c99f539f8e7e1e9a9cec539264d49163a49244a7370d0c21983eaa7331a7c9a0539780e60ca29cac42f27270a1c1f8539188aa152a9c7c4b709cd4e363ac87c098c310dc630538b8d62102c3d95389847a0ea29c3c6a30f514e160838130a707180c45688d0a7031c4433585bca6ff0cbc1c4537d850210241f4537b8ee210cc3e8537984f6412a9bbc75926654d7e46688cb218a24dc9af5375840218729b9c6cd0ee6121c31653718eb24d829b7c4b10cb94db6105874f0c394dae21488e6a6d30cbc48253678ce60f729b2c16326854d8e498887712394d8621587c0a6bf108c3e187c10cda1c4c1ee535988564d629aec60b12094d6e1fb890ca6b31b043e1535787560e8a489c7710da6244a9aac34504814d4e20f827b12394d4620f827b119a431448e534f84fa0b0a9a6c27d05f54d2e13e8690a6930364054534782c60f6a9a2c20b06bd4d0e29d85bea683118c30f52c5880a0cf4962933ca67f1014859533d880a4c6a99dc33d240642ca99cc4b722ad4cde83c85c0a66b443c34853338f4643343e05331807e0da2997d20307dd4cb633785bca63b1d2c352931ca657023401853298d4a1e8a993c11d264b166c2b85323a0aa43aa990c7730c5d4c7e24d9186a63b0fec3d547698c1a1da4482531b867a0faa98cc8d70f814c5e33985c0a4ab495491e5315851a0fb292ad2550ae14c4e3a587a6a623233c3c24ee3833a0684771530f8cc21e8a986c137223a04241f5530b8fee247a8a0d14103c14c2603e80790b6d4c1e1148f96a60b1d7c92e530388de15d2980d27f0ae14bfe08e876b223314e488c52fd8e7e48c297dc11d22794be634782c2a5ef04743b5913ca5eb054c09a50f384c60912630c6d3050e31823e4c7cb0f9243cc85352f382ae16dc03b81eca5e3199c3de52ef8ce61712976d0c10b814bae0aa83c8a5d301cc29a52e7867a0db2933c40924cd0ae615c8690a5cb053c09752898a724a22971c80f0fd94b863a492312182237296fc17d21f14b7626192aaa5b705f483352d98d624b5e20a87b8a5ab1b5434852d382fa4ad2968c3ab0f094b3e29c8560a59b1d8c2cc87c120c2180a965c28107d14b2619e873aa58f248430152c587de0a1c22452c38d6602cc27f52c1916a233c482856306a61e1295fc49b04ba461e8c38526a57b232c49b87c0a5771d6439f929ca57324c43f387a2a56f1a743a387a2a56b103483652138fd215c490985bea5670a0485952b1842a0afa953c53b254d4abe3a487630b324ab69528602a5571acc05984faa5531d4448252a78e92175494ecf8520aa16f4498929ca54b234c46887e720924a8e3d1865f0f794a862d087430f02244448790fb253f41242de929d8cd61ef245bc4630d3e1d3429c8561116e22c48df88ad0c3615bc94dc63508de18b294cc8cb0b7d4a5e86687a4a52b22e44945223a44624a293fc8c11075495e39f875d24ae166c826846f118e49fc31652938e8214fc2cd9214a523099411f528f92521e8a946d0fb0b794a2e4458060a513166c2b75287897e4a1604c8514a50722ec4875281896240a293fc8cf0c6a1e027a6cf551e9a15b4762527d8fce22f293dc78f08460cc486a9279920624c293bc28705fd49d61d5836aa4e7232c41d521588c64852938c095019949be3f38910a4db0544097526b82b216da934c7410c721e0a933c28107dd4996138865aa4c717442cc915f9f0a457a930c8cf118d497e20283eea4bb1cfc2e885a11f0a24443c2525b8fde2124115525985f60bf41428242a4af14fc2cd904d0ade495645f88c6a4a7216c3f75251a45224ca927c28707d1403e92385c09ea7108c43f88c49de73d4c77981a5201d49363f7885b0625492e31c91ab8d3e46aa90ac5d3242a2372924c93121f62372923d0c10f55491635287aaa487118c8114f85a1f61f9c7c2504588c6166429c874d208949063f18804a47f048c40c87e4a47b173c25b88fca43b173c90e523b82c63c5a91cd07b0c0548de30d92358ac248ce45c88e2a4631774917c6a30f4548b635185d7243e48ae86087a2a4530cc448252278b4217342ff52258afa16d2911c7e90bfd41be2ed906ea4431abc3d8521f8a7e175c90ec4b70b79486e71581a51c2148661338220a42b1584908c8b5118d) (q (ReplayFast.packedGroup 6 0x52f2aadc39b216d55660d482d10175555e0d493d6aaab112c3118476aaa7072c938555182a64e12aa7c03d01da01faaa6c4ad0a69546636a9518a82f1cfc3d24c5b8822505a629d54d18b6176c629554d8baa316aaa5c2e105da1a42aa4c1c92709551e2b6812089d703c427580930169551607e835b0229550e0178483048154961279524aa83054c2c08130aa7f01243f7c7ef10e20ed2a9ec849045d54ee03b807508d200bc10e51a7827a040c0ce91a7023d54e62c4810b026154de083919eaa6b092c0f8820ea10b03dc8425533811202ea683c753043933f667e86231a0d54c66128637184d025604a90e8aa5b1a2ca9651bb809e0144a034d679a822f9c5d8841b158935068dd841d08462a9a69fc423153d34066a08d3f1ace0d74680552f81a633aaa96c2c52a220b0a96bc6b10e424b5aa95c4d901ba02a2a94c359028a0452a93c13b01f6047a0e0c7290e6e07040dd83a8aa4b0df41da55238c7630c2a90c4ad0b6d31c6308952108c631c431b8c6aaa43190431c846318d1542608890e8a38f54246cd84951b5134f669e91c71a95547e1ae93c0aa3b1bd4329551b81ca546604680ccaa2f00fc01e82c4aa2b0364a89c0850145544630a93feaa1f070c17f4d419a82340c1ab8cfa9a830d641ad8d40aa1b0dc41e14d3d84ae094469e550b807600e46a155098936125c6ca518983e24622668c0d901c23342a09c80f2825541e01b803b1a09541607482e90651540e44287eea9bf1b64a6f4d4f9a9e358c1268d589a9f096c1288d4ea9c3128ca7055019a0e15b467b54ff80ea01cc1e554fd80f601f41e5543b8d2a50eaa7dc63718792e5e31c8b96a9f32dec2318b72a9a720bc40c811e99531844138865900f60f2a652c61529a5328e6528ca30c8232a2652c6390c763292a7bd07f10b953d630c8d2ea9e704f409054f18e521cd42828594a9df12c432c54ed8f9a1f72a75d4eb0bfa17ec6d754eb9b4e17e46d254e98ce6170aa73c61529cb09ac10e52378d3e118c91b54e38a7e16fa8f9c06b00ea03c407b91f2a9c31844309857d0911537e168830ea9bb1fec05154db9a96343c1ad8d78a9b3129c23454d7894e03c42778534a9831fc4a605253a4a60c32a6ad0b905ed534e134821c86670c5c37e427984c209020f9c279044e080c19981f2a9a309c41e054cf82f605dc01854cd8d721d6486a513b894a44ea2c9c0470b263842a65c35b1bfd44ee132913aa993113c23445938096394c2c785931cba37fc2ad8e5e8b27012c72981530b25531e0a985830b27128c2d9458b8b16164c39d54c583ca20c4a61c80f0229530641981e4a97f098c12154bd83ea0862318c26104de18c29f3c53f27cd52ee1a18775074552e61a4828b07d14a4631992910c5952de35982c4a8a71d04a2954b581de03dc27c54b381da13ea830c5a10eb2418430154b181ce49c2a57c6f10dce1a42a56c53f0b894c469888932a9571d9486a422184d20882a54c5d10b42457aa53c90f0f0952963b1853f0e094a7694b87bc8e0b174494e47038e0a19dc38154a3875a3f8aa50c7390b8e527e82183f0a93b1d742e8859d29371e8c9378780a9330cbc3b587f6a8fb51f436d549782a204d2a4ac8bb123d524e3b187bca923171c87c51a38fe2468aa47c6410f01428e30890a2a91b41248a7548b8fa61ecaa44d4510c39521e1338320a90b51443c0548386820dc2a40d0d50cda0f522a8c85f119e24141b085510f0951fe3c1947d919e23eaa3dc7730c5951e61a183e8a8ef137c28b86faa8eb082c41c91bf0c3951ce3bf8560a8e34f0c86a546fa37e2322a36c4e7114e238aa35c26b044151a6255846ca8cf0cbc3fb5465919624a43d454638f2e1dc4a30c33b0e75517e35c869928bb146c36d545b84ee0f52a2cc63506021b72a2bc1f5047d50ee35c87590c8250ec86a41b1885206c293ac935126646fc467861d0f06080493a5445a88a24d246cc8d911f14fb69f68932a8ab190430e94510f05514e320861aa8a323644885375a37e4dd2a27c157289b03d40f6544ba0924352a24c34106d9511e31b861aa88b237c36e5443a0921ef2a20c74b07ee1e92830d0610f7950fe0be943d8a82419a99dc79b267550ee87086daa873176ca1bc7490f4550d616b822aa867042c084873aa84312fc36a94208023004400480bd08ea202e44f880a89ff1b3c17b44f789fe19f427b543180221192a17c34905160fbaa16c115076a21c440a422d8c4608b2a15c2c9019950a633f868f09f5208e44f8822861f1fbc42d830ea84f01e42da53c580fa4f12a12c0f70a6940f603985b49f373e6c81e539780f24e5aa11c11f001e08aaa10c6b32695200e0448802a1cb1a5c872541f89261fc2a0ec07d0651506e3ba86cf047a18baa0cc67d0d1e0afaa0bc6b109e31d4c3dc43a789d613c4348439f874e1cb41cf5415828e03ec2b68122a7e712fc27d484181ca4fca086c10d0e75017e0fc821c80bb017402c805f041a210440a88012827045400480a2a82315ac2d7438f87320e3c39d540f870607c4117540981065022a06c7fb1009502e6178c050bba31329d5c11527560482a04c0bd100a1fec05254078e6e1ca41d254058e1e1c5ca01d0d52803416c1ea53ff84ce0872872d0e50f454ff6134821aa633174498c53fb8e92176c3d353f981e642328a2c0412289) (ReplayFast.packedGroup 6 0x515634a945488d71a54320846b28a559f62e9967c88d7236436e445188a211aab3fc26d079159f63a686950c8214ec23184b70c3651bc2e155d1aba20fbab3dc6bb0db93b767228f3d03463b72ae7c42f2b9d594621a9650acf301844508524acef1d742cd8784aceb014c2428030ace7098c12045b380fa16ca661c637198559c646c936cacdf145c27b48bb917623da942c6870d161a3c94244ff847a13fab36c26f06554e263ba93889aef35dc6b987f69fb33f7c747855d1fb1115e22b854aacd705c41f652838eb61adc31d862725061e0ab34cd6f2cca2442b33c0290a9559963c8853b1205598e1e4836eacc305c4b2e565f82e24e52b2ec34308620fc2a22c287086a0fc2946d4930a7e4a3449853758c821d0434a9445299a0c0449a9375057d596e13884a50cb95966356870085b31b0c37f82d923854ac613f92b0acaf46fc46f861d05261b72b2ac1510261594e11e877528360e8431a83ab0f05516636782f728b218bab28c2872165593e36483170d5a1bf415f86350402593634e87470c39592e26180b32c931acc27e50df8986437ab23c03f00de01b41e48368a5db12dc2eb92ed256d586ea86836a88ab00bc22a961aac8b1124221964382e2590619e9266ac7f1e948ae8874ac7b1ab414082bea7db4fb4a66563b84e21972a22c6b90d2a53343209444ac7309d48fa51ed8c7247b28adc6cf283608f431a915aac6f1b2413e83170d5a0bdc85c82beac134a5c48f866d2c1158d61409478ac6709f43568690ac63058c3e187c10cda19ac3889062ac5f1e94866936aac5b417c8669358a2431ab42649120a96f0d0c1f753ff8d6652dc9ff82c2ac5712dc2eb900ea8ff51fc36e562987f609d4181905f23ea589e428892aa52f4a5c86a5625a88245749ad545b86620fd4a2d5623875a1d7c3c1532f8f364cba95cc6972571585e34b9616a2bf17348af542d828a50b2294c14b0a514c9e3b59326a4071e6c901520580a64812827c793209d21fe3b2887eabdf1274af752cf8e924b3a835c1a920d556be12895aeab67035cad955c98eb25722aacc0892ab156ae09e95aa8023035c00854058cce50129cec76b273948563a69214ac3b0cd4b0e561b8d96586aa55c6b9295558463549610abcf129caf3518b809e462aaeac4152ba955160a29544aaab035c9eb5547892e5552a8fc1412a8d49a6125951e83e7182c0f9422d84a208b27c2c5d51f091fd63ad92688c1f183c3fa562184d657ea278c41309e14f0612593c0a3e719e48f954538d2a514aa96c6792a594e2e205938aa75f1dd49d753bf84ce4efa9ecc0d727b138760718e1ca79b05449e6490b8276242a483c261120d23b636288ec922b1dc448a551981ca5462a2bc25f28ad164e0228592a993127ca6450af807e42bab0fc6d501960bfa43fc41d10fe24b2b0ec277083a0f52b0dc76d2521578e2199478a5734ae4a5543418682578ab0cd0f722d205d41f75617a52e52aab0ac15d24cd584e18b934eac2310543e987b6ac1f10543db560da18a24ac3d3560b83d607a403f5609a0fe0f52b03d16707b541e683c90d4ac0b197c3329402ac071dd4319517f84da45fab00c267043157fe4818865070d57f635787b8abf712ac32c55f980fa01dc15693bf004e02d2afbc07d00f608fc0158132abeb011c0a087f0abe71b1c19455f18daa1452af7c25d029a1fc2af6c6ad0dfd57ae0749270abd3067ca9955e7808203c4277807f0046119aaf2c859106957060ab85b6a10b03c4ae0409d84de421204dc09d01361a42af1c33f0061578636384bf0d561a42aefc6a3096e175c26f518b829e462a964c79b2591577693390a72bb705e40ba90e8abb3552caabc0e901314b3e2ef92cea1c7438c36f506baaae040c835503da326206405e8009023d0bf603b903c85eb0bf434382f4abaf10c499e55d5a6fa1ac4ae9c7250f71574633f87b8905b24e43e141b1836220b449c9086ab9f0d0c92755cd8c2611a2a23c695288d572e355826f0dee451427a55c98e7e4a72ae3c6c30c5957162c78130ab8705441c9812eab8313bc05a410d821e0432adfc4db2b7b020cade55af85ae56baadec0d1014956ee1548690ab7307c411555b7807612543f9480383c6200c41755b5894601faad9c1ad017956c623d889f00c156be3118230ab5b16042d655ab833a078a912c4a302ae4892acbc08501ba4694acb554f896216da163c4b12a9d0af615e867f058d56a6148821aab4f15ac2d648238246208c23c506ba0d6047aaa7c1572a9d569612190bd0c59568e0ac83c8ab43112c23a559f82b212c42d954d3a9a60782a61d4c3113155d6aba8114ab3b113c24f8466ab37070c0f65599895216baacbc0dd09b20292acac1972b2703b40f65591810a0292ac7c48f08e95636138807eab17055cac4c0e703d9561e0ab81eca813034426e9408ab0b0344a045583837e07b2ac0c0a1032d55fe0da9384aafb03d40ab957b837207b2abcc08301a202f2abbd433026155d6407883103c1432614090c8871b0e541c6873aaae709c41e55571895a16d2a0fc04b283d55be00c801f00fd55b600b801d00fd55960e49564a8271feca09556b80e601dc2db556988a2119aab3c2710cb1024e366862e812302440498690aacb1604aa85563895a55860a985810b5d557e2558468aabb0b5c05d54bd84be)))) (q (q (ReplayFast.packedGroup 6 0x5f4bc6933d272a2bec5bc962d16795e8ebd197a1293e16b45ed87d91812108cbd3c59b20215e963a185a707661e12bd1c5e12e9d5e86a4f8c2ea6af14e445f88cf264a4d5cb3b579f8c724db28a8c3f904ee1a948a8560988460fdc19896052c125102bcec42127515d3ea4f8c172e9e30bab78cb3d2246309aa4fcc2d2de25e743b8843313f20d0c75f817d293d5e762f696f108660d0c3b88743182e302429d8f850b361d7445e89110ae21e149abc11726ad5e6e198827b07b54a6e3ae859b0a7222fc467856f25364372b78c5e72de15e661fc93c8ade35bc421f8bdb185a305c55c85d502c6309495b971d923e44949a1490d87ee2432b78d71d0bda5bc2bcbc6d10fa15bc63b8874317b630b460b8b79181214ec2ea8f8507ee0cc42cd875d117a24443d3856f0f02249423786352de25c4c6135795a1825baab8ec5ed0ee230b460b8c090baa5c746128925256d5e4e83f9346af23107cb12578f8be62ae29bcc41f26f15e360be9266af17177c91756b7868a5adabc4d2d70d621e6413e96b4af0f24cc473578584fa593abc1d46908da129c37f57818d3e5dcabbfc76f0e755df635487d30f6123fe8ae88feaef75df43929142a0db05f483687cd0f6a1c8c392977aaefb5dec3919142aef705f41f797798d1e172abbbc03f06e15dd6b6d8878aee70eac3a188952e0a4d02924d2490f815dc6494922ea2871ed48a187b8a1eb43d446e576f81960bd2a36c69f08c61aa43ca86c9062e4d2c13e84b528320b0c10080a128da4d02bb6c16326be16faa3bc69f08c612dc36286a911ba23248df88a5235618d4a3b576b91962372bb4cea9207615748115767920a5d9687d932caec71b1c29686feaeab1e3cbaa5761881a16c2b61d14d2d86172abafd04929995d760be9394aeb71904a2985590f01512ea25891eaeb310ec85857578f321b2484d548190f25202baad4050e362414862948192665202865d10b219624c2a02c6712809583620295ce921b583448657538d9244aaba8cfff1fe2157474d55d782e2575aba7c759254d58ce3649632ae9b0984190574b881a05f483257498f2e1b4c895574782fa4cf2a0ec07728395d167aa97439cba068c77a57418aa22492b9ec6af2e795cfe3a99220ae7b10343db573b82fa410ab9cc7710fa15cde0588320ae6b103cb9257338986419c8a696c38a8e1524b618690ae631aac29693f2ae3b233c45f859b0eba5c72b97d16726855cb605880ad019a1452b95c33d080a5c5a7a1ce4b1dca068c7a157298a5a5c9e25f84f8ae4b0c5cb91c27d224d5c7689e9677022e5c729f8c52d27e15c86207833d0502577447a82152c315c7e253846c9f7317ec7dc571d875642c2b65c0fb02765b2a91cc5cd24724d0ab8dc40d2b9d5c6620682812bc55c5e21b924ea8cf1d7ca33571586760efc1b657138d9618b2b88c75d27c243729a5c6b125ae4d2ab87c4a908d95c2e2ec85a10e865acc320970b237e1c4448b8780ae1b10e4b7b570b8e86118c91a96b2a0f741ec46e5709887245aab83c63526e5485629d9214a4d753f4935570584020da2b81c53926495c060be828724bd5bfe3c085590c3551ce8d5846328e51de645a87490f1a182c8d58463120a1de42b056fd8d921122b2ec729068610c4b2e81811d7e05fc87456fb8eee480ab7cc17108915bde0b8933cadeb430495b4c5d8bbe175462e56f38d9a18b2b78c7490f1a5bbe29c8766a8b308e4a2c56ed807a0642b75c5d52685497e19e925eadd30a1cb73c43507d95b960a28562adc71e042a79452adc318d4a0d56df80a2014c31956dd8c764372b6dc75f065e1542b6cc17d2c815b5e20492deadab07d41d256d383ea0902313c6b70c761d6c31356d1880a4b7ab67c4332565147e28f80d90dbe19ac27256cd807600d42744d73865e35ca8cad19503c55b2e9d6811ead9303f408a54c581fa050ca6256c7806e00ec2b356c5915622342324b358c761d6c3c14b3396664dcc59a47678c1a1d9ab61c289050a00c2919d2330c3d5b0621d9388ad7f1a8430d56bd8ac222e441d4d738e86217c467855106c21e142ad8d72ad774f84b3b56b98a821cea9c7c5d3271d5ade1a38030a1bb1d0c86e56778e8659da865c74321955ad636a84c90d215ace2319452ad6308f41d056af8eea08f41d2565ba836596c82056ad8d5e13c286ec75d21b9560603d80790cb9236634d820b0c82515430e871323a5229ea2988d90db5139e34a84b708c659f4a29815d11c6229cac084e6ac0f581c74656ab90f2170cb54c66f12095a9e6bb94a68ecf1d9c48256a584460eac1d050cb8c1a1d6cb32470f8a761aec13d87930d323a34865870f0e2e5a82b51c6cb0eda18bab50c793118e233448290c50ce20f722a8c7430aa13f6625484669d1b174c8d84e899d1a3a247ec50cb8ba612dc8655667acce0612b4fc03f007a0af2b4ec6cb0c5d5a6e111862ea64b1d749925699805a0612b4bc10d03095a4e11c9692a1331aac84c53698ebe4da2b4ac1512ae55a4e3b991c2ad2301e40398320ad1f03bc05a568d86d25a2e133821aa197432c8d8568984da0c82b43c1072b853a367ec855b0abe3f5a744ce890ab23a32b42c0b303314ace20192b2a50708a4941568380ea01cc1e45681886e0a1c1f644f38c8232fa276c4ed09e61a429c9c4372725485e8df88a5242d) (ReplayFast.packedGroup 6 0xecc5d291631266233c3c9875f0e860cd4928841d1b1e2414bd086a90a9949465ed97a3185e0ecc5d291631266233cbd087dd0d52107419a875f0e86153438dc71b24a11536bd083b3174a1d7c3a184f116f20f0c1d687850a9a3f4abd1d7a317b55ed61148626af4717cc1d98ba50ebe1d0c55c9083182e17b43c985ad2f6a3022841c41b066a1e4c29d81632d42171448ec6730cde420c48e57a1985a5edc61783b3174a1d7c9538c172f4630b41d98ba50ebe5edc61792a7182e5e843ec842927a22de41e183ad1fa95e8661697b7185e1f641d98ba50ebe1d0c5ed8335083a363cbd085e1182e175429d97b98f1a240c4828931124a4f92bdbd7b7182e17b46048539185a0ecc5d28f85117a4c9cbc757b7af6e2f6c2f68c090bd62ae429c83b3174a4c9c456890f07662e949e89677075a2de2bdbc3b3174a30b43c685ed0b5a3024bd9978eaf6b0ecc5d297b30bd62ae2bd9c3350b3614e43af874308364c9c6c5927ead43106c19a81632d41189631d8624af631d6447957af8ea6101c99d57ad8d72524abb3c7910f7a24ccbb38930aef70cc4b88c7430a725c42b79c6110ca63702b16d1cf23e958563ba96f291c3082c9b688e106c553dea6484f4a8eb0cc413b820b07b653dc1b154038846516a9a0c6c30eea4a6a908d3730481223e3e989148e1f1084360827b28050ece447870f0eb20ecc90886d726810d4632086950eb21d0c49a893313ee46fc467861d06a21e0a9a0c7bb0fba2f6c832973d081a573c5fc8b3d21eb1b0487a5211a42214ec1d9870f0eb2223c6148bdb081a0d0cae79761167a2ae49b0893121f630949a086630d421714b0a8afaa6831c3c3c787590e8614ec44783b317b65d8455c840d2b9e2cf49b08933126243ec46e8bf9184a182c48286a90f721c742788b79119e24d48df9341184e1b0c94d8c0927e22becb83936ca68318e43fa83510c3948461d9870f0f76223c832cc1717b61034bbd4863913621ba1d9c3b30e1e419435c888f0eb21d0cb168c252452104c20a8b7915f60cc443189f70a72484486a52298f76309435c875922861d4c5bc833113ee1ef2832d065185148462118c090bca2ae2832c88f0d5213c45bc83310e861c3c3ac8c250c161e3c8328bf908c61a7c2f08c090a72166c3fb88db1162243c9a0856506b659da832c6a909e22de4198906507e61054908827715f5419635484f116f20cc4832815d02e62ae421187c1126221dc1ee945b04f62becbc48b3ca42327f44fc92110842108c59e8ab902e65d3a908c3d5218a24e43e04f53920a231c2de49fb8ac648442de49f78c82182c3ac878f0e8624d449991bf119e5b8c48248398d1e0bea38dc3f32ea90ece60b853b0e1e1d643dd878f111e1d0c1d986d70d7258b43ee871b16f20cc441c841515f63094431c7590f1e182c3209474907358b43a18c250c1619044818839122246fc3c0878328a618742ac835720051c6eb5690f517f10ece60b888f0a7627ec4fb870f0eb21d0c7a98ab924520fcc20a841315f62de4612833104ee1d643c7860b0d42082c41c871b237e213c43190c526da47d414f835f07aa192432380db0766108492652298a761d643dd878f111e1d0c8a1871d0ea630945bc860b0662240c45e8911126217bc604859b21ba524c2b7914f0c6a1ad4237862d184d3d4e3c7842324a20fcc20988c51ea62de443c8667245149463dd878f22861d4c6128b790c1649443e056718d761904b3886dcad4b41fc46d470f985e17cc387562d8d2a3092387c88f15721c3c20c843d2c5a2cf42f68c092f5e1d7429c874326ae0cc45bc96ad17f24a4c612535782c61e4c9a996a110f25aa42e247b38ea6104c3d9470f95721dc444788ed18525a9459e86bb0e1e2f6c1a1937d15f60c0c34d85ed18124d5c47d86dd0c823092387cb3d11da30a455c87430bda16b4604859b0eba5ebc29c841f02c65eb4387833117f25ab45bc56a58ee2223c4768c290da617b460496a52f5f179c60b56a58eba14e4447971b17b61e4c3ca81632d4a2de419897af10f2231c2e28673096a4d1c9a583f515f55ebe29c874325361d9c61357ad8f26362cb5089050b8a21e49b356a5911e1d0cb56833b17f23a3446388cf119223acb298c270c4e5a9459a574f8d921e643559732ae6b0fe447f9244ac5b10cc5ed56098ee25e5a447c88f185945668ac8932a93f18e486e488fa93e5d3cb168419111e0d0c2178c2f167a1d6436090d512621f9c9e88b7920be5e3457d53d193fa27e4b68488fac5a527c4478743185e1d64b04841917b62ae45bc843b07ee0cc459e960527a158263ac874317b658245bc56f18d0e0b0a447d62d2e9e527c3a18c2f0eb2223c20c8bdb157205cc21d8b3d0d82435449887e72f165e645fc8afb081e4dd605981c50329223ea4f962d185e1d641a6841906ea1d0c9ba87c1126624c445a88bf119e1f9cb3b90dd2f16223a9bac19b293e58b461787592de224c43f387432f1630bc20c8bdb088e2fe4bcc8afb081e5cd413e86b3184a4dd461456f18832435488586c12de23022447c25d0eba166c29c8743264a15bc8ba811b09260ed4a16886910d6159444b888f089611dc31c8464af571b04ae457a9846e0e82b16d62d2f465d3abd3c7d920755e8e2f48ab8a7cb4f943d157a18b5a1f64bd38c08ac5b5e84ba797a30686)) (q (ReplayFast.packedGroup 6 0x19ccbeb43af8ebe1e041d78784961317442ee8b08a897107419a944a875f1dfc30185ff01c2126c1d7544ba89614dc4fb866526655f7e95285fea7cb244448787e720924f92beec5db20755796af281e0af83233cbe053358d8e4cd2bedc0b309864b74b2584a708d200bc22993ff04e627da9b3d3670b895f660fa94e4afa3182c34f97d0afaf12d44fb57d587f257fabe9c75f0e8641b2be8c7930d8209ec33a57cf8ea61ed2be6c741066a0eb4105945b07ea5eec43c57c18b425dcc3c257bf8e8a588a1d7c3b1075e4502bbac79304ee1a6c33a506d866a1e4c2e6853b20d9523e3a0948eadb71e54be656bd876616843a1875f066a1e4c2b585390b5a5efc8b1564f839e064ab18c59d0bfd2316462905b2c61587636482f8ac0b1a3c17c55ff8ebe1cfc9bf543bac3a431449c9162a80b146ca1d53d1ac0a0fcc3a193d10ebe0cd420e97550a76308429c9405170614dc20784c90bc257fab02c4132c0957feaff8af6ac0b1d0c1f9841d0ebe0cd4baa94050a7614e45bb85e116e94d765bb8b7b0a764d729e8c75f26ff0cd420e96050f4a593cbe7537584fa0be297dc7730d9e18ba157c2a1055e1a4223fc64f0ee61b0c23f862c9faf182c23196bc9b1702b426284fa87670ecc5d2854d984a362c60b871b0a9a3f5c97d8c090b364854b9e8bf8a5f717b46c58c17185e4dd42a64d8b8a9a362c38d4d73875a4dfa2a6c54d185e5b6c1f98c2d0e8635cc60b85d525f61e9a6b9c54d0bce30ba2a6cc2d0ebe15349538c168a9b153420c88e72db60fcc616878d0e360ecc49993d116f20f0c6b9573385020c8297dc54d0e3610e455c8925117e4beab6dcc2d2db630bcb998c170e36153421c8ab91f0a22f497dd2fb0bda3022b99c71b13fa27e496f56db985a1c6c4fe89f90ebe4a9c96f8c169faf3f5c3e6854c9faf3f5c9148c17185e4dd629d87910ebe153420c87430f8249244998bf92d5a2de49b4860b184948a638d8d8b1faf153443ac7cd0fb11c6e38d83f310ea2f6c19a854d08321d0c20a841315f62de41d6945b10f2217c1af820b18491c6e7eb8875184a182c5ed83350f261d7c3a190e717f21c6c60b853b120a231c46e471b9fae21d461290e717f21c6c3af85e30f6e3024354859b2f8230a2832c8cf0e86182c83248758e36179c60b8c25185a175429d8bdb066a1e4c3af8743261519861d687932db61994330977510e93f5e2a687cd0e372f6c2a683b3185e111422193750e360fcca02841316f11c6e9ba8c2f0e3648a43db86a918511c6e9ba87dd0e36305c36486a9184a1e544fe89f9076605ccb9984f10bca5b0c5fc8b79078616b4604845108c60eb42cd8fd6a6eb30bc3af854d0e8630b43ec937518495ad63cc96b4af9f581494b57b98a765ee29bac33508323ebc57d869d26ea0fcc8f292972c9f247c336907f12594dd620c964f0baa4dd460b564f84fa4c9495b8c29124e46fcb27537582e6177c9ba8bf8af9b1b549a55065a0ca2412a3dc6cf28f55f2e19a83dcaf931e6c1f787372bc14bee3af859b25f55d6e3a1975aad5705f40c95073866a1e440b196a12d5641cabe3c6ad0df95f161ea915d0f555ee62ea944baf721984333944b0f455f0e2ea930aaf831d0c2318b34af7f24cc6da8904af0f4e7445f9786adb71e343a183ad07ee5104b1f89250ce25b6a453c641114d5ef635c9616ad371b2c3b6969aaf77217c1af57af8d565ebabdbc6c325355ebe020803d2e515e8e19a8faeaf4359d43194d738ebe0eb46b956e3a65a5aee34b87a2a8ab082ca2a530b8c164c2c95b448189021162b4ec04f009a0762b3ec5b70b2959ae0be977907d959a61d694819ade5aeaa02c3ad083a0cd43ac879329025014b6d55ff84ee27de20e83350b9605744fb87c0aba71c74476487f84ee21fa996c925123e2414892932ca8a71834a2954e9a86604daa2cc28528b1514e31d9710a64b1ae495c5251899258ca839d4e907b941b68b197671266199c48250658e861904b7145538aa62cd27d7c27707f25e648ae83d4966b1904a4294528a9b5e842a68b351b1716e41e69065081a41b259acb350a9a5e842069072966b305c29d879107662e943af8743166a30bc9288faf0b5a30242cd8d8b11ce24cc45f88cf120a4c941bd9676a4a3305c59a8c2f0a9a5e841d98ba50852109c55c8b3d050e43d6206966a9f5f305c59a8c2f0a9a5e841d98ba50ebe3ebc59a87dd185e14ec3c8854d2f420ecc5d2875f13fa27e43a190cb184e1dccbd78b7907860eb46b495ff2cca088c48891c30c6a588a7d7c40d065a0cbc9278b79167a5ab487a8bf8966b1534bd083b30fa62cd42d68c090b36574c5d2840d24a23ebaae9cc090b3616b41d98ba50ebe1d0c196833d16f20f0c1d696692ced4946b8b83eb167a05c42128ab89f5f2e947d7833d24a13ebe614971726fa2cf457d832306063eba59acc29166a17c455c854d07662e942128b3d050e30a4bd0840d2ba60fb4357815d184a59f45fc55d3881a109459e95d32e2d2cd61d98ba52f4227e44fe876f0a9a5ebc5bc832f075a0f0c29d87910ebe1d0c6b496652bfe24441119623166a18d4b4e8c26a4a32de41e183ad1fa11c6e29d83b3174a30bc3af8743083a0cd438d524b8e86492a4fbd05b07b915361d98ba517b65e8c617833522c6153461489f7184915365ed97a3185e) (q (ReplayFast.packedGroup 6 0x30ba92cc0cb24b159a625b8674acbb17a4611560f87ee2e12affd26f23c9231621188c4ab671a84bcf55598f365d4a84dc799213542663cc9098aa7f0224ad9548181aa5562008c48f00214e663a69398a6db1d24bc5534b8d565ca2993c79526954b06345965ca3571d348d552758d424db2491c40d02fa0fbc39295ff12451f263cd87c8a3a71d0493a4d7b8e8a4b026b7c0392a7d347603a865c91b312dc2e784e491171a849b6820b23a519c6350863926da51443fa4661875a2e122d9c6b12c1d154e3b697128a9b231c4668905218a19c41ed43af86ea1e4c19a875f1116154c6b788d90b660eb433083af0a9a2a8e2ec8b728b67166c29c87430b652a8655185d31541236633083af111615342ec8bf48cc335bc2a983af11161d0c3af83350f2634742a685ad0b4217346da86610a721fdc41d890f118259dc99383ad16ee17ac54f45b3acee24444818d7b1b6a05642d983c68cc334742a983af111623642ea8b7507ee198460385eb1569236668e8d6f0aa6222c3a18b75075a304c873922107e61054605871d15ee2364be68c0f1fa310644764d6f9a3a154c1d7888b0e861d7c19a879306ea0f0c2a685ad0b4217346b785eb1fa214e4a409669153d52063c987cd2f653f4668e888b0b5a15342d083af0b9a35bc2f5855306ea0f0c5ba8ab5075a106c3e68fd09adf154c1ba83c311161d0c3af83350f262ddc60383ad0a72520268ec55311161d0c3d0875f066a1e4c1ba8c1507862e1429c859b075a35bcb3b4553875e15342ed85d90b425f0c3af83350f26347460187532efa2fec2a98bfe9a3b0ebc2a685db0b9a222c2d697c30f265ab46098c210bd62b0cbd987cd0b3614e444587430ebe0cd43c983751a395f0e1d787a10a9a17642ed8cb69a3b04749ce88bd120636d497a8d1ca8a71aa42784cb7989a5ab460243af875e14e429d888b180e179c65b507383f6091a633c2e32e990ebe6bb888b0b5a36b42a6874318ce35dc3af8793066a4c2c445890512061fdc46a88bd122222c4b638c0b264e5af41d7451f81be147a6b7c911120616b46b74c679aee222c63385ad1b59319e1d9888b18ce304c50e8a191aee1d0c3af83350f26241448188d5117a24448399327184217a45614c679aee32dc633888b0fa64f462d6903a98cf35dc44583350f265f4c2d68c67188a1f7ca298db52faa30fa633d3d11b5a1d0c3af83350f26240c4888c66a7a31d7c19a87930ea6104cb56874309e2316c6d6867712065c44488863527a259dc61983ab28a60da41b697c318615f5665b876d0e861d7c19a879312065c4445e86352e2611bc2b757cf88265f3abe9cd7711161d0c3af83350f26303c9ae8c0a9aef16841d94cb78f42222c65b8539182932de65b888b0e861e843af83350f2630542cd8d76a0e71d7c83983ae996f1e844458335196e1d0c3af8793189a4c2c61c4cb78e861d7c1ba96ad182a0f0c5c2859b196d5f4687d88fcaf8742bc396862ead7b012c0238572ad4f176c601545da8ba4ada74fc5591d3d599631c924b2c4751448db545d8c725172affc67d0f714f8635b863b27c1222e2f0888aa8fb234c2ff546d8d6e1b6a2a9c7430aa64d72a2ed26f236d222e2f6888aa8972cdc1818af4a7c351f48db53d18e863f5c3208bfea7572dfc58f830315c932d61d68b1e98cf1d7c3c283ad16fe523c5bd488b8f42308c6338cb4902f222c40b8114a0e7106c8394cb58f260cd43af87a10e8614ec62697c31871319e633854d0f42308c2d087430f420cd429d85cd196935de61c8fd7180932d6354875f06ea13c465a8b84996f0eb4b534c678f42308c2a685cd0a7616843a187a10ebe0cd43c9837518ce4eac65ac3ad0f0a243c1e18d7698cf1d0c27896ad0d2632d48db89171222237cb32860b0cce32dca2e8c66996b173429d85a10c6a4f4465b863b26e632d29e8c7430c823f5c63953ab97322e549aec60b27c2523a914cc390c82311a893c0fb2755432e13d83d4a0a346bc3d149f7862e57b23d0d16313ee1cf482887a093ef27dc3d0875320a34f443dd914293ef1074498887713ee0cd43af93d112661e8446787bb0a9a5f4c2d08785075a2b945bb827707ba450c0ae87231ad313242e549f78f42316c3d086b127a227dc39e87b893ef27dc2dc8375078624cc4678867126210743dd875f066a1e4c1e6935d219659941d696230c1635a41c396770c6a302c618844304464bea4fbc933119e1d7c4fb8b77075a1e142d08c1693ef1e84358893327a21d7c3db97db13ee233c3af92290b4217643c283ad16e527de3af87a10d624f443dc87232fae5f6c3db87a11266233c49a93d10f761d7c3ee89f720a248a24fbcb7316f651b4be88b1e8f4324c43f3841d0ebe0cd4b5e873f2faa1e84bdc978b15f25fb457a47a1ad7a1cfc19a875f083a5ee449887e70f42306495b85db182d1e86aff873f126a237c8df93d10ebe1e64bf784c32c964b74a25845b0a2e129c3d095cd08d2151c4fb82730cda23d48938201060252bc30f86df18655fbe49887e72fde2fecbf8d7e9256d5fbe39f89310fce5e2abf6c4c328965fa62ed83b2a6cf21dc87d9366ad7b1534be997e90f761f64b5e8c12aa1f0714a8757eb9fce3f742fd8f3686671ab43648332afd3178461057e78d8e1452bf2c0cb03b15f8e28d86990dbd5f8635c86daafaf) (ReplayFast.packedGroup 6 0x4b8613b83f92c7d4a463a98c48a4af1e4c19a811d0ed64c0289ad39722c1437e2ef91ab235e1eaa860c5f31895413e31b946c9907596c4434c6581fa2c660a195749483120c948408b811630d2457c76526fd21ce892907f209d214e9379652902f1b2484c408bb002205c3ac83b301160b6634b9439123e4124479408b85b22cfcc0088170766022c2ed873d26524db43ac92a70e42526a045c8170eb26004953808b1831193612e85a10bb617fc24d888c81171cf440b875930020ecc2d08925119e1e148db825d0bb622d48be89290fd2022c61986c30c421c7495685ff25360524070849b0c9a22bc03085e114810b6640b875930020ecc95385a10bb6022c39e871d0d8221cc9f290d5236e24d449889370c6a214c3f387e926da50e499486650d261a5c2ff851705b2319458c92dd192d21ce40b86c107661684c0085db0eb2022c310834d0e7a109c95687bd254a24cc49885ff119e1f9c8db87852872097424d81490d2e19341da88af10e5313e319862d252208d432e4367885e573c1b3888696231294135865c961b1cf438e92572536198c49287a2902f205c1d94a038d2e50e240bcc39106e1684c00834d0e7a52a4501891f224a205a501d801011630e42d085db25c214ec365873d0e3a50e489a8663118e495c45a856108b617b434b8c831622313c059934a902f176c29d8f85226a5bac46e85bd11a6249425c85ff116a15842b1849501fa050c40b846493ff3a3447fd0c126d9221e392871d2d611bae47f97988d7f1bac348408b8766022c61c8887300230c435f875b0b42176c1a6873d161a2f741d7842121aa4f9450189ff21be24da586d801110e30c43ad92a70d7e176c39e96c512621f9c9b6932918321c943918b0cad8b435460c943188325d1a8bec037007615a2586d78d25b62c3231fd7952871022e1d99801069a022c1d78c31140627fc41b875b0b42176c92e8f8511a6244431f91b6a1bf1fa48db87850c7f18fc31e888d8c0617fc0a480e10fdd022e2d098010bb61cf404594310b4260043a9872117ba30cc36285db22be180c60c88d30fce4db4a1c8bfb21be45f2045c08b106f179c60c408b8b4260042ed834d0e7a4b847c288d3244e038404581dd111a20dca18d49518612236970853b0bb64fec994913507fa231c44088b5102222342b18561022a1254a1848378a76249448f88b5224a158482684950a4e12e4b62408b8a76176c41b8925116a158c0a1808a906f14ec2ed93fb265244d446388b50ac6050c0f083fd110a20da412d26f26d9022e29d8925123e22d489285632dd6413407e8115011620944064887910e0ecac04c6ab2ab15d5e55d842317b9221e59f8887186230e439e98010bb61684a4a875b0e425d5ac03d0cd27f55d5e95386bd0f7a24c43f3936d2652526e57e8c3318325d5c5fd4887910e30c2724c3af17bd221e59f86d33002176c3a9873d0e42221c48887e71f0a4db43d18c1917f6426c8be488793fe280ca4d843d06ea1d6c3dd85a130020d3439e87250e3a46dc3c2863d0c7e0eac1d18117300e05241da886910de221c3f981df01a62aec21685f103a616b472458078bb6457c9c18c190bc6302aa4dcb3f174e0ebcb958bdca92b1d6c34b863b2935189e34b8627292a1e8ac02d69122c1600e07380cca0f341e448058018ea630dabffd4c90a295ff660f8641183132e631d863719715fee10597f886a30d44bd8575b8eb25d6abfcc8dd28de4e62bfbc1a71cbd4ab62ed87490b421d6495657f589461222bf9d24d04b2096c3c1522b8d46173c388870724564872490c9210c095a5e04d9696afdf03cc19557ed8b3a40ea875c8d721d64c643e188cb0e0e197c94757db852e37caac6c4af2b195f5e31a9274afab174495b57d3865e1d4448157cd8f863e1449857c38a2a032c2fa50a38dfe1c0c35487d885bb1b3438e871f0c5e428c13081fb05ba08fa5ced37317395eee86e93c3292546261259188a84720744239422af67020c05d55f381d257ccaab579f88125b9abb9c17128895c163559728a8ab14ec2b05273897e32de29684f48cc31e4491e853f24e5139e1d78be72e0a31345118a272e76308cbb983af17ce288c5139705189a5cec611853b0cc2057461c87410c161e442738cb7170a4da446385be89cf0ebc5f38a23144e5c14626973b184614ec206866102ba30e43a0860b0f223a3427388c7188e4da435484f1170919861d78be72e0a3134206942f0ebe30e43a0979f24be0fbc3308b850e4a1ee435486b1188e5154583579fae0a31341d78be71872288c513973b18460dd433f828109e22c1c10f83c30cc22e141058f732ee71734617573bae76248ab73c28702e25b9abb8c6ab288a1cdc8b49558ae0b5c142ed8c2eae274c741fd820b2f762492b7cd37d2df2499ab82c73f2e0a30149178925119e0ebc5f3875f2ee218d4bb986610f0a5c4cbcf8c14aee71cfc91789250d465dcabcfd37318821fd461c5773880a18d44678c390c725dcc62096772f174dcc60a57718e7e5c14602922f124a233c3af91b7185d5c163ce87d92ee25c1431a9229227314b43639138aee34adc61c57058e7e0ebc5f3875f124e24948df88cf2f7e1e0c5c283ab080a30e4b82964ca5ab0a1c96a575391965dc2a8ad64d235e4ada834c0a120d146968d29514ae531f6437e57138b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e8459d498b8e46262a51ac69d0eb218e48a78935126624c48df88cf0fce5bfc95b49c38bc22ad24c5c17d2ef2497a4bfcbd906ce2cea497c14903ce44fc1da42db8bca0b6c1d94853a1b24daa326c30b06121fba2b4d1392e6247bc9f880ef064d14f62ce857485b70b6c20285690a7a17942d088530eb2022c1a6873d0e4a1c8c497869d27664a9c99992a5124a106421588b5119e59ac927917d236e1e144bf864c925f0b6c20285690bca1684429875901161d4c39e8725125e1a7c90a97c111aa24cc30187c126b2076c20c96ab249e2d6a497c75318061d4c16d84050f7614f42f285a10ad2022c450892f0e421c7c35587d9175e40ecae785ad2ad615f4363852d250d24be3a98c4491431d64bd893c3291d15a616d87530b9a17642ed840518421c9439192db02fa28dc51a904307dd14f62f285a105b6214c3ac808b0e7a4dac4998931119e1f9c3c293b3075614f42e685d9080a4cc420287530e46308496d8a3725bd14f62f2873d0eb216849b58933119e1e141d8808b236e192431c864712621f9c9d9948f126e1fa445a87530bfe180c8be80e10a7a2a04030840511425e04293453d8ea6179439e85a10eb2022c9b58933119e523c49887e7276646dc31a89370fd217fc30180e1116a1e141d886490c8e24d48df84292f0e0d348be892f0fda461c407846328e615a429e8114925f4dcc52842db90a61794045875305b64dac3d089310fce4ecc5f242db90a62ccc49b87e912621f9c87d8933119e17943ac808b0ea61c742d093b3236e523c31a863916a20b6c4c5892f0b9a4d924c5c98b16be1b2461d498b8d861b3c5b0492f8bca022c4678759236e192431c86470c6a1cf42d08785291e22d43a9834d0e461c7449796df253618bc316898b22fa2874446498b8bb2262c5d589c317722efc5da8b2f090a5d3cb4994ce9317506c11d898b16a62d3c5ad8485156124be1d585e50b421eec3a9834d0e4a1c8438e8b5f18762a0453e8bc9193a22342ec8c6d213247e4b8242db811617944298b331266233c3ac91b70c721684a4782db0d9a1b1c61d42db859217940458853166624cc4678759236e192431c86470e7a16843c2948f12621f9c9d989370fd21d4c1a682db18762a0453e888d0b9a17645268c9d18da130c355852d2e6224bcb964a4d8b9a178464e42db8e3a1d4c2f28853166624cc04589310fce4ecc3ac88cf0b42523c8db86350c722d4416486490c8e1cf43c289370fd20d3439196df253618bc316822305b6011452693731771293611d823526e62934aa1888d149e17342ec8c79156231425a8cbdf17e21b0c94d937317d12cce2f287590ea61c748a787bd0f824d6432f86b508462f94599892528712cce5ef88cf253646dc31a8b9d28362cca429c8530bca022c3a9873d0eb22abc561869d0bb64a9c9999431156d214e045875310a624c43f393b315852ac6a67906690a717943d08759229e1ef43e0865f0d8210642f287530e7a1c9455e8ac3152e2a9c42994388bcb2d44948808b1f5617948f2891f224a1a7439e91eb156258bc5f691eb17c52fb6b808287080a497cae7815d2dd62ef2558d2911f56022c2f291e5123e41248a78bed16a20b2455896c527422ab420c88e6a3d72fb4948808b1f5617948f2891f20fe41249ee842315812fb69488c2b1f561cf45ac94a50bde30425acc5e9183d2d462f28b512522022c7d591e5123e4124b1f4b51a522022c6158fab0bca479448f90490d3a1cf48f58b5917da52942f78b50a3d747ac5a24bed8d821f0c20c980d02e22f8a5acc5e916b22fb22f2d29118563eac045869d301e50e448f90490bca2d145f190598d8251b22f2d80f17c630ac948808b0d3a50e449391bf07e641642f2875307f21f64bc28b02b01f0fcc615929101161a747d59439123e4124c0795d72dce2d148898bacb01f30ac948808b0d3a3eaca1c891f209258fcae78ac126d62eb2b7ad0cd0f854ece34e9438a6ff16649d94faba0b2312a7c7c3f926fd39167d58e4505a23e3a1ecc27708460f625acc4052bae5b9c5de911316b14f763e187c10cda4f7282cd0592d1b179c60f50598be62b042f692910baa1cf4b4696f520b21064994891f224a5bac0ae980da67a2f8ab46c53b25221754b46808aadeb2c0c5f185e501161c8438f828118563044af08599242a3002b46c1632dea16fa82cc2912522175482c8be32e564a4439e968d2652247c89296eb02ba1f3499e568d8bca245420285e501161c8438f8c2b1822166490a8c012bc247bc14596912cfe5a32841c76b2105602e03d81ecad6314e4b5858018a76118c2e98566a75b03ec09d93acad6316642b04adf8c6e2b7a2f2c7530bca3122860c5991919320e11180928bcb022c62186950bca50e461545e5a182310c35c891f20921ef43b18c112182310c35c891f20921ef43b287c32d6217945d68ac1083243048a79359168a320c61e56b1ad62307ab62cab115be0d9c54e56b1a52243047c28931254e1d843b2949b175a304461e91230bde58fe5a29575a6b22b02861c6950b9a118c25b88dd0a36430a836c76520d9526e3b192a6a8db10843e153018d721f0a860cc2b2182022c948869d18961d4c38e86d10fbe17b42f387d12872304460f8925123e166445f912525ee5bac5d6816308662f8a92bc5390b32495a860d0c11581) (ReplayFast.packedGroup 6 0x1184323861a8a4f041429385e7138b17b46034527820a17940458753069a1cf44e28b9d124a17342d0853b116a15842308563242a2e74a548f85123e050c4699125244e4d0c07080fd022a204c44d85270c8231424e2c5ed182525fe2f981049157058c9a387190b7d1de62f381048b8b14fc0b185c48dd71f347ac45a78eba45c2291c3f9160d0b6e3569612820b0b6c0828bf086f314ec2e68695122e244448c91bf11be43ec45987e90c3618742de85bf0ac617fc30184610cd603f429181dd0dba045412992e286cf07740ef87ee820b022c08297f10bc90416045869d1456041416d85e5069a1cf44938925125246fc46787e92c9a186c01c84610ef21d7c1b38a8d195a35dc2ed878b12fe22321b3c5e50ef21d7c38889d306f2022c34e81050e7a249c8df861b08c2593401c8925119e437448f9125116a28ac37582db0ea61c74455866b0d6a1aec52a85a70faa0ecc6bb878b138a25fc5438b5515a231ec1b385c296ab413464f4ad1890e4dcc31982650cba14ac25890312052148cad84a878ea61f542f093d086cf0b6c5688c8917762d540b1836717d522ae2f287790ebe1c444e98105124a233c86e88b5124e237c8df8a2b01160d3439e8a550b4e22ac6bb89c491571a7436e86db01c65934129861b08c200e453e87f1115614942d08b5f0f15169e2d396e50f152956bf485e4938b0b6c3a9871d00962a1c52a89c5090e4dcc3669123275e313c3ea928096bf1a7436e86db01c659341298b5f0c351de6082873d0ef217925afd5b710de2d7a4e9c08b227e17921bcc08b0d3a041439e8927237e186c230964d124a233c46f88eb14fa1e3451582db0bca0d3463989d318de1d6c35b90ed0fea1e0483286dd0db60de412585a701c635ba89fc3b320cf1d6c2ed945c9f5746ac8df89170b4217648db8711246d322e0fb828e98db1a749ef8b9c96c70e8cb5784468dd71bac515c5e5076635dc636808b0d3a50e40828927237e1cf449288cf0f16593430d845b04020eac1b483f314562d463559272950b301453ecb51235528ae045869d020a0b6c2f2873d21be274c63794170eb61de649288cf1aee1e02375c5ef05b6305416d8753189a1d4c04585e505b6041486e89110fce1bac34a8a7c8dd75fc466241058bca022c32082db020a31b43758c730c7232f431a8bb526e6322a082ca2b0dd61cf404585e505b631b43bc89d3069a175c32486470c6a14ec9b68bb5124a22d4b63810526e629523bcc6490c72191c1a68c6f150e2a14082c4630a76174c34e936d13fe249c49291bf114a22d43bc95df271e60042b0810501ba051c9074a2b8dd6022c63685e50c720b6c5158c6f193e35dc5b085e1191128ae38e86c30c6a18b4a6486eb13a6022c63684630bbe408c3a987d88e3f1aac390871f0a5a57849a586ff03f60244152828e8dd71bac636863505b62d8c61185d514565e2a65bc4bf29692d8e04585e50c720b6c62046eb8bca022c31c82db18820b6c2f2871d0c6a1bac31686c324511bae63685e50116190416d8723299232dc3754ae18eba4a22375c63525b6419cb25817317e6057458d8ae1075e2f34a0d8b63083e1baa65bd4c918f313243558cb698db0b6c5f8c753189928ae16d85e501161c7495b8925119e4374bdb922893a70b6c602898b8be62acc2f283b30e7a2c342ed85e50b42022c9d98925116a45f449487e9123e4494365898b069a1c7494d86030bfe077c0ee8bf118a2191c3208649230e28ac9b289d298a3176c2d093b3124a22d48be89290fd2233c49391bf0d3a46dc30d964d0f161c443af846104aa158c446800728592fc62f08bf4961b1d4c601498b8ea6300c586898b0baa2fda586c2db180a17b45f886cb0bca2c345fa4bf18bca022c6288439086631b45fa8ab3173e047429c875d0b364adc4938925237e22fc4678bf10ae715cc31a846f0aa531b62f18bf698a35d1c5fb4bf1a35643745fa4bed8842109c5cd4bc988522e8a5dac59b16c12e762ea92b696c3118c9b69295259d2d7e4bf83b496a75acc5a8d1af26d92cce3a98c20965f109c9924ab18d5612fc065852d29ee57c2528c29f01b60a6a4bfc64904aa5932431c8630c0a037c06c829c90c7038c06e829c85b7179416d808b0d3a25fc2688759069a1cf45288ab12f620ecc6bb94390bb64ab449292a50bfe233c07087850f0205243238649076a218c2934ab18bca022c16d869d12622a063f38a7da8720eca528ca510bca0b6c3ac808b0d3a25fc268873d076635dca1c85db255a22844929333254a17fc45a88bf119e03848be91b70f0a191c32483b106fe5c0c4f5918694a3179416d8759254e1cf4045869d12fe13441d98d772872176c95688a1124a4a942ff88b5119e03848be91b70f0a191c32483b1230e17844f94a4fa24a4a7a16dc7530bca25fc16d8c130a72022c2cd88a1188a293c61087590f761f6461685cd227218d495042db8bde0b6a526d13b074925fe2f2808b0ea62944527897f0bca022c34e8a4d0eb21cf43928a35254e2e8c5fb8c1b17b2177c9b69333124a106421088cf2ca62cea4bfc5e5149a1d64045873d079a28d49538ba317ee306c9b6897f123e1b04a214a4d8bca022c3a98a4d14a3293c6018c211aee4852527c5e905b529362f282db01161cf42f48759254e1a743d08bf70bbe4ccc20c842717b2)) (q (ReplayFast.packedGroup 6 0x31343c68c390e8e288c3088c41217e26a451c83f323761a2c33c86150c26330c16080b3081202ac6028be720a200c41988c2302562eec60a90fd1249330e5c28c4d187253dc583927515232254492905e94731cdc390836b1872472462649a9a17e1cdc39089a906d634045c249a99352102451c4a758962314251cc7370e524f7c4d490bf0562330c1d0831723fa111a4d4d0bf0e6e1c84b3189a92ab642fca7b8405147229d419080ef032129d61379612947346ec394873707c2576c1d0806b2e9926a61f991bb29ee4f7c345842f272a4cfcaed97af152226a453a8a390e961a7486f555ba17e4f7c30886152b6258fc1308241062e556cb3281892729599639b87212cc70dbc20b555ba7be56c4b1f86110c2a09841208317296a556c85f94f70d161cdc390836b28f231348d48d830dea3612b1fc7372b621ca41d094b52a93053caa45613a9b62e12aefd1a9189956d603a807903d956c63ec95b0950b2a1461c55b1a7be1ca434087370cf21c0407a95b52b620e94adbc14f28d956d63948737074256c634086790c221c0437e84af04ca196285fd3df217e5444a7386810cf25ca285fd4f70e6e1c8461c90bf1899510ea2183a0a3931a2c33c82bf170a4724583554b89de119a8c2c615007e099c8c2821a8b071844309858309115526079946caa871cdc3909511276a0db28e4c3fb239153de61c861129eb310431c8c4aa987576c1f754b58e521cdc30886150746241ca0354a7a9ea34a2a21d46d0749330e345867905820c5c18e90fe9977330c65d4c738d1219e463950518c2a184ca21461ba0a2186a497c0df125d52362098d82a8fb0cc41fb835e9a97352c5c254738cf21c840c687b89a97082c6a5546d837a07b2a2ec61100ee01d432b53df988e1f749ef5443a99e4532a18c4a92b99505e5a48303160d5006ae68d9aa7bf184461c8c410c6e5bca9e8c7290e6e0ba417283a0a76b1854155968aa767082c6a653af86621d3c13b820b23ea21841af53659a9218646cc51a59a5e333c69180d90286469204ac10701294cee1ac835b1ef54cc61978386a61712bc62852e18cfe1a1c37e52db81165ddc99d52cf81b24af60a181e0a55303ccb445181895a4602950c3b318554a7e59d830315f14a4e7ac903b0bfa40d2896c5fb0bf240c288bc06d222e10c489682632bae0f2a948c7590b9a1d0c6bb8a4f294d4a266bb8784a50f14fc95d52818ba251f4939d0fb0fce48743858e48a2931b1c029804d097e4522882c75b2209493e365876d2dbd48be363867d0a021bea914c75b2cc9484e2f08c0ea41f552c04c51f988464d8482d916e965b136cac24aad80a656d2227c4bf09de113c28a4a9d955a10a42138a9c955b2cb42158aaca3d71ac43dc518782fa414a7ebc74d0bb23f5a8b8c1512a9144fe7f78e990aba3ff2496c93110ee24cc42f8935109e46fc350827706620fd43a7820b24ea24b414d835f14a20d8c30f849704b642ea87ec53f0ecd43b636087be9fdb05c474bc6b108160a049da87b89c93175c9174d6fa91a247a65bc0cd24e24c52657c4a1091132b63b190d4993f1c343d24c9d8a721d8cbaa4c898d4a4b8263dc53b255131ce05684fc98df182c34e90fd23c913a6aa4819289c313a433184e098a3184432c4c4f8826450a5f8d36d235e4e625f5d1bf24e91efe3df8beb0e1a50025f5d0d50e0e1efa5f4c6970f492eee34f87470bae1eaa5dcc08b28ae08fc131836a973b09ac10d4b3386920a2c1f84b1181160dc41b6826925d52c3676f81a31c8d2a06881832293171d8494e497f8ec64a723bcc08f00611d4e95e85c08e3f1e64b5c46498dae1f72319cd77195e1664647462f811600fc1b745e582e2497a293c08b28924ff4838445d89ce2ec21bcc08b00de00fc036966285bb42bc11ac633162218ba082ce491751022e1a6873d01161794293875d0a72166c11a8791020a1a742ea8b9d2616249c49291bf116a22fc46786470ac2158c3c2878108ba03fc0a286390a7215bca618476820b17940458753020a0b743208c4485bb041411a85e50a4e25fc04587530e7a0d3429c859b0eba1e0448788ad2d7a28645618c4506f20eca082c2350bca149c2cd85390eba25fc3a9873d0766173456181050f022444487891921f622b49094105846a179408286490116149c9498b0d0e3a1d4c362852d0d5618d431c86ff187e154c31782dd28361f34a64852d0d56041436286ff196e1c7c959974c8c9308d42f285270b3615ac1d985ad0ae7173481d42358ef21794293859b0a721d744bf808b16662adc11a8ba3023a2ee42b842358c92188404585e50a4e166c5998b6113161a74082875d046a2a044884235897e1b2c39e87210e3a1e04a478635183a154c317941b0d5614b4a6482350e3e13e437f91072e6d0dee3ae87850f020dec2b94bb98d3a2a0445e46498bca149c04587530e7a0d341d98bb90c9232725dcc5e50766022c3a990671841223674b855f1fd9192629c875d0b361e3434e93b30bb64c2c4938925125246fc45a88bf119e1fa4323917d2d7a15c486e96770c920dec446498b820a262c62b4b5f8c8218e461d4b559c823b6c0d18f3695a32b445d54a8d951a2f5a568c3af17c12a361d78ba094ab29545dc4a8797ca0ebc5d74a55875e2fa2515c6d70fbd274e02491888a4f179429383b28c8f) (q (ReplayFast.packedGroup 6 0x559a0f8d5af0c46339c11880e7285502761c98d8906ea211401b861524ca02746cd8d6316d608bc0f88d43007e3294134821b06ca4acc6be822b19ce035406893d28457013c30880951a460f441158bde845f50d41178ce70457188c2888d92813b46141c98d8902a2013c1ba8049108a09c49858d4303e250d41158ce705920b3c0e980cd1ab6005c046956d199e122c04e87eca61709c430a803f00fe4c2c2458d950fda037407193d3999e4efc6ad5265849a09446ad94f71b3546160a8804f0c2201dc9e9824b049a09446a18d5b1b36461493253d3819e01dc02486110fda46266b195671b3543f61ba8d510092211440d80370e521cdc39786110e4234541d4813b01f6549c091856b278e356c126940121fa01dc0679189240a1fb46738d9305a211c49e950fd833643f40f68ce7034634baa00c13b01f6048c2b587290e6e1cbc308872100f605649028d97282a364a8c4c7290e6e1cbc308872100ee033c075920523121fb287ec19b03da34bc06f87ed0a16365428890fca78f066c9e38ce701d20ba4aa98d23033a423469753c78336068c9fc8d2ea77709b4308861504864eec87f839705ca0dd46c48d1519ce06bca934b6b809209443f643b78092011c6a883971a29088e079822307060df468a95b71b11088e07987f50756088c1db94f71b361dfc6cb8157280245840cd944316d63454b658d0496d706f40dd8d89278e339a1dbc3b716d6088c1db950701e60eaca21c7290e6e510a5b5cd4307561cdc3908d0506de2daaa83cd4307561cdc390814f1a0a0dbca038b6b86b62daa1dbc7f50592093c024861504ce4efca888ccf069a0edc43795071b39027606e80d11b2a339c026809caa0f00d407983290dea1be46ca91c701ba1fca92dc0491a86542c0f8925a90d3124c2828d92908702fca1188068feb0eacaa1884307063454434848b1ac61fd46cd51899b2a43f62478d9290d336744348d2f0756550c421837d1b1234146a1835b0e6e1c841b781452a0e093c0248611163e2dec5be82e919ce034c3f9918910de0a441dd90fd0c72366a6b1c48b1ac6124c2c1c5831b2521a61d5954310860df46c483832a923452421cd05028a093c6a181f106b608ac4218869076950061a69511280153de308951d1b3953d60c68d7ca91b1a2433c83b989ea2102002c0050706093c1da83b92803350c1ad8d048c7b184432987f50dae0c4c6ad40058706093c02487290e6e1cbc308872110d221bc40c8843280208c4002800f0246047c2b581a319ce142c6ca80e10fe6122ca4643b98706093c0248615076a0ee41a69511043e539c6ad82911b36037c1868857108e500411880050c7a1fc2a61c143022952fe3d882910145523623892051b25517614c93c0a803093c1c1822a82df05bc87453c78c22185416482d7278d4f7e30886150176557416493c7848e35429d9c14901be5794186533f81a6037c67152c1940249d44ac51fd8c7218dc62151c9809a014417f50fd8dea43f28c1c6110c2a09841214d279a4e0144340868b086a460c693c7371a4d46ee13b97c4a353074408850fda8ba59b286fc6110c2a099412150bf81763eae8c9882f03c133f667e8d0e9b1b505c6234d839a6234ac3118d389ac7125c24e8d969a9b350ca9a8d509a8f184430a94be99f7351c2ae8cfa819303246804d4b8f721f62693cd27288934a66e08d9d0c323532693c17f030243a2680c45d1895330e3458737298532a60e783ee977749d4b52945a935309c498547f584de31423d8c6152d15187666784db1b29032606492d70c2a312c3088c3929ea1ec430e8b9d160e26a46178bbb0fea2e141058d451a8e17dc6a447f5819230bc61c8c4b0e821844a7a87f497771ec46258611187253d430e8a858962314403c954e9353032496b86151896184461c94f50f6218745ce8b0727be1bcc4d493b3170926a606486790f6518763088c410eb630e43a080c925ae2c1c3508d63150a165c3c08917237e49d44d4861c950b35dc6d949a9852652345c247b18c2230e4a7a8c4b0f62165c3088c410eb630e43a080c925ae2c1c3c08c2f122e46fc93a8b850feb5ab47d58c048f631ec43088c3929ea36cc6bb8c4a8f63032430886790e4254743d840c9989a26a4064827129ee1a2433c930b1a0213d454240c9989a03244d494f718722c1c3fa8ca51a951fd63088c41187203244d483ab0e6e185439083bd1896086c1b887f507e657fa064c6810d121cdc33c8a27144657744d483ab29ee1cdc3088721187231040648c4b0fea245c48891bf0fce59348f2820107e60dc2064cbe729ee583c6c180c91a4e062c5dd40c9a9ee2f9cb078d83019234e40c68bba819353dc68780fd02ba360c4d48ca518721d1c34e8a23144e0a441ba81431a522b140648d1b1986047c65490df103633543fd93488193288c51386890d1618543098129006202ac0644d29834206746c683931a3534866268d13ac1e2f9a680c61104e257ea654c0ef0562062c20b93952d112eee4d494f70d1619e46528ca929fa2eec160914b02b2343c6d9855d28012eee20b8c4d2352360a4d4d0bf0e6e1c841b789a89473099412049a9970a288c61c90bf2ab626a451c91bb1776330c20b8b072582576c1058ac51a52344c0ce8d2099871cd434587370cf2185430982c10156062c9e34bbb970a) (ReplayFast.packedGroup 6 0xc8a005c0130e6e1c841b78d431ada05146ad830d0016333c0c58d991afa0a4c2ed8400801700dc14a80a32826254c005805d0fd90c3634586790582062c15f400980261854aa18d5b0012087c85c829123e6354418682c905a249c467340098026550c6b68145006e1cdc30a872106da0c441da942d10de001c00480fb0fe6062c68a8d63199e366c051829117390c461f0803f0d021a2c3088375211635441c18d15009e025417c8440841f004c6b6814510da20441da83bb022a0dd42d080fb1b2e54dc68a40ff802635b46648609106620d442c820f1a8604041a680fe8203004c6b695431ab609640a280370c2a539c10f90b91b360a446a8941f061a364c168850719cd03fe0098d6d0c1233241078d432a86356c12c883310da20c44078145006e04541dd83b5000e03ec08080ff0ebe1d0c3f88d15120616946b182cf92221e02107c83310da20c441e880f028a00dc12a835b022a0eec1da8007001e040407f875f0e861fc4106820f0fee1a8446d86468463069c05f4013802636642ad8d9702b25482117c083014503160c48d2e817f142c673405b85d2554a009c013107a00dc39a87370c2a184c6ca80bf00b63544024822b018a356c12683111a5e050c1678d8906e60b241688ce7009a08bc118803d01ca023401891a9019908c6117831100b635440628d5b049a012405f8037199e08c48d2422f818a356c02d8d51006e0124009883d045609341888d2f0286365405f82cf1b120dcc1688ce7059208bcaa9807700e614a42db8d9686e7365411780bf24990b3e1268049059e08bc9264311818a356c009883d00b6354411587fb0d1219e41888ccf030e51cc6cc84f5229a314a188c0a104620c4c05442318c2a0a4414a93fd1a850316009883d00b6354411587fb018a339c1888ccf01060dcc69780a305221ec41188d4286e703146738311199e020c009883d00b635441158049017e1fec01b8143297e350c12587f1100e02f40d38d8903364f1c0cf8d152d0e348a188c0c519ce09b4009883d00b635441158049017e00dc30a93bf01de350c12583110562062c1908d23059202240c68d2f0286067c3f8880701750c4630a93bf1a860314136805b1aa2004c41e880f0d021a2c39b87211afa0dc41ae926905220c440478d2301fa04540a1813b1a5e3454954837305fd0c46344867909ea5a3a129c0fd29850316009883d00b63544115880f009a094c6a180c51a5e050c188803d011a43a407c83931afa0ede1ae811487271a2433c82b107710c4602d8d51002620f41158253017e031469781430ff6333c188829126920c4e30e8d988623350c12580e904da0c849de82c91b12496c1ba83851a2a0544b3f4253809a09b400987fb0c2a00fc652821b277e0d341488ccf2826544c09d8d23012a3452062c013107a016c6a88d43018a333c118c2311afa0a649344231999e004c41e805b1aa208ac3fd81891a46366430e9590818b0634a4680c51af908ae6ca861501c6035c06e80e11ab6339c6678d2f031a4efca468d7d1a860316148926880b702fc6ca826321fe016c07180d71ab60b9467340bf8916031202dc05b1a8e0e5c68a813b04c643fc1c88d89076e0dd401b86810d161fcc40f93bb2a4e500417d819b034a5624697405b84c643fc1648d47072236241cb8d1500b6208440f885b101208ac6ad82e519ce06bc05f422b84c643fc16486110c2a094c12d8d431b36086c32982910dae0c4202dcd47072236241cb8d1504c643fc1ba86810d164eeca938d5b05f60694129825b1a5e350c6cd80e70a2200fc6c990a5282a365a009c0370d021a2c40d80131a8e098c1cb839127760dd41db90ff1a2a08ac6ad82fb027603ec091856b0a1614446ca8d9301c650543f68d9704b6567c6cd4013806e3544024805b0026345409d926504561fb411883931b2908c66a880131a2a04ec9328037009208ac3f680cf00b611ec1188ccf01b60364189447b913212b425084af1b2e364c6cd856d0c4611ea1c9c0e301c20c4e6ad8d2f04da4baa118c03d1aa2004c68a813b24ca00dc024881b04561fb407d87290e6a1cdc39786110e4208c46cb94f1240a364ca0a951f070a36249e38d5b01be03546978ce7009a02340c39508846335440098d150276499401b8049103608ac3f681592822056407d813b1216048c0cd83851b124f1c6ad80df03da34ba115c48b018a26a44348d9a818b18441184013802608ac6ad40138d021a2c180831305f20314345868106020c4c17c88051aa2093402480370c22004c69781430725004e0a880131b121a2c340830106260be40e881ec900b038c2858d948627004c6c48313019e036c06f80d5199e34bc673808d037a0332189cd51049a004c6c4805b1aa2012401b861106260e4e3f6848b23110c4e3458143028e34bc6cb81bd2a6e110492f83c28463559c8e3401382a2016c6a88013059e59fc6ad40139aa221541158d5b049a004c6ca80e3062608be30886d70db2194c6cd40139b3a35441158d5b02a2016c308908f0026366a116c1bb03d9004e6b18845100a2264282850b1b26339c311822d01aa002c00993df08f2066c2b5813484570544b3f805b9aa2016c87e41f1838e49c204ec0e103c5016e1c98d8906ea2114308809d00b6050c0a38d2f1b2e48940df95411b2600940f88d9b0962)))) (q (q (ReplayFast.packedGroup 6 0x3362283c0d319b6001430c847b00ae033c30884d319c2551c311889d14da21248bf940f19c9134e028918322fe52d2257c35d224d07460e882e90199088e257822288f7037c99f80e10a163572220c0df03cd05be0d19584800b0014a18816e8803123c3f943bb89261fca1dcc6151a9e4efc69e405b81d2016a1b9c27122890c4e3a788e084571b5c329416f800a08ac0b74311833e4654af4430f81c254ba0b7c16f29d64a820e3c1c723fa2fea0e3c61118d231ac3208c6282df0014189830f062600140e394c902dd071e03d95cc82df05bc03495cc82df0c440f680410e521cd439b872f0e4205bc0e3818d037e47fa0e3c6810d12065c0e385148623184c03b831086270014a188d3719f2156c69a431188ce1a2433c80f529650c3e0e180e730165732186c695114d0b4e207821a82df07b40b6c16d02dd08c60ab80f5033607b2111c611044508ae25395cc84471bdc8b6420f87f21eaa106c81d2a3d071e30984a72a9506ee3a3869d0c3504060a7957e81ff020cabc80c5a81a028a002c0051a0902fe02780530b290256033806918a101765878b09161500260048c2a8027324462f85d71955002e026932a8013184465140078c22184c6574005800a004c6b6825904aa356caa18d42800b00146ca80131ada05140038d1501f6002c667805d022a204c004883f01c608ac6ad8d51296a460a02ec0131ada18541a6835b06b2350c6be82b7043d002e0038d1501f6011c0028d95002635b40a2803719921a0433c861501ba002408a834d06b60d646a195432172539c10f8d5b1aa2501c6cd91c70dfe0a4496b83830db2431c5e3830f1796134c16982cb18dd002607d80471b2a004c6b68145006e1844309880d102620643f9848b238e123c6c984890ad6048c1ba838321be3542003c0051b2a004c6b68145006e013c004800b102602fc0038ce7008a1fb43fd805d1a860d6caa281151a4603e404a86150c2600f43bc405d800a365405f80370012004c6b68145000e339c02287ed0ff6002c409804f0c2a184c01f805d069a045407c80fd0062348c0478095999e0c4cade405d8026550c6ad80451ada051401b86152172539c10f8d511b360a44a6f4007800a365405f800b1026002402780131ada051401b8615018a356c0038d43007e025469180fd022a0d341ac90b929ce087c6be8d511b360a4415b8b6b199e1fec02e40078016204c0628d5b000a365405f8009009e004c6b68145006e0d6caa281151a46001c00780950fda00f441e8ccf052a0832062c04f002635b40a295431a860d6caa281151a4603e404a81c700da57ac9e8812e817f004c6b68145019e038c06b80dd01c2356c6738ccf1a5e088c04681bb1aa20b94066400b800a365441f800b01c6035c1158d5b19ce3544040c26105ca43fa005c037000a365400480131ada05143f980491aa2001c0098d6d001642e46a1835b132d002e39b86110e420d341b7942d06ea422a004c48b0932123c2c18d96800b004c6b68145006e1cdc30887210016001469180fd00120d341b781152a8620344098d5b232621640408ce7008a03543f9848b285a0dd48458d5129020b4468a863d1ac6366a040c0eb000a348c07e80131ada0514004834d022a205443887370e420dbc0058611285a0dd48458d512a4a0e0c6c48d15010256dc6974081800a348c07e80131ada00241a6800b285a1cdc390836f0c220dd48458d51070634540248145022a205443883bb101e20c4aa18d5b102600dc06f81e70fe6122c2d495611b2d00260028d2301fa004c6b68145001204544078831010234bc0628d5b01be07840cf80be818b004caa180051a4603f46b681450012045440a8871102620fc0058611285a0eec1ba94f7230636746cd8d4d0df219045cb4081802635b40a280f50102088c6a89183296a053cac140818102350c0028d2301fa004c6b681450012045440987ff1ab60314667829500b903166ad80811a86001469180fd002635b40a28009022a20544388813107e002c07f80c5052653d2062c0131ada05143088aeb15da4f040628d511b36427c1ba90de81ff02043458679031a0afa062c0131ada051431c83ba810303d40028d2301fa004c6b681450012045440a88710c2a550c10e90b91ab601e46a8909f07060df468a946d1b11017604280db014500260028d23002635b40058145006e1ca439a87370e5e1854390835b06b2350c6be803f2a86539c77f821f21720adc6ad8d9b0522354466780db0092544c3fe87f1283e358c6c9850723fd00160098d6d000a34bc0048359031235f2004c0130d121cdc33c86150c261c840048ccf0102350c1b7805d1afa54b414c895512a2533c6cc84fd15d2174c5734081800a34bc00480130d1619e430a95430102087c0c482c28103004c39b872106da017600280c4801300140c38d2e800b001406980be800b004c6b6800b028a185407f81e104623624004834d06b60d646a18d7d007e087477f821f21720adc03a82911aa2333c02e80a30102020c8748ce7020e554c68a82c9000901763fe880110b60402005c6110492097412c8d9b1ab61bdc25786568013004c6b6814501fe07841188d890336079c01b86110c2a083c3fe888110ae00246a1800b120e35443fa82c92bd6339c0d18d152aca14146cb8d93092236744e986f90522) (q (ReplayFast.packedGroup 6 0xfec1d6832f2e810d86283805505ee284c39f87590f1e01b4020806f095e254449288cf100a0f1c4dd89a3075a0fec3c2885f075a0cbc2a883610aba35aa402c4af14260de4402495185ee141c3528a130e7e1e941f9884505ee141c438d05f132912be02a8529123e41248a78a130a5212bc31a8925119e29ac86e9123147d14a617b85070d4a284c39f87a507e6573c26989508a0f25648e88a0d04fa015417b8a130e7e00f401f86b90d2e141c160951706020fcc5f4892711be1b743208a008a0f0bdc50986b314022d4c4f042f794360bdc43889e088d701b401f80710b6e35dc73c8f7906b23dc217bca1b1402284c231806f00da141c1e4806b0a5226c41d782f705220cac23583ad132a254e1bc89ca88d700f401f80411eda379c14a8fa285ef0154231803d007e0ebc17b86b908d62564180827d0d620b0217bc9db05ee2592294d1d112b201bc0368507079200fc294841306d114a6231806f00da0f244ca803f0082082c7b683ad1361141e036804100e2141c29492a10b6e17644a98d77203a118c5004953807e01045388967134e118c1058f7e92a3417c3d283f9132124be023923e91c349d4a2897be86f30cf41bc48ab94fe258c4d288a78416545244ec287272a0d0c891823d0eea587c82348998e2223ca438c03d00821abc437c4bf09f921b6305919690d314fc93f92f690b716743ae878490af1a5c3d44855a2ae19cc45548498d4658aa422c4d32c8d20f678e835d1e6120960c296ec90473bf47108ebc90433c847ab40559446208402a8019002e17cc2f38184904301544108a131396244c1d789b09043284c41087d323a25ebc50d83b30e86176c41192fd2652257a411c3b30bb635dc49487e90c06076cb764821941a0ecc03780710cba01b403885b70b42010450086411d4a407c2af9038900b26ec1d789d88f631d6c31d91b6895f506c53542f7881612ba02ac2f7081a286c51185e7144610dc9d087b100a90bde511843727421ec414383e907da3184396817d05ee015695089b113e2265402a8a1285ef0bdc2578a1a85ef286c369806b003601bc03887d30656197417d82f70a2218b412147f58e7e52723d8c7710686573c9ca843700da0064037840502e20f2c1d185ed02611de635291ba818b020c06880c52f651c7e30588ef109647d231ec74d246d187693a83f52c59186e13e832a8c27209486e46099aee52522d2c77701160cec38f458388c6415a294c41309a5141e20a84ae89a7022c19d9776895f09f4358951688f7014402787390e560ea223cc051009a1a3c34282fe861f05fc1a5944483830b9419440f9969202062118b3080b3067409e94d280af09644974055875a4c12005c63517d5001e00280071a32157c67b4007800e0234002800b030e015467c400b8016023467c800500ab157c69b400b8e6a1cdc088800f000e00f402a80cf0d1218540ab818d28e6172c00580d701aa015c25685af0ad601649df822309a602046868d251b0235240d484ae8103001422d861127de314c63990e900a603e467e4059800a35842af8cfe8017001400585a4801f00140078d0b0abe36ba02bc7350d12172c002845b0cf213d46298da6801f001400785591a19002e01e86150c26002a007c55d0009001e18780db08f6001c6af80050ab23582003c61b08f653c4003830f01a20234067800508b618441118507001e0dd48c181c11a22337469a8d391a56360c69883850ada34b464082e9294e554c9da818e801f11ec18780d1000a003c0408528801f141c30d822308f653c4003830f01a2023402a805900ae033c0028583038234d46958d831a62112c2b6847910462274007953c8383055484686092cfe07046794609a11a09b4340868b0df218222c1c507061e034404680cf1a22160c66d45078c3611eca5a9183044653c4aa180070a0e18740028d170aba33da30ec61d000a33ec2ae8d771a1e540430c8c848c3b35c41c18d548a0f00143088cfb0c3a367c2838db28c3b00142ae8d772a022eda30dc47b061e03740028da50aba34222c1c1552b3511ee18780d101ba11ec675808d1a66055c06d8d5d03864582283c619178911ee23d830f01b603442858ce288f70c3c06880cf08f6538400285830c36141c04085a599b2157c67745078446141c2d2461b8b06088ca5a91830c3a16966788ce90c4633822c1c223095a160c2d2861b0c3b055cacd461ba96a00143088cdb19e233846728383137e2f144de8619231a099c66f4583800a184404084d319e200fc2c145a582ae07b4136861b0df2169230dc6810d161826a8783288b4b141c679458394d6186466f450782ae07b413681c125d511ee18780d1011a142c66e43b78d1219e427e43938bc2314a187cccd19a603e62af8004811b023406c80d31996142c668408d88f60384067800508b6141c1878393011a02046bf8d5301f218549df8d45000a116c34486791a1249a414884f5016903e60708507000a185423d93bf1a8a0c3c026803d011a43a407c845b0726015441f88131afe0edc684450781a6142c282847b0c2a4efc66f803d0a0e558c28580d30a520012283c0d319d2001423d822319e218640ed87290e6a184430a8cdb0a0e01a42568ced0b2a15b46408c7d0c46077c6708acd120e05b40ec450781a6001423d822319e2141c294cced0aba) (ReplayFast.packedGroup 6 0x3e7a01ec68f09f100ce181963880371d2cb5d40198082288c01989730036006418185f306022654035803d007e286c4a089590d2e0af4bc88409139501be20482bc80330064506401b803228342838071132a00cc50989730d2e10643a58033003601bc35d9625139610cc11f89b1075a1d7c941947f140e18d4b51407180e217b44ca85070e961e3400c85e7141a27a44fc89f11362174429f832f0ed65b8a038c6d10ee21f4400c806b0fbd01b61148f9e803326540208a2300de01b41e585071402284c00c86350cba272c03886f50dd210444ac8a912581104601e803f23c501c600c8635122a01c44d891e524de5efa00cc0190e3e272a00cca01104a1b14019806d0032006c0378411140e470c31685f3047e10cc1a195c5074510460198973003601bc31082410c5e1042412c03312e6006c037876d0ee20904503841193620eb4208471f9402197634e803312e658940198973083e17cc4a0462f8ee210cc8e0450780d6286a208c2291eb90c962ce8fe280d71c7c422899500d61c7c036803f00de0d3420883251efa0d6c1e58fcc864b0d34035806d00de0c92208c34d00d61c7c036806f1d360c961e580718c5e141a035c71f082200cc035803d007e01bc3e9884506520af403780710cba00cc4b98a01132a25645098a0d0c820c9238fc40d002f1044036806b0032005c2f981ed104a179c20844d586860ea2235c74f26890c96019806b007e01bc148830304160c947b444118082288a1b0c6a90d8a1bf217bc5d328ed0b06350871e8083284c3ac82f7126a237c019806b00de0104194836112a21b0401f8a0d14021a5432086dd06062564160969f21de26544e583f309a50bde4a886c122264d849d489b1128210844e59117292627a202ac08b20e1010602a8a1b00820bdc036803d007e01bc20883f305260a5c4228dcb132a0f2c1ac8dd88823280417b895100da01bc5098759082226541e5820b09a6272c206846a80830bdc02083f3108a1354148803300da00fc0378f8b14020f2c1058f5f06b239ca317c03f06ae0d6473e4507807e3dd41ae8e9089ab01041f988451329010602a80411435134e198870e8083134c4a882f704ea1b043c786a9052200cc01e803f00823e2c4ca8a010d42082c38f8dd71ec612d426a91d889a70d84208c41310890bde02a82f714361aa4208895f12b110464a8827b08420bdc422803d132a284c1988759275224c443b83dd02ba065a17bc05505ee286a1b0c05514350bde20a8958858300cc035806f08220ca4b4f405592a20d842838055080a134a02ac62f05ee1ae416083030d2e00f402084f70a2e1b7c02a88f885830bdc36b862f0a0e0b044ac450792aa0d863a482f711fe2534283915106060d844d64507929a23fc3a4803312de141c4b6494d91fe18bc3a480330082254c4b7896d129a0cd43b2841d2f72592c4be495393621d2417b86b9007a00fc21383612c2e0c041f982bd12b123fe31782f70dae0b044ac82f712a20c0c4d883618c5e0bdc34b86b9007a0104889836112690b06019806b007a00fc03786b305020ca4160462f92a2263c21389b11322254c1a1898f0832134c31792b311fd264617b895312a2263c1a1841926fa26544ac96291401263e4f082f726da259e48f90492601254e019897305ee254c4b391e9135a1d2459749678842278417b86b90e92177c95c89b092a7259c9b6891f20fe254c17b869709a60fcc4e5893b884224ea4b3c2f70d2e2744210893b2c4a0fcc269899c92cb177428d903492c71d643c2495faa2e0a044e5493b84f643b23dfc3f90f7d0bde506893b13620bdc4aa49539396254c4ca49558e9200cc509897313961d648a8842112b24ea4498887726b6265420784d285ef0d0c17b84d30c5e100c47fc3f307561d240198a1312e625643ac86c10d4a4f2494b89250856233c4a09677222e27a217bca13132a0bdc9b6905f12b223fc140951707e6255217bc759006625cc48f904926c2250488b82f692ab4fec95042f7807a010450089e92696526c4f089f108c60bdc002912112b1254e210935a92772834019893b12e5254601989729277444c49887e726da5ebc4f048ff8d561ab44af48ab81164752438c8ff11b920162ea87490d46491c46e464d91e6191e86696ba8aa31ae421492b885ef118c2ef82f68a9f41fc824842327b914a649a88df2fc1141e3b28f8e895f145cb9343c78d721b721bcc287085e13fa1b0c8df2cde1b7a17bd31d235e415a02ac7e710e100ce1b0850700aa0bdc509873f0eb200f402080330a5228d49538927123e46fc82497b106f218d4a0d8a7714b24d2c5188463176a001482b8a450b4a26921bcc05505ee284c01987590a52247c82487c1083224944678927237e0d8439f8a350c16141c148879d0f1e5afc3c187810756153c2ac8905065a594c31788aa80670d8417b85070d4a0154509873f0eb20b2401983c712760de44d683f92f32249c49291bf109e233c32384af0aa226dcbd789c10d721904bad948f0f0643940a6864c8aa346fc5da8a7d249626e431a9373137912be32388cf04ee1d643c78331041647d4bd2906514a25fca1bcc3c706c2141c17b8a13007a01041bc898f20be082c4938bf1237e26dc93a8641269627021e3c05514261e844a982f7142601543ac83610c161e3c283899520be))) (q (ReplayFast.packedGroup 6 0xe401d874f0c3d21861b18861053d31be8d7803900761d1c30f4c6d97aa0fdc5b9416da4d20d7441f88130229005e00b816c98d7005c8c04c69802e349a631c0172bb5318600b8cc298bf005c8284c51802e582a556c01715592fc600b977097d7005cb9d4bcb802e4cd25e3c0172f412f1600b96b6976f005cb614bb5802e5bea5cec0172dad2e5e00b96d096d7005cb904b53802e59d259ac01723152cbe00b96188683005c1a04b0f802e45fa585c01725bd2bb600b94ce95d7005ca504ae9802e5242567c017265d2b3600b92008f93005c3e44a91802e480a544c01723f529fe00b90f094fb005c8b44a77802e410a538c017215129be00b90f894d7005c8874a65802e43da52cc01721d1291600b90a08063005c018407f802e01fa4eec6c113b9290e14b82931b8928fe6f582951ef928d636296fc94631d1c8bd4961af7e25844874a298f2e5dfa511c0170e660d2c1a482812669286e202836a8e631cd439587310e4653a2509d6f517d128360fa93be940f486c0d781a71d89280609f811e85ef1d3417b451f8d32147a200c04b080127e63c88c7a92b305544ac4059820601624f8c33d25b527a63a38c6c8a4f00ac29349e18d725eea4eec76320f1276e3a5971286271a8418949718d1a25c2455c5cf115527663cd92d4810310ac040461d84ee18724ebc3f5275d27563a5947c841f1a9410749d38e9a6002313c73f0c4d25a61fa896893a3022c84841158276045207ec0fd2a51272e24695a0904b0cf441241d181d2074244ec42f1139150e12595b886c31f4c1b044818a8612024e0c0d12f6526fe0459714937b022c97349bb81164b224dcc08b289126de045946286d7022c1b5437181160dc21b6c08b06d91d560458754836f06dca5849b1811653924d2c08b23a50bde3e982f69343107c9ab499d8d2a595a4c6c75b27c126163c8932c92e319fc942488b8e9e222a4b5c741166925a63a79474921b1d2c48649618e8a519a4a7c74526d124f63ac93ec924731c4002491b8bb64aba3e2c017096209bc8c6411581f6045235ac08b217111ee1cb926c88030384200447195862abc1fc8a9485b31f9c43b8331288219941ea4225887a1b4c9a6410b87520e84085965482372fac49a40b9809a014c51382250bea132428a95f10d8e1b344a280b9130e292461d842b0f8a24cc4678a89293e29ba05cca27044a014c02685f5128a132428a86cd2be2269405c811b1306298448d8935237e297c31b944708b613d48d58a2e8237014c02682250bea13244d2811b009a014c4d28a27044a17d426485150d0e1ad44a280b905b2453c49887e7140624dc3f487610c1a11c428d85d9133911c65148a37124613c429c89d524f6268216cc053009a08942fa84c90a2a1b3450540b9944e0894029804d0bea132428a86cd0d0e57c44d2873d0e0e1c3405c898505b22a0c3dc83f30e1e248c5ef42d98e8e29b205cca27044a014c02685f50992145434395f1134a02e44c182d914ce1cfc53242d98e1a1c1c39e87b907e61c3c49189d681731c1c39e8a27044a014c02685f5128a132428a86b52be223cc49a893711be1fa405c897b05b228a428d869908f61b7c529830325b2258216cc73d044a11c45298747148502e6029804d144e08942fa89450992145434395f1134a0b6438388f312621f9c50180b888f7146c2ee899c81731c1c479893110ee1cf405c898d124613c496c897112d6500c4a740b98e0e1c3439e80b90f72248c1f9870f139d02e651b893d0a36176405c42d98e0e014c0268a2711e624d446f873d044a17d426485150d6a57c423892dd05b226344b4869b06061b7431b8a7285b31c1c16c447180a6013411285f50992269427d8a270a2a1ad4af895fd25ba0fccba5818b088e172c23d89cf12ba21fc4da4225928a08942f089f4844b27f42e682250bc2289c00f801d136206142388065009e01a425b85b708e627743ac8d7724923c540d58ef09363013402989a51362269c86d49b180ca018c026804f03da1f644d6cef71cbe068c7ac49a99dee06a472f4955833e3832239c16326be455a238c9d5044f058cbb6935f262e2552112c053009a12fc4d2811b89ea0466011806908d102e60298051008601340278eed1f32409c72b81190236089c112847108e602e488049a780ca014c02780690e3a1c8cb3e49a58cee19f428a49a38e3a1c8c2ca499d809a013c7768e57034618124cac14b02921e124c8c06500c607b24c7c8dd28de46aa4beca03219a5eb24b9c3af158125be89c91ef04de14b435586c7097e5cc427a80ef08b600148839559064125b6289850f0d210dbe045836e92bf160497a4959a9fe07b22c8cd7718561664567415182a254e41c7812f026a1644a19495588461c4438c93630f81254e32891da92a3005cac6431181a60c424a6c809112202f40068474928312a42db4915873e4d541d1490781961b5421a927691ff125424d901891f31d742ce948e870f233c433875f075a5efc1c386352d3522ae28d923d224a2344b184845802e1ccc8b4912a904b022c201836a8e3f022ca4146e98282048232ec87d218a232c49585c30cc61ea2283c6b1057a0b0c0fb821c88230e8c48383a480e3005c02791ac80d70dfca9340418e9217548074019805213146c594d909f9005e00b88ab003100fe730901505ae) (q (ReplayFast.packedGroup 6 0x405a41ec83d1cd639b41ab8e6e996732cc6e98e9506b63dda659cdd306b20d5c73b44f3997213cc6594e8b9806146c6164e658e962fa26e9cf6f1d160d747e4421d804e3c4a02fc21d00be3c726e8cdd11ba5011602580449bdf37bc732813f1cd9385e70b95231869374606f8dd09ba7374407180db1ba538a6014969895bf2a5c1818a9495bb38a47708ec295b72b7c56e863b15b53c3e25f85149dc306bc7a248ff891e23fa76bcf0f04aa09747c04ecb9d963f3c77083831f253b2e7918ed706fa3b2a791c37f070a3e1a790c37f070a3e22758c37f070a3c8a6c9c37f00b12b265648eb115a5208e6c9882295bf190456f4f1380560612758c5d715ad3ab62e785dd15a9387604480bc94b3044452c4e178c8253ea154c2bb055208447894e139c2e068c75841fd83fa00c26c5c0df1c3935f60708d7c9047208c6c58e13035e3ab275cc37d1d71382e7058e1c9ccf050c7334e0b81c6382a041c083034642d485f88310606537272bce5718593c7e04d80309e3b185439d4f1b887a0e7a789ca6b0d213c3e7b982571fc938f6028826100fd20f641e835906b63c7a702ce3d034a381277ecf2f1c76068c7694ef19e5e06747694a07940e39347a381a31dd137e6142827d043537de6fb8df89ddb03740688e589d673acc0d28f0e9c6f038471b4def828a050c09d8eba845f37bc1178e589dcf54ac05180831c9d353e0268d4e9c0355b405a4dfb80a201fa6fbcdfb033e06746fb4dfb9cca06a46fd4d939b16364c0d381a51c013786adf8fc49ba3374406c80e11bc137466e880dd1e513abe7818e2b03523b12752ce5903463bba733c149027a399a71bc0d31cb138769ec8e1d1c6d39f673e8fb91f7d39f62fe85f91f7537a62538de89cf32b043208aba9cd317ec7de4e6397da340272bcbf90bae305a6f4c0f11bd1390e437853499cb339457a4e2586062d12710c9770606257270cc6cf2dbd38567898f4f033a3bba6fccdf91cd2068c7314e0b81aa3892703c297015101160228e0a824703ec0914e039df2068c73040bd9f5602f26f8c1a3034e3b9a6f6ca0b0c76285a6f4d56d2109379e30a873704360dba1ddc04b0775377657d83031679375e07885349b97037c02c422d829e039c1164dc582ae56626d9c4952b2d36963cb87990be9202eaaa880b1395367e156968e9b3b3e341268fa69b370e9c05a47318b121cc25c8c4a10c592dbe130823e96432dbc5c884211641366698a8030976b0d0c5da4d978b3a4bda554c53b25212a666cb8aa9084e2a626cbc42b08522c9a671c53b19c5365699b8cec87630ec41c481410f09364e7578efd034638526c5cd8b035a06840d58e029b17208c0cf819d1c0d210e168884289af362c6c98df309ae37b26c9c4d909b6408a6c5d01b1bde137481a4d899be213648104a3f9bba28fa6a2c5cd1a8936062e7933891df09ec4774d7f8cce5d9a6bec0d31c8535c64ca9140993f0fe413b86a5193e0f526b6c163224a41fc977904a88e7173c25b84729ad7022c308877528c1358e0aa80f512a1211639b88448f7f09dc3df4c6b809a31aa532c1f7043112ae12e8037028a507a173d53f101611da000c047207a02f400087e4855f07d41738051095642bc1578a652ad1357e08396549abb166483e97ac9ab71b54be14d558daa49626a9c1fd0485354608b8f01033a068c70c4d4f81d201fa6a6c04f00a20e7a6a3c8d10c0535160b1972f268d07e60fc821e9a8709dcbe54b958e9a1d445ca4d3d9e123c4c36c8f1a852b0a546f44d358cfe19dc8e4407d80fa509a699c2f10a061a422e0c4b70b9e1702698c08b067a101cae8479f8cc61c2c3cf85bc915f1d2c1fb88ae9a5f108c0b190ea9a5b0cfc10d4d2b8b4e1b64b184d278a8228a2692c2592345348e36a90769a2f18dc93a417f869605fc1f54d158e864a22688cd772471342683d92269a0b0eb43af878491df1aec47749618c82258267fc463246a4e623dac7b50f6e1c949d24cfd80f64ba267dc26b04e20dba67cc6a328ca48f2323c6472f5921b6198886c825308f4094436586ca086267bc0d900b133ce1368269057933be35486c50fa61bea0f2c37f03ca46445004ced8eb21ef2661c3ef285e1cdc1a58bca818b06b406242d987ee0b62459cb3d0c821a544598b4719862d242d088a0998717b42f38b390fea2cea459cb3d198622cc59d4cc38bc2179c59c8b490b3a2282459c6410e822cf46bb88a1169217b445990dd167122ce2e6853b1222246487d88b30fd248742de85610bfe2cdc25a845b0a2e330a675c5ed167133a607087850f02265495f46678cd6199c7a94bed97da2c9420e8b3099cf17b42f9813099cb2ffc1818b3699c74a646664ce1aed6333266fcccd0f821f0c465938099bb0cec1b54843849a210a66dc1c522c104a636696030906032c21d82ff05120a145e2803102525b0266cc5cd26853346133836a999f1d9466688cb0f1e173429d85bd0cd619bc86a97d31261333649b938d221630f43e186c10f821d8c4738b45175a448c6084b65991a2d948918bce99971e14664c3ab06d9330e35784f4995f097cb694cab812202d2652c74129121e1a651c0b128513246181967a990b1e44b3444e1806a00ec2704c81896e4a3263ec6bd292531be34e8c6f146131ee93390a7069629aa638d6052be1138628d84e08c3f) (ReplayFast.packedGroup 6 0x14ec3828765175507062138cce82df1a7457e40838bb65cd2008c01101061b5c0b792d7145505be00886890cf205bc002845b09ea17b430886d70fb636ac69e96f282df17b41f9808300224ed432486d7095a50942f082230a2e001422d86110e420c042f6922101921ae46e08d292a6213cc5f48b5d0e7e174464c40118022020c36b84151455035eade940d1381004604180110bde035c36b85ed0fb615fc289850f0afa03a40e0816f05ca160424a840905661ccc6c883a91acd125604186d7145505be36b9397283a0c8c7708ad9056500462f0857d0b0217b436b87db010617bc68f816f0ad6004456940d7810617bc68f816f0dae15ac2c0857d0bda17843ed8d3b05d20046af88f311e3a314c72f8acb1dee3d64811902b01ae068c24a894d0022207ca794d3daa62146c7d04d3b864610242234d1f82ae4582569c0830dae4e5ca0e85b694571954ab591550b6d18c634b913682df1b5c04184ad284a12fc0b786310b6d1b7e16f82eb0d2118c632a96db272d05be2f7944f0dae020c0b785ed0fb6160428b83f30bc2142c5038ad30602165c36f8ac283831dcc8848631038105be2c086d7010612b4a1284d11456548403c865502ae4e5ca8282b12842347c69d8cd702de33d25aec69721c6215a56cce171b851b7e34b87a9124e24a446f87e90dbe17fc35c8ad895b74b1c3d442e7891e0b9a260c4c10db31b640d581ad1c211b6670d81af1d6d13067268ee903523c42132c90b129a207a041c5810982020c36b8265201e3a84b878e130abe1b62260c5ef25e61b5c13280830bde403c2608e1315b6062c69e943d15a52b6e80785ef1dde3d846e884f709523a840c88adb034a17849b984691c2e405c7144adb8ad62d72260cf611c2613040c58d3d254217ec73c90368983130427b4083a01e17bc36b84ad289e2b6c6eb954d019e03ac13293731c2e3be47ad8fc71bea020c7304adb8dae099456d900f0bde15ac2f093731c86142c701ce171c05390e5698f591d523f147e780df16b52b6e256900f0bde1b5c20686af04ca55ac97985e126e62b6c0c58e2908d2390a56dc6d70322535c56d850b1d5d2b6e56d903f1d56157c812501787c24052132c65326de09948844fcf9d52242c77b4a23978a0e8a39bc7371445284e35c8a12803302b400c410b8e72042a671c5cd19c534be2e88d2e992303cca4347c98d363242293c4050a4d1c6604b8fce824704ec09144c78ee22caa1b2c26906c91206263848086f71c641bd43e587ca1f22793c74126b918263a18608976f1e645db4bc78ee62f1a5b5c6b316d52cbe3478b2e95af397c7ac819f1e312b567938ecf034638ca569cad515ae175456940f981f2020420f8be6a01f1b5c2f687dc9fcb3ecc769837f1f4d3b362e68c2296bb242c5adc819105e4af236cd0250db23ed21bec37f06fa3b325abcb570b9a176c5ad4b5796ae17545ae409d8bf60272260c4a909825c3a41cc6d5107257c27e7c2ef21553f2686b90e1078d3ee6a5b84489f5705c47d1c17d0be93a6654a8abb155e25a454f4e8f9d323a3c1ab8e7a9f432fec31b8bfc9f3f00dc85d41fd80a6024c24181fc9f3303ac9384083827a020a748cb3b0bae2d1a071c0d701c638ea699cd3301312fa634b90e317d139ce0a181491d212b2e7528aca961b2c3479f4b0996122c121adce7306b53e4eace95690a29380e7018f5a9f1f3b4c0d28fb29f17034c06c8dc89f0f17742e78b5a969b2d745ab85d716993e0622c8aec9eff171cb33445588aa152a5c4cb8918053a967528f4e9eaf114c2a546d98db2406a260c4f70d5e13ec26084689e6312fcaf84e818dae3d5a739cf311d020d5c7394f778bf6400a777cef91da61b647774e0b816207ac0ca4d8b9b16382a7b8c38507063f52413cee91d9e0df476d416b904e05aa7b7cafb07f62de2780ca2f146e173c52e4a2f945e299c2eb8a56934314fc4d049a993523c6269ecf611a7a067470a8d510db23be2757cf011d5d3db62fd94c09ed301a403285b49d433a847434f638a1e483a750ceab0db23a82789c19f1c993c0670b920c9c4709648a04e13a06a3f1436c903e9c13388c709819f033a3822778cfc51d0e3ab62af8fb495972b1c81a4ac99d5e2b2470d81a31d6d2b260cf819d1c212b1e5648ead159617445634d519de23c224aacf131aa225547804f61a12a3cba56ac5db0b9a2b5267cc5d119f13d7e76081af1c4d3d762ed85cd18413d5e6ee92070ba24a7a7a9cb6d16ce0ebc5c04843827e210a262c08f016900f633f803c813f131404f4d998cf21a2427a436986d20db2696d4b902fe36621b4cd2d06d1296639b873514b10d061a0836c9e8b1d743ad8c0c9e630d6c1ae83591ebd3c8e79196a717f13c8e2ec85df1859210e1c18842808b011c0224f1d895255a2789cd511d6932e665c903285670acc8ee4ee184de353a733c4bf2c910ad61308d52854b0a9415a86909bdf19f497c478b8cee5bc2167c74512060b3a15cce671bdd0a9e15382b88f131e24383878a9d8707dc10f4e958d2a1d04a44948e916722cc59f4e83884646e2712ce25160539deab7956d030939be1fd8af4971729ac28a435b9ec23e841ad8e829713173c6104b8797162e1c2e88b88965710cc9d14b27964e146c5954e6d96ce0fec5774e6b857656ea6e9c0370286450265cc4970926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd541e981711a623a5c1398c39184615d66028b072ff62e12139ce97032a21043da92b508321d8c3e08933117e172416f86770cfa09cc2ba45c990821e543548f1d0d8e330c34785758a2a11bc84043d3830629ba1aac3550be909ce0cc82731bad0d565858083801a020c2f48354879f1e4c436435586aa2f645eb8be717ba1e4429f87630b9a16643a68c951ffa1abc3dc808b17c62db46bf834f25210d561aa86af0f720b7c39e808b079e3b343198b851ffa0fd49f88b06879f1e4c1e78c0716ea304419887591afd0f3e2cc8ab10ec61e4c2ba85cd1afe3ff419883d3079e277458f45758ec61e4c60c8b771676182c198853924f25e721aac355182a30e46118c050b3248521aac3550116450a1aac57506aa301c6058af717ea5fec5ba4355a2861cf41aa4575a3d6316c39e83550aab301c6058bf51822168490a43558ec616642aa83550b9e48f46d688cb0cc233341e78ffc86ab1e4c60c8b7706620d522aac79317ee2dcc1988d7e89d316642d08c1088ef146c2ec8d5c87bb11dc79e43558a723f5a041c0830be90bbe5bb923d16e50b7e3ee87b68107020c006879522861f7439187b71e7216cc6b486770cfe05ec6e8819884e701dc54440838bea00348a1808b0e7a020c5f38c15170a34046258c390f260cc429c875d0c16240cb8888bd0c6a18e48408c4108de5852041c00d22861c8c6b4815d0d52022c392871d0f2a0d543b1859901063d442e486c70d2209cc2968b511946532428a897105e20bbc7a090471a8109ce36f827308461764559427384e61f047a08931088e0b7c43b978307ba3d2419894f886ab2f5c55a8c1116ea108c3ac83311c8647e457b97891671020e00691430e4635a40ae86a90f6e1e542cc80831ffa3e842e486f90dc614146fa852d2f061b7c22c907509d22bb41428a96810700348a187250e3a1e5404184c30d8e14b4b988b512bc202c4a64851512e20bc417790471ec23f3a041c00d0d5216643b191430e4a1c8c38e879501061724363869106aa2aec5608ab3245222dc55e435586aa106407c81a71a82396c177904686ab17243b187c1201a24cc22382df05e222fc14297831cb62bb422c81a32605020e0ae87630f1e00348a1808b0e461e542fc85fb0dbe020c2748e9915762a7c55983550aaa3f5a274c4230ae9020e04184e908321084b1b8a968dbf17645ea4575801a1e5435491430e46022c2fc85fb09d21d8c3db87c1126622fc6af84470d921724b5a86df05e20a14bc18aed08b211bc2828575034639526afc5fb0bf2401c78e819889d3020c20c963701f1020e7a785c9200e3bac298850504fe11b47c0400da54200345858f3b001a13a42f487db1e72142c77c90031eb2397c9fa8471034e067c6af8f5b17ce020c5834ef99df211c42ed8f5b989a304c62287632f5a16644998f551cba22fc0d1911889d300342f48f3b0fb600347d5903b25261414285850920563d6c84d8cfd09d226b477b856d15693eaeb428f229e733ce49494817850a205a64fc8770fce327a79dcf3b2541357e2388fab0a1626b419d8ad71abe0db27d5c471088a3a0c8094f3d9ffa3cf42fe8ff89e773eac79d87d925253f3e6b3900d0bfa402279dcf3b0a5a14cc5444fab8fb23ce42968f229e3b1b8c78e447788ee3e862fc85fb1fed3d8622285f90bf6359c8034f3b801a2c2c79d4f4f8f3249442234f3b9e763d3c00687d90d5a1e6426486c71e9658cc7b08a709f0f09fc0184f61a4e23d6e2238e5f1eb2404c07c91b515893d3e006879927e23cec2649633088e1f647ad80f91e9d3d6e80885f91e8d3d3e55985dd15853cee2f4800c9e7344b47aa85f71e9d3c7e3cc9132801b00347d581929c3b034c70e4f1d8dda31f60788caa929b2ddc1fd8af891af48f44658ccc801b4a8400680bd18261f64bf68c4888ef3cec2fb8f38817b3d74950400da5423d740068bd717b22f9c9438be2801b3d740068c150fb25fb4625400d9eba003460387d92fda307a006cf5d1a5e1f647ac903b029617f481a85050a1640ac72f849101a602f40f0800d011220bc41a88d7112e253463e84769df33ffc2fc8f3e9caf30ac6048c17185e30b49438e5717b630b41fc968515f53bbe6168bdb07ee2de26fac6e31be93bae35691109dc319f434287009a531b1c2968d2923dd3b3e5688c428e371c6c5d24eb798862eac1d68b7e92e72a9c4b98aae9d6b34045ec8ba30f42307a62cc5cd0bb23162757c00508b602cc1db4eab8846390a750c7d91eba36f26bfc5cd1afd392e21d839e9c87516c82d938c9aff14ec6bf4a818fbe2a02706c3431c1a0e8a709c159229538360ac83c329fe53f452284d49beb1bb43484dd181e2366a311ceeb1df2188c7674b89971217442ee8bf69b8706b40d78eb4969f087471481071e3d2d2e7c38b4b0ba22d3a6e0c4b1095a1bfa65cccb9034a068c7254cb99dca069c70648ff91fe32e26d5c4b1095a1c0a6d1c005092e12346d14d6f8eb21d149b583ad262134f63bb97589a7730cc2318bfe9a53576428a482da18a20b268fc23b006127ee29d89fa999f10d41914c95992a2f6218fc31d063e01fa64cd45b15f132565ea921517b9315e2118be48f3f1ea43cf87a697d3453c5fe4b5d9ade4fea56cc78f0ec249e48a74ad398ae118c64a4acb8d565d8a515ca4f11a112562118ce08447) (ReplayFast.packedGroup 6 0x14c6d1800700ca010c0338005281233541dc800106ea0e0c1e48d7880bf0234002845b18e63abc0078d99095a0edc02f86790e424c242db815902a6379c52c8c6303161ee49fa868a8487157c687408d80be023410fca2d2541023602f800f000a18542d6930914ea34e40468da9095a16dc2f0815918a64b5c6f3821f29b653e2046c5fb2541017e69b808d001e001422d85ad2ad64c242b58a75048601fc55684ad1b42369c025844b2b5a346409e84d91b32017a26cc04b000a36e424b803b09b2272c66988970fca096c12b83b91ac228346a4405f9b7234dc04686810cf2071c37f805f000a125c01d845b26ca352423282572515017e02f95f90331090e0028a751b72125c01d86110c2a04e40ac81531a1a35d468c80fb04ba24bc1ba83830486355a516c5d9000a18442e68a2f18be28b2517cc5f18b128b6569863918a91de60028daf0aba343214ac4e905291cd65178f0123421774516472f87f21de2345c0050abe340a265c68b099606fc52c47299a160012169d3bf0331017e39487350e5e185439082d300bd426e7108a0e9a1715642af8d0aa12b163c09a4365856e0d92638c6d518e1424603480630a6902467358090a11f0ab4a43507b8b5a003283cc6a9291541c65028a170c72282a2c4c77710da1624858503782a6531cab885149dc335dc56048279dc25f9a370c4e920751afe37086be86ff209c1bf90369b4b369483850778f324272750c6590dfd36767508d9c9abb35740d381a11c3541d654f8ac1075a2a9a838d1310be93d3e7a783a2a0cb574cbbe505b873e52ec12050518efe40fa7cbc5011be93c9679983831e493dc67cb8f711dd134b63bb83a492db0bc44b641819a5a0604018504b8eb251c43c2504384a20eea81ecc4309ce2f32815d02b1a0140de1c28f8ca037406c5b94a238eee288a654cca907d140ce6248b83075a2eba790cf8b1d323752405cfbd1f6e38ec7da880b1e11254e4a9823e94fb19fc8e6495392a6091a421cef71f3a3f9c7e288431cbd28e63158a3886fb3c841be8ed889f750a427d8a7d07e1407e615901f16f140ae3ac87651759409e01b87f0922b1ddc48a4e259c4a310a65acb25196a2d12812c0fb125d3ae675c8eba9bdf4b5c6f7502384c642f280fc3ad174940765f183ad1735406e60083ad173d37be14086b10f1637bc34845af82b216ba80cc20b0d420a7a7d4c06700ca0f2c6a6440b88163ea26a3ca4f1a8d34162ce8d048f0f166c57093eb0f0d1fd62d387f51222198cbe8482d884220b48654fa19f42313280bc38718190f163a28d0484eb1e3c36082750789403e3ac873f0c99401e4678ce89fef35ec4994fcfa53e30727d5c0cb22f129161d483a329fa29127d4d6db297229aa244c02f0911347e5bb8ba3075a307a049c7752c2a024c2418d1e9f432d1c2138bae9f031cfcb5d4f7f8d462bd2546ca8d18213de65d183af183d22ce4598b429ec30c0c59c48b391662d1274ac60b1ec132363208e9495b3183456c4a5594aa32322aac2850aa93d0619d836e9c330ebc5cf486b8c9e3d023c0c73f0f0104a63ba81288fc71f8c43541299c3204a27b2c41d17452a1e5438c489ec31e4c198875127c53d7e3ac93a8859f0cc41674387865e0e1a45dc8bb0db531a64658929270d2fc66348435301211e45f84f5b8e9621227a8c93312625d944fc4f4face60ea27a4c64124e9153619887450f2615327a1c6c30eea193caf684a12b8d3d0623e96149e7b0a1cb994f3b8d920c5cb2c4f2b9bba30a2794c40b276d2cbebce905b165d3c76862892b10ad210e06a88429e072f6c617842116793be691797e69dc735345114eb3a79e1aa48b940fd806e4b8c07e4ea1849e09647c14e999f1603447154e9795d6172a749c5a1218139f667e944c9caf043c7bf4b5f9c2e30cc5af8c429cab09a410c4b8f8b4216645c74e4398262f5c1fb8b74868326f471483409c3b09f4a6a41f783ee5a2a1f1c08501123722088d42f07c60a3408880309bc703d4846409f8512027a6edc0f917da2b123dbc6a90f6d375e80197db1f89367e19d836c8f5f1ebc37787da8dc71b8c8064d8585be1f6a1d3c01d004202cc14783a69abf19fc34386fe907b0d3441e8d9f055a009cb004d5d9e0638ac0d68f469a83067c70e42a581de0a946554a0186fe2802698cee31d65347654f8ac307ee2aba446c88d227d269632089a4997332e47af8f4299871d249924c958e7e58ba446c88d0ab2156c74940038abe3a9a000d03d00021f94403800327a91cf662d8506852b1cf47bc82951f51322e81d8ef70ada40aa399c0e100b11c9e393873307452996a5e8a652c3d318609e81e0965f10848b749099cfa242479485f71e5514a6294930094df01dc68e49dd8bb6191a45bc23d073d21b604594608f6b0d141d2473d8e7a378c14c8f648e7b0a5c1498dda8dc7396c0d38f508dbf1b245db46618eb21684bef45c9894e128422c45658b421d0c2b2416f8d4a05ba048c6910122322a2aac23905f109ce39f9376810719fc17c400d801a1c8433c87b904e6020c2aa87db1b0a318472b455584e60034002845b16a20d56612846317f109ce00687210cf21ee4750808398be00369508083001a0d5413986af05be1abc3dc872502e24ad4a1783ef165e1a1c0eb852d2ffe2d42139c08306aa0f4c2aa800d0106)) (q (ReplayFast.packedGroup 6 0x53c8e281ed289a3c240768fbd1bca06b42624427829e109c08081b503da06242f084da89db0af43c58e1c89b73f1405e90e70f6e5f3c53792f312b24a849048c58884f3ecc78481ad09b6109c1a183eb07e206fc33f814f009e51340c692b509f63f1453b8ac689b73ecc78481ad029e0f447d681bf289a06347de8de5098b2cb47e24427837e2aba068c0d1006a472cadf42f1884e308a153c1c91da501260ed80491dfa142c7de82a71d3237d47e28e6905e2079c6f2883509b6226c29242f18092076c77e8f8f1aa2066c6b280e52a32546c28782f305e23f147438f831c32092c7b58b6f098a13b47564e1980923b4c0ed8efd1d0e3f1470c850b1f7a0a9c74c80471bea59e42ad8ef109a25c3c7e04e19806e3a1a153c48f0a223eda024c04901fb3a1c7e0855b1f8901f62fc8fc48093066c6fa8d6502a638647358fb31f4e5594aa0858112be54e4784802b073a0e6c436819f1d0e3e0c6ce8e3b00923a6401b8d650a26142c288850f1f7a3edc247840101fa204c7d695451ed60a9c03e82189d3303842858fbc9cd738647d9819b0b024f3270cc1a12aca3c226fac1431d0d379e7348fc49b7b13bcb8f46e7aa36140c4dd88408d0b038c9eb422f9dda08bc7768ee685d7076c75285fd2e85099e5368685081236f4a5c92ab22520bac204828111ea099c07b86e7065137461a5817524cd36f6059840905024ffa45dc6bb0c7622ecbda42ef85de2dd23d9c6a90fa61eca6dcc8dd118e22d4bfc835d13a536ce4aa83e11db936be2ef92429b53255465c83e71ced369e50289f5131e2792077c0ef211d36968e790569b47040c1c2811e8efb38cc1c18e1087130e243be85709b4304743394d9b90d2467a6c2c11d24150a6e3528d572c4e0a6a478d26711e2414a657cd850b65154e2a98cae8e6f0fd4269405f80be1cda6ccc1630a764d9a6c1c5e917ed35ee2cc85cd0e65024eb0a805301250fb67dc83ec9af34e34bdb893294cb2994a5e82672edd26963ac89a5299934ce09b81091a6535d62e888549ae714ec6a34d6d84ee0cc41fa8d449ac31d649c693c3236d3576360904a859f1d6c167473391961fa446094e30c0617fc399913c9ab314fc6b64d1b867e346a372c6e50d21355e35287a49a9b1d8ca49853f22b10a0e1418f869a932f641fc8af897e71a947bf45238a462f9a5cccbf300822e6269ed359167134e639283a097df0fdc5bb4bbf977e32841d78bee9a6f022cb0d4105820a30f2699d49706d91a0635687e48cf319e4215868098ab1a8c34e8c549a533d945ec424384865be2693cf7917b12c965988b25075e2d1268dc21506d534662108b3a9a1f10144de46738ebe35ca020c1630e920cc41fb87ab0082247c33997929a1b10ac59b4d0b9af62492681cbd51c32300267fd083175923debaf88f68003000483b496d800225b22c4c0010b1133c60008f968d7f000435f4cd580023692669c0011d650a9600082a4874f00041d348178002205a655c0011a5131f60008c7c992f00046fa4c7b80023c7a639c0011dd521b6000886c812300040484b4f80022d3a631c0011ba1317e0009576979f000469942b380020aca5e5c0011ec52dbe0008e6a854f000415342a980020aa25a6c0011b352d2e0008d26855f00041574b29800232aa569c00118f50546000815089db000427649d980022762555c00130110e3e000838e9453000451445a58002169254dc0012be52a16000969694eb00045e54a6d8002441a52cc0012ab1026e000809a945f0004ba44a2d8002555a511c0012841283600096b493ef000484c49bb800258ca4dbc0012241254e00095e0925f00044dd410d800204321c6c0010719248e00094ae8b1700042c54869800250ca416c001136d0f9600083e48133000404c4629800218a22bcc0010af11f9600090a68d230004348473b80021cea3dfc6b92f62421c5e74779884a2ec23b5c90f19d11cde7a890868e0f1c1cb5d472b8cfe1a1c37d47298d9227da213cb3b084e2e8a390c07b08d91c4621494aa8d17069c76a4181a9720602344c42b16891a062148b288cf32aac2138a9a8cd31d2c333c74716f518963ad86b70c490b3e306863b059d1856a0d8bde8c23096c92945f188522eba2aacf6115ed13662148b24899710646ae43b996de254a1dbcd4d14450ec6360882c808704f4021437b81423a6207fc0d101fd0a860968d3c84871ab439b410b8e56042a10fc6cf0aa907de15081f683fb175c86c88f30e0e12dc38897530b7907963b58868838f1c341bd40c98ebe0ec204ac05f2ecd023601b8db280bf19a43334043834a079200bc2592765003e5a58b4c80131cb40fe40078d4a1efa002c74d19fd0006000806900ca16dc00740018002001422d86890cf20024003801728e613f410f8242802f000400b81572a42317c004800508b6366462940078002001c00bc729001336f43bc8c5f001200040ab86810cf216dc2d68dc122c2005c2f887d928e6132a004ca851b7200240008157000a116c686956b261216dc2d68aad095a15ac6d08d991b4e071c491851b0a3a136464b8c43028a2aa42f680c8800f055caa74001800a116c308861500be019c0288053012a000469b8d831a72298453694a704364b5c54185dd1d5e28ca000c05f0c2241c402f8095009e346c0268cf1034604f40288d591b72) (q (ReplayFast.packedGroup 6 0x18c033806919ea01846e480fd031237fc715837b0232066c5038e770b8e047c4da839510da0f2a08fc19b06ea047422285e313d9046609d80fb216a2c6408f882e81fb013c7088e1b020601841f180511c6603f46ff8e5f027604644a281c513fa39346d1881b0b9a05aa08cc0fd0336264207ece1b00c2372401a8e41009e384403280671c560dec564813d19ee07841ba88310782203c1a681151bfd01860248e47006a39040298e5300a238cc0278e1100ca0084033859303160d940c68dff1c362b247188e2b1cbe00dc09d824b00c2157c7278de91cb238dc07e4061881e0ac41e0804306ea372a024c02300d201840b6804907f225740598a0508ce36bc4f24049809238ac0308dff009e384408c834d022a20544428e5f030e0194031806707fa0a442af8e4f1bd2273c92f8f3d050e29f484d80428373481c021416d82325f3c50f41199bfe0144719804f1c2204640b681b8823337fc01a8e4100420a4472a8e3106ba2662030cdff0232018209fc6d72fdd01860278e1100a238cc6e4813f1c62008403381bd069a56a403041bd809e38440288e33027e06e2030ce4f009e38446e48115101a204c44b87ff045e014c729844b091a013c708806500c211d209fc29902d9012609f804903733bfc7184049809e384409e80531ca60144719806500ce00e412581b91c9e06f46ff816d00920a444098de9080239620dec0511c66013c7088dc9053205b46ff41b9837237fa09fc0511c66013c708806500ce37fc09f8f8b01be38dc02181cb1c6205b414881bc8397019403382ad037b37a472781b98abe397a09fc34d009e38446ff81151026203c01b813d03b60fcc0298e5300a238cc01085932086398409f8e3103721fb412682d3008506e60298e5300461234aaf8e4e827f0d340278e111bfe0454409883f006e04f40298e5300a238cc03280670b26092ca2e84010fe6372472c848d2bce393a07ec48f1ed903061c28e4c806b01440278e110efa03f401a80c11bfd00d60108067069a532c7188219006a0adc72383591bfd00d6033834d0042532c718821901fa0144027877d1c66093c708813f00a6394c6e480351bfe048c1ac881f1c8e0aac02180db07765394730414180c601a429a80b881fb013c70880531ca615b472e856b1ed1038e0e2899081834eb409140618ad615b4ab88e5c80930d7408a403b889600ec025825700c2227cad3958e80873f140248f2f1d0e010c2ad92f31f8101f607695868093038c2858e3b0182379402495851f8a03046f2807d1f82134426e970f1f69038e0218fc5009239a455c40c19f8a4a847788dbd1cd101f6024804300fa2ae2021c0fd008603047978de701823cbc0a08ed301c638ec213819b18d605647438fa703723ecc0358819105e4b3c6f28dbd1f6a157c7e241b981c6075c71d404382823b4c0718e3b084e066c0dc8fbd18d605647438fa7008601ac0de40439d0e3e9c0608f2f103220bc02180d91bca36f4778404382823b4c07d80e31c76030479780432b563ecc0e58f08837305047698e8701823cbc07080e31c76109c0cd81cd03ae3c247d994c51b26469c1a68fa706ea47c20a0c0e303a638ea08fc34d10320f041ba952681c7038c78481cf01c63c2415380c11e5e066c09e80d303c220bc40c811701fa109c74380fb1632549c1a6837523e23f9207ac13d01a60dd483540e39d0e030479781431a81034609e93da8183066c0688ed3038a3ecc0718f83070a0304403881d2a4e3a1a060c19b038606e478481c51f66038c7c18e3b05ae022406040e3838a070c21381ef01c6087c11b8d5481c701442138c5103de0b2407a80d11da606e47848103038638ec0e28047084e066c245823b1f8205042b68fb70942129424f8fbd1f8e3ed4071803b2a66201c40e95ef2bea047c7d3825706ea408c7b58df905f508ee0e281c303de12b4251883883df01440e28fb3038638ec0dc8f09084e12247e081ef0482188425384ad0952128c17341ef89123f0402880f50ad6034476981b91e12040c0e18e3b038a011c213819b005e07bc59981f51ed600e4122823b2fea3edc6288089095a12a47de8fb52aaa112c9204245838a3ecc21384c504890b9e7db8fbd1f6a112c173448983723c240688ed3020607147d9842703360504244881f1402047c7d38375047e43cc59984c5a2ca398a244c0f501a23b4c2b68fb703723c240e1819b101238ec28293d701c63ef2132c4a5147218ac24440f583723c240cd80d11da6040c07a8fc10dd209947de81c31c76207c404868484cb07147d981c31c7617bc13280510989099613284a7884e3142132c19b01a23b4c0dc8f09020603d47e086e9103e224425384a11f6a272c7db40f5837207147d981c31c76109c0cd815709b6099407a807f1bf63e0c17a82d70bde25ea132c19b0372070c26d842704ca014c628426583863ef407180d11da638ec0cd8fb7091e099474344db895a12a4251880a898b3e0c17a82d712f5109e98480fc837b075c7d940d19d0e053c11685931c76109c0de95b72b6a513407693cb1f7a37947d38145098a3c248e28fc507363674068956b1f8113160a7822d084e06f4adb944d1f7a38ec0768de5098a1ff46f044c59d0e109c0de95b527963e9c0a295b710225514b648f6b069a54ec7784427837e08b471d84271f66) (ReplayFast.packedGroup 6 0x27b20f7c823128901b60368a268173299c529859d151d01b6927803f00c6019c03480b90bda179c0f785350be60cac5418a8b14a616b40368a728657493c032806300a20134027806700d25f3cb9e922103da39dc2db83cb0e3a1c9456483a50b2241d41bd41ef8bce17b436880b9249e1e5c01f851700ca018c03380690a5a17cc19585b30d521edc63e81ef081a39dc0c8432b809a00d40278a3714ce294c52e8735129648f477b91250346454a05cc5ed017228f49278a61007e019c03485e714ae0cac8d0914914c616b452f806d8cae18dc036432b865628f205cc5ed08f202e49278a4700ce01a42f391491476196c24485d1207d02e623c8bf50be6177405c894688f300fc23c856b06570194ab8832a88f315ac01f80652ae200fc032804f09423bd42fc84791d8912862e8879d094215b4927805300a2019c03485e70e6a296c8a486571f35128601f806500a6013c81485f91e9a11e62f9944c8657014c0278c8a8173013401f8065009e51344d6403f807e289c05c84a3141e27f45028479143e1d1c19584a113ea4b744b289e4894301442e894a50c9a27b43b09109141511e650289fd0656105487389e52e16285a195c06300a6014402680670656010c6388e20807f128c05c84c500ca018c0cd81ed007e007c00e804d009e179c0c28ac880db014c028804f205a3e6c2b68622807f01b423c84dd09b6137401f924f14c21b442f385ed14b612845238a33115629ea01fc06d094e00fc028930689bb01b423c84a7007e493c0288a79260e261a036c4a7249e10e421b806d14f2261c114894900ca018c028804d009e07b456a406d886e25dc03384a7249e0144034865b1bda01b450544a7936a0bd63b88433094d00fe50782f50832493c03380690cb601440268ded007d0bd620c82f508f2261c26dc6d10bce17b4250898112f6260c4bc88ab131111e623c8d35145d0bd617a8977139e107c262c5f312890bd620c879700c60144026806705ea11e469a86d30c361a42251c0b9009a014cbf384c91df218d48a48da6891b176c4fe40b98172123425144a786863afa251c79d0fb112362f3848c8943014c0268f0e891b02e43ce87df0bda45244f68a170e7e27d491689e48173285c50f848d0d5202e425084f11f5112863e984a300a601342508e6308f25f9a250c7d30d5213c425044a3881a128c4d3914289474b4c029804d0bea43d434797e689434a840e2c5a1038a1d643e08933119e26d41e28998838b139c4e340b9891a1f4c05c848d09420714b2744a18fa60194031806700d2105405c81c5039e06448a48e00891b12343ee85e7249e2d7c6d3449f896e3652246c6af004601a423491468917014c026804f1de62b746f88e0f0ada3942244ca490c76292a23ad1090be9119e3619602884f0134027882310ea2b221f1c7cd10450f8691187a887770c8c6c680428053008c014802d005e0a3c08c439581e202d21bdc65316be3f821b2c73312510bee7c288d3122233a483742d3897e0b4a173c0b31ccd0b4e3598690856f09dc1fc8f1d07a90ac6399883a85572dd45d083ad18210a663a896ee84970f3c499408181020a649fa8799055631145c1824b0bc2288c2f48e43168e347420f86bb0ea214e42f38d1d1a421f6c22387631b1e49ea125c5e101020aac2f3824b19fa287c1f985e92ae239f42f0800c8557020414c93f50f322e0c19885e91a3a0aac0ae84c913762d1c20f916f218a24e414c841f0bce17846908e430d8232b2155d3f50d5a1b1c158424b8bce4fd4040829925ba1e6469084c905563a2c1258c448563020450f84c914e24fd2155c0811a420a649fa879909920aac125c6ad04961b1c4dd8331168e287c2f08e430ec62cbc0ae8a708557020469085e91a3a315c9fa87db2016111c13e8a0d0d2631143ed8d211a3a315c8058529088a111c31a941b09e50a9e0aa83c085332f94040c0810bce344a040c24b07ee1d2c9fa808118da17849f88e431dde27745f040818992092c1fb874b27ea1e64351829917c226ec2f085e91dde390c68e85dd0ec60204999429984961d2c77785dd0c8e178472142578d5a0c5c9ba81f5057d092e9fa8b8316da09145bb879904ae13244dd8b1f1dde092cb0784210d821f0c49887e727e231b43a4923084af2e0c3a48b6d0496583c5bf824516ee17845ba89dd1ddd092e12285e716ed09161258b6d1a3a2e0c77782451a5e2dd42f68b84849709142f78b74848b3bbc5b68b830ba22dec95b891f224a538c0b18d1d0cce52942f98b848483487c2eb8c688477232449a88990b7908be0a480df1a49087e0b18d8122ce350a0f7d5b5289a458475041e1986a2dec1d68ba68397096412e86dc837b3d1c7898f1082db2f647558af882d73894021413dab2a064a02fc7510a761d94197805e823f0ba466941198f2a1aa453a4107a5ca4ec43b7886881fb366c2c292f4815b1ddc8ad823d20821b3ca2c8289090a2f1c5e2812b2711027e056809e818319bca564061820e4b92024c58b222900d66ff803500c20124723804f01fa2b2450383e1139d00d601a8e4100a238cc0278e1100c642340cd81c50182013c7088dff006a39040328067023103f60278e11006a3904032806701fa0dd408cd6cb069a0f2a07ec0351c82019403383c880c30f340248e47006a39040278e1100ca)))) (q (q (ReplayFast.packedGroup 6 0x102c033896d04ad188e20a83170d924c9ca0c827d0d62111489790ad03ea180668392d886af114c9f880510b8e1eec22495d500a2171c3dd8449082a376c4b98d03164a17649ac8c5b1fd224d41e18f53237e3f4c0f08357273116f62de84528b8f114cb088d00842f0ef410b8cdc8a3b1ddc436405188a65844311965d16b21d640cd85c70d821ef44998937119e1fa42f489ef13e618046bb8743236e4fc412e8bf70bb20144301851d0a3235c22e3c5c70c3617a459d462388a6171cbb096110c364fc43118c4b180a35dc90a8c388c4717343118ce111ba232c49b8421168a35dc90a8b3e88431b042108ced17c5188e5ea8b371802278c4ef86c120b21d646bb874320c224cc80380508c3709f418b843b019645da2e3cfed0b8d180668a8c1e8b8f58442e385e91d69171eb088d010b8e33849f88d028b8f10647d58bec8b7b10543db445388a617cc2da44538b6a179c2298c1c8b6b10543588cae8b0b120c0b44453957e310c6bb87430a761734229858517c2058c9a188c7116a34ec2b0458b8bda303a2c2c453082a02cc5f08c43157e058c68881db0331114e62184150d6216140ae8f29285e4e2c3ee87cb08a516162d987dd18b65c641338bab0ebe3adc5ff8d1524c23a322b6c14f289914d60758bce8a531f4c489429b87f209dc14d412d825a5b02284ca7d09464b8227dc6c90d5a1a0418b92b100cd1376298806489b7169c9e1914e898b10c48b544c18646010a0e9c1d30131129e343867f01d60262056c5d10e7e1fd200ec01d0159046600e8118850700741414243803a090a0c0c01d0301128e00e8d62894300745c5448d803a41ea205c01d0815044600e81108917007474b4341803a0d021e9c01d07a5122600e86de801b00740064479803a2d3a18fc01d063d0aa600e82a888a700745694373803a0dca213c01d10890f9600e87c4879700744a843c1803a31421d3c01d17d50e1600e8a7486f700745e2432b803a2eda17ac01d17690b1e00e8b9c851f00745cb420d803a2c3a0f7c01d2b95071600e82c682e700745854169803a2bb20a0c01d15d1040e00e914481c7007456740bf803a2b3205cc01d07c901fe00e8a9080db007453f4069803a29da033c01d14d500c600e803080cb007403f404d803a1aac3cb808b009a1f343e3892f15d6019499e810d0a5a152c229914680cb007420289f080a7014c7588f2480a73ae475e404f9be6035c72f404d880a47bc00e86c5067a5c5c9bd8b6b2d2259fc1b6403fa47a146c46140358d8a1a42011c695209d008651585fe803f1d242ed8660803b00d400e8023003e26d40108419083a4ad44e74021806a007c00e89fd00da1eec0e28a16803b00d4011803f00ca0074026804f004251344a289551bee064c0c8855f082a42147044021806a01b40104051a0fa1ef2010c0352ec2008c028969d0876014c01a976100465a7421d803500461aa43ca803f003a008428085090d220a3c031c4150325014e3ca803f00c6007401080690a6a1abc25f85090d220e9c1478415032901460718fa8806b287c01f8023003e1eec3ec82f5009a00d4033806501720f2c0298051009e251450b8999091a1d6439f80bf136a22bc1d68f0b1db63e347ed8089070a040c9f28169078a083441440bf9332019c03283cb00a2013c7d48e4b083210c44bb890d139d02e600f80230f7600fc05f87d902e6050417a80b9128a285c246843b0eb225dc9d489310fce4adc50240b9803e02fc19d8051009e299c54780b90b4a34b452e83ab155102e601f8023003e1eec05f87d9151e299c0a080652ae202e452981ef1e2d0bd6032804d009e066ca268ac883df013401a804f0b3a038c7aa80f581ea3bd20a0c173003e01343dd80bf0fb20cec011803f00ca013c75f84c10eae1ddcab89011028202e20b9c01f0f7602fc3ec833b0046013402784190db2287c75f87570eee0506011801f007e145c026804f13fa251450b89ed091a076439f859d03b64a9430040bf817e007c4da89cf0f42285a05fc023003e014c028833d24ce497c99e8687050e10644fe8a1f12ba25dc35285db0e9250e4886891f14164124b019113136901b601f97cf2d5a13c43769090804701b44fe80230bb617642e68a1f13ca27d4b56817d1332273c05f83f307ea0664059895c817f27f401185cd13ea05f44e7801f02e6251421185db143e17644f296ad13320cc40ae83d7218a24e49c68a168047057400f802302e605c44e789f50282232c49b80be828324042f789ec817f014c8a78cdf22c6282c21089b5208225da011c023128901b603280632af5008e0328063033607b40cd801f0f7600fc28b8053009a013c011817d0b8e32e42228419088e41044fe8a0b221624dc3f485ff0b2e01b44f68777017d01b62ce8a168047066c032806300ce01a473b806700c6066c0278065009a01a46d4879b003e1eec01f85090a0226b43488c9702821abc3ed401f944e008c036806500c6007c00e804d009e179c3e685f3030a07b40f7402380da019403382f500460f24687402380461f4c50f8023007e1e5c195828119e10cae03280230fa6018c1bd85e70be607b44a2842713ea05744cc89e506563d6a1bdd14900450cae1fd895c804717cc2f687cd05ea493c032806303da019c1e0802300d216d432d84691d1241d475b8ded0916) (q (ReplayFast.packedGroup 6 0x10456280b300020a443ed8a230196335c07f8cf4808300041e680a50d2a2e1462685d500810296662869d0baa2e62051c6950f56249442f8927109e46fc198820b04ee229c4ed872f1e9229441b186430c8a029201cc575007237442048281000230142e984b70a760b1431a82b91a020d0c933815d02f23a3446480a3242e1ab40498cbb198903768fe8cc0807300e45f340a388c61d3c46488c7119646fc45a89292732159c1ae9386810f12e425d87e0807315d416282b90e9e16e41548617063a247c01c800118ee31741fb87aa80730c7448f88b111460b1415486190572082430b8039066215d4148874f096e0c5429d85d3271e274c15f856109be03741ae849d06ae1fb43fd95130146021cb03435780022a4a18ecc05224a237218ac5d707ee4e1a154d7f918090a7e13b83f50662082c350853b0e9e1fc43fe82a9010a0a7c426884b10be0f3c83f835f28b61dec052c3811f3d021604280a4855309dc1fa833104161a843a7896910c2059c052408587ea021425d82a885cf082c350874f10c20a7c2ae8da4858b263c60242bf8a76174c23189d3028e158215cc2b9242a2e3215ccd7717010aa629d8277066225a41ed887b10fa46fc46590570abe170a152c15d26850a0e25f89d8843b08746b9411f8d52047c29a870084ff17b45eb42578116313a119c5d10f3d0876527876b004108462ea9436830b1d0c3b2878f1afe0ddc55441398a362632057c5e1182902ae560842317c501d63668a4080a31d34919856080031ac4278800080770e4466e4001800200ec2d987cd2ba900ee028800180760002028c001254201d45ee8be301565c2c2dc805117a901d603a80abad1a02ac2f3805117ed02ae95080012e1620da03ad2a1000216e403a80ab00a23002055d0c3186901d6950800100ea026e28d8d0880eb16e43c9800100a217b45fd8b7317ea182c320977a80a3105435880b30be64fcc173852b08d238a40cb403b8dae16d2013c3012e45000695084530d8e0d5c0288453082a1ac40008027007604ac09380750ada1edc37c809b016602bc0559783016e09fc15f821109b902de2408030813710540cc4075824e04ac35886ff22c20c7caa0858f096610543588795033202cc22882a4808b03e48d98ac48077009c000805108a61ac401d86ff008a018e0a79160808b33bc20a848c8077009c0288453082a14c401d9611091900eeada8b34804f114c20a87b700020d5c0288453082a1ac43ca87d3004e0c74851803b0a6a018c22380451bdd018e1199374808b0c746e882a92c7900ee20a821700f201d496c871d0e4a2912013c45300a20d5c000802700764b643e984150e3a1c94045809b008a0ea41d1963700c612340c985e1043a484204dc7d3082a5c6c4788681030e123428689a2808b01143e984150d621e54223827d062e0afc85186e704ae180201dc45300a20d5c3e9841505b600ea031d3f91bc6428a01dc4150d62316c8f5871d0e4a00ec1d183a5088e42e48ef40458fa61054b5680b32bfa5c94133871d0e4a111c1d1803b92b20662013c0270b6e548425492c30076316c935403b8f2a1ac401385b71b820c5c9848a9b095216b423f956b155a54843bb92f30fa60dd420a82910f3a245422383a705020d0c1d2841103ea337416282b90075009e2d6877725e64c243e98375082a1ac4148879d0f2a04e44df815900c600bc013827f068a026c1db83a5062e1be454d81f5088e23d416283a71fb215f401dce75079a15ac022803b030a3b5c47f8db3016e077ca8183fe816f3b5c73a883d1d8220847138e71204a02dc5914185830a20f455141858bf632cc551403b80762a8441e85fb196500ee47f818505063dec6be8ff91fde400401d8ff285072acc54f8abb1b722ada0c2c83d10422a92031c15925e64c242d687d3082a1e540cc806326e606146e880670d01061628089bb088e2452031c5ad015602cc3bb93090d621e5437f8317054a018c2238915076e1214ae340639ba2019a000c35700a2114c20a86b10b7a1f4c37a80010b5a4c24aa781530eee056404d80630e79026e13f83452daa0afa031c0ab016616b43bb9309017e018c04d872525b1026e20a86b10f2a1cec1d289b122765e0ca0c845880c71ddc1bd83b700620e946e8913b29de4104223400198b6114c2de86f50fa60d5c02880630002026c0c28415091a56d40c385068137105404d8185091a56d439e95b5082a02bc0f691eb00f61c743928b630cb106163bb841523d61c9452689a280031bd43e9841512b200040c9409bae3623c2000c95929fa000420a86b101360afc8f586b508ea559a04dc6b10f2a026c4ac94fd00020a0413e8e29030a111c1bd810f082a559c3ba83a9091a44ec2ca4001882a1ac496c871d0e46064c246956702ee00042ca84850505018eb4a806280e309c4038406388a616f437a86f30fa60d5c02884150d62018c1d392d925ba1c7439187252f125e0c22383a1217244eca0c82bf08b2172c13f816880c716f402884150d621e5418a847900c6053c09e43dd8bea163cbf3406380a21e5435885bd062a11e4031431588a61bd437987d306ae014420a82910f3a1e541e6971b11e2099c6f7951b030e51a41ee89091b163a2412c83ff062a216444143578b8e1eec0288453082a1ac43ca83570d9209f499386231ba2) (ReplayFast.packedGroup 6 0x6047f840179d36005c2548056802f57040358ffb00563b7c74d813b1e7e038403e8f0d200602744178819121615ac00b407d9e7e3a6c0358ffb01c200ac76f80fb027601f42b58b5b024101f679f806b1ff603840158edf0b5e01640158edf1e7e3a6c7fd80e11f9a364c7f5837507063e44632834d04064782035c06b0326055ca90406b80d6061c6f5808d011215ac0158edf1d3603ec09d808f09a208c4090881b0ff656f40e9406b811215ac74d8f3f00d602ec03e8deb09de015a03ec02b1dbe3a6c07d813b00fa048205dc089011a023e1c99002811b439cab587b72a9901ae015806a811355f479f81f30a1600ac58684ad002f16bc7e6802b1dbe3a6c07d8b1918c2478400b882f1032549c1ba838328ae3e4203ec819105e4b3a035c50b1619015e0358ff08057015c0df814f00563f340478f0d019e160474d8145244a3fd402580891ff602ec046807d1bd502ee7e6825904ba07347d681b5200902360468dc51fe102262c0957080d7157c801402b80ae053c0df8d8700563e44044806b1fd502260df95b5279500ae0a8808b0e3a0e5c131847b212a534401595a480d701ac723808f1e1a02240d68057037e03542c98d8702a2022c0a782d7029202ec40380c506ea257ca688fff1d3640140a3849d204d03160358e47011e3c340d6808905ae015c0df80d50176201c4238d8702a2053c0628deb1d36400c0cf90050ab656bc7ff94c71fe9035606a93f91f59067e076827106e60714446414980ae06fc6c381510116053c12895732009031616b81ad011603144e08291100e211c2a182211ef9023eab280ce80d708b402bcf3f00ae01ac0478ffe80d755940c9405784123cfc0f980571fea01ac8b88f0d04aa1444723880302863a6a035c0571fea144402b8ff502923ffc0358f3f03e6164c12741499e7e3f340a480571fea07ccab28f0d033e078c41791930a224f5c723419faaca3c3479f819f0a22391a02bcf3f1b0e012c06781532aca3c3474d803704923f34135819b033e0684aa0895f2a72391c7f5802b004a04241ba839d0e760744021822f00ae124c8f089b1200909ae1248fcd019e55947868e9b1e7e050c01b8153009607cca6281e323c220bc41991930956558c8028ffb096209ac247955500ca388c72380e91f59092606795651e1a3a6c79f8143006e054c10481f304aa078c41788352326558cacf8ffb200a5554200904304b6391c1248f911f5a353c17283972bed09560cd81a1279a3faa127ce9b006e3cfc7ff814b2ea2468c0e6cfcd04aa07347be42098b02033e74d8fff0ab6400a047c5f9200501ae24c85051ff5005e7e681491b0e0d348f080171fd601ac40c882f18c242d406780e101be034c6f58ffb1f5a391c156808f05da0b845a640178592052400b8f910706093ca11883318c2037c0698fad00b6391a00bc2c9297a0b8c1488016840707d4a5e9457216e0a441648017802e010a0e6cfcd1b0e093c12c825d1f223eb40e6900483e703840698ffb03a7142c72341cdafb226e415741b587ca5d420c0c157128105fe06993d6820709bc0814061836a01820b3d7170d56109a0b2c92f10da1112098c927126a1c1c47941138d9e08f4820812d05fe1214063837a81ff373c6e481a31ba9010629c8d0a80731b44536403382fe0602014c039006600a407f804100024a845628be7170a35b45834041807200cc01480ff00822b146908be702c64d0c46589291462313207fc52d097e1aac3cd8a5912a6035c06ecca312e1035e29686ab01ad00a601c8033008200a206bd4c9228d00a601487d9156215a2014c52d0d8e12fc35587950002254c5588b5119465324bf381d30bde07340eb85ad0c664ad480680290e32398c23494fd073d029e0008b06810b05c45f840418b9a4a82019c085008200cc01c8be70fae099c1dd40a39e92225447d87c8810b01045c28c470d2a00044598c4b1b1a59c4583404180820214b8d8d00810b00cc5f34051a8361dd4b2d88b7224604a4ac088870c5204c2020c03317ce1e6c01c8a23170a2e5429d860b0f224a840208b1b198a310c82f9067124a32f44a7889d1799010695085cd0faa14ec3c88041113a194c81f864101b901063058041198e25845e940418c16280c4938925123e46fc020894f29321da458e8cc1191e5c1c453404195e23d245e84033970a311c1988041079a14ec5ca803909a2182c3c880512bbe00cc6588b1714d2175405380a30fed00ce58385cd1ada00cc426884f112a249c7a49245198d00ce053907f28b614ec30583310f221fdc13b820b0d2a40640198a51010a2004444842d0702276c62640a784ee082c34a833111b6212c42e91e70c3e49d452883631526190c3228113053d01460288041160e18743208c4a80a300e461785cd0d2a0cc4020853b172a1344053907f160e28845128d8d04160fd413b830306120c2c6b6945b07b62b1420c81670196299471780d70176218417388070226014423087f0814f236c42586af160e0fd413b90572032116c050886e814b1f6c1dd4041800231345c28c470d3a0cc41fb8b950baa1eac48f860b124a27e43ab892b0072010483f85d507ee31bc198869d0166000414884d10c161e445128b4904f65e6c477816502ce1f7c0528087040607cca8a860f188218d464140a58ff2029c6f940418072))) (q (ReplayFast.packedGroup 6 0x3cf497096210902033a019c33d011601fc3b982f5050e0a0401982bf06d609540fa42bf8ee601cc045950d2d1207d69709621090102de19e808b00f601fc3b9828d05160bd41438281057201cc0fa931b137a5434b4492e12c4205d405b41f580f60a1c04582f5089101ee039807b216607d42f7844904a226f20fac33d00f21e6cae78d37021a1b241b681550a160be4491831709d60662086d5cf067a0fbc045879b03ea422c3b9821b021a13ea15cc6ed0563022c6a542af851a00c2154c33d095a0db41b8815904d2098e299806484bf098c12f836a84db09b4668420f83ae05c419e8439086a10c4b7c836b041e03bc6488194841f07540b893a7067a0dac107819b02e602f4421425581ee521a128c3bd077e01920dec4cb037904b645485248227044c0969041050a0a241a38b52849f40ac68085e91d6a4a9c54386d70a7617341278be3173627344e487431aee06145278d73004233843b5424f840a2eb4836841d0ea233847a996ad1801081629d85cd149e243c45887431aee0ebc55491b7018a158c12e8331067250b2101c5ef1811071e1e18fe68263116c0dd404f8ec21c1200ec131003a17b455a401d826200745598ab9009e2b0c56092fd123e449491e82ae826300740278ac31582080c56282550eb22ad495385e1156d035629c8ad8809f013c54f801d15662ae455d84f10d522afcb858ac0809f2ae455d8001152a007455985830416238cbfc88b9156e41144e1401d803a013c1d38ab901aa2b1456185db0e92013c2f08ab5049e1d8c12896b108b631e206ac5e7009f013c55b853b157217342688943127e2b0477087430bda2b143ac8d470042293c4878ce91cf246da027cab70a762ae42e6801d156a16640278abf158216b43a1875d0bea1b4406a937b154e5cf45618a030c123e144c28abd117a24440e340d580721f7c357828306462b7c7df404f95722adc55a85cd003a2b043a184bf0d8e1a0454a85f5009a2a7c02787d315860794994404f809a1b1c25f86ab0f3632ac89c937b08de18d483a80d4803b2ae42688943127e2abc00e804f02622ad42cc820515861d24560875d0bce2adc17d9262840b2ad429c8abf0d8a1f4c560875d075e2a9c2949739152e1064873973f07e62a7c74a8aba826317b4027c01d15722b1402781311586176c2f08ab70a764aec5604131958a178455f86ab155e2ae455b84f1153e2b043a883310eb20312027cab50bea2b143b1801d157e1aac55784c312e6013c499979d229e2a5c55e8489102e1614820404f9582233c9a090dd157a18e455d401d955e2ae436b8205158a1ae400e8ab50ec625f4bd68ac312661abc45f908108de0b7c1f987630a721e4c00084f1152a2a7c43f87370ea20cc45538a970ece410455e401d840a2b145578ab902622a7c3a88331009e2adc29d906d15b200745538abd1586000454a83f50762448c54b404f840a04c456286d7155e2ae426882a915861f6c68e85db0d2e005c49d943d0312062c0088f390a16013a154caaf040a04c454f8331158a1b5c35782df287a0fcc0ae8001152a09dc1ed90c512725ec4560413182622adc2d2897282632b1455c801d2d5a2b0a00ec5cd0d722abc3a4869702625f34953906d11be10640848761154e007455e42058bda081455c8ab50b5a2abc35784f1153e1d4419882a9055f179c55b42a98b3217346d685390f262b043ae83af0561081655c8ab50b322abc4a18ac30e92176c34b8a03124e249448f8929109e237c45a885f224a1fa49bf82a9152a11c413b85e7156e538c8af88fd20de218c632866b0a42374c0e5820513a90aa656187490bb6280c49288b52d62116c25f89290fd21acc05984f90a2e41ba14fc18907e109ae492893325450956560856b0b3616b4bd34251916222d482489252545093e5628ac30c8e2afa126d1bd277a541417486ad153509261a297a884631a2462540838cee020a117d33b1ee60d747e542219d0a39fc1688dfc843f019c4ec420faca210c4a2b406180c2066202bcef71eb226b40d2805b202500d63cb803480a7014c76585fb00ad08261049768841b0e3422442098ab63a7a101cac30bbe2aca0fdc22917f907ce3ea801682cf1b140b341e5924a233c494875d0b3a0f1439941e384ee0fe40b190891aea0f6c465870d1252083a0e9c163273e0746844891f224a35d20e6c7630a7e293c48f87a90cbe198c94641c58b321d8c8408d4d117a19acbe841b98e7e24cc49888cf0fce4bf467441b5860a0c1c3f9419f864606e20c0c41727ea005a0a8cab717460474603414981160e346cf41478d8e0262078c0f1079505162aa8c0e8277106c10f41218846366206ac75d01a9033e1ef80ce8177144c05d41138876044a088c741220904263dd804480eb00bc03a41078f2e041a07dc68d094d03460ce80d081cb374429340e18f22079206ac7430f0d033e1f38110818b1e446bf40bb81d22f2a04ed4b92b9e416a047c37f1ee1015e1be8056811b3f54808877f2029022638e8d3880fb3f9c828903a80d704bc09a8545021228a202bcf9506fa3b941c18fd2806f07ec51c402b8962083200bc0cf00d63fec015801700ae2c3401b80e5033100de0158edf1e7e06947f58b0d033a3c3402d80431d3604ec01b95530a220bcc7fa8f91049a100441a8f770881015e74d90030abe) (q (ReplayFast.packedGroup 6 0x47c28d902f1cfa142c371411f8eba36c46d683ad0e8a2fdc29f811f0e663ff41a7883a823f14fc3c8800115ea1d743a283f3081a2f54198827702c6047a0b6c5551f7d05660ac8ebb1c3e06bc799411f87b615341318878818b03141a680a30233179c05740c5815e03142f684e8818b03142e680af0d8a1f4c00e879520ca047c81d92f32b5a26b2062c001003a02bc1a68b010b9a35b45f0840d018a046431784c7297a56b41178ea282330d34057801d0b9a00045808d6d17c2031475b8fdf0bda16b2062c40d29fe0f0c4ac926b2e3610cc65b86e2815f02bc1d380c501f30d340148c22815f00040628ac5018a2c1c5f383f5066209dc6a28c2301f203145838be707ea0cc413b815d02f605dc1ed8879015e2f9c1988b0704ee0fd41ed8879119e217c43d91bf1aee046461c8bbb12d211ac82b877b0aae0f3a08cc45d0eea1064022941b047a1b3c31a878905620eac1248bc6815f0cc43c98c41053202ba07cc0c517ce03e46b48045083235dc5f3879308ba14dc2a485410a8e042c11e8237188200c416782890232311a07ccd690a6e150460a875d160e516c43c83cf187103163a28759003a0bec1d680c50002092c1f980f906623aac21188c515f24e34baa89310a6e21dc1eb815d1ad103e600e82fb018a000457982a9075a1d6404a91b702da18d45cd85e117ba2f5c31c835117be2f84a0d877501f1092e3ac809502da450c38e85e104962e6c5eb8af317ba0be431c83510c6a2f7c5f0941b01f303e46bc424b8eb23aac2118af715fa4e3429c824a85f7007400080c505d2243c824938d08460aa457942e98eb23452154c759122e243c8df904926d64d849c6914f17362cc45ef941b2fae5d5a062c34d012a0e9c05140958eb21d145548d77018a17341a980950cd627ea051c2a91832307c60b80a318461d6417482fb180e167418283078e8a521493a4305982e16744508c1d0eb218e415f8c1b16761b0c3ba86c10f7a4a6c49942fb8eb2305c17c86350c724dcc60d42e9983e028c6118c190c16347c5d1867118360ba417d863511c10bee9b98c0685d30cbc3ac8c170f1e1d142ce83c5122214e448140a398320a4460f82e917b2028c68f8ba30ebe0bec31c80f70eda306a17dc20b0d4235dc65240a38522306460f888f0ee20bec60e80f701462cea174c2a90522305c60f8c1905d20c1468f877105f603dc30e8bbb1fa23f3a07bcc19183e18d4bfe8639183a306c1b088ed19de470c07b8c66860b30641fa833113ae222c18086352ffa0d8460e42fb982e14a415f8c1d24ea46fc48b88f913890ba660f83cd1d6a308c1748759057e0be6b119274857f18d431c82be8553000457c41f58f2207d2104c1530b020aa2001c2092ed2000c81042f580022bda014c02918710bb635c88f70db50ba63ac83f506621c3c59d42e786463f3c02142398ee60b7403c40c7a5f651ec11c8b52813f031c04f4049867604a46b59041047a012408542e38bde2f5a162c40d17c50afea0d8c1a85734c04bd880aa8563312c86e8c1485534e140c8428d8bd20072145cbdd075e2e9a138cbe3175a227461e426d90821b1cb2c40c1865e1d143c8875f023a14fc339886521f6030448142638eba14fcb5485c484bf1d743a2833113410186030819684ab1e9c3d4870b0e1a199432e83da8427194c3b68234841f051402141ff86621d1448241f7867e085469b41f5866a106c29f891d0b8a14fcb5041a38bc22f6201ac4050069063e36990d082b338140d1868a828f546c170831712a621020a0c57b0a39043e2158778821b13645a440fb8e861d640628aa9065a3322008c0110b5902563a287590f1e14ec6768ff70e2a1c5c04a40ef9e4e3234196820106e103aeb21826681131db43cb843d208208f4a0d965b1e360224ac086292b8902de5a48033a71a2d12017c02f001a01ea017c02f1b560cf4006870306da33ec0ac956b00c900be017833d2e2e00cc1b8402f867a0dc401783ef050e03bc0c7402f867a0dc401781f7216500be006802f00f73ce4950402f805e1e6c045833d0af100ce0778198805f0f9c19e8ca91f45003607580b7005e00cc15485e52dee01ec0068509041d03ae019802f02e617d2067c79b0a0603ac52c8146816f1bb4158802f805e02dc3e792b2816f00bc3b8833d06da5a0c05b804d151102de0178771006b0cf4588402f8f36022c19e873b02825c343cd808b067a1cec01980350cfe1ab437683ef2bc6043c2a5802f016e086c69b40b7806634cc026833d2e2e3e640459079055202dc629903b135a164201ac9bd009a378c3628501006a1a041468395033100ce2f6803280f30cf469b40338a66033c019850101f500ce19e807907de00cc3cd851d024a1374109810c824b1e6c28e833d07de42cc01d81ff021b05e405f40fb8f3601e4491833d216628d422486910a16020c12f810d1a6d033e2f2807980f2022c17a8287089200cc98d828b051a02fc34780cf02ea00c42e48262819f4c6c19e80cf016f02dc4e840cfa63600cc03c808b05ea471414380fb0cfe00743dc807e816f09a41b6407f8fb2281a03cc0792ded01ee19e80f704da3cf203cc079041e022c33f8d4a80f3022c17a86870cfe00ccb3f83c904e21bf427887d880670cf4045807900e60ae403d828d05160bd403f80bf0ee602dc09280331a6e) (ReplayFast.packedGroup 6 0x93c62141f98832101c9d096f701f62a720c2c53b243a232c49b90c322362e9a09dc00b2542035c0e08b8119c235dc0c2921516d1035e0e081f9001604ec06b82f716f507e695081c10a36002c6848b808383002c0778bf516e64a8420981c10bda30120e0c0fb180100fe2e68599007d00163a0859d0a7241147eb800511720cb4100891925a20daa077d2a101de0704357803300162ddc2e685390b3215ac5c085ad0eba07e45bf903b097e53b43ee900d0be60074105845b09ea13f428586e31cb615b40c38dc284171d74005859912d62dea0fcc00b17021d0c0198b770b9a13444c989970dae07e410e8b8483f3002c3e9973d1ea6244c2b441c18066002c0778b770b322dcc90a8b7a81df514c0e0853f0f2215ac27481f92d5a104c5ff8c010eba03bc5fd41f9a42a30d44558c3283835ab40198bf728a630740198c1f00975c2c60c40478096011c2bb417b8dca0b0a0bbc6d105a504ee0058b7e823310e496541118f9a4022086c10f0219035e0058b848067179c0058257170a17a41d38b6d1a7e17845ba8b790002132429c80330b961c8c06b83f3228503e626486d5065503761918e250fba010a06ac18b065500ce2f483a701aa00ca06bcb81171e00747a98ae513262e145b68b75132e153c1ba87431ac21d649c68c9d1162243c3c2893312620ce419b825d117e21dca168ae122ea0f642b283b502c2112c3f140d5801600745c2842316d900ce0058257170217840198b8f02ee05ec1d38f53170a35849c686351266024c4678b7d02222dea019c257185600cc5bc40b996660abc1f840af9a52308a055c08b256602e4b2040a38ba2058c439891f2d761c2c38693510b7d02662318bf680a330741d38be080130024316400b8032002c61a40238276017a005c0510016000400c8b031856008c60f8d6d00bf17cc00e40238e9e182c00c80510046002c61585eb0bc6007492b8c1080a30d3401183750786002c000801916062f8c16283a7183e30d410580510132017c1808019069a07e4a35971706c2389204cc01917c60e9c60f8051001600041a68099297a51ac90c96a306c22d7c7e1409980320b145f183a7183e01440008b03186a082c1a6802306ea0f0c02fc22f1cf501462e68c2a8047002c0008019160630ac1a68bad00462f8c16283a72e36223caf18c1f186a38941918ec3041617347b3402380322eb4005800116061e5461a80230c6a2eec30e841920ca194c0288e248047000400c8b03186a082c350827707ea0cc45d6800b142a30ac02f927517761874189888b11ca225420c825910a223ec8328a51188638947cf941b0a42008c61e405f800200645818c35041609dc1fa83310f26002c5d68771142a017ca2d83db083241946218b5f0d96506c16e8b451c4a0c8c35d841f05823d9c00e85bb0bd6307a02fc20b0d421d3c13b83f5066221ec43c91bf109e217c82b91f514a211ac1b1849704b23e7a005c0190156026402f8c3500322eb400e8c3d18960004581800b06620fd421183b117765b845a2400b803230f4625800116062f8c13883a7168a17d4aba9373001624d202fc099003a00646258001160630ac21488e7126221dca018be3074e307c2e6805e813300640558c3d189602645f1833100022c0c1fa8c4b00022c0c1d880a3168902ae00c8c4b00022c0c5088a15015602645f1914f125a30d204cc019079a0e9c04c8c1e815700646258001160630ac00e80ab074e103460f8c350b9a017c1058bad2ff25c6c60082310d5e338c16f815d2f92035c29680dc815700745f180ab23ae500a051c12928762eb204cc01918562f8c16281712ec25ba45d681c11689025630686bd1909006601985f3003100ce00080a30eb2006407c811900664a8404a8af3015e2f7404c8306815f167417140998c6a18e430a409581464a8404a8331014600cc08c809900321d140948c1b015e0354603411f8f1e412497887f6806703e400080a30eb200cc57d8bdb0e6e2cf2019c11f01f2028c3ac8033049210845984033a75200ca124c0a30132025468c416d8bde2ce208fc0f9000224c443b811f15f62f6c781945a823f03e40518099023e05b411ecd1917b105b604a80a2823f028c498887701f2000404c809519322f6208cc0f90e36028c04c80951d6903e6051809900321d141a6840d2ec24a84b738d77012a2cec1788d1f1ab903166bb85cd28a902be2f78018814703e404cc5e900334a8405785ed0032031400e80af0e8a13a404c800115ee179c60385cd1ada2f5c0518785122e46fc7a48c0a814700042d686d70ebe3d145d0889d064605b204cc01d0eba13a400c87450f0a243c48c81190eba13a41a680a3115a4bdc6bd4019869a006415585390eba16741d680c50132347c1d38b9b0f260cc47938ba681331d742ce8001075a2bbc2e6873311c63d245d340198b5a0d3408c801909d215cc0514019823e16b404c84e9047a57f42068018847b1eb47fe83591d4502265798303166100662748099023e1abc08c80af0ee20eac06285ad0dae00743ca8019011240e43e68e170c52024a04cc119047902263b887952b0229bc3298c5f03da1b2c0448a8501320f8a11ec34d0b9a028a08fc119069a13a405185cd018a02bc2d686d7003a40ec08f8bf50a3640bc73e850b0f9a1b8a08fc0c520761b5c00e80af0f9a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0cb8e87492d7501ae36b806a83e343ec3f38232837b01b407041af9eb25fdc80941a79ede060209bc1f100e6339a083cfb1034e38e2070c4332c11033653e83270e55023e079937d06460c84137872b053e0fa2012c0252f1e1f3c3b68025184e1dc4615872d26fa2bec0478405203e2de43388c24811f1db40128c270ee22e940cd836d0ede1cb4b8b83e9261a0dec59e4025804a1dc41b9808f06da03343b88aef0be61dc43b7872d01c2041c1f997170f8e1f3c80883eb261a3bd40d281af1eaa06dc72e41078ee21db40838405175a093c5d48b6720be249c8df95b3174d041e3e3801681c31dc455340cd8b3a2eb2047c76f0b5901ae0368018805f101401740258f8e00943b785db0b5a1b82012c02502e21f3c39680e107d500963e387cf0ee21dbc396871d011e041c0358137223a01cc0129393019a06f400e408f86fa1f1c3e7836d0ee21db4396808f2116286c1ab8edb023a00721bec7c70f9e1dc439683c32d06423495984052e2e00bc1af40e181c204ea1bdd0731d9103863b8824f06da1674202819f0e8a0cbc02f876d044a18343b8824f06da03841bbc5e702d50db63b8876d0ede1cb46068c1106e62bdc1b68b392e2e10141558b750ce2302a1b6c36d0ede0dcc57b8c110e7e1db4606877117420ddc1f98d57124e23ac8f68c0a86ef1dbc1b9836d0592041457b87710f8e005c1fd8b75006a00ba1b9c72d08121f3c96542298c761a5cbda88bb045223ac31389170bee1e021b6c76f00f104160368104825719fc33e867b28361afc27f402d805a00940958ee286d70aa400b43659cda093a1b1c74b29490d860b9808083c717440f1435f857e13020f9c6d700d9000600081f28027000400940a5800202921aec0011a4102060008080848b00041224357800240ca05ec00101790d4e00085f086a300045df434b8002315a1a3c0010f7d0d160008a54867f00048ce431f80023e8218ec0011c850c5e0008e92862b0004584431380024fd2183c00115010c160008b8885f700045ab42f980023a4202ec00100b9003e000800e85ef000474042f580023d7216fc00109e50b760008b8685a7000474542cf800221d2162c00116c90b0e0008c5285830004a0542bf8002481a158c001190d0abe00091f6855b00048c742a980021f6214cc0010fb50a260008ca684e3000461b42638002286212cc0011609095e0008c0284a3000450e424f80022eba125c001168d09260008c7484730004649423780022dc2118c001194108be0008bc0844b000461f421d800231fa107c001197d082e0008cc6840b00045f24201800231320fcc001188907060008416833f00045c1419780022c520c2c0011935042e000875481e32f5c2cc8bda812301a4599848b07e21334267807f869600c2036c0010fbd01163568091008a1a1c66a4045881e0854356833b008a1e6c14092cb07de1f940368148808b103c6cf8001030a02443ec840f042a1ab41a68375077e03c4223804502163a746c883991dd2065cb2c93f9145a01fcb6541979dd23a746f196cb0a16281a078c2db066603c479d410b8676022c22380452ce63d3c6c8810b071d061600080910fb2103c35687751b3e0efc0c2831f0c9e2e4437d41858002367c3ec8f431e960942048c40f105a5b3c3628797042a26fc0c282ad16de02442878224830b395c0cb40918d8a1e5c356809100da04f20c0c001185905ae0008c208277000462440fb940649f497f40f7851e2cea077c22f1d1d03962e8873f0eba16741b296ba81bb1d742ce873281af00048cd40a78002148c626409b8002060204cc001150d01e60008c1280a308dc3da404b80023c8a019c0010fb6067a011cc15174210745eb4019864605aa005c7590a7e16746a34001801617b4000400b803203bc17a4001a54200cc01180190002002c5818ae5082603ea019c019000200cc57c4023814e006601196ad00f203bc01192a100961abc02896ad00322e1400c85ed16e901463a18d770b9a14ec3ac8a4f004222c428b80c508b6451a025c0232d5a026a011d2a1004603bc025809b000200cc3ca8c0717ee307c5ec8d270bb235dc3a187770a3a14dc60c80990c7a158407b82bf1162308c59d8d1920923d7a025c0232542026c209808b0066307c8a1803317ee0f343d9804b00a1026e019800b16ed008e07280d70046070407792a1081a5c6c005809b170a514c06e409b911e17b4608809b181d039606b80230382338495087bb00161034bb0971b003a10ac11880fb163d035e95080e501ae002c5b68b810eb2081206bc0e501ad04e63ad8d1481cb4a84072813917ce104c07d8be282734a8407280ef0272305420980fb182104e695080e5038204e42f7801c82731254a298c47218630e206ec0010fba037407d83ba81cb039495041058646083a072c1c101de17b460880190136303c3d98b7480f3002c5c0402383821a9c950813b01ca061403c8023020a1ecc09c8ece80f304ec0c287b301ca4a840e086a700f20804bfc8c35186604e4618418583824a8409d81851a0101e6203807881cb0704950813b030a039468087b30046026c5684023975a008c5f140e59a02022c19e9093080e5c5c3b6803303f2038c072845483f3101c19e97170116424c83c86cb000200cc0ba823908a906163dd8ce1030a07e46b3841301f6) (ReplayFast.packedGroup 6 0x41c5c0873f203e5294092c5f31a0104469168356820f03dc1ab874b020a099c916901a820b0d5c1fd8b03075a0d9207bc357048a0fdc80e40e992de4fc404d40cd828e09b2047d36b173d01b62968acb20d24fca035c5d119bd006e2f992a10036176c125401b80360aa403580e102e201b478c834308621314b3085ef14fa0334074808f29fe0bf472f8f591fce40ec79c814d06210386b2185e5005e07ac066406d996a071a035d2a100d61064125801b168a02dc39f89310fce4bf459b80eb15c6355c82f83f3001a2c7a035c24b2dee2d2458f8b3d0e9617a459d94a502d9006e00d96f700722d24027824b163e05c400d905315c6417c48f90492f5a05b200dc039009e106412580b712621f9c0358b1f1cca417c00d83f315c6099c1e9800e80d7092c34b94370baa03da01cc06d03f20c8cb8481f90bce01ac01c8b3705f2007459d824b01c210cc036941d272e0c8c0279135284a2cf428d9273250237444698597025e18143e6839105d501fe1a4807e80db179c0fc85f3003a01b40358039001e041407084191ba201ac2f981bd0072013c3758e7d25ca1f340888ef7164e0474675410580d600e4036840903b6064c59d824b166e05749768b3e80db01ac01c800f009e01b459e81051f76146c59b410580d600e4007806d007217cc73e8f2d00861f34285810700bd01b67e78ce510e20afa01cc1f900da049401c804f06460d7c00c83830e7e3cacb5d89251252233c3f48d2b0bda0412092c06b00da0e5c2f382fa8233142c297852b1c7a0bfa072c2e5212e57c2070c6d1004a01b43e8407582ea52e40bc8031004a01d2035c06d00d6046402785ed0b5a0b2401285e70be61b44536979726f610641e180e100864e5c66d941d026a509479c8ab9203e0672070c3c30b5a0b24037801d01c206041ab832500f10386161873f2d7603844928c09174a2de44338da081c31cfcb5d8925123e449407280e105dd03965d080e517450386467873f0ebe08a4682901680d7046402785ed0b5a0b24035822300860c0c79593ab01c204941e194a315dd04660278119004a24bc2f685ad059217ccbcb84330e6201ac0828223003a010c1818f2b1b0a2bba08cc33d0bda013c16496cf0806590495981f7023244745dc801d2db21b4453682c304264f14b41963b211a554cb518e028427013cb678025067a100c0fb8bb9104a08d41098e17207d00263968008818b1d0c06241d38ba2074a0e2c5cd03890a6625f8298856702041b140bf880602fa024c08b00910216b2f8084805b1ddc01641778f2e05da0c7c437031d0a663558caa8447009418341f980da0e5a0c1c5d107ee0b320a2c3432f1a05f49ca83ba8267601c9b541138eba35dc45e88d32232180c0d2900c809f0cfc00e85e9183a17cc61481f90e92013c62394a5181d013e29d8c290be604cc0fc8749188e41b40278bab1f0a30ec498811320b22d0a099c33f02660fcc00e8be1028a0f4c60e414583f20e8c1cf8c4682670e8c0c1815d067e07e461485db0e920a643d38017123e0dec5f08133003a0a641d381f918521d2420482e7028a088a099d39520920e8481e944506920c3c21a93950f36453c61d86cf21a6241c2f7806704c20acc32a97ef02665f921bdc33f0519060e0fc8c290bb60dec1d083a305322f840c18f18874f102405243a38be60e821bdc1f91852176c3a4837b18390e8619f801c86f75e543d341458bde06f4aeb829902890cfe0fc8c29067e2f841d083a318390cfe1d38b43067e303c61481f90e9217b462385e1183a14ec027870518761d941bd43a7874230740fc8f8512624d64623833f0b150e86909833f867e30a42cc81f9188e0e8460e8f85117a4bdc5d581bd17c20e8e0b1863f0d3a30ca1d0c33f0bce311a19fcc290b3214e40fc85db0e921eec48d8763294a4a94135906f183a22fc28b8571034a4ccc35286a316024b7419f439f8baa14ec95d8c42873b05f42454399a72a23c41af4397804a440a1cac53f24a90e4e3ac876318210e4602d850b1c29067676d8f3716aa067402d8f0a871f4fa409d4195aa360652074c0cd01d229f218cc16f0f450ad6364879b1082063c18d86ef165107661618fe6810b5b9c0428171288a10d459986c9050e0c3c3cd85f3070a434c065890700ce17bc37887af063257c415a847d2b3a0f040ec800281b7036c70342219c8a08841ac8e3f1f120b447d2438d9882419c61c433f97fe095c4be8c04862b01e423b8180832f0cfc102405d862a01740cb438380da010a1c0c7750c590dfe18b92a086f722745d5405d86f601721bec6a30bba2b6a092c06d020a167400c40bf85021e6c28e8125042a02fa1bdc3150bae2c4a16ec2dd0bae17745c94111822240d21b9c967140504f63cb808b0ee226fc542813c86db096457a8af925da2bf21b1c24516ed076681b81d8864f06346cf42d996724e545d042cd83ca4e7a165c7410c72136a14fc709261d08ce16c893107ee4f748ae905c828b02941af82e70646010c795814506c64eaa037c06b00de0b1c60f406f84662e0436b813b00d61024036830122523004190801b124e1d2c14f8b450d761a5c1808dbb190a0b2c1668f9d1cbe546c85c806e8643175c0b98c1e853f1024864916b2e122eb420c8d01264a175c1e98c1e846704ec035964102ba0c0489496d9183e)) (q (ReplayFast.packedGroup 6 0x1faa009c0010812004c041841922d658d48c381fd0cf1020e0098409000219a4a6689310fce392497e8173182d004e000866904ce1024009806fa99a24c43f396bb02e6057a009c409083245acb1a8a988003000401c82008003099c12b840904ce0844163806f0d32000411c84b70026106404182d305d9020e3208288802708e43ac8745081245acb1a9053003a08bc0ae83ad0852030449e8753043a18d431d9373002500062048267058e01bc000916b2c6a414c00e815d068e24d449888df21f6517c2e08641030900062048267058e01bc20c94050002173c0c240018d7210241338211058e01bc3ac841921aa24d446f97e3114a1a6428d82ed0c9600e432480010502138404180c92cc2043c0b5815d093d032635c875921aa24cc46788670c961d141e6829107fe220c01c96f904960944127832d019206d2041c4190d72102414882c92b9e5e7c00e83c32772077c73982510c2101be01c820b0462092461586b9096e173c34c851b251a08ec60888a511be2364a2f97e3014218d4180806f0f16020c27682df05e64c82108c19f170200e41338409042205cc16e8f81123e4124a668b84842300e4204841922d658d400e8b8508522d9a0b0c2671809057e13382c2816f0d0c9be84190812573c3dd80b7050259849ac801c8283092c9b8813a81fb022c0a080fc825b1cfc3a28236824310140064083a69e0af485c8082812b111c222839b079d02260e88856810f3d6477b81a5202500561af891304b2080435c8015033e026c44e82250ec21ef449a91bf1a2e09c200ac21106be244c10086b9002a089444e82b0802b0d7c4898201002a021c9d0834a810f188409d863b0456405200ac35f1226080420c910b126a23ac00a86250275005612c835f122608041288263083210bc102808702d61694885893110ee183435c89352eea09dc226808907b20f540b0815f066e005418a84bc81130d7c2d28079085e244c1008419221624cc467808921ba04ea043c60d0d72442c49a977511be09dc49887610d3602540b188c50242338c0448339066e23a47e497e1010e123c185812c8563244c100820508461b3c15883030f3205ac29d82b686071dd410082050846066c0b28537056e169403c8cad12664a6c09d42b7840a08040b580bd2ed90ac66c88048842300741af891304021ae42f7812900f20ac411287bd1266233cb6e813a811318ec1c74007803a017c00382b706c208440f98088842307cc218801b033a1a5c20c83bb00860c0c57794ab12621f9c1b885e104224a7a1b8c19d00860eec2aa828f29364a7a044c19d0112010a1b0c2b7000e017c20c801d086a10ec5f38b9b17b6176c661435797b625f45eb42b7800e007415b84350409001e02f801d000e00cc21d83cd01310ade0f9835e800f106400e805f056e0d5c35c800706c22bbca5589310fce1a5ca1c8afa86c30d5c20c843b06e637721abc419282e10ec58397a317610ade02f8357160e007402f8357083207cc1dd843b06c20adc19a8bb086c33ebc2ed833517850d5e35c8419000e017c00e8afb0d2e10643248043033a10ec57794ab05f724c43f3943885b31d24501929526fd04e61d5813880d305f43cc806905f109ae09a91468267103c19d821506e1047e19687131995043e0f98398820f047c4874105806a00ba036c63500d903de0878d1f020a03dc08341058bda0412087c5e7020b043c1e985e907a641d45c08d0106ae2eb4457842917c630ac099837305f604120f0c3f306c1043e81583d30f3234041ab866909920ecc6bb82a90bb617a483a900f03f209ac00f88cf0a2e46dc31a83c1064604bc1c8901b0d26026c99981e102fa1784214810f16c20b621e9cd0106ae347c074d02b254d013e074804e819b033402743cfac3a013a036c06d009d0386070804e80731b5c01c41458dae05121ccc6d7073100ce36b8032810b021402742b5856a013a00cc6d7003104ae095804e805f00bc027435f8dae0d7a022c045009d0f2e394804e8793119c027417b82f6013a173c6d705cd0036006804e80031b5c00040cf819e013a0b3c167009d0f06395804e877f0f7402740a58dae02921dec61b009d0eee36b83ba809b013402743b9904e013a121c243009d0ede53e804e876b0ee402743a990d6013a1d3d5c7009d0e8e36b8e7c8743357c02742998532013a1cfcc7b009d0e46639804e870b5f1c02743838dae333a1bdcb51009d0d8e4b7804e86932aac027433fa5c2013a199d22f009d0ca6199804e85b70b6c02743258ad2013a191d139009d0c6e1c2804e86235cc40274307a7e2013a17fc9f7009d0bf64dd804e85f726dc02742f992a6013a0f7c1ef009d0bbe7a5804e85d7466402742e5a3de013a166d179009d0afe328804e8557193c027426d8636013a11ac6f7009d08a6379804e84471bbc02742138dda013a0fcc6c7009d07c6362804e839b1ab402741bd8d56013a0cec6d7064505b636b8328829b1b5c32a41478a66013a09ac52d009d04be37d804e824b1c0c02741118a32117c26f410786ae0aac083901f0ba20734092410785560d5c83a901f03e222f40838b811b2e2d9a083c5d10a7e1e343a59313123e449447e866f03ca52645d640f781ee0d5c155810717022d9c39f8111203604bc83a901f0ba2365c45e87e704ce4ca4572412f86ae) (q (ReplayFast.packedGroup 6 0x95c5fd87470d2e1ae400f95cf113a0fcc4c58bfc80c305c404882c7086a0e0ca25804280bb095c0198a12803f095c5ea8c010e7e007c211801d00b62fe4211801d04ae52946c1405b8bde2fd200fc25717aa08cc02e8bf525420dcc02d899f13362e043ac938d003e4ab42d081b880b7095c2ed805b0b4a30043ac8273254e315202ec76304ae1f044998937116a22fc3f487490a72011c950859912fa176c83792cd22fa06e4600405b973e2f543d08c0080a700745038135077d00de154801d026a0be425f83bf07ce2b22018c031001a0c4c2d8817100360f0c07b942f055239047f38173006e3f5402982c30626006c7c682d1008606741b14053a16e515c0218f7500a60a4c1da81bd00b900de7f382c305ae0b547058f8d2e9a010a019cb731cde095a018c031001a0c4c01981b7006e600c04b83ec806f070c019c00d0552069c18980330b620f0c07b80368067003415480310626546c0ca815d02fa57ac7cc804300a600cc1728a3f06d9014e17b80188063003418995cf078603dc01881a7055200de28597ea806751ac09240318626573c07b83c32dce00340d382a92b163f8c7f385f70a163f72006c31300720034018817102f200cc0db80e72e2e059c287851103da1ce403f872108b100ce1898039006205d40198397050e063c11180b680670034189803102e22564ada8033006e03da019c00d062600c40b8980500662b8c0068313006205c44ac81a70bce2b9457c82590ba203bca5e82208067003401885e7006500de219809d0bda0402019c187062605c44ac98050066069c074803705ea3e9201bc29705260b446ec94bd1bbd00ce6e382971c6900c6189942f2d024e6c00685f32b6a08fc10c980501ee0f0c0ed81a701d200c40cf8259006600dca8d958b0bda0a5201bc01d006e0a4c02d4037803a020c71681a91d8d00ce0a7822d06b6564c521829705a2377a018c00d03b6069c2f3894d006252a45c0403183b60feca548b02801b0c4c0068171032500360c9801d062600e401281f10bce00cc3e8800d2b9e059c1e180f7056a01841618f351fa6069476c400d862600cca5c8025007207c43e8801d034e17b401883c301ee01d488e824702b200340298364806317b40bc8175297200c4012803903e21f441a195e3208e00dc03984c71e9e53fc038407382ea05e401c81f1270a04dc03984a1033204d405a407180e2024a074cb1f04960fec57140378a0a00dc2418279074100ce189843301ee0f0c1f381790072069c0f893f7059e066463197ea803300e4324800300660294807801881b703f4aa840cf855204ba064c07916ba3032060d5b5027d02fe33487a48157080460a8c050c26312a054c2fd0a1e0b32038c229050e1dc44b884a504ca18bc03884d481073c144ac8efa80f7058c29f875d066a07d408e841b26ce219445e838880cf19a43d3405b9e0e3b440d48e3480ab0afc1558064806b0fdc1594013924a4fea006c213019d000e00084090502000c01c95e3039a00d40fb80ab005d000e0009643003a5b641408409216659046e8800d00ce570c00180b3030e015410a82bb0106087ca8d40038502102400090b31ba2590c03395c3069a0a441e6800d03e6005c1fe88830ffe22044088003003a5904679807b00b6004c01a80f32b9e05b203dc0170086036c6e681151b9d019e00084092c8659040bc96d90681004e79080a901fd00360008281081237443cd81cd001a346c18d400d88120004140964102f25b64b2190b3011637443cd800d2c8a083405f84570721003620480011ba21e6cae782fd03ee019a001c0012c8205e41408409216637440069645006a07dc018800305b607cc268848d09025c7cb87807a800700046e88409001a07dc14084d10f36343c02a8269278a568c15d846d063607cc001400d89a20004b21801d2c8205e4b6c828108123744ae780bf137e4e14099800d030e546c02a82bb0026020e0f982c31359004e3cd831a801b0004b208179017e10242468409000259040bc80bf09a25b64b218281216637443cd81491eae115c00681f30746135a006c2810f360734006817b09ad000600982810812578c1e180f7000207341338dd1010602de3cd82cf29720c6a041c2c703b101be042801a80270b1c133806f0276004c1a1926702ba30044ff8c1e8027004c163806f027603a460f406f84ce01bc12b806f00261d6400084090106573c042801d06a64924163816a81070004121806f00261d64163826708120a041a1947924ce10640ae816b096e0b0c3a9406f80261d64000840900de4db448f9049010602dc12140838e864db449288cf124e2294351879b05fa0b6cae784b5014203dc3c187850c6a0f2c28b84e30ab21392037c2c704ce004c3ac92a717ed004e100866902c20b1c6258c231c92175c48f912508ba0d0c933815d2361000601c8013000201bcbc640018072004c6118267000219a401c8013010605746028e490bae247c89291b0810700e4009926700df0d0c6804013800219a434b82670d72004c041806f083245ac8c39053003a05742148bb3177a175c3f5406f881201bc041c03908120a041a196612b9e23c460083212f1a05743188c1e80df300419093251759004e20480010cd201bc009979f003a1024ae78419230e2f24829815d230e1ae4000869702be) (ReplayFast.packedGroup 6 0x307c00a8027124e02f47c040278032017475a8b770676308c60f80150d7200a434b88df004e3524ae440278032307c00d80150d2e103c60c97fd134a0f1c0138d1880bb017400a80190bce1d243cb8029003617cc511801d15f23224030405d8032179c02e806b83e60b9a02ec0290032179c59d827b0032006c60c860b0d6602cc59d86bb002a1d2434b878d182e02f45018927124a19d445a84b500ba145c27c845b2d62271202ec0151406249c46f801916761aec34b97fd0db500a600c8bd90bce00a400a835717cd00a60d18019a542006c00a8029003a0174075817100324e5404f90d3120e1b541439773061e10d425f814d04c2354c00481190bde039202ec029003a01d400a807f0be62f9ca5282e2805300542e88075005219ac35c805d00f62f9c48f912511fa09fa02ec0290d6e1ae400a80390032310444e8d00805300542e8802900ba006401c864900d6066c00d879b14460a1c34b8f592b6a0304041925f054e03dc7f3408382ba061c0c487eb1bae2c1a035d3952b9e06247ac405d80f6247c824819b00ea017415c8be680bb01d401480150ba201ec49487e90c0617b40784029802a174403a801b09a21a5c0ee81df0106145c29085fd005227244e6807b00fe249c492891f11be22d4892904900d62f9c29d904d00ba15842b184b908b600f457980851026094c1a681f30135021644987f308ca0c2432286dc807b02cc01e817680d7174431881a100d5020e0418029802a0064143803900ba3e140ae81a11262497c0358028810701d403d89290fd2489c5f1407f8e92005203dca03002901d603a85f303360f342dc80150d2e192403f809b017a0d340418a0300f6249c48f8929160e029c42791250fd209dc2f78c1505b2498ca71886318c901fe2dc80bd00fe020e03a85f3185e0054a4d820280ff01d403d8015140624a43f48925116a1d2400d86b3016617cc2f78c152d6241bc22d84ae80f70054501891f20921d2403a949b20da4164035863107a217bc0648ba102522ce203ac015003a058c02e92a080c32e8c0f989128037018400d8075002a305c50180010a3624a43f4906f138901d60308001002a4a842f6851b09d24a02039c0f7038d01c65f388550039018695080150d2e00042ef943712521fa400d851b00c2192400089650a361a5c2ef943712521fa448f904910e2181461185ef0a164c04bfb801c80c321c48378c068037005400d80610072192461785e1028a30545d880fb0519018600d85e7002a30bc50189290fd22494467892711be22943a480010a362f9c5128a210c92012c3c68c4b1aee139c30385e10a3e30542d680ab0a720b643ae885b1b6a097432581ff02861fba00dc5e10002012c00a936d12521fa448f9049124e237c45286b92f5a1ef48a78c0913ce27ac3b28c0d0a36517cbf185ff0c0a2e8431a825b0b46167c28f941b1a7a450200ac0610216179c03087bb0072006c0f98099002a1acc3b882050f2e04ec0b585f30da217b46bb85ad003a2a1491d406180e2018403c40718276060410087592f6224cc46791b70f6218d49b9822480c3080403089e10275018609d864104e100662e8801880bf0d742e88c391462247c8928be720fe35d400e8b851896060c2f78c1480b7058c2e881d104a900fe8a78224803708042f380010bda06040b5803f00f1000612b801b0002017a00dc01b180900ce2e8873f0306167403d80ad27ce216c30185ff091e007e12e8366800300045ea805b17ee058c0198035003e2fe4161808880b7006c2f38c048067006c602808b00b61ce40198b9f0bce006c602801f03e6244c59b8bfb180219040008bd517ee27a4051835480bb1a5c31f4033803e006c602837500662fdc5a58bf501f62fe202dc01b180a20b40008d0280672e7c3a4801b180a00045ea908300b5007e00d8c0500022f542f38bf917ee0b0c0198b3710e6247c00f4033803630142f382c317ee00045ea8bf90f2e078c57a82fd096a455c4658929003f5f545fd40018036007c60280330bce5cac1618b7317f20004600805d03ca016e2f68bf4803f2fe400f8033803630142f38bf6803f2cdc00f800315e9007e3528033003e10945cf40338d4a174400f803326521cfc60040338ba2247c8928925117e219c00d8c05004a2e7c600875f1b2e2fd4019901b16e64cc41c381fa8067022c202833d054a038a00fc5d100360dd460285ed18022fd439f80dd251d006e12b801b003a01c400f8bf917e62cdc17d9358803f007c03880332c1a2274030891f20922fa2019c7bb055201c402d801f04ae04140198073123e412400d808f003901ce5f980be80e3000c00f405d80664c4c9228ae68037016c3dd801f010a01742188243003624c43f3805b003e02143dd82a900c20484070406184ae19a4030401b803e0174218841900b6021400d8f5f22262eca030c2570066355c57a405d84ae007c0b89053267a00cc02d808500361b045b98bf30bde1d2c4bf8bf480b7007c02d805d0f761924030405b84ae1ae402d84192f9a2fda02dc01f00ba05c412b87490d2e1ae4829933d00664a743b1805a80bb0074039807504ae1d2434b805d173e0784b17405d84ae1d2400f834300e25e34686805c80eb007c1478073803a095c35c8bf700e62e7c0388d0d2f9901ce12b8bfb0e8e0074161855080e3)))) (q (q (ReplayFast.packedGroup 6 0x1845eb8035063a134c59c40a3847a023a014c085013e17441564005800a00a204fc0051d9901c6002807080bf001402f409d800a033a029c00500a500de0028036812b001404a4097800a065a049c00507190246002836a811f0014611408b800a029a011c0050045022600280d6810b00140574083800a359a03fc005021901ee002816480eb00141ae406d800a1232035c005063d019e002863280c30014590405d800a117202dc0051ab5014600282c0809b00141544049800a3102023c005088501160028444807b0014223403b800a312a01cc0050be900d60028c14806700141004031800a2e12013c005160d0096b7380030061006e0c683108027177449092fc802317741f0400d82d600445f7800317b100162f380052542004c012856b001a000c00d85ad0be6007401380bd040a04ec0b1811321f6538a013c00506ed00960028026802717cc006800504b2004c2f68007000a0dd409d87431aee4a842f3816b04c6094405e80790eba037448c87850756131c08b8395270644f467488bf11aa489a009c01d254200142f3816b017a08140b18d6d19b2067c46388cd21f6233c862813b002616b403c801b0225004e09d87431aee08142f3816b0026092c9a9937907e6047a009c13b0f2e10f4024858902720892006c5f3000a093c00285e702d600740068005000e04ec3af8013009a03dc01288c1273a009e2f68078804b246468a4013800a04ec6bb8001242a09c2006c099000b4a842f685f3003a003429d84e9000e16b400280030bb61d240098a8d004a33fc5f140258e9252a43ae88711f0a22f4469891125ee011c2ff89af19d1004e00e8003000e179c3cb801b015221c47c280270002044c09a803d17ae2ce422d887311620312006c5ad000a000c2f385db180e307c69385f30036007408987e7256e3062002c005006600942f685f3003a179c0068c07183e004c45f88cf25fe5c0cb3b8ba3022e0eac595400d8066001c2f68005100a00040268669037a14ec27485db002622d42b0845b04d5001601985ed000e0fcc006804d000200d42f385db0f1a301c60f875d000a306201ac007006600340268871000100ce2f685ad0be600742f3879700661dc400d84e9006a0fcc0068d49071e26fc045882d2952317c72b8d30806b00742ed8039180e307c01a93fa806717b42f9801d0bce00cc69380398bb6004c02d88bf17ae2f8c9ce803a806717b400385e70be600745468d49071e14ec3ae80ad295221c47c2925d03be077445e88d3122209749ce804720de00cc4d5931e801b0fcc00640358fce044a014c447088a0704028821b1e81005627b8014803f19ec341812e803710fc00e8375087a10cc2f384190036009c950801f005200d40b58b771676589434e8c18806b00d403c819f04be092a01ac03503a500a6157820517b22db45eb812d0ba2079429f875d01ba019c14f891910760d3c3c2401f800e179c219843f087a0dd401392a100361dc40f88797083200a400f820517b22bcc5eb873f0ba200e200fc5e7004e0074022805d00f20964125801f0e8209c200fc27706ea098c128801d02c61dc43cb886d0a6e0d3400381f10bce007c16181bd027a0fcc6ac90631096243c331806d0b4d007e3ae887311a2243c2ff86030f0a169c24d801e80bb0dd40f1873f0ba22bdc06e8929063101163b8879710da14dc19d85e702d62be4603873f0eba327c45e89110ade15c43c285a708de045c1d5863506de154c1d2403383c6256c4ab803315ed00ee1028bd915e62f5c3a48039a6521d746bd8928805321b40458007039a103c0228a85017a337401d871f07564e441e48f45007200a492e8204807305ac60d9067183100a62d6801d02c63c52013c01d0276307c5a28be318561744439891f256e30d200dc4e9254100665d68ba10b3a2e9200ac4d7000100464a6816a8013235c0b54007802a006c0088039004e00a400384c302e60e743a483f3083210d450980a4800f00440138029000e05c401c80190036005434b8c2315f21ae402e8ba30eca25345bb874b20be4a5c49382f1237e027cbb9830f1832345c93a8c1b0c6a1b3c00440078336001cb7b405d8022006401380292cbe01aa014c1f3003a004401c801b002a00a4261943f02e60e743a483f30832284c60a805d176203ec617405d802200e400d8029002a1d240b983f309860e7420c8a13028900a6014801d004e004401c8019002a308c57c8b7705ce417c493891f237e41243888ba3113a306c68b8c188053007401380110072006400a828f18462be43a486b900522e8c5e492c50e225ef40ba8179126a01740f98061133a3062030c011051e009c00c82e70c6a031c70b405d803a004401c8019051e308c00a802917461c4449b882b126622fc433893511be2f243a4932505ea4b140ae87650d72009c57c89ef13e61a5c60381510a7206c42bb85710366052c24880d303ce468c41a81cb06120e2c8218fc880530064008828f080a009cae7806a804f000c008c0270bd200540088029003a108c1b992a080230174680805d0036009c625801125ba592c28b845b00c22d2435d830d1871018600d802700221e64511401180ba30bc0308027002a029c04d836b0b4a004431997dc80c30174324402780ba006461186b90052005434b8c1f004e0fdcae440278032) (q (ReplayFast.packedGroup 6 0x1c008800f07e64a841728323026a09bc188830700163ce4058802b06d1004600280112541003e00380910eb20014950800f0cbe1a8c3de800112660c8c09a88cf0c6a1e042cb801b1e71003e00292a1001e00460ed92ac801f001c00f800525421cfc3d2891f20924e3420c8925119e5eac00886350b4e004c59c83250bc22cfc000800f167617bc0dd8849003a042422d815d00fe0d0c240802d0171004e003873f0f4a249446786350b4e247c824938d0832572435e97ab0026007403780cb059a026c01c85ef0045004e00387590e7e1e9449288cf0c6a1e042cb85a7123e41249c68927114a572435e97ab0336153c64a8013000206f4172826b050609b4081808317ae049c0ad40138c6a1e042cb8f39000e177431a87810b5616a439f8517046a004cb66804303be5fcc00b89cc8023001c00f800525421cfc3d2891f20924e3420c8925117e572435e97ab0eb20c8c00085dd003200740438117004200442cb807c8023001c002873f25421e9448f90490a9e0c8c000938d0832249446795c90d7a07e44b1837d0022068428b8849013a00cc07b80af1d0500ce003812b17be5d7460d4021800e07e45a0807f26e60e0459c846f0a790066003800525420c8c00085dd0e7e1e9448f9049271a106449288cf124e2294bd5875900320c04092833f0a2e348c00980112d9a25d406f89950b525fca00cc007000a5eac037832300021cfc3d2891f20924e34ae486bd006600645ef9373283617a40428241004500660038005254200cc065859301225eac39f87a5123e41249c6801f004201bc04d834d064600042ee89290fd224944678927109e2294ae486bd0cd619b43ac83af00722bbc4d78ba910c60a6c9b9828b00460064088820710b60df44ca87ee80730a8409485e9181a529460d4033800e4a8400280912f561cfc3d2891f20924e3400f802100de026c19180010832249c42795c90d7a19b45f6833b219e2b8c5a08b39053a1dd41d3859d014242c4a63959d1b120042010c007064600040fc800306520e1420782a302120e7c2f780610145007e002873f0f4a249446783ab05d1005e4d983791411002600385a70b3a18d42ff8517024900169508009000a17bc18b4005809600140b5400b800e013a002c007000a012c005804f0585002e003813b00661d6400e80051b76089c102800306c6096400086a7096e09d41258073113a09c405a863904490026002819f0096002400e8033254200e4005857d0afe160409d8d6f049e007c000801704e1007e00381f905ca0c8c09a84bf0532384c1378515049a1c9a00bc60b006604ec3ac816b08e612dc34f82050006383412c842f04ea092a005d2a10016001c0a380171e71002e0038009009600e4950800b0b1e36dc14c83052075002e004800b003a4a84ba2850b1e71002e0048005033e012c0054017800e07e403b814701e6039c076903105ca3e4c6c480008017001c8468fe31d4e0d6400b818d20760c44161400980d2001c025856b001200041728323026a12fc137800b003e11bc025816b00660714950401f800e07e402d8515012e01ac0618f3d2cc1002e003804b0ad6002400084bf026a00cc3b1816b199a14fc460856f08de016c1924009809600cc9508009009605ac0038033254248f446589370b9e320401f86c1049601bc0948088800b001c0258033000a00bc005801f0042022404b80cb025200f400082c300f205ac64086bd044900f600381bd026a02a2010c01f0016001401085ad06fe40447aa81cf03ae075478b80f51cb9008600392a100960014005802f06a200cc00f83930f8224c487d8933117e16b41a2837f014e14ec91e856f20220084000846f03ae011c28b8f30803f17bc005c007000a00bc019801d0096002c10280bd044d002e025816a800b001c005801d006600f402a81551a1e0d2c025832303b64a8405b89370fd2001428b82c30c090016003800b009600e401e80550666007401981551a1e0d2c0a781572b6a0f0400f839102760da404680050eee011202ac007289a4584092400b800e00f4191804b254205ac182803303b617bc03c800b027500f60038033254200f40f581e900aa09c4112813b059601a62f78078807b001c025816b00664a8400e806908323334465803d026a128c0008d0f1b020812034c01d009605ac950806900660d2c21593a1049501a60198ccd119601a499e80c11e2101a6003815d030e170405f403d807a053c00a403d800e07b48b080e705d60ee401c867b0b1a161c03d401582aa343c022803d06760c9c7a096af2c420052025c00703f2132402581bd00da0cac192404ba54201a40cf828f0132169409d804b0b4216b40554069800e00cc3c792a1069a0204148813b013617843ac80790b3a16b46da8539018a17a4127801d00d25d740a0804b1fed020612c8007039a0d3401982c70102081419883b1049609f450640c58eb21d141978107078903060b18204816f00cc9b580b6817f0c4400040b78066453c3e09359271a083c3b182c4816b4a8405a816f0ba219a43d1891f2092453c6188b7d114e2bfa05ac27104b2067c08d803e815f001c082406d800e1784188818b030e01b2056c00700d102ae026903a815312fc88f8f30814f176c2e68350814b001c183804a80c3025c9158061245a33e43a5824480c3) (ReplayFast.packedGroup 4 0x2444df808b05de085c03283a901250026007800903123aa478c8011002606fc00e4013800e08b472f819b035a15b40319013076e0252008cf19069a00341ba8ef72d96066c4d481ab01ce562c285901303da423400a807c8013003c00292a1001a0dd41a6840f002237cc1f9939f12521fa449288cf0e7e3d6406c80131dee002402c8f1880133bdc75481152d96203402b88190012048a009c007254200140068375069a103c008831100020fcc9cf891f224a002c0c8801303920072009c15d1b7e066c2e080db011e40ec2d28066802306340c58f591d523c64129880d232620640688ef70022210456b817f1cbd004600382e5064604d425f80b103de054c79c400f800e002c0fc8005254217442ee80a5011e000404584c9037a0c4419280d50121003602e800b801e0044005815d07e6064a005c007001e00440058019000a0fcc95085e9002e004c00081bd05ca0c8c09a801b001a35244df82ef0166040cb93401b8eb21cfc2e89322802f1d6400b93191a4d005e2f480168033001c1f9802f0049005e3ac873f1a4e00a49914013800e1d6400292a10e7e48c448f90490f7a1b042ee90550016003c1f985b10b8217a459d83bd1a91002e00880052542002c00085dd0d4609cc20c8007003a36fc0d780870a1603341048f388017))) (q (ReplayFast.packedGroup 3 0xd401880670b5a48c46da80408007002c0048003004e00341ba80050e7e4a84047809f265224a400880dd0069004600580090006009c002873f2542027c994891f224a023c2f7801111ba0002008c0070012000c3cd81bd05ca12fc1a480bb300a00dc029400f800e00243cd800b000a4a843ae875b006a01242f085ef090e023c14c922b00010026003800b03f2001495080090136004417283850c6a003c39f80012462249446785a7123e41fc89285dd00ea00d403885e1011d003e00292a10012002c2f4800e8023001c005800900ea0014950809b01220a8c1cf800f80be023a004c007001a002c00292a10012) (q (ReplayFast.packedGroup 2 0xb941bd8311064a0b84142844f02d203e2001c003000a4a8400485d1183d002600180052542307c01d800900024364915914f0f7a30f43608b4500163044a5287471869002e01d85ef224600744298bac8013001c191863506f604c461a4003801e002400580050e7e4a843c68003015a1784147800100a2) (ReplayFast.packedGroup 0 0x13400185e1000a4a8400085ad09d202aa000c00703f2177400081bd05fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35818 : (runProg 6 (evenMask 217) (s35818,get4 s35818 0) p35818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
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
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h64 h74 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u106 := (R u42 Z2136 42)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R Z7764 u110 110),(R u1 Z4 1)⟩,⟨Z864,(R (R (R Z4446 u32 32) u96 96) u114 114),Z864,Z864⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2476 u47 47),Z6901,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨Z175,Z3601,Z175,Z175⟩,⟨(R u117 Z1058 117),Z4703,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z1802 103),(R Z5802 u114 114),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2742 117),(R Z7107 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1182,(R (R Z5123 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z6126 u74 74),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2909,(R Z7303 u110 110),Z2909,Z2909⟩⟩,⟨⟨Z639,Z4224,Z639,Z639⟩,⟨Z1348,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1348,Z1348⟩,⟨(R u111 Z2222 111),(R Z6554 u110 110),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3073 u64 64),(R Z7562 u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3428,(R Z7811 u64 64),(R u65 Z26 65)⟩,⟨(R Z916 u114 114),(R (R Z4465 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1568,(R (R Z5630 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2613,Z6937,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3665,Z228,Z228⟩,⟨Z1103,Z4940,Z1103,Z1103⟩,⟨(R u68 Z1851 68),(R Z5835 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R (R Z7162 u64 64) u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z515,Z3874,Z515,Z515⟩,⟨(R Z1229 u96 96),Z5199,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2047,Z6238,Z2047,Z2047⟩,⟨(R u121 Z2932 121),(R Z7407 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z708,Z4268,Z708,Z708⟩,⟨Z1389,(R (R Z5434 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u42 Z2254 42),(R Z6638 u110 110),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3178,Z7633,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R Z4599 u114 114),Z966,Z966⟩,⟨(R Z1600 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2677,(R Z6991 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R Z307 u39 39),Z3722,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1125,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1125,Z1125⟩,⟨(R u117 Z1903 117),(R Z5867 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),(R Z7198 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4070 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1271 121),(R (R Z5242 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6362,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),Z7456,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,Z4354,Z739,Z739⟩,⟨(R Z1441 u96 96),(R Z5492 u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2319 u47 47),(R Z6710 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7681 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3568,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z4656 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z1726 42),(R Z5691 u112 112),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2722 53),(R Z7036 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3780,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1158,Z5053,Z1158,Z1158⟩,⟨Z1946,Z6050,Z1946,Z1946⟩,⟨Z2892,Z7259,Z2892,Z2892⟩⟩,⟨⟨Z613,Z4156,Z613,Z613⟩,⟨Z1311,Z5308,Z1311,Z1311⟩,⟨(R u42 Z2157 42),(R Z6478 u110 110),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z3010 57),Z7502,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4422 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1476,(R (R Z5517 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u111 (R u103 Z2438 103) 111),Z6823,(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩,⟨Z3317,Z7725,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3386,(R Z7783 u110 110),(R u1 Z12 1)⟩,⟨Z879,(R (R Z4451 u32 32) u96 96),Z879,Z879⟩,⟨(R u78 Z1534 78),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2507,Z6909,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z186 1),Z3611,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R Z4712 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,Z5810,Z1815,Z1815⟩,⟨(R u117 Z2747 117),(R Z7120 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3840,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,Z5130,Z1195,Z1195⟩,⟨(R u111 (R u103 Z2011 103) 111),(R Z6146 u74 74),(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R u57 Z2916 57),(R Z7342 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4244 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1364,(R Z5356 u112 112),Z1364,Z1364⟩,⟨(R u111 Z2228 111),Z6570,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3077 u64 64),(R Z7584 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3445,(R Z7826 u64 64),(R u65 Z30 65)⟩,⟨Z935,Z4480,Z935,Z935⟩,⟨Z1572,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1572,Z1572⟩,⟨Z2646,Z6944,Z2646,Z2646⟩⟩,⟨⟨(R Z254 u14 14),Z3689,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨(R u68 Z1859 68),(R Z5843 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2781 117),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨(R Z1233 u96 96),Z5214,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2055 u39 39),Z6294,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2936 121),Z7428,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z4310,Z716,Z716⟩,⟨Z1393,(R (R Z5438 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2259,Z6666,Z2259,Z2259⟩,⟨(R Z3182 u64 64),Z7647,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3505,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4608,Z970,Z970⟩,⟨(R Z1604 u96 96),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2681,Z7004,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z322 103),Z3738,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1129,(R Z4995 u112 112),Z1129,Z1129⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5923,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2836 117),Z7218,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4108,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1279 121),(R (R Z5246 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6386 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7463,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4369 u32 32) u96 96),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5501,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u111 Z2336 111),(R Z6730 u64 64),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3244,Z7691,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3581,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z4671 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5698,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2727 53),(R Z7053 u74 74),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,Z5080,Z1163,Z1163⟩,⟨Z1950,Z6074,Z1950,Z1950⟩,⟨Z2896,(R Z7264 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R Z620 u14 14),Z4184,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1335 u74 74),(R Z5321 u114 114),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u42 Z2162 42),Z6497,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u57 Z3014 57),Z7510,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4434 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1495,Z5557,Z1495,Z1495⟩,⟨(R u111 (R u103 Z2442 103) 111),Z6843,(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩,⟨Z3337,(R Z7737 u110 110),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R Z7790 u64 64),(R u1 Z16 1)⟩,⟨Z891,(R (R (R Z4457 u32 32) u96 96) u124 124),Z891,Z891⟩,⟨Z1544,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6916 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3635,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1076,Z4730,Z1076,Z1076⟩,⟨(R u4 Z1827 4),(R Z5818 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R (R Z7127 u64 64) u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3859,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1206 u32 32),(R Z5159 u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u111 (R u103 Z2021 103) 111),Z6174,(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u57 Z2921 57),(R Z7369 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4258,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1372,Z5389,Z1372,Z1372⟩,⟨(R u111 Z2234 111),(R Z6600 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,(R Z7836 u64 64),(R u65 Z34 65)⟩,⟨Z942,Z4494,Z942,Z942⟩,⟨Z1591,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1591,Z1591⟩,⟨Z2663,(R Z6958 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z269 78),Z3707,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1116,(R Z4976 u124 124),Z1116,Z1116⟩,⟨(R u68 Z1864 68),(R Z5852 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2788 117),Z7180,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z541,Z3882,Z541,Z541⟩,⟨(R u57 Z1242 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2062 103),Z6322,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2940 121),Z7434,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4318 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1404,(R (R Z5442 u32 32) u96 96),Z1404,Z1404⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6675 u110 110),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3205 u110 110),(R Z7656 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3534,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4615,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,Z7020,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z335 4),Z3758,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,Z5028,Z1135,Z1135⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7227,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4126,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1290,(R Z5282 u124 124),Z1290,Z1290⟩,⟨(R u42 Z2140 42),Z6418,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7479 u110 110),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z748,Z4374,Z748,Z748⟩,⟨Z1450,(R Z5507 u124 124),Z1450,Z1450⟩,⟨Z2351,Z6781,Z2351,Z2351⟩,⟨Z3259,Z7700,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3586,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z4682 u114 114) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1773,(R Z5702 u124 124),Z1773,Z1773⟩,⟨(R u53 Z2732 53),(R (R Z7078 u74 74) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3803,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1169,Z5101,Z1169,Z1169⟩,⟨Z1966,Z6094,Z1966,Z1966⟩,⟨Z2901,(R Z7283 u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z628 78),Z4200,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1339 u74 74),Z5338,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2212 u47 47),Z6514,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3038 121),Z7517,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4438 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,Z5582,Z1499,Z1499⟩,⟨(R u111 Z2446 111),(R Z6877 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3353,(R Z7747 u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,Z7801,(R u65 Z21 65)⟩,⟨Z911,(R (R Z4461 u32 32) u96 96),Z911,Z911⟩,⟨Z1553,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1553,Z1553⟩,⟨Z2576,(R Z6928 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),Z3644,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,Z4925,Z1093,Z1093⟩,⟨(R u4 Z1836 4),(R (R Z5825 u114 114) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2756 53),(R (R Z7133 u74 74) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨Z1215,(R Z5179 u114 114),Z1215,Z1215⟩,⟨Z2041,(R Z6218 u110 110),Z2041,Z2041⟩,⟨(R u57 Z2928 57),(R (R Z7394 u64 64) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4264 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1377,Z5414,Z1377,Z1377⟩,⟨(R u42 Z2243 42),(R Z6614 u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7619 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3477,(R Z7844 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,Z4510,Z956,Z956⟩,⟨Z1595,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1595,Z1595⟩,⟨Z2668,(R Z6978 u110 110),Z2668,Z2668⟩⟩,⟨⟨Z295,Z3713,Z295,Z295⟩,⟨Z1120,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1120,Z1120⟩,⟨(R u53 Z1888 53),(R (R Z5860 u114 114) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),Z7189,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z3886,Z546,Z546⟩,⟨(R u57 Z1254 57),(R (R Z5238 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6342,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2944 121),Z7447,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z735 111),Z4334,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R Z1419 u32 32),Z5479,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R Z6694 u110 110),Z2295,Z2295⟩,⟨(R Z3209 u110 110),Z7673,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3548,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),Z4630,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1706,(R Z5684 u124 124),Z1706,Z1706⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7026 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3763,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,(R Z5041 u112 112),Z1151,Z1151⟩,⟨Z1937,(R Z6030 u74 74),Z1937,Z1937⟩,⟨Z2878,(R Z7244 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4138 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1300,(R Z5289 u124 124),Z1300,Z1300⟩,⟨(R u42 Z2147 42),Z6442,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z3000 57),(R (R Z7485 u64 64) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z752,(R Z4398 u114 114),Z752,Z752⟩,⟨Z1471,(R (R Z5513 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u42 Z2359 42),Z6795,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7708 u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3593,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1036 53),Z4696,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1789,Z5794,Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R Z7090 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1178,(R (R Z5119 u32 32) u96 96),Z1178,Z1178⟩,⟨Z1973,(R Z6110 u74 74),Z1973,Z1973⟩,⟨Z2905,(R Z7292 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z633 78),Z4208,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1343,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1343,Z1343⟩,⟨(R u111 Z2216 111),Z6526,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3060,Z7526,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1509,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2467,(R Z6885 u74 74),Z2467,Z2467⟩,⟨Z3372,(R Z7755 u110 110),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R (R Z7765 u64 64) u110 110),(R u1 Z5 1)⟩,⟨Z873,(R (R (R Z4447 u32 32) u96 96) u114 114),Z873,Z873⟩,⟨Z1531,(R (R Z5596 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R Z2477 u47 47) u64 64),Z6902,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3602,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),Z4704,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z1803 103),(R Z5803 u114 114),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2743 117),(R Z7108 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1186,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1186,Z1186⟩,⟨(R u103 Z2007 103),(R Z6130 u74 74),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2910,(R Z7306 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z641,(R Z4228 u112 112),Z641,Z641⟩,⟨Z1349,(R (R Z5350 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2224,Z6562,Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z7577 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3430,(R (R Z7814 u64 64) u110 110),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4466 u32 32) u96 96),Z917,Z917⟩,⟨Z1569,(R (R Z5631 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2623,Z6938,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3671,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1104,Z4944,Z1104,Z1104⟩,⟨(R u68 Z1853 68),(R (R Z5838 u112 112) u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),(R (R Z7163 u74 74) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,Z3875,Z517,Z517⟩,⟨(R Z1230 u96 96),(R Z5202 u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2050,Z6262,Z2050,Z2050⟩,⟨(R u121 Z2933 121),Z7412,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,(R Z4290 u114 114),Z710,Z710⟩,⟨Z1390,(R (R Z5435 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u42 Z2255 42),Z6646,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3179 u64 64),Z7635,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨Z967,(R Z4600 u114 114),Z967,Z967⟩,⟨(R Z1601 u96 96),(R (R (R Z5647 u32 32) u96 96) u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2678,Z6995,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z316 103),Z3733,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1126,(R (R Z4989 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u117 Z1905 117),Z5868,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2833 117),Z7200,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4071 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1274 121),(R (R Z5243 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z6370,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7457 u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u111 Z740 111),Z4362,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5493 u112 112),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2320,(R Z6712 u64 64),Z2320,Z2320⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7683 u110 110),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3570,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z4660 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u42 Z1729 42),(R Z5693 u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2724 53),(R Z7037 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3782,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1160,(R (R Z5060 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1947,Z6054,Z1947,Z1947⟩,⟨Z2893,Z7260,Z2893,Z2893⟩⟩,⟨⟨Z615,Z4170,Z615,Z615⟩,⟨Z1313,Z5309,Z1313,Z1313⟩,⟨(R u42 Z2159 42),Z6486,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z3011 57),Z7504,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4423 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1484,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1484,Z1484⟩,⟨(R u111 Z2439 111),Z6824,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3319,(R Z7726 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,(R Z7786 u64 64),(R u1 Z13 1)⟩,⟨Z882,(R (R Z4452 u32 32) u96 96),Z882,Z882⟩,⟨Z1535,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6910,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z193 1),Z3613,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1067 117),Z4716,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z7122 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3841,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5131 u112 112),Z1198,Z1198⟩,⟨(R u111 (R u103 Z2012 103) 111),(R Z6150 u74 74),(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z2917 57),(R Z7352 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4246,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1366,Z5361,Z1366,Z1366⟩,⟨Z2230,Z6581,Z2230,Z2230⟩,⟨(R Z3078 u64 64),Z7586,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7829 u64 64) u110 110),(R u65 Z31 65)⟩,⟨Z938,Z4483,Z938,Z938⟩,⟨Z1573,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1573,Z1573⟩,⟨Z2649,(R Z6945 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u78 Z262 78),Z3691,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1113,Z4958,Z1113,Z1113⟩,⟨(R u68 Z1860 68),(R Z5845 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2782 117),(R (R Z7172 u64 64) u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,⟨(R Z1234 u96 96),(R Z5215 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u103 Z2057 103),Z6298,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2937 121),Z7429,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,Z4313,Z717,Z717⟩,⟨Z1394,(R (R Z5439 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2261,(R Z6670 u64 64),Z2261,Z2261⟩,⟨Z3183,(R Z7648 u110 110),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3527,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4612 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R Z7005 u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u103 Z327 103),Z3739,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1130,Z5000,Z1130,Z1130⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5954,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2843 117),Z7221,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4116,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z6394,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2953 57),(R Z7464 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z745,(R (R Z4370 u32 32) u96 96),Z745,Z745⟩,⟨(R (R Z1446 u96 96) u124 124),Z5504,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),(R Z6734 u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3246,(R Z7693 u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3582,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z4674 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5699 u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u53 Z2728 53),(R Z7068 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3789,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1164,(R Z5082 u114 114),Z1164,Z1164⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨Z2898,(R Z7277 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z621 u14 14),Z4192,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1336,(R Z5324 u124 124),Z1336,Z1336⟩,⟨Z2189,Z6501,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R Z7511 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4435 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1496,Z5558,Z1496,Z1496⟩,⟨(R u111 Z2443 111),(R Z6847 u64 64),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3341,(R Z7740 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R (R Z7793 u64 64) u110 110),(R u1 Z17 1)⟩,⟨Z892,(R (R (R Z4458 u32 32) u96 96) u124 124),Z892,Z892⟩,⟨(R u78 Z1545 78),(R (R Z5623 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6917,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3637,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1087,Z4731,Z1087,Z1087⟩,⟨(R u4 Z1828 4),(R Z5821 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z7129 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u42 Z456 42),Z3860,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1207 u32 32),(R Z5165 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 (R u103 Z2023 103) 111),Z6178,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R u57 Z2922 57),(R Z7387 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z4261 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1373,(R Z5390 u112 112),Z1373,Z1373⟩,⟨Z2235,Z6602,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7599,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3471,(R Z7838 u110 110),Z35⟩,⟨Z948,Z4496,Z948,Z948⟩,⟨Z1592,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1592,Z1592⟩,⟨Z2665,(R Z6970 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u78 Z274 78),Z3708,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1117,(R (R Z4979 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1865,(R Z5855 u114 114),Z1865,Z1865⟩,⟨(R u117 Z2789 117),Z7183,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z543,Z3883,Z543,Z543⟩,⟨(R u57 Z1244 57),Z5226,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2066 103),Z6326,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2941 121),Z7435,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4319 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1410,(R Z5451 u124 124),Z1410,Z1410⟩,⟨(R (R Z2292 u106 106) u124 124),Z6682,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3206,(R Z7659 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),(R Z5680 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z7021 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3759,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1136,(R Z5029 u112 112),Z1136,Z1136⟩,⟨Z1928,(R Z6014 u110 110),Z1928,Z1928⟩,⟨(R u117 Z2847 117),(R Z7237 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4127,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1291,Z5283,Z1291,Z1291⟩,⟨(R u42 Z2141 42),Z6426,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2979 121),Z7481,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u111 Z749 111),Z4375,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1453,Z5508,Z1453,Z1453⟩,⟨(R u42 Z2353 42),Z6787,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3292,(R Z7701 u110 110),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3587,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,(R Z4688 u114 114),Z1023,Z1023⟩,⟨Z1779,Z5704,Z1779,Z1779⟩,⟨(R u53 Z2735 53),(R Z7083 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3806,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1172,(R (R Z5102 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1969,(R Z6098 u64 64),Z1969,Z1969⟩,⟨Z2902,Z7285,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4202 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1340 u74 74),(R (R Z5340 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2213,(R Z6517 u110 110),Z2213,Z2213⟩,⟨(R u121 Z3039 121),(R Z7518 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z833,(R (R Z4439 u32 32) u96 96),Z833,Z833⟩,⟨Z1500,Z5583,Z1500,Z1500⟩,⟨(R u111 (R u103 Z2447 103) 111),(R (R Z6880 u64 64) u110 110),(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩,⟨Z3355,(R Z7750 u110 110),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3424,(R Z7807 u64 64),(R u65 Z22 65)⟩,⟨(R Z913 u114 114),(R (R Z4462 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1565,(R (R Z5627 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2581,(R Z6931 u64 64),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3647,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1098,Z4929,Z1098,Z1098⟩,⟨(R u4 Z1837 4),(R Z5826 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2757 53),(R (R Z7136 u64 64) u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨Z1218,Z5189,Z1218,Z1218⟩,⟨Z2044,Z6226,Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z7397 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,Z4265,Z705,Z705⟩,⟨Z1384,(R (R Z5418 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u42 Z2245 42),Z6622,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7626 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3486,(R (R Z7845 u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,Z4592,Z958,Z958⟩,⟨Z1596,(R (R Z5643 u32 32) u96 96),Z1596,Z1596⟩,⟨Z2671,(R Z6981 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z302,Z3716,Z302,Z302⟩,⟨Z1121,(R (R (R Z4985 u32 32) u96 96) u114 114),Z1121,Z1121⟩,⟨(R u53 Z1891 53),(R Z5862 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),Z7191,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3915,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1265 121),(R (R Z5239 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6348 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2945 121),Z7448,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z736,(R Z4346 u114 114),Z736,Z736⟩,⟨(R Z1420 u32 32),Z5480,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2304,(R (R Z6697 u64 64) u110 110),Z2304,Z2304⟩,⟨Z3211,(R Z7674 u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3550,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z989 4),Z4632,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨(R Z2717 u124 124),(R Z7027 u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3775,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1155,(R Z5042 u114 114),Z1155,Z1155⟩,⟨Z1939,Z6034,Z1939,Z1939⟩,⟨(R Z2880 u64 64),(R Z7247 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4139 u32 32) u96 96),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1302,Z5290,Z1302,Z1302⟩,⟨(R u42 Z2149 42),Z6462,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z3001 57),(R Z7488 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z758,Z4406,Z758,Z758⟩,⟨Z1472,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1472,Z1472⟩,⟨(R u42 Z2360 42),Z6801,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7717 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3594,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R Z4700 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1790 u39 39),Z5795,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2739 117),(R (R Z7091 u74 74) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1179,Z1179⟩,⟨(R Z1974 u110 110),(R Z6114 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2906,Z7293,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z634 78),Z4220,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1344,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1344,Z1344⟩,⟨Z2219,(R Z6529 u64 64),Z2219,Z2219⟩,⟨Z3061,(R Z7527 u110 110),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1518,Z1518⟩,⟨Z2469,(R Z6886 u74 74),Z2469,Z2469⟩,⟨Z3373,(R Z7758 u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R Z7768 u64 64),(R u1 Z6 1)⟩,⟨Z875,(R (R (R Z4448 u32 32) u96 96) u114 114),Z875,Z875⟩,⟨(R u78 Z1532 78),(R (R Z5597 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6906,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3603,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),Z4705,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1805,(R (R Z5804 u114 114) u124 124),Z1805,Z1805⟩,⟨(R u117 Z2744 117),(R (R Z7114 u74 74) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3837,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1189,(R (R Z5125 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z6138 u74 74),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨Z2911,Z7309,Z2911,Z2911⟩⟩,⟨⟨Z651,Z4236,Z651,Z651⟩,⟨Z1358,(R (R Z5351 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2225,(R Z6566 u64 64),Z2225,Z2225⟩,⟨(R Z3075 u64 64),Z7580,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3441,(R Z7817 u64 64),(R u65 Z28 65)⟩,⟨Z924,(R (R Z4467 u32 32) u96 96),Z924,Z924⟩,⟨Z1570,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z1570,Z1570⟩,⟨Z2634,Z6940,Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3675,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1105,(R Z4946 u114 114),Z1105,Z1105⟩,⟨(R u68 Z1854 68),(R (R Z5839 u112 112) u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),(R Z7165 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,⟨Z1231,(R (R Z5209 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2052 u39 39),(R Z6278 u110 110),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2934 121),Z7414,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4294,Z711,Z711⟩,⟨Z1391,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1391,Z1391⟩,⟨(R u42 Z2256 42),Z6654,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3180 u64 64),(R Z7639 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3500,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z968,Z4602,Z968,Z968⟩,⟨(R Z1602 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2679,(R Z6997 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u103 Z317 103),Z3735,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1127,(R (R Z4990 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z5871,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2834 117),(R Z7201 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4072 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6378,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),Z7459,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u111 Z741 111),Z4367,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5494 u114 114),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2321 u47 47),Z6717,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z7684 u64 64) u110 110),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3574,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4664 u112 112) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1735,(R Z5694 u114 114),Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R Z7038 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3783,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,(R (R Z5075 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1948,Z6058,Z1948,Z1948⟩,⟨Z2894,(R Z7261 u110 110),Z2894,Z2894⟩⟩,⟨⟨Z618,Z4174,Z618,Z618⟩,⟨Z1325,(R Z5310 u124 124),Z1325,Z1325⟩,⟨(R u42 Z2160 42),(R Z6492 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z3012 57),Z7507,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4424 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1485,(R (R Z5519 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u111 Z2440 111),(R Z6828 u64 64),(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3321,(R Z7728 u110 110),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,(R Z7787 u110 110),(R u1 Z14 1)⟩,⟨Z885,(R (R Z4454 u32 32) u96 96),Z885,Z885⟩,⟨(R u78 Z1536 78),(R (R Z5620 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6913 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3620,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),Z4719,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),(R Z5814 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),(R Z7123 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R Z5132 u114 114),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 (R u103 Z2014 103) 111),(R (R Z6154 u74 74) u110 110),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u57 Z2918 57),(R Z7361 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4248,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1368,Z5362,Z1368,Z1368⟩,⟨(R u111 Z2232 111),Z6594,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R Z7832 u64 64),(R u65 Z32 65)⟩,⟨Z940,Z4484,Z940,Z940⟩,⟨(R Z1578 u32 32),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2660,Z6948,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z263 78),Z3692,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1114,(R Z4963 u124 124),Z1114,Z1114⟩,⟨(R u68 Z1862 68),(R Z5849 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2783 117),Z7173,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,⟨Z1235,(R Z5219 u124 124),Z1235,Z1235⟩,⟨(R u103 Z2059 103),Z6314,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2938 121),(R Z7430 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z719,Z4314,Z719,Z719⟩,⟨Z1398,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1398,Z1398⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6673 u110 110),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3197,(R Z7651 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3530,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4613,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1672 1),(R (R Z5652 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2689,(R Z7008 u64 64),Z2689,Z2689⟩⟩,⟨⟨Z328,Z3741,Z328,Z328⟩,⟨Z1132,(R Z5023 u114 114),Z1132,Z1132⟩,⟨(R u117 Z1914 117),(R Z5958 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7223 u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4122,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1288,(R Z5251 u112 112),Z1288,Z1288⟩,⟨(R u42 Z2137 42),(R Z6398 u64 64),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7473 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4371 u32 32) u96 96),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1447,Z5505,Z1447,Z1447⟩,⟨(R u42 Z2349 42),(R (R Z6747 u64 64) u74 74),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u111 Z3247 111),(R Z7696 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3583,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z4676 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5700,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u53 Z2729 53),(R Z7071 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3800,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1165,Z5083,Z1165,Z1165⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨Z2899,(R Z7279 u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z626 78),Z4194,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1337 u74 74),(R (R Z5327 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,⟨(R u121 Z3036 121),Z7514,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4436 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1497,(R Z5563 u124 124),Z1497,Z1497⟩,⟨(R u111 (R u103 Z2444 103) 111),(R Z6862 u64 64),(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩,⟨Z3351,Z7743,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R Z7796 u64 64),(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z4459 u32 32) u96 96) u124 124),Z895,Z895⟩,⟨(R u78 Z1546 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3641,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,(R (R Z4908 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1831 4),(R Z5823 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R Z7131 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3861,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5176 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2026 103),Z6202,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2926 57),(R Z7388 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4262 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1374,(R Z5407 u114 114),Z1374,Z1374⟩,⟨Z2239,Z6606,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7601 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3472,(R (R Z7839 u64 64) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z952,Z4506,Z952,Z952⟩,⟨Z1593,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1593,Z1593⟩,⟨Z2666,Z6971,Z2666,Z2666⟩⟩,⟨⟨Z277,Z3710,Z277,Z277⟩,⟨Z1118,(R (R Z4982 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1871,(R Z5856 u114 114),Z1871,Z1871⟩,⟨Z2806,(R Z7184 u110 110),Z2806,Z2806⟩⟩,⟨⟨Z544,Z3884,Z544,Z544⟩,⟨(R u57 Z1248 57),Z5230,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u112 112),Z6330,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2942 121),(R Z7440 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z732,(R (R Z4320 u32 32) u96 96),Z732,Z732⟩,⟨(R Z1415 u32 32),Z5452,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6685 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3207 u110 110),(R Z7666 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3546,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),Z4619,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1700 65),(R Z5681 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u114 114) u124 124),Z7022,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3760,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1137,Z5034,Z1137,Z1137⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7239,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4128,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1294,Z5284,Z1294,Z1294⟩,⟨(R u42 Z2143 42),Z6430,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z7482 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u111 Z750 111),Z4376,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1469,(R (R Z5509 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u42 Z2354 42),(R Z6792 u64 64),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7704 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4690 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1787 u39 39),(R Z5705 u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2736 53),(R Z7087 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3823,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,(R (R Z5115 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z1971 u110 110),(R Z6100 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2903,(R Z7286 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4203 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1341,(R (R Z5343 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2214 u47 47),(R Z6518 u110 110),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3040 121),(R Z7521 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4440 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1505,(R (R Z5589 u32 32) u96 96),Z1505,Z1505⟩,⟨(R (R u111 Z2450 111) u112 112),(R Z6883 u64 64),(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩,⟨Z3357,(R Z7753 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3425,(R Z7808 u110 110),(R u65 Z24 65)⟩,⟨(R Z914 u114 114),(R (R Z4463 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1566,(R (R Z5628 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2582,Z6934,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3649,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1100,(R Z4934 u124 124),Z1100,Z1100⟩,⟨(R u4 Z1838 4),Z5830,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R Z7144 u64 64) u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1221,(R Z5191 u124 124),Z1221,Z1221⟩,⟨Z2045,(R Z6229 u64 64),Z2045,Z2045⟩,⟨(R u121 Z2930 121),Z7400,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z706,Z4266,Z706,Z706⟩,⟨Z1386,Z5422,Z1386,Z1386⟩,⟨Z2248,(R Z6626 u64 64),Z2248,Z2248⟩,⟨Z3158,(R (R Z7629 u64 64) u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,(R Z7848 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z961,(R Z4596 u112 112),Z961,Z961⟩,⟨Z1597,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1597,Z1597⟩,⟨Z2674,Z6983,Z2674,Z2674⟩⟩,⟨⟨(R Z303 u39 39),Z3718,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1123,(R (R Z4986 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z1893 u39 39),Z5865,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u53 Z2817 53),Z7193,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3966,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6350,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2946,(R Z7449 u110 110),Z2946,Z2946⟩⟩,⟨⟨Z737,Z4350,Z737,Z737⟩,⟨Z1422,(R Z5485 u124 124),Z1422,Z1422⟩,⟨(R Z2316 u47 47),(R (R Z6698 u64 64) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7677 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3563,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z990 4),Z4644,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z1720 42),Z5686,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z7030 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3776,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1156,(R (R Z5044 u114 114) u124 124),Z1156,Z1156⟩,⟨Z1942,Z6042,Z1942,Z1942⟩,⟨(R Z2881 u64 64),(R Z7253 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z599,(R (R Z4140 u32 32) u96 96),Z599,Z599⟩,⟨Z1305,(R Z5296 u112 112),Z1305,Z1305⟩,⟨(R u42 Z2151 42),Z6470,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3002 57),Z7490,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z765,(R Z4412 u124 124),Z765,Z765⟩,⟨Z1473,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1473,Z1473⟩,⟨Z2362,(R Z6805 u64 64),Z2362,Z2362⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7722 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3595,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),Z4701,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z1797 103),(R (R Z5796 u112 112) u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2740 117),(R (R Z7094 u64 64) u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1180,Z1180⟩,⟨(R Z1975 u110 110),(R Z6118 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2907,Z7298,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z635 78),Z4222,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1346,(R (R Z5347 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u111 Z2220 111),Z6538,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3068,(R Z7530 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5593 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2472,(R (R Z6897 u74 74) u110 110),Z2472,Z2472⟩,⟨Z3375,(R Z7759 u110 110),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7782,(R u1 Z9 1)⟩,⟨Z877,(R (R Z4450 u32 32) u96 96),Z877,Z877⟩,⟨Z1533,(R (R Z5617 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2480 u64 64),Z6908,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u1 Z181 1),Z3606,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1064 117),Z4707,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z1808 103),Z5809,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2745 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1192,(R (R Z5126 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u103 Z2010 103),(R Z6142 u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2914 57),Z7332,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4240,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1363,Z5355,Z1363,Z1363⟩,⟨(R u111 Z2226 111),(R Z6568 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3076,Z7582,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3443,(R Z7819 u110 110),(R u65 Z29 65)⟩,⟨Z930,(R (R Z4468 u32 32) u96 96),Z930,Z930⟩,⟨Z1571,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨Z2635,(R Z6942 u110 110),Z2635,Z2635⟩⟩,⟨⟨(R Z253 u14 14),Z3677,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1107,(R (R Z4953 u32 32) u96 96),Z1107,Z1107⟩,⟨(R u68 Z1857 68),(R (R Z5841 u112 112) u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R (R Z7166 u64 64) u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,⟨(R Z1232 u96 96),Z5210,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2053 u39 39),Z6286,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2935 121),(R Z7422 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,(R Z4302 u124 124),Z713,Z713⟩,⟨Z1392,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1392,Z1392⟩,⟨(R u42 Z2258 42),(R Z6658 u110 110),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3181 u64 64),(R Z7642 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3501,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z969,Z4604,Z969,Z969⟩,⟨(R Z1603 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,(R Z7000 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z321,Z3737,Z321,Z321⟩,⟨Z1128,Z4994,Z1128,Z1128⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5872 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7204,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4088,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1277 121),(R (R Z5245 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6382,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R Z7460 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,Z4368,Z742,Z742⟩,⟨(R Z1444 u124 124),(R Z5495 u114 114),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u111 Z2334 111),Z6720,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u111 Z3243 111),(R Z7687 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3575,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R Z4668 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u106 106),(R Z5697 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2726 53),(R Z7042 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3784,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1162,Z5076,Z1162,Z1162⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨Z2895,Z7263,Z2895,Z2895⟩⟩,⟨⟨Z619,(R Z4178 u124 124),Z619,Z619⟩,⟨Z1327,(R (R Z5314 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u42 Z2161 42),Z6494,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z3013 57),(R Z7508 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4433 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1487,(R (R Z5520 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 (R u103 Z2441 103) 111),Z6831,(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩,⟨Z3331,(R (R Z7729 u64 64) u110 110),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,Z7789,(R u1 Z15 1)⟩,⟨Z888,(R (R Z4456 u32 32) u96 96),Z888,Z888⟩,⟨(R u78 Z1543 78),(R (R Z5621 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6915,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3633,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1070,(R Z4724 u124 124),Z1070,Z1070⟩,⟨(R u4 Z1825 4),(R Z5815 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R (R Z7124 u74 74) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3858,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1205,Z5136,Z1205,Z1205⟩,⟨(R u111 (R u103 Z2018 103) 111),(R Z6162 u74 74),(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u57 Z2920 57),Z7365,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4254,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1370,(R Z5387 u124 124),Z1370,Z1370⟩,⟨(R u111 Z2233 111),(R Z6597 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7593 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,(R Z7833 u110 110),(R u65 Z33 65)⟩,⟨Z941,(R Z4488 u112 112),Z941,Z941⟩,⟨Z1590,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1590,Z1590⟩,⟨Z2661,(R Z6955 u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z268 78),Z3696,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1115,(R (R Z4966 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u68 Z1863 68),(R (R Z5851 u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),Z7179,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z540,Z3881,Z540,Z540⟩,⟨(R u57 Z1239 57),Z5220,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2060 103),Z6318,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2939 121),(R Z7433 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z722,(R (R Z4317 u32 32) u96 96),Z722,Z722⟩,⟨Z1403,(R (R Z5441 u32 32) u96 96),Z1403,Z1403⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6674 u110 110),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3199,Z7655,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3531,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4614,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),(R Z5674 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,(R Z7015 u64 64),Z2698,Z2698⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨Z1134,(R Z5026 u124 124),Z1134,Z1134⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),(R Z7226 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4124,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1289,Z5256,Z1289,Z1289⟩,⟨(R u42 Z2138 42),Z6402,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2955 57),(R Z7478 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4372 u32 32) u96 96),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1448,(R Z5506 u124 124),Z1448,Z1448⟩,⟨Z2350,(R Z6763 u64 64),Z2350,Z2350⟩,⟨(R u111 Z3256 111),Z7699,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3585,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z4680 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z5701,Z1765,Z1765⟩,⟨(R u53 Z2731 53),(R Z7072 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3801,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1167,(R (R Z5089 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1963,(R Z6086 u110 110),Z1963,Z1963⟩,⟨Z2900,(R Z7282 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z627 78),Z4198,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1338 u74 74),Z5331,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2210 u47 47),Z6513,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3037 121),Z7516,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z811,(R (R Z4437 u32 32) u96 96),Z811,Z811⟩,⟨Z1498,Z5564,Z1498,Z1498⟩,⟨(R u111 (R u103 Z2445 103) 111),(R Z6873 u64 64),(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩,⟨Z3352,(R Z7744 u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7797,(R u65 Z20 65)⟩,⟨Z901,(R (R (R Z4460 u32 32) u96 96) u124 124),Z901,Z901⟩,⟨(R Z1548 u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2573,Z6924,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,(R (R Z4924 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u4 Z1834 4),(R Z5824 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2755 53),(R Z7132 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3862,Z493,Z493⟩,⟨Z1212,(R Z5177 u112 112),Z1212,Z1212⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z7391 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R Z4263 u32 32) u96 96),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3473,(R Z7842 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z954,Z4508,Z954,Z954⟩,⟨Z1594,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1594,Z1594⟩,⟨Z2667,Z6976,Z2667,Z2667⟩⟩,⟨⟨Z289,Z3712,Z289,Z289⟩,⟨Z1119,(R (R Z4983 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u53 Z1879 53),(R Z5859 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z7187 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z545,Z3885,Z545,Z545⟩,⟨(R u57 Z1253 57),(R (R Z5235 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2083,(R Z6334 u110 110),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7443 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z733,Z4322,Z733,Z733⟩,⟨Z1418,(R Z5478 u124 124),Z1418,Z1418⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6688 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3208 u110 110),(R Z7672 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3547,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z4624 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1703 65),Z5682,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2715 u114 114),(R Z7023 u110 110),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3762,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,(R Z5040 u112 112),Z1146,Z1146⟩,⟨Z1935,(R Z6028 u64 64),Z1935,Z1935⟩,⟨Z2859,Z7242,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4137 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1299,(R Z5285 u112 112),Z1299,Z1299⟩,⟨(R u42 Z2145 42),(R Z6434 u110 110),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2999,(R Z7484 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u111 Z751 111),(R Z4396 u112 112),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1470,(R (R Z5512 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2356,Z6794,Z2356,Z2356⟩,⟨(R (R Z3312 u96 96) u124 124),Z7707,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3591,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4694,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1788 u39 39),Z5707,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2737 117),(R Z7089 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3826,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,(R (R Z5118 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z1972 u110 110),(R Z6102 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2904,(R (R Z7289 u64 64) u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4204 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1342,(R (R Z5344 u32 32) u96 96),Z1342,Z1342⟩,⟨(R Z2215 u47 47),(R Z6519 u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3041 121),Z7525,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1507,(R (R Z5590 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2465,(R Z6884 u74 74),Z2465,Z2465⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3427,Z7810,(R u65 Z25 65)⟩,⟨(R Z915 u114 114),(R (R Z4464 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1567,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1567,Z1567⟩,⟨Z2585,Z6935,Z2585,Z2585⟩⟩,⟨⟨Z225,Z3651,Z225,Z225⟩,⟨Z1101,(R (R Z4939 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u68 Z1848 68),Z5831,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R (R Z7151 u64 64) u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z514,Z3873,Z514,Z514⟩,⟨Z1224,(R (R Z5195 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2046,(R Z6232 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2931 121),Z7401,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4267,Z707,Z707⟩,⟨Z1388,(R (R Z5431 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u42 Z2253 42),Z6634,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3175,(R Z7632 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R (R Z7851 u64 64) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z964,(R Z4598 u114 114),Z964,Z964⟩,⟨Z1598,(R (R Z5645 u32 32) u96 96),Z1598,Z1598⟩,⟨Z2675,(R Z6988 u110 110),Z2675,Z2675⟩⟩,⟨⟨(R Z306 u39 39),Z3719,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1124,(R (R Z4987 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5866 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2819 53),Z7194,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4069 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6358,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7452 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 Z738 111),Z4352,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1423,Z5486,Z1423,Z1423⟩,⟨(R Z2318 u47 47),(R (R Z6700 u64 64) u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3233 u64 64),(R Z7678 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3566,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R (R Z4652 u112 112) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1724,(R Z5688 u112 112),Z1724,Z1724⟩,⟨(R u53 Z2721 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3778,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1157,(R Z5048 u124 124),Z1157,Z1157⟩,⟨Z1945,Z6046,Z1945,Z1945⟩,⟨(R Z2883 u64 64),(R Z7256 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z611,Z4142,Z611,Z611⟩,⟨Z1310,Z5305,Z1310,Z1310⟩,⟨(R u42 Z2154 42),Z6474,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3003 57),Z7501,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z767,(R (R Z4421 u32 32) u96 96),Z767,Z767⟩,⟨Z1475,(R (R Z5516 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u42 Z2365 42),Z6807,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7723 u110 110),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3596,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1799,(R Z5800 u112 112),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R (R Z7103 u74 74) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3830,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1181,(R (R Z5122 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z1976 u110 110),(R Z6122 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2908,Z7299,Z2908,Z2908⟩⟩,⟨⟨Z637,Z4223,Z637,Z637⟩,⟨Z1347,(R (R Z5348 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2221 111),Z6546,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3072,(R Z7542 u110 110),Z3072,Z3072⟩⟩,⟨⟨Z859,(R (R (R Z4445 u32 32) u96 96) u114 114),Z859,Z859⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5594 u32 32) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z6900 u64 64) u74 74),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3376,(R Z7762 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35818 ok35818)
