import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s30230 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125353386082309) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 123153356161052) (lf 3288670245) (lf 3288670245)) (node (lf 1728659) (lf 1144031961552978006) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 6124994650483552600078) (lf 16175194345) (lf 16175194345))) (node (node (lf 1646761) (lf 1026919680013271092) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 9371981911925203976236) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 1022439170599796748) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466033208) (lf 7969687075554907602964) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161240211) (lf 1026943869403299936) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 9298086853637220974644) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 972862188551864346) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 999881586957074454) (lf 3522847) (lf 3522847))) (node (node (lf 4228128783) (lf 1080959575597105180) (lf 4228128783) (lf 4228128783)) (node (lf 14027415693) (lf 8265123232001670463546) (lf 14027415693) (lf 14027415693)) (node (lf 1080992018976014504) (lf 1044959922616074328) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3277145) (lf 127550328651808) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335431) (lf 123154362794012) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 139646433427484) (lf 12550774955) (lf 12550774955)) (node (lf 134154513055892) (lf 9372081016405773746266) (lf 134154513055892) (lf 134154513055892)) (node (lf 679987) (lf 8559982882616152113166) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 139646903238710) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 1008901980485500974) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690034767) (lf 1130525561790906382) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544902398014) (lf 7674584206371291693076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963853893275631750) (lf 1080989263820882020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1630279) (lf 9298194940028278063156) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 138002668584992) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522861) (lf 891797393312579610) (lf 3522861) (lf 3522861))) (node (node (lf 10551960982613441822734) (lf 102258474139676) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 100949364644900102929465358) (lf 9298194943326812946490) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958059) (lf 7674512144379207122956) (lf 1958059) (lf 1958059)) (node (lf 3391845) (lf 1044925280483147812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1613957) (lf 981879285692973100) (lf 1613957) (lf 1613957)) (node (lf 11611234445) (lf 94566053494828) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415303) (lf 1035953266674679908) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 747675607630135310) (lf 2007157) (lf 2007157))) (node (node (lf 927820697673220230) (lf 1008919575289135182) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1531963) (lf 9298122879135705120814) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 1022435872601735188) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 693636810148102166) (lf 3416479) (lf 3416479))) (node (node (lf 14563877013) (lf 1144046255673950320) (lf 14563877013) (lf 14563877013)) (node (lf 5436416071) (lf 1008923970718318646) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 124805710331942) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277113) (lf 8191327230915257237530) (lf 3277113) (lf 3277113))) (node (node (lf 8338730055520019054755) (lf 1035930175722176540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8781587041621250719886) (lf 8855419053356566134862) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484325) (lf 8191048000041778364428) (lf 16980484325) (lf 16980484325)) (node (lf 3457393) (lf 122052099424304) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598041) (lf 1008901983103090734) (lf 598041) (lf 598041)) (node (lf 1071952929991475342) (lf 8412697176895033917484) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 66526963769431) (lf 1144046255204139120) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 7969930266636251168782) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940559) (lf 1144031962157006934) (lf 14026940559) (lf 14026940559)) (node (lf 2072757) (lf 9298194936729743179822) (lf 2072757) (lf 2072757)) (node (lf 1144037465621446862) (lf 1022431474689376278) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244303) (lf 738672806421889046) (lf 3244303) (lf 3244303))) (node (node (lf 2214830107) (lf 1008900880973791260) (lf 2214830107) (lf 2214830107)) (node (lf 14564335817) (lf 1135030259721961526) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 127558583386168) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260743) (lf 4161142816) (lf 3260743) (lf 3260743))) (node (node (lf 56628540203047) (lf 1026938369496236060) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948559) (lf 981902374564741206) (lf 16174948559) (lf 16174948559)) (node (lf 16175194343) (lf 747674508118507532) (lf 16175194343) (lf 16175194343)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 95666437472284) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1080989262411497500) (lf 7046832169) (lf 7046832169)) (node (lf 14698569875) (lf 1008926171352268890) (lf 14698569875) (lf 14698569875)) (node (lf 16175177937) (lf 7305586271203111387150) (lf 16175177937) (lf 16175177937))) (node (node (lf 1812045835) (lf 98964972961844) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 1135001672419835948) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 1130485979371716622) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007675) (lf 81367081943060) (lf 1007675) (lf 1007675))) (node (node (lf 10182728842672787832836) (lf 1080987064797626464) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8338874188302428700867) (lf 8265123228703135580212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1130525562596212762) (lf 843875) (lf 843875)) (node (lf 3326241) (lf 8560181045397803286550) (lf 3326241) (lf 3326241))) (node (node (lf 4228079639) (lf 98959670804508) (lf 4228079639) (lf 4228079639)) (node (lf 15906513037) (lf 9298140900131284402234) (lf 15906513037) (lf 15906513037)) (node (lf 909387) (lf 6124958620587021942796) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 936857579513495584) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 126452897726492) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 9371729710346070769708) (lf 11745452171) (lf 11745452171)) (node (lf 52232775721031) (lf 9298185957018279116896) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 78069083930638) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 1008908580038639674) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65425170178103) (lf 1144009971319881774) (lf 65425170178103) (lf 65425170178103)) (node (lf 69825498701911) (lf 1130488178797658132) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783967) (lf 936830091722686484) (lf 17114783967) (lf 17114783967))) (node (node (lf 1677910037) (lf 1135032459483644004) (lf 1677910037) (lf 1677910037)) (node (lf 118211393167559) (lf 9372026952319524274228) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 138003608223776) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211569) (lf 1044919782924877850) (lf 3211569) (lf 3211569))) (node (node (lf 6509830169) (lf 123151745204252) (lf 6509830169) (lf 6509830169)) (node (lf 122609573945543) (lf 9372026955618059157562) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 5682272791614206427148) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 91263223595046) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 1035922479140667397) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 9297996777246626889772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976631447) (lf 9298240002412830916708) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 78069486714894) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 1135020364721520718) (lf 1187857) (lf 1187857)) (node (lf 11585104749883086422042) (lf 8855419035764380090414) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025195727) (lf 1130488178931875862) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 8559982887014198624278) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 139646903238776) (lf 6107144219) (lf 6107144219)) (node (lf 5973286981) (lf 117655797940278) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 15234170928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 891802890870751264) (lf 3440955) (lf 3440955))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 1008919574282502222) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 76969035431948) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 972891874627551294) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253511) (lf 1080959577141149742) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 9371927868729675431980) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 1022398488668962828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986798679) (lf 675621310113693716) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1026940570868416602) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 1135002771931463726) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 124804904779802) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 8560036930209727168534) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 94566053412892) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107553867) (lf 1144039658134208566) (lf 6107553867) (lf 6107553867)) (node (lf 66527500738633) (lf 1022425980218163268) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490127) (lf 122052099309600) (lf 3490127) (lf 3490127))) (node (node (lf 127005338443943) (lf 1135024762163740700) (lf 127005338443943) (lf 127005338443943)) (node (lf 15101206729) (lf 8855446079352376918102) (lf 15101206729) (lf 15101206729)) (node (lf 17114718439) (lf 999876089398935564) (lf 17114718439) (lf 17114718439)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 102263507337244) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 1080990361923141660) (lf 15637749925) (lf 15637749925)) (node (lf 16443449541) (lf 9298185953719744233562) (lf 16443449541) (lf 16443449541)) (node (lf 958563) (lf 8559964868217642598414) (lf 958563) (lf 958563))) (node (node (lf 11476770955) (lf 1144013270459334708) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 6862999539014284247086) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510305309) (lf 1022407284896333838) (lf 6510305309) (lf 6510305309)) (node (lf 2056379) (lf 936830091722489876) (lf 2056379) (lf 2056379))) (node (node (lf 12147925139) (lf 123153356161031) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 9371927873127721943092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 15234105376) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 8191327228716233981974) (lf 3227941) (lf 3227941))) (node (node (lf 6375858203) (lf 981883680853491740) (lf 6375858203) (lf 6375858203)) (node (lf 1062963874826322060) (lf 1008908579166224442) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 614443) (lf 8559928838321111941132) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 972891874627551264) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 138547391594524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 9298194964217533874272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 936826793187606542) (lf 2023635) (lf 2023635))) (node (node (lf 11611021453) (lf 1080966174210916410) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407855638) (lf 9371783754641110941742) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 1130493676355878932) (lf 8523620447) (lf 8523620447)) (node (lf 2089201) (lf 999880487445446676) (lf 2089201) (lf 2089201))) (node (node (lf 2214797333) (lf 126451891093509) (lf 2214797333) (lf 2214797333)) (node (lf 127008023109831) (lf 1026922976333217846) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 124805576114212) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 999883785980215322) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 8053506076) (lf 2617548835) (lf 2617548835)) (node (lf 122609573945487) (lf 8265105228598277226574) (lf 122609573945487) (lf 122609573945487)) (node (lf 8389533805) (lf 675616913677795340) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 936839987327385638) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1368199) (lf 1135001673023848492) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 9298086849239174463532) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804116066455) (lf 9372081021903331885156) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 999877188910514190) (lf 2072821) (lf 2072821))) (node (node (lf 5435957263) (lf 1008923973201428566) (lf 5435957263) (lf 5435957263)) (node (lf 12550758555) (lf 8486511175887282241582) (lf 12550758555) (lf 12550758555)) (node (lf 122610245099727) (lf 1022408384944848918) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 82467130441750) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868939) (lf 1144052852877934716) (lf 120409073868939) (lf 120409073868939)) (node (lf 7047159881) (lf 1026940568519524406) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 124809065988144) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1044925280483049504) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436579) (lf 1026933971449659420) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192777) (lf 9371981930616901648462) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 891789696731185164) (lf 7584211023) (lf 7584211023)) (node (lf 3539315) (lf 1044953867785797694) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 11215841098488869093392) (lf 9298167914032467279916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384969) (lf 124803965255692) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 8191029990041315360788) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 119855693889626) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 98964100005940) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 137999044444186) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 999881586956959766) (lf 3227927) (lf 3227927))) (node (node (lf 10477894764999764770828) (lf 95661135872028) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1794251) (lf 1144046255204073526) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205353373736) (lf 1022431477910601798) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342673) (lf 118753161838624) (lf 3342673) (lf 3342673))) (node (node (lf 1035920284480454790) (lf 1035947767908483100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8855446076609906933904) (lf 8855464093750886432854) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718383) (lf 6124985643284297842702) (lf 17114718383) (lf 17114718383)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 117656804573212) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 131949449314332) (lf 3959791659) (lf 3959791659)) (node (lf 134154915823812) (lf 9298239996915272777818) (lf 134154915823812) (lf 134154915823812)) (node (lf 974931) (lf 693632412101591054) (lf 974931) (lf 974931))) (node (node (lf 13624270987) (lf 138547391594550) (lf 13624270987) (lf 13624270987)) (node (lf 12148170917) (lf 810743598491795502) (lf 12148170917) (lf 12148170917)) (node (lf 191323345469468) (lf 1022425976594284558) (lf 191323345469468) (lf 191323345469468)) (node (lf 2072813) (lf 738671705970737172) (lf 2072813) (lf 2072813))) (node (node (lf 5838921751) (lf 1144037459580928096) (lf 5838921751) (lf 5838921751)) (node (lf 15369543875) (lf 9371954894725486215220) (lf 15369543875) (lf 15369543875)) (node (lf 57731139018789) (lf 16844832800) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 747682203089240090) (lf 3211559) (lf 3211559))) (node (node (lf 6375858191) (lf 1080962874132037660) (lf 6375858191) (lf 6375858191)) (node (lf 1695823) (lf 8855464078357723643962) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 666609713886167052) (lf 1941707) (lf 1941707)) (node (lf 3375457) (lf 1044953867785797664) (lf 3375457) (lf 3375457)))) (node (node (node (lf 565253) (lf 783720902088310828) (lf 565253) (lf 565253)) (node (lf 11068532859376786292748) (lf 981879282806997036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311441748167) (lf 9372026976508780085344) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 738668407435853838) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723237347941498886) (lf 963883579015348302) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524279136309) (lf 9298086850338686091310) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451407) (lf 124804502372372) (lf 69825364451407) (lf 69825364451407)) (node (lf 2072801) (lf 693636808134836246) (lf 2072801) (lf 2072801))) (node (node (lf 5972959257) (lf 1144040757645852677) (lf 5972959257) (lf 5972959257)) (node (lf 8486466157489772093574) (lf 1144016568389681206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 1022435873675477028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 972862187813453850) (lf 3473719) (lf 3473719))) (node (node (lf 12013838499) (lf 963872580610506780) (lf 12013838499) (lf 12013838499)) (node (lf 122609439662223) (lf 963883578008715342) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389500973) (lf 693631312187310092) (lf 8389500973) (lf 8389500973)) (node (lf 3285391) (lf 4161208368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598021) (lf 837765197128482862) (lf 598021) (lf 598021)) (node (lf 96218744414351) (lf 8855401020266358947884) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076770979996205891734) (lf 1135033558257041510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 999877188910563342) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 117656804851798) (lf 3288604689) (lf 3288604689)) (node (lf 2072763) (lf 9371954891426951331886) (lf 2072763) (lf 2072763)) (node (lf 9371954918371161194702) (lf 124804636590102) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260685) (lf 972859988789952534) (lf 3260685) (lf 3260685))) (node (node (lf 119859250946186) (lf 837764092583575580) (lf 119859250946186) (lf 119859250946186)) (node (lf 15638012103) (lf 1144034160575987766) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498665) (lf 124807857881144) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227973) (lf 936839987327189024) (lf 3227973) (lf 3227973))) (node (node (lf 8412526037914533249156) (lf 1135020364117164060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396716465226540187664) (lf 1135020364117508174) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449927727) (lf 1044912086343483404) (lf 7449927727) (lf 7449927727)) (node (lf 3424633) (lf 8560226107782356140102) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1384593) (lf 963869285229969460) (lf 1384593) (lf 1384593)) (node (lf 11216124826914660876304) (lf 9298185928430976794668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 124803965452300) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 693635710233821204) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403111059) (lf 1135026961925505114) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 8855274923874838855732) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 1022424877887946778) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359007) (lf 999881586957025302) (lf 3359007) (lf 3359007))) (node (node (lf 6375612443) (lf 981880382318559260) (lf 6375612443) (lf 6375612443)) (node (lf 13893197963) (lf 8043708259921224646714) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461608) (lf 1022435876628267088) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490135) (lf 108856349278240) (lf 3490135) (lf 3490135))) (node (node (lf 2751782949) (lf 1144034160575987740) (lf 2751782949) (lf 2751782949)) (node (lf 6107586627) (lf 1080981566367072342) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 8191020979543525720078) (lf 62129454063665) (lf 62129454063665)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 126452897726469) (lf 548869) (lf 548869)) (node (lf 3825541157) (lf 1135030259721961500) (lf 3825541157) (lf 3825541157)) (node (lf 14698602707) (lf 9372081014206750490710) (lf 14698602707) (lf 14698602707)) (node (lf 16175194321) (lf 675618012652552206) (lf 16175194321) (lf 16175194321))) (node (node (lf 7379454317793767374980) (lf 1035926879268028468) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550840499) (lf 1080958476622889004) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 1044959917515800588) (lf 122610245001371) (lf 122610245001371)) (node (lf 1024123) (lf 8191048004439824875540) (lf 1024123) (lf 1024123))) (node (node (lf 7748434236364146507923) (lf 1035951066443415557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 8265105214304626065460) (lf 13356277955) (lf 13356277955)) (node (lf 15101272273) (lf 1022435873004388378) (lf 15101272273) (lf 15101272273)) (node (lf 3211553) (lf 1044917583901868054) (lf 3211553) (lf 3211553))) (node (node (lf 6375612431) (lf 95665565057052) (lf 6375612431) (lf 6375612431)) (node (lf 13624713357) (lf 8486484160886587736122) (lf 13624713357) (lf 13624713357)) (node (lf 909421) (lf 1044959923018727518) (lf 909421) (lf 909421)) (node (lf 3293529) (lf 891820483057057824) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1597575) (lf 125351036682247) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 134154915709076) (lf 8486529217773582450784) (lf 134154915709076) (lf 134154915709076)) (node (lf 111830139851395718072385586) (lf 738668406630514702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 24740957921293) (lf 139646432886791) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098977826827436180) (lf 1026916379263418414) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 1044959917650018318) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544365527102) (lf 8560027921910960783380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117657945956486) (lf 125352379449349) (lf 117657945956486) (lf 117657945956486)) (node (lf 56630687948871) (lf 9371981916323250487348) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 124809065988128) (lf 134705812644005) (lf 134705812644005)) (node (lf 3359023) (lf 936833390257373210) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 113254932594716) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 9371981919621785370682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859787) (lf 7969660049559096819724) (lf 1859787) (lf 1859787)) (node (lf 3424613) (lf 90164114685988) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 1008900883457245228) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 1135001672419295276) (lf 11611185293) (lf 11611185293)) (node (lf 119311441649815) (lf 9298194966416557129828) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 7674593210272011567118) (lf 8389599349) (lf 8389599349))) (node (node (lf 7600842263877932630150) (lf 1026933973664432206) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957909034) (lf 9371909855430677545006) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604055) (lf 1022439171136667668) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 7674539171474529533974) (lf 3514795) (lf 3514795))) (node (node (lf 118757524684948) (lf 1144046255808168048) (lf 118757524684948) (lf 118757524684948)) (node (lf 5973286983) (lf 1026938369496236086) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 1022425978204897318) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 8560289133987883630618) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 1080966172666970140) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297806) (lf 9298140911126400680014) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941733) (lf 8559982881516640485388) (lf 1941733) (lf 1941733)) (node (lf 3482023) (lf 972891874627551280) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 1026916381478387758) (lf 598057) (lf 598057)) (node (lf 130853629149326) (lf 8855419034664868462636) (lf 130853629149326) (lf 130853629149326)) (node (lf 66526426882121) (lf 9372081028500401651824) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 8191291195521168441358) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 1008926172224684122) (lf 14026940557) (lf 14026940557)) (node (lf 2072749) (lf 9371981913024715604014) (lf 2072749) (lf 2072749)) (node (lf 1144036915530088654) (lf 1022435872735952918) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178773) (lf 8560027923010472411158) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1026915279751708700) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638077641) (lf 1144037459110920246) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 124808529051710) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342663) (lf 108856349163552) (lf 3342663) (lf 3342663))) (node (node (lf 88858040197222780681601030) (lf 1035945568885194780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 17114734831) (lf 76969975087116) (lf 17114734831) (lf 17114734831)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 95666571690012) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 125352379449372) (lf 7046897705) (lf 7046897705)) (node (lf 14564352197) (lf 9298167939321234718810) (lf 14564352197) (lf 14564352197)) (node (lf 16175145169) (lf 7674521152677973508110) (lf 16175145169) (lf 16175145169))) (node (node (lf 5033287691) (lf 1135006071070359604) (lf 5033287691) (lf 5033287691)) (node (lf 12550824083) (lf 1144008871808794668) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 1130488178395004942) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072827) (lf 81367618813972) (lf 2072827) (lf 2072827))) (node (node (lf 10182836929063844724740) (lf 1080987064931844192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1613893) (lf 8855419039062914973748) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 1044959918455324698) (lf 811075) (lf 811075)) (node (lf 3424547) (lf 7969930271034297679894) (lf 3424547) (lf 3424547))) (node (node (lf 6375563287) (lf 837768490630152220) (lf 6375563287) (lf 6375563287)) (node (lf 15906414733) (lf 9371927876426256826426) (lf 15906414733) (lf 15906414733)) (node (lf 909355) (lf 639588116121894924) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 972886377069330464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335443) (lf 131950455947292) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 7600869300864496861228) (lf 12550758563) (lf 12550758563)) (node (lf 52232775720983) (lf 9371972933313251541088) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 78069486583822) (lf 2007251) (lf 2007251))) (node (node (lf 9887652997285959254020) (lf 1008908580172857402) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339772698647) (lf 8412553062806469427246) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 124804502126612) (lf 6510338135) (lf 6510338135)) (node (lf 17114718431) (lf 972858889278521364) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214797335) (lf 1144039658604183652) (lf 2214797335) (lf 2214797335)) (node (lf 127008023060679) (lf 1135006070466347060) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 127558583386144) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244337) (lf 8191093043734633545754) (lf 3244337) (lf 3244337))) (node (node (lf 6509830161) (lf 125351036895260) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967751) (lf 1135009369001230394) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 675616912067182604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 1044926379994775590) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 1080958476085460999) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 9371783753541599313964) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 9372026978707803340900) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 936826793187737614) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 1135020364855738446) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 981880384332185646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862875) (lf 124804636344342) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227913) (lf 738672804677025814) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 139646433427463) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028805) (lf 1135024762163740726) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 15234220080) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 936838887815544864) (lf 3473723) (lf 3473723))) (node (node (lf 88255274414891845003001860) (lf 963883575726948380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843434569) (lf 9298167932724164952142) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 76969572302860) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 999913472794427454) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384583) (lf 1135002772535476270) (lf 1384583) (lf 1384583)) (node (lf 62125695688745) (lf 8412724198492798189612) (lf 62125695688745) (lf 62125695688745)) (node (lf 103972048137830297584074776) (lf 1022399588180606988) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 675621311724306452) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1035947767908483077) (lf 1812111379) (lf 1812111379)) (node (lf 4228341815) (lf 1144009971320422446) (lf 4228341815) (lf 4228341815)) (node (lf 6510338081) (lf 137999044313114) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 82467130572822) (lf 3293461) (lf 3293461))) (node (node (lf 2214830101) (lf 1135001672419213340) (lf 2214830101) (lf 2214830101)) (node (lf 6107521091) (lf 1144040757645852726) (lf 6107521091) (lf 6107521091)) (node (lf 66527500738601) (lf 1022435875822960708) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 127550328537120) (lf 3244369) (lf 3244369))) (node (node (lf 127005338427555) (lf 1144031961552699420) (lf 127005338427555) (lf 127005338427555)) (node (lf 16175079633) (lf 1008923972329013334) (lf 16175079633) (lf 16175079633)) (node (lf 16040911055) (lf 5534689832924518449166) (lf 16040911055) (lf 16040911055)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 102258473926663) (lf 548899) (lf 548899)) (node (lf 127554691580068) (lf 126451891093532) (lf 127554691580068) (lf 127554691580068)) (node (lf 14564237461) (lf 9371972930014716657754) (lf 14564237461) (lf 14564237461)) (node (lf 958547) (lf 693632410088325134) (lf 958547) (lf 958547))) (node (node (lf 13624254603) (lf 113258623778870) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530148) (lf 8043591159733843034158) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8389353501) (lf 124804099604494) (lf 8389353501) (lf 8389353501)) (node (lf 2072701) (lf 972858889278324756) (lf 2072701) (lf 2072701))) (node (node (lf 12147957909) (lf 123154362990688) (lf 12147957909) (lf 12147957909)) (node (lf 1459221259480481796) (lf 8855446060660679245876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1859779) (lf 16844718112) (lf 1859779) (lf 1859779)) (node (lf 3309861) (lf 8560262110191096102934) (lf 3309861) (lf 3309861))) (node (node (lf 4228046863) (lf 1008905279020367900) (lf 4228046863) (lf 4228046863)) (node (lf 129756332376204) (lf 9298167921729048674362) (lf 129756332376204) (lf 129756332376204)) (node (lf 109412288176133264657432618) (lf 5682263784414951669772) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244381) (lf 999913472794427424) (lf 3244381) (lf 3244381)))) (node (node (node (lf 106501) (lf 138547525812252) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215052822) (lf 9371981940512506298464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023603) (lf 972855590743441422) (lf 2023603) (lf 2023603))) (node (node (lf 774698310208405636) (lf 1135009369605242938) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104703966975552176150) (lf 7896134300734210031662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909938767) (lf 1022408384810631188) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089185) (lf 1044916484390240276) (lf 2089185) (lf 2089185))) (node (node (lf 3825410069) (lf 1135033558256893957) (lf 3825410069) (lf 3825410069)) (node (lf 7896134315035445444742) (lf 1035930175722176566) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 1022424878559035428) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 84666556547098) (lf 3473717) (lf 3473717))) (node (node (lf 87650737709102135901454371) (lf 138546787041308) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 131405666967695) (lf 8412679181188222074958) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 675616914080448524) (lf 7584194605) (lf 7584194605)) (node (lf 3359083) (lf 999890383050096678) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 1144008872278605868) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169894) (lf 8265105209906579554348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061571270) (lf 1080990362460094566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 1044913185855307790) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 1008923973335646294) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 8855446057362144362542) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202699612375) (lf 124804636475414) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 82467533094934) (lf 3178765) (lf 3178765))) (node (node (lf 102264984453258) (lf 783720896249823260) (lf 102264984453258) (lf 102264984453258)) (node (lf 13490512069) (lf 1080983764853276726) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 124809468690480) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 91262686642208) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1035941170838618140) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192721) (lf 1080977168320561230) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 936825693675978764) (lf 7584210991) (lf 7584210991)) (node (lf 3252619) (lf 1044957166320730174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384581) (lf 1144009971319816199) (lf 1384581) (lf 1384581)) (node (lf 91882494582086001678942224) (lf 9371954890327439704108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384921) (lf 137998104789004) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 8559964871516177481748) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 119854821228551) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 1135006070465806388) (lf 8523341883) (lf 8523341883)) (node (lf 6510288977) (lf 124804904976410) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 82467533291542) (lf 3277079) (lf 3277079))) (node (node (lf 2214813719) (lf 837765192095219740) (lf 2214813719) (lf 2214813719)) (node (lf 1663115) (lf 138546787582006) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 1022435875957178438) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408215) (lf 122052099375136) (lf 3408215) (lf 3408215))) (node (node (lf 1035923583082487942) (lf 1080983764853276700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728595) (lf 1026938370838528086) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 666610813397794830) (lf 16040714415) (lf 16040714415)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 119855693643804) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1135039055815114780) (lf 3959808043) (lf 3959808043)) (node (lf 118761350267028) (lf 9372026973210245202010) (lf 118761350267028) (lf 118761350267028)) (node (lf 974899) (lf 7674539167076483022862) (lf 974899) (lf 974899))) (node (node (lf 11476885643) (lf 138546787041287) (lf 11476885643) (lf 11476885643)) (node (lf 12148170901) (lf 9371756733043346669614) (lf 12148170901) (lf 12148170901)) (node (lf 191323345518620) (lf 1022431474152505358) (lf 191323345518620) (lf 191323345518620)) (node (lf 2089087) (lf 738671706507608084) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546404981246148614) (lf 1144037459715145824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15369543875) (lf 1026919679140855860) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 124807723647008) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 84665616826394) (lf 3309863) (lf 3309863))) (node (node (lf 10551960966120767406094) (lf 98964099989532) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 44535523106831) (lf 9371972912422530613306) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 666609714423037964) (lf 1941675) (lf 1941675)) (node (lf 3490145) (lf 1044957166320730144) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 810742499852582956) (lf 1155205) (lf 1155205)) (node (lf 11068532857727317475340) (lf 1008900880973873196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122610110881991) (lf 1135030259722158176) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 738668407972724750) (lf 1859763) (lf 1859763))) (node (node (lf 113811198713999) (lf 981897977390645326) (lf 113811198713999) (lf 113811198713999)) (node (lf 11511025036863824265240) (lf 8043744282121173909550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087631) (lf 1022424877485293588) (lf 6376087631) (lf 6376087631)) (node (lf 1974497) (lf 6125012669280108625942) (lf 1974497) (lf 1974497))) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489704943750) (lf 1026933971449659446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726957799) (lf 1044959919126413348) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522871) (lf 999883785980330010) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 981886979388424220) (lf 11476983971) (lf 11476983971)) (node (lf 131406606491791) (lf 8265123242996786741326) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175177957) (lf 693631312589963276) (lf 16175177957) (lf 16175177957)) (node (lf 3375473) (lf 127550328602672) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335889) (lf 927837189676056622) (lf 335889) (lf 335889)) (node (lf 131403384938639) (lf 963864886311043116) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 1144040757646000230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523817079) (lf 1044913185855356942) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 1135024762768031830) (lf 5436088337) (lf 5436088337)) (node (lf 16980074677) (lf 8855464071760653877294) (lf 16980074677) (lf 16980074677)) (node (lf 1008928926708973774) (lf 137998776123414) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 999881586956828694) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 927836086473162780) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14027399365) (lf 1026943867054456886) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 124808529051704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260741) (lf 972868784883023904) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113556504708) (lf 1144027563506122780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396716473473078771728) (lf 9372081009808703979598) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523735119) (lf 738667307924226060) (lf 8523735119) (lf 8523735119)) (node (lf 3449251) (lf 8560262136579375169606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 981883683739484212) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 1022424876948422668) (lf 6376087635) (lf 6376087635)) (node (lf 66527500640313) (lf 693635710636474388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 1144034161046044762) (lf 12013723795) (lf 12013723795)) (node (lf 8523341871) (lf 9371783757939645825076) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738332016672) (lf 1022425977399590938) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408159) (lf 1044917583901818902) (lf 3408159) (lf 3408159))) (node (node (lf 2214780943) (lf 1008901980485435420) (lf 2214780943) (lf 2214780943)) (node (lf 14698504387) (lf 8486430117691059191866) (lf 14698504387) (lf 14698504387)) (node (lf 8855486620552901755048) (lf 1022439175163199568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3539287) (lf 114354578505760) (lf 3539287) (lf 3539287))) (node (node (lf 3288670247) (lf 1026943867054456860) (lf 3288670247) (lf 3288670247)) (node (lf 1761491) (lf 9298239994716249522262) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992464) (lf 5682272792713718054926) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506559))))) (node (node (node (node (node (lf 286727) (lf 131950455947269) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 1144037459110920220) (lf 7046766629) (lf 7046766629)) (node (lf 14430134419) (lf 8412724223781565628506) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 675618013189423118) (lf 16175177961) (lf 16175177961))) (node (node (lf 1138699) (lf 1080962875541815348) (lf 1138699) (lf 1138699)) (node (lf 12148170915) (lf 9298239971626505338924) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331868874) (lf 1022398488803180558) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1040507) (lf 8559982885914686996500) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 1035951068523839584) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 9298122882434240004148) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 1130522264061280282) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244321) (lf 7674737329858134196246) (lf 3244321) (lf 3244321))) (node (node (lf 6375858209) (lf 1135002771930857500) (lf 6375858209) (lf 6375858209)) (node (lf 15906513093) (lf 8855419042361449857082) (lf 15906513093) (lf 15906513093)) (node (lf 892971) (lf 5460875833932270125068) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 936856480001851424) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204363) (lf 125353386082332) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 8264925065921484406828) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 8855464099248444571744) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 747675606019473422) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 927843786880041018) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638441930791) (lf 95665565122606) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510338139) (lf 1022399588717477908) (lf 6510338139) (lf 6510338139)) (node (lf 115457101795695841518534718) (lf 747678906165018644) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117657878806662) (lf 125353252028516) (lf 117657878806662) (lf 117657878806662)) (node (lf 98530627489893313900199942) (lf 1080962874669400116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 138003205521440) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 972862187813208090) (lf 3457327) (lf 3457327))) (node (node (lf 2214830097) (lf 117653515976732) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644899552838074382) (lf 1080966173204283450) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859755) (lf 8191020978444014092300) (lf 1859755) (lf 1859755)) (node (lf 3457381) (lf 1044925280483213348) (lf 3457381) (lf 3457381)))) (node (node (node (lf 122887) (lf 1008900883591462956) (lf 122887) (lf 122887)) (node (lf 15906218149) (lf 1144008871808253996) (lf 15906218149) (lf 15906218149)) (node (lf 135804250415255) (lf 9371981942711529554020) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 8191102044336818536462) (lf 8121131109) (lf 8121131109))) (node (node (lf 927837190414786694) (lf 1035941170838618117) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11585104751532957909018) (lf 8265123225404600696878) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604047) (lf 1044959918052671508) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 7969687076654419230742) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 138547391594616) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 1035945568885194806) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 1022431475763118118) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 90163174998048) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 102262634922012) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125265038) (lf 9371927887421373104206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 738667307118886924) (lf 15906676909) (lf 15906676909)) (node (lf 3506545) (lf 114354578505784) (lf 3506545) (lf 3506545)))) (node (node (node (lf 79791760605869320014184452) (lf 1080959575597105157) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130853629116558) (lf 981879284820557868) (lf 130853629116558) (lf 130853629116558)) (node (lf 66526426882073) (lf 1144052852273938552) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 8560262105793049591822) (lf 8523800663) (lf 8523800663))) (node (node (lf 114358941237388) (lf 1008926172358901850) (lf 114358941237388) (lf 114358941237388)) (node (lf 16980025517) (lf 1080959576134516782) (lf 16980025517) (lf 16980025517)) (node (lf 1843297) (lf 1022439171270885398) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 1946378261) (lf 1035922479140667420) (lf 1946378261) (lf 1946378261)) (node (lf 15638143177) (lf 1080989262411497526) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 138003608223806) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408207) (lf 114354578391072) (lf 3408207) (lf 3408207))) (node (node (lf 88859811084653856798556166) (lf 1080981565829988380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085573265) (lf 9371927891819419615318) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 936825693676109836) (lf 16175194319) (lf 16175194319)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 9060139036) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1135032458745249820) (lf 11342766245) (lf 11342766245)) (node (lf 14564352149) (lf 9371954915616207143002) (lf 14564352149) (lf 14564352149)) (node (lf 1085498367919587536) (lf 7969669057857863204878) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722763) (lf 1144013270325116980) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 9372080991117006307372) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956382669815962) (lf 124804099473422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 81368021467156) (lf 2089211) (lf 2089211))) (node (node (lf 10182836931263069331460) (lf 123153356161029) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 55530236715075) (lf 981883682867068980) (lf 55530236715075) (lf 55530236715075)) (node (lf 811043) (lf 124805575901216) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 8191291199919214952470) (lf 3178789) (lf 3178789))) (node (node (lf 4228079631) (lf 927840484519739420) (lf 4228079631) (lf 4228079631)) (node (lf 129756332376260) (lf 8486511182484352008250) (lf 129756332376260) (lf 129756332376260)) (node (lf 811083) (lf 639588117061419020) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 999907975236206624) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 8926461980) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 7896017206044386557996) (lf 12550758539) (lf 12550758539)) (node (lf 48934106488855) (lf 8855473106447699329120) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 882783596853854222) (lf 2007219) (lf 2007219))) (node (node (lf 9887652997286160605188) (lf 1026922978548154426) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307581975) (lf 837765196256067630) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 137998641659924) (lf 69825498701903) (lf 69825498701903)) (node (lf 1148555360443678942) (lf 1044916484390191124) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 127007486173379) (lf 1144013269855305780) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074083391570215076) (lf 1022408385884373028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260721) (lf 747682204699901978) (lf 3260721) (lf 3260721))) (node (node (lf 10625756950164750401552) (lf 126450682740764) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912858267791) (lf 1144016568390189114) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 936839987327336486) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1171591) (lf 94566926450732) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 8412643133699505373228) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804653068487) (lf 1135032458745413732) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 999877188910448654) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731791) (lf 1144027563976278094) (lf 2214731791) (lf 2214731791)) (node (lf 12550824107) (lf 9298140893534214635566) (lf 12550824107) (lf 12550824107)) (node (lf 123710025162959) (lf 137998775877654) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260681) (lf 747680004065984534) (lf 3260681) (lf 3260681))) (node (node (lf 6107389979) (lf 139647037456504) (lf 6107389979) (lf 6107389979)) (node (lf 5973352521) (lf 1144031961552699446) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 124807857881136) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 972867685371379744) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414894044227608580) (lf 981897974504865820) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 62128917192783) (lf 9371954909019137376334) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 76969974956044) (lf 7584211047) (lf 7584211047)) (node (lf 3424627) (lf 1044949469739221054) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646727) (lf 1135002772669693998) (lf 1646727) (lf 1646727)) (node (lf 62125695688721) (lf 8855446056262632734764) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691900407449987383320) (lf 1022401787203895308) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986667575) (lf 675621312126959636) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 1035947770123173978) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705591) (lf 9372080992216517935150) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1022407285701640218) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 82467533226006) (lf 3326229) (lf 3326229))) (node (node (lf 2214830093) (lf 1144008871808172060) (lf 2214830093) (lf 2214830093)) (node (lf 1695947) (lf 131949449314358) (lf 1695947) (lf 1695947)) (node (lf 66528037642313) (lf 1022439174357893188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260753) (lf 4161208352) (lf 3260753) (lf 3260753))) (node (node (lf 783718705347707014) (lf 1008926169741606940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15101206673) (lf 9298167937122211463254) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 5682263785514463297550) (lf 16040911023) (lf 16040911023)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1135033558256893980) (lf 1400875) (lf 1400875)) (node (lf 16443449493) (lf 8855473103149164445786) (lf 16443449493) (lf 16443449493)) (node (lf 958515) (lf 693632411162066958) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 123154362794038) (lf 10403045515) (lf 10403045515)) (node (lf 11363716797751741530132) (lf 8264952088618760306734) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389402653) (lf 124804099670030) (lf 8389402653) (lf 8389402653)) (node (lf 1711436586065756268) (lf 999880487445200916) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 810731505810817156) (lf 1135030260326170720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1459221259681832964) (lf 1008905280631341108) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1859747) (lf 15234170912) (lf 1859747) (lf 1859747)) (node (lf 3326245) (lf 8560289131788860375062) (lf 3326245) (lf 3326245))) (node (node (lf 6375530511) (lf 1026919677798285340) (lf 6375530511) (lf 6375530511)) (node (lf 129755929673868) (lf 9371954898024021098554) (lf 129755929673868) (lf 129755929673868)) (node (lf 1958125) (lf 666609712812425228) (lf 1958125) (lf 1958125)) (node (lf 3277149) (lf 1044949469739221024) (lf 3277149) (lf 3277149)))) (node (node (node (lf 172037) (lf 139646903238684) (lf 172037) (lf 172037)) (node (lf 11068262641749675245580) (lf 9371756731943835041836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 103367511432038389123694614) (lf 1080987063925211232) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056403) (lf 999877188910317582) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 1144016568860000314) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 8043708253324154880046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451415) (lf 124804502257684) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980517089) (lf 7674728321559367811092) (lf 16980517089) (lf 16980517089))) (node (node (lf 5972893717) (lf 1135033558861054054) (lf 5972893717) (lf 5972893717)) (node (lf 8486430125394151096454) (lf 1080966172666970166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 1022425978070679588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408183) (lf 999883785980280858) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 139646432886812) (lf 11208532131) (lf 11208532131)) (node (lf 122609439695047) (lf 8486466157483194499150) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501029) (lf 693631310576697356) (lf 8389501029) (lf 8389501029)) (node (lf 3391851) (lf 1044926379994890278) (lf 3391851) (lf 3391851)))) (node (node (node (lf 335879) (lf 810743599364210734) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169870) (lf 8412679162496524402732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191327264458147414166) (lf 9298240003512342544486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 936826793187852302) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473613) (lf 1026938371845161046) (lf 3288473613) (lf 3288473613)) (node (lf 1532085) (lf 1008901982096457774) (lf 1532085) (lf 1532085)) (node (lf 140202699612367) (lf 137998776008726) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195149) (lf 891795194289324054) (lf 3195149) (lf 3195149))) (node (node (lf 119857170497674) (lf 810742494416699420) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027399367) (lf 119854821228598) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 127558583386160) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 91263223513120) (lf 3178821) (lf 3178821))) (node (node (lf 6641602578041397330052) (lf 1080977167783411740) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12396716473473078771784) (lf 9298239990318203011150) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523735143) (lf 972854491231813644) (lf 8523735143) (lf 8523735143)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646725) (lf 837768495663366196) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795126800) (lf 8855464070661142249516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101272217) (lf 1022407284762116108) (lf 15101272217) (lf 15101272217)) (node (lf 139654554501334) (lf 693635708623208468) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12013707411) (lf 119855828107354) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 1144013269854765108) (lf 4228309039) (lf 4228309039)) (node (lf 6510288929) (lf 124804905025562) (lf 6510288929) (lf 6510288929)) (node (lf 3375389) (lf 936831191234314262) (lf 3375389) (lf 3375389))) (node (node (lf 2214813711) (lf 927837185984806940) (lf 2214813711) (lf 2214813711)) (node (lf 13893198019) (lf 139646433427510) (lf 13893198019) (lf 13893198019)) (node (lf 132506789404841) (lf 1022439174492110918) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424599) (lf 127550328602656) (lf 3424599) (lf 3424599))) (node (node (lf 1035923583015338118) (lf 119854821228572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 1035945570093285462) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 666610814337318926) (lf 1974385) (lf 1974385)) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 119855827861532) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 1144046255204073500) (lf 11745468587) (lf 11745468587)) (node (lf 134154915823764) (lf 1135026961187274842) (lf 134154915823764) (lf 134154915823764)) (node (lf 811091) (lf 7969687072256372719630) (lf 811091) (lf 811091))) (node (node (lf 13624369291) (lf 138547525812278) (lf 13624369291) (lf 13624369291)) (node (lf 99517816152213) (lf 837765192095285294) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 1022435872199081998) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 738671706910261268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83573018345606) (lf 1035953265466703877) (lf 83573018345606) (lf 83573018345606)) (node (lf 1646789) (lf 9371972909123995729972) (lf 1646789) (lf 1646789)) (node (lf 107598678076773038304280612) (lf 124807857881120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440941) (lf 84666153697306) (lf 3440941) (lf 3440941))) (node (node (lf 10551960982613844508694) (lf 1135006070465789980) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 52232238784527) (lf 8855473085556978401338) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 666609714825691148) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 90163711967268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 94566925910060) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786243596) (lf 1026915279751790636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 135804653084887) (lf 1144037459111116896) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 738668408375377934) (lf 1728691) (lf 1728691))) (node (node (lf 113811198697611) (lf 981897977524863054) (lf 113811198697611) (lf 113811198697611)) (node (lf 11511308765289750265880) (lf 8265105211006091182126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604059) (lf 1022425976996937748) (lf 8523604059) (lf 8523604059)) (node (lf 139654890127584) (lf 693636809208578070) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 10268893333) (lf 1135039056419192944) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 1080977167783411766) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 124805710217254) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211577) (lf 1044919782925123610) (lf 3211577) (lf 3211577))) (node (node (lf 12013854883) (lf 1008908577555300380) (lf 12013854883) (lf 12013854883)) (node (lf 8781650092566125297862) (lf 8412697195586731589710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974509) (lf 7674539165976971395084) (lf 1974509) (lf 1974509)) (node (lf 3408241) (lf 114354578505776) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598033) (lf 981880385338818606) (lf 598033) (lf 598033)) (node (lf 96218677297294) (lf 9371909854331165917228) (lf 96218677297294) (lf 96218677297294)) (node (lf 9076798001593970114710) (lf 9372081023002843512934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 8560172033800502018062) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1135024762902249558) (lf 5436219409) (lf 5436219409)) (node (lf 16980074669) (lf 9298185929530488422446) (lf 16980074669) (lf 16980074669)) (node (lf 1144037465621479638) (lf 1022424877619511318) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162383) (lf 1044917583901622294) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 963864884028997660) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564270277) (lf 1080987063388209206) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243913) (lf 124809065988152) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342661) (lf 999890383049900064) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113757855876) (lf 981902372551442460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12396716473473078722576) (lf 8265123247394833252438) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8523735087) (lf 738667308863750156) (lf 8523735087) (lf 8523735087)) (node (lf 3473785) (lf 8560262142076933308496) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1384601) (lf 1008905281503756340) (lf 1384601) (lf 1384601)) (node (lf 3691421747) (lf 8855473077860397006892) (lf 3691421747) (lf 3691421747)) (node (lf 6376087579) (lf 1022425976460066828) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164312) (lf 7305604288900155785236) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 1144034161180262490) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 8855364995867386429492) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 1022431474957811738) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440927) (lf 936831191234363414) (lf 3440927) (lf 3440927))) (node (node (lf 4228128791) (lf 1026916379263352860) (lf 4228128791) (lf 4228128791)) (node (lf 14698504331) (lf 8486466146488078221370) (lf 14698504331) (lf 14698504331)) (node (lf 1049465172316979368) (lf 1044959922079203408) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211609) (lf 118753161887776) (lf 3211609) (lf 3211609))) (node (node (lf 3825541159) (lf 1035951066443415580) (lf 3825541159) (lf 3825541159)) (node (lf 1794259) (lf 9372026971011221946454) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992432) (lf 675618011578810382) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 94560953008135) (lf 548871) (lf 548871)) (node (lf 3825606697) (lf 1035953265466703900) (lf 3825606697) (lf 3825606697)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 675618013592076302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1006739467) (lf 1080962874132037639) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 9372026947921477763116) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868826) (lf 1022399588314824718) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007707) (lf 738671705165398036) (lf 1007707) (lf 1007707))) (node (node (lf 83417800140907063963435012) (lf 1035951068658057312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14161600707) (lf 9371909858729212428340) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 1022439171539320858) (lf 827491) (lf 827491)) (node (lf 3277089) (lf 8191246163922941165590) (lf 3277089) (lf 3277089))) (node (node (lf 1812127759) (lf 1144009971319816220) (lf 1812127759) (lf 1812127759)) (node (lf 14027366541) (lf 981886981401952314) (lf 14027366541) (lf 14027366541)) (node (lf 909411) (lf 639588115048153100) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 1044942872669356064) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335435) (lf 126450682527749) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 783720901215895596) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587159) (lf 1026943868396666976) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056437) (lf 78068547059726) (lf 2056437) (lf 2056437))) (node (node (lf 9887580933094851559428) (lf 981886982274367546) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 34638441930775) (lf 1135002771930923054) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690001999) (lf 1022401787740766228) (lf 53332690001999) (lf 53332690001999)) (node (lf 17114783983) (lf 81368021598228) (lf 17114783983) (lf 17114783983))) (node (node (lf 1253401) (lf 1135032459349426276) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 9298239976024551850036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 124809468690464) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506479) (lf 999883785980084250) (lf 3506479) (lf 3506479))) (node (node (lf 6509830173) (lf 119852807667740) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300559) (lf 9298239979323086733370) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056363) (lf 8559955859918876213260) (lf 2056363) (lf 2056363)) (node (lf 3359079) (lf 999889283538468900) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 188423) (lf 188423)) (node (lf 15906218125) (lf 8412553061706957799468) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631495) (lf 1080989262948466788) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 78069084061710) (lf 8121131061) (lf 8121131061))) (node (node (lf 927837190347636870) (lf 1035941172919189582) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11585104751532957843482) (lf 8412697177994545545262) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025195735) (lf 1022401787874983958) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 8191048005539336503318) (lf 3178761) (lf 3178761))) (node (node (lf 3959660571) (lf 138547525812344) (lf 3959660571) (lf 3959660571)) (node (lf 5436416069) (lf 1080981565829988406) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 1044959919260631078) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 90164114522144) (lf 3391803) (lf 3391803))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072813) (lf 747674506507845644) (lf 2072813) (lf 2072813)) (node (lf 3539313) (lf 122052099424312) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1187975) (lf 1080959577006932014) (lf 1187975) (lf 1187975)) (node (lf 26941189365777) (lf 9298140892434703007788) (lf 26941189365777) (lf 26941189365777)) (node (lf 12691792317210438467608) (lf 1022395190134030348) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 8560289127390813863950) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1026940570734198874) (lf 1204243) (lf 1204243)) (node (lf 138550948823212) (lf 9298239972726016966702) (lf 138550948823212) (lf 138550948823212)) (node (lf 6510338137) (lf 1044959918186889238) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 7674593214670058078230) (lf 3227925) (lf 3227925))) (node (node (lf 1946378253) (lf 1080958476085461020) (lf 1946378253) (lf 1946378253)) (node (lf 1663051) (lf 1135032458745249846) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 127558583386174) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457359) (lf 118753161773088) (lf 3457359) (lf 3457359))) (node (node (lf 88859811120682653817520134) (lf 117655797940252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178595473) (lf 8486511197877514797142) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 936825693676175372) (lf 16175194287) (lf 16175194287)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 102258473926661) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1144039658134208540) (lf 15637749927) (lf 15637749927)) (node (lf 14161584277) (lf 8855464095949909688410) (lf 14161584277) (lf 14161584277)) (node (lf 974965) (lf 8191029986742780477454) (lf 974965) (lf 974965))) (node (node (lf 10403029131) (lf 1144013269854748679) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 810743594062610478) (lf 1482805) (lf 1482805)) (node (lf 8389402715) (lf 137998239006734) (lf 8389402715) (lf 8389402715)) (node (lf 2056411) (lf 891794094777696276) (lf 2056411) (lf 2056411))) (node (node (lf 10268876947) (lf 123154228772960) (lf 10268876947) (lf 10268876947)) (node (lf 1459205866317692932) (lf 9298140896832749518900) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1876195) (lf 124805710135328) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 8560226081394077073430) (lf 3195173) (lf 3195173))) (node (node (lf 6375563279) (lf 963869282075574300) (lf 6375563279) (lf 6375563279)) (node (lf 114362766885004) (lf 8855446063959214129210) (lf 114362766885004) (lf 114362766885004)) (node (lf 811051) (lf 7674485122781442850828) (lf 811051) (lf 811051)) (node (lf 3490139) (lf 1044943972181000224) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597603) (lf 9060679708) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 52232641372183) (lf 1035951067651424352) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 891790796242812942) (lf 2023651) (lf 2023651))) (node (node (lf 11610988683) (lf 1080966174076698682) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855654) (lf 9297996778346138517550) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338127) (lf 1022407285298987028) (lf 6510338127) (lf 6510338127)) (node (lf 2089213) (lf 936830091722735636) (lf 2089213) (lf 2089213))) (node (node (lf 5972893719) (lf 1080990361923141637) (lf 5972893719) (lf 5972893719)) (node (lf 127008023044291) (lf 9372080995515052818484) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 124805576065060) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 84666556481562) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 131948911968284) (lf 1335331) (lf 1335331)) (node (lf 131406606508239) (lf 9372080998813587701818) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584194661) (lf 6124994649384040972300) (lf 7584194661) (lf 7584194661)) (node (lf 3506535) (lf 1044926379994841126) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1237127) (lf 1135001672419213317) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 927836089292013612) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609976533143) (lf 1144039658134372452) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 78069486780430) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473615) (lf 981902375437156438) (lf 3288473615) (lf 3288473615)) (node (lf 12550824091) (lf 9371927869829187059758) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862871) (lf 1022407285433204758) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293449) (lf 82466593570838) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 1144052852743716988) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047094345) (lf 1008926169741606966) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 124808529051696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 999889283538255904) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565667) (lf 1008919572671741980) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843434513) (lf 8855464089352839921742) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 882782497342226444) (lf 8523751535) (lf 8523751535)) (node (lf 3506547) (lf 999917870841004094) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1187973) (lf 1144009971319816197) (lf 1187973) (lf 1187973)) (node (lf 62125695672337) (lf 1008900882584829996) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272279) (lf 1130488178260787212) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570224147) (lf 1080983766396960858) (lf 5570224147) (lf 5570224147)) (node (lf 4228341807) (lf 1026919677798301748) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 124804904910874) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 936831191234248726) (lf 3162391) (lf 3162391))) (node (node (lf 1946329101) (lf 810743593928343580) (lf 1946329101) (lf 1946329101)) (node (lf 1663171) (lf 1135039055815114806) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1044959921273897028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293521) (lf 114354578456608) (lf 3293521) (lf 3293521))) (node (node (lf 8486285992611741450374) (lf 1026940568519524380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16174948497) (lf 9371954913417183887446) (lf 16174948497) (lf 16174948497)) (node (lf 17114718415) (lf 666610812324053006) (lf 17114718415) (lf 17114718415)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 113258757996572) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 1144040757645852700) (lf 3154485291) (lf 3154485291)) (node (lf 16443285653) (lf 1080983765390327898) (lf 16443285653) (lf 16443285653)) (node (lf 974947) (lf 693632411698937870) (lf 974947) (lf 974947))) (node (node (lf 11476787339) (lf 131950321729590) (lf 11476787339) (lf 11476787339)) (node (lf 11363716796102272647188) (lf 8412526041208705155118) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 191321466421276) (lf 1022424877082640398) (lf 191321466421276) (lf 191321466421276)) (node (lf 2072821) (lf 1044916484389994516) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 1135030260460388448) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 15234220064) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 738675003700281370) (lf 3162407) (lf 3162407))) (node (node (lf 6375858199) (lf 1035926877187244060) (lf 6375858199) (lf 6375858199)) (node (lf 129756332327052) (lf 8486529196882861523002) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941731) (lf 6051198665889813790732) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 999917870841004064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 139647037456412) (lf 303109) (lf 303109)) (node (lf 11068532859376786292772) (lf 963864884029079596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122610110882003) (lf 9298240000213807661152) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 1044913185855111182) (lf 2056371) (lf 2056371))) (node (node (lf 5301985295) (lf 963883578881130574) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813353) (lf 8265069182209072152622) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376087639) (lf 124804502323220) (lf 6376087639) (lf 6376087639)) (node (lf 2072817) (lf 8560226080294565445652) (lf 2072817) (lf 2072817))) (node (node (lf 3825475609) (lf 1135033558995271782) (lf 3825475609) (lf 3825475609)) (node (lf 8486466154191170060422) (lf 102262634922038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214755541699262988326) (lf 1022431475628900388) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424567) (lf 936833390257618970) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 927843783054671900) (lf 11476967587) (lf 11476967587)) (node (lf 122609439694991) (lf 8855401038958056620110) (lf 122609439694991) (lf 122609439694991)) (node (lf 7315693613) (lf 693631311650439180) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 7969930279830390702118) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598023) (lf 95666437537838) (lf 598023) (lf 598023)) (node (lf 91277957943849737030778894) (lf 8486466138791496826924) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571222) (lf 9372026979807314968678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 972855590743687182) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 1035945571099918422) (lf 5435957261) (lf 5435957261)) (node (lf 1532077) (lf 9298167915131978907694) (lf 1532077) (lf 1532077)) (node (lf 140202699579599) (lf 124804636540950) (lf 140202699579599) (lf 140202699579599)) (node (lf 3244301) (lf 936831191234117654) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946194) (lf 94561624227868) (lf 119859250946194) (lf 119859250946194)) (node (lf 14564270279) (lf 1135026961187029046) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498697) (lf 15234220088) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195205) (lf 91263626166304) (lf 3195205) (lf 3195205))) (node (node (lf 8412490009117514285188) (lf 113257751363612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12396644407632502259728) (lf 9372026966613175435342) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7449927759) (lf 999876089398689804) (lf 7449927759) (lf 7449927759)) (node (lf 3408249) (lf 8560226106682844512324) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1253521) (lf 927840488210939956) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795094032) (lf 1026915281094344748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1008925627905540248) (lf 124803965386764) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66528440295481) (lf 693635709696950292) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161191059) (lf 1135026961791287386) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672815) (lf 8264979113515059462196) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510223393) (lf 137999044558874) (lf 6510223393) (lf 6510223393)) (node (lf 3473693) (lf 972859988790149142) (lf 3473693) (lf 3473693))) (node (node (lf 4228128795) (lf 963865983540641820) (lf 4228128795) (lf 4228128795)) (node (lf 14698537163) (lf 1144052852273938486) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461640) (lf 1044959921408114758) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473751) (lf 107756703432736) (lf 3473751) (lf 3473751))) (node (node (lf 1384489) (lf 1135026961187029020) (lf 1384489) (lf 1384489)) (node (lf 5839151171) (lf 9298194958719975735382) (lf 5839151171) (lf 5839151171)) (node (lf 62129856716849) (lf 7674512145478718750734) (lf 62129856716849) (lf 62129856716849)) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 123154228576284) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 138546787581980) (lf 11611234467) (lf 11611234467)) (node (lf 1098997070428668052) (lf 1144034160576233562) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 811059) (lf 8191048001141289992206) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 139646432886789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148056213) (lf 981880382318624814) (lf 12148056213) (lf 12148056213)) (node (lf 53332690034775) (lf 1022439170734014478) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529086) (lf 7231862348601457147924) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963853893275631750) (lf 1035953267681312868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1876165) (lf 8855473082258443518004) (lf 1876165) (lf 1876165)) (node (lf 107598678076771388835266596) (lf 124808529051680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 84666556350490) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613844508686) (lf 1144013269854748700) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 52232104501263) (lf 1035930176930496570) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 7305577262904345001996) (lf 1958091) (lf 1958091)) (node (lf 3375461) (lf 90164114620452) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1351813) (lf 837764097616855084) (lf 1351813) (lf 1351813)) (node (lf 11611234469) (lf 1080958476085542956) (lf 11611234469) (lf 11611234469)) (node (lf 122610110881943) (lf 9372081019704308629600) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 8560027918612425900046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 783705509597364358) (lf 1008919575154917454) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511308765289616048152) (lf 963865985822670894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364418639) (lf 1022431474555158548) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162371) (lf 693636809745448982) (lf 3162371) (lf 3162371))) (node (node (lf 14563877015) (lf 1135039056553410672) (lf 14563877015) (lf 14563877015)) (node (lf 4899528773) (lf 113257751363638) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 124805710282790) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227961) (lf 8191291202118238208026) (lf 3227961) (lf 3227961))) (node (node (lf 12013887651) (lf 1026922976333217820) (lf 12013887651) (lf 12013887651)) (node (lf 8191291231262545068174) (lf 8486484171881704013902) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177901) (lf 7969687071156861091852) (lf 16175177901) (lf 16175177901)) (node (lf 3441009) (lf 118753161887792) (lf 3441009) (lf 3441009)))) (node (node (node (lf 335897) (lf 1008901982968873006) (lf 335897) (lf 335897)) (node (lf 130853629149350) (lf 8265123224305089069100) (lf 130853629149350) (lf 130853629149350)) (node (lf 1777753) (lf 1135039055815180400) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 8560181040999756775438) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 1144031962022789206) (lf 9731956877) (lf 9731956877)) (node (lf 1482925) (lf 9371972905825460846638) (lf 1482925) (lf 1482925)) (node (lf 1144037465621479630) (lf 1022425977131155478) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211535) (lf 738672806019235862) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 981879282806915100) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638012101) (lf 123153356161078) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 124809468690488) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211591) (lf 3758489632) (lf 3211591) (lf 3211591))) (node (node (lf 1368103) (lf 1008923970718318620) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 8855419057754612645974) (lf 15101206735) (lf 15101206735)) (node (lf 7449731119) (lf 7674584201973245181964) (lf 7449731119) (lf 7449731119)) (lf 3506553))) (node (node (node (lf 1646745) (lf 1008905281637974068) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 9298194935630231552044) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825607806998102042) (lf 1022435872064864268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164280) (lf 7674539170375017906196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 1026943869269082208) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 927840487338524724) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 1130517866014703642) (lf 15101321433) (lf 15101321433)) (node (lf 3490079) (lf 972859988790198294) (lf 3490079) (lf 3490079))) (node (node (lf 6375612439) (lf 1035923578652311580) (lf 6375612439) (lf 6375612439)) (node (lf 14027415749) (lf 9371909862027747311674) (lf 14027415749) (lf 14027415749)) (node (lf 1080992019110232232) (lf 1022439175700070488) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227993) (lf 122052099424288) (lf 3227993) (lf 3227993))) (node (node (lf 7046766631) (lf 1080987063388209180) (lf 7046766631) (lf 7046766631)) (node (lf 1728707) (lf 1135024762164019286) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 6051207674188580175886) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 113258757996549))))))
set_option maxRecDepth 524288 in
private def p30230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a3b3c7c30ecd1d1625a869c8d8b1b143a250858d06421434a50e983be097a74ec68904360ba41614ddd9d3a3d1c0b48ddc8f4b0a4c399c7a50f861cca873c03b007e439610e82488e3b1e8c3ed871ca1c71c943a55013a026188a391c7f30e45436e86d8064a1c3019486d80aca1bf17842a550cd8f861e92861c5d50a651b2e3e986cb00c9333686180649993019486681c6994319242da85070546070c28e869519171e8c3ed87ea991333246508c8b089e05cc6444cc982f605d4664844f1a11323e6948ceb191e113c0c38ccc8ddf1f8437747cb8fd21f2c31150dd873610b445c477d8efa1b963f186e4a1b71b54364477f8efe1f4c86cc7050359435e09f811ca1ab1cfc39550d3866e0f1a39bc7db0e6d1f363ed87cd0c4543463e9877e8dbb1f8436e50cf8f5a1d2a36ac7e30da923a647488e70105240647f89010105433638786c8a1973fbc39a50c988da1b3603286cd0f01430e86186caa18f0d3409c84f908da0f74862c77f21871f4c3b547118fa61c42860c92b125a020a0acc0e10105055e0ac802502ad42fe2f382628e9f0b1c3a7847e884708040e3441b883618ac21150bd8d1e17bc1bb86ad0c6212123a7c74f0ea61e4285dc68905da1e6a859c66d21651dd63ed87748ed31e743b450b98ea61d3a3d6c7c30f59415634482ed20a91fc6344828105d60b0a34fc7f10e8a1a1434f861b0585425680687e4a0e31a442f885ab09060df41bd907105a5415e284905695e3425457850b78cc6175434e4af18d0a2bc2838c28920e142d62d18639091542ce08c82b4a1630c8c29950af8c5a0a2420c8317006139ee0b0816b1cf542b61f083c0a1570db41c650a986be020a7efc6cd00c908b634885a9045608b47ef473f8fa61cfa853c2110afd1d0e3cb8742a14b0fd421847b78b9e1a722c9c7b70b2542262df907586ee42223f3c6910c7a0a2414590750919121e34884870c7a0b4a360c6c10fcd1b1636287e50d29428e11385aaa1431a4411385f10d5a18cc169509f863e0e3284ec62d0c7a107284dc45f083941be35c906e8f0f1fcc3c346a38d0a1a8a578c79b15e142662ed86a2a12f02dc72c479b8cce1a82361c6c30f35425617c8af0a12703e40aa509181f204927d9c1e11f65423e328841ca11b12444cd43ff87fe1004018445b8d221ab222ac45b0c621152845c5dd0d0a199c17b869ea11317942d5508786f20dd4018504d86ee4132842d05b21071a1433185d50d3d14e62848538a10314442f583310ce6153a83fc36d205941f6107820d0a5141ee288851503dd1ece36287b30b251e3e361878ea0f31fa43c4507786fa41d61bd803086df0dcc1b78030a0e700b40aa5071851600c2837cb2b0926266a836c5530a691eae3d587f6a0d7144c28a8030a0d3199425f869ca0cf1f9c3f487bc9f47082c1028fa2a0cb3f843dd50638b6641642fe87230fe61eea816c5c920594186342869ea0bf170c2d5505d844e098a82dd0490fe11eae3ed87aaa0b3085c1348252a0af0c8c29c505585020b0a829c2570b220e82828c1190341413e10d82810595413620184848d3b1a1434e504b818e02547b08eed02e63cba824c7f30fc91c963e18724a08f1c943e187f8823f031c062802500ee047a822c1ed0bda07c2821c05103da17b43a346cd8f721b32820c303066940fe01f820d036a076281ec403090d03de07b80f50c7d40e6319863d08a510de21b843d0c7d3e4681c8f8b06823e4281dd03b1ebe082c7b5503b840e08247ba503986860d347c45037836a075a81ac053060a0db41994f879ef20d147c04f859f0a3e1c1a38f94a06734741a08d1e9f073e0c7c7833f1f0d3e0e1a2834b1f050ed61da8305066540c60dd822e9f0b0d3c1a58f8486770cec8178339066e0ea4181838ca05f0d4c1aa838c86770ed419d502d8d2208842d5502b8bd60db42d5501f80a2407a814c0f30229409e24185aaa04b08742e4902386e216aa810c07b00f2019c80fc1f1005e0cda223c44d088e18fa80ec35507520fc280dc05306b2020a80cc5110d1a19bc31f5017848602ce01d80b28e1f1f8c3874747841a01440da81f087d30fa404146fb859606843a387e90df54056342866705f21a92809c7cd0fb61d22808c3fd1ff71a3c2648ffaa01f1a141798fff1fe21a92806c7f30e89402e34282810cce0b2c7f8869ea0130dc4803c68f07fa12122bcc57909193fce3478ff2a00b1a1417885dd04361a8c7f882c69fcf141c32685b71fcd149e2878526a0070ff4800c68f06e2122a7ffc68505e6051c7fec219058d314e0a682ca8f333f843cc4a7d94fa314a0cec11903393fae3478fea9ff70ddc2424ff98d1e100c268837709193fde287831f0a593fd632585b90d293fce1fe848a9fdb1a147f94fe58d0a3fb436287e51fca1d1c36087f51fe71a84351860f0b061a527f2c2c50c2a3f927f8c7f51fdf1fa43a34fed8d0a1d143f882c50c361a827f5c40306ee13442424b1f84fe0b0a53eca7d163e2e727f4c5071fcf071428f4b1f9fce0b6462a4a7d9fce315462b865b09621a1417986a10fea1b043a38fe9058e0b1410c827f14fa0b9458f4fe9828e28427f3c49514213f9616385850d293f8e1af857e8f6b1a142ee82170d3e164c3fa87e90f693f863f987f09fbf122c2bcc407081200c219dc305067515de2bb80810af1) (ReplayFast.packedGroup 6 0x132459e90690fea1b0427f8b6f0c8643bc8bb8694a2cb194435e5059843209fc1644b35893a41645b7917116e22db432d89af05c60b6451f8b351ffe0bcc8b251798be616aa8b8d17120b341645ae500b87fa400c0a8900aa2ef16d48928b64a2eb0a0c31f4ccd999a0f628b9cb5322e6450435c8b6ea2e72d4c5ae8491135d45c63578b6ea2df025c063516d812202ca8b5c371090945a619883bca2cf0bcc10c82c722cb3fc435050ef8c8241645ae84c7168e41a43fa86c10ca643bc5b2516386e2170c18f912509fa0e328b0c45f0cf9457e1fe8418a2bb416c34a515b837207528acc3030665455e1fe912521da0c7c1b28477028210828aac695212a0b12385c7790e15454e2f4866f06ae0d942a451518bd219bc2a78549041e16028a7c3fb0831453608e8025018d452e10781eca2930c3c3a88064a28f1f6c33e91458eda1f528a1c3fd063a10628a0c493135d44fe04a80bea27b1b043eb513b8c8a155433f5113a22628fa89cc26304ca08940f851378e5e1b3a89ac27f058944ce790842d1e4944c6146802702a544be04a80c6a1db170c876512d8a1e0c7c20f912b81ee0452894c0d9224f1b3c39782768fa3082c0fe87d0a24b0ff418f84188ddf1bbc36351238ca6149a890c31f07f611bc3298418a23f0f7c88ec36d213f170c84f511b812a030288cc0f902a544561ef836d0779444e16c89af201e2cd2883c5b50a3544162e1865321db0c7c29350e186ee1212869c0e10189431e21d8476a18703e408e50b18d9e1cbc13c50af898e100c242507188c219f2831c21b0595416624a89aea09f085c2c943bf8b3e0efa823c303066d402e14590ae9ffb00cc8704ca18d063282647c22720e11d3e344874e8df71a2437d4c89809a4452629c50f22092c7e00e90d28fe7322464747e984d2418a2bcc68f0af11f8e17a90468fc3036c86347db8cd242c219dc05306751f663448c528fa70bb480546bf8d0a1afa3e8c50922251f3e34291068f931a2458f47c38a12430a3e0c5bf21d91ee63448ffc884700dc21147a78ba6416208fc04f023d1e86174904e8f371a143cd45378a1214da163c689058d146e283851a820f00d408345338a1214ca0e4c0370391072e01b81ca838f00dc0e3431380720c4a187c039061d0c4601c8310815300cc05440ab806602aa052c0330149029e01980a6815b00cc056411b808e046a085c035021502e602280b883cb01240f241e78092079a0f1c04903c5043601a810c862b00e418a41cd806e0732084c03502110c9e0258326864b012c19246a18d0a1a8229ac5090a691e763f487a08da31fcc368476d8fe61e9a37cc7f30df11d6e3dc875a8db31ee436c472d8f721cb23b0c7b90ed91d663dc87608ea71f4c3ac46f18fa61bc2373c7d30dcd1cee3a9873a8e431d4c39047018ea61c023bcc79d0ef11bfe3ce86fe8b271f0c2c947b18f861f020d9c7db03651e8e3ed87d88e631f6c398475d8fb61e8a3a8c7510eb91e163a887848ee31d443b847638ea21d8a3cbc7970f611cbe3cb872e8e371e5c38d47138f2e1c4a3abc7e30ead00563f080148e2f1f8438b46238fa2188a385c7cf0c451b463e4862283671c2c0d940658da20192367c6cf00c91b2636480648d8f1b1c032506d8b9a14248364789897a0bcc0a682c50c421a1416385910c36162c35287f50fd21e2423f50998d0a4262161c68905850b2e34482ca858b1a2416242c98d120b22352c6850d4911fe343847e8a3b141c28e451f8a0e147a887c04d221d435e02790d6a1bf144486f510187c24402875c5bd21d54136347904ca22f087485f50bd89aa42f2821c20d208541160289044a0fb143c83e504180a64102848c04f212141a62ed9068a07b1a3c81e43b580a60ed281bc20d206d40a601e902883db01440f641ef80a207ba0f8c05103e107d602881f4866f014c19b433580a60cd2199c05306650ce602983388d5b1a3435641f380a207ca0ebc03f03ad1226347848885a71a44169448d8d1e1232242c68f0909122e347848a838314540e043098a260c2208ac03d0229030e02680c2818f0134063454f8a22153a090c04f0241049602781248247013c09140c5809a031205fc04d017d030602680c0823b013c08e45298a1e14a2295c50f0a551536288854c8a9714442a545498a2215220eac03f03a9077601f81dc83b300fc0ec41db807e076a7fac6831fe914b6287852ca223013488851098d064422010c03f0041439e2df90e6a16b1a3c85a507b80a241ea35fc2fb0986441a00ac6bf0029445605f8097013302642d551138baa14d2888c0e1074e443e04c80c0a21b01340288260a08f177426280b7202a411c12b510b8b6e071411b4c0b896212f460551098d0e1a1461051078bb2198c35251058a2a16940ec8248a1a700a41bc90d2a2070fec20f51018bca0db41e14da582d605b46d250ff9e9e3a541488f72a1fb3a446f7839b1d1d0086035802103b143ee6e6816f1d1943e67bc8e2b07363dea87bc01d003e0552362c6830d8943d67f0879e91430bc417488a0907b20f441c82e9107d19ae28485d90cd643d2879c2f121e543d60f08534a1e7177434fc6830d3d43c632490ef8b6a1a563418694a1db0884124471f8f861c7a875c03b00820fac1cb504982c633a258fc21b163d377601e803b007e377234fc6952092)) (q (ReplayFast.packedGroup 6 0x6c47ab854523fd09ce19f8f7900ba016402b8063067a145c1868015035e06c47ab854503de15ec12585f504e50736043833f1ef20cb47be81cb00ba018c19e8d171a32103420a816701523c7c36b90290e220a3c14d81cd0c7e145c2a0857ca413059c78f52038466480c004920781420cb47be806100ba104c74690fb02121ba4902c6d90159480e11980a1065a3df4030805d08263a3487d80a50dae1b9c900c10d05223db238cc0a1065a3df4030805d08263a3487d86df814a470c084432d869a3dec36f80e31b9a03847158f6100f20cb476983491eee01041a18f790606014c1a88f81067a345c68c837f070a0f8c19983350ce614bc29e85450b563d5c38c91f1035e06c47a3852503ae07641118657030e0fec018863f01fe3c7a38cc23104663d1c29281b703ad1b7e1968ed306923ddc1a18f790606014c1a68f7b06a23e040e5833d1a2e3464854820f04223d5c7a38f6d1ec206c4155838706fe0e146e682330dbe38ac1d683350a7a48042d546df80ba018c12780870e32078a196c3431ef2014c1a48f77069a3dec1a88f810396017419e832d20820e641d68e2b070e0f8c6e690a9010e083c1088f571e8e3d84127823323de1b7c054432d869a3dec1a18f7906a23e04297853d0a8a3d5c19683df07da0d0c7bc83491eee014c1a68f7b06a23e040e58d171a3242a4108838706fe0e147a38f611b9a16ac0d8823323e238ac900c097018147c602e8063049e021c0f28719815215d636a8718865b0d0c7bc83511f02150429e833d069a3dec1a48f7706060cb435685451eae3dfc2738053039647c41d68e2b240242a41088575070e3d1c7b082651b9a08cc35e824f05c62892900c34d07c63dea8f8c3431ef20d447c085410a7a0cf41a68f7b06923ddc181832d0d5a15147ab8f7f00a6072c8f880e11c5609947b0824f156e131456c51f1a15215d41f8432d8752113c19941cb867a01f41968f7d06a20d347c08f7b039647da371cf7f032a38aa0e5c32d1efa0d247bb834d1ef60cf403b83511f020d0c7bc83030dc647c41d483ad1efe38ac0e591f9832a3b4a0e5c32d1efa0d0c7bc83511f0247e42a28f5706923ddc2928f470362145c1a68f7b070e04f47b68e8d21f60a440e551f9865a3df41a48f77067a0d0c7bc9041069a3dec1a88f8100fa0f8418f857aa3e30cd42b983f08e1b03f409246e3865a3df41a48f7706863de41a68f7b06a23e0403e833d0dc61c341ef830322e20cca386c52107d61602371c32d1efa0d247bb83431ef20c0c1a68f7b067a04f420783df06660cd4339850108ad072e030806303961b8c08641e783ce1c5c386432d865a11cc8f88f7b068e3ddc1a08f79208e0d3c7c085451eae04fc76981411d1a03a47b6807d00c2018c19e85810a2e14947a382910362042c0e586e38e261baa196cf6d027e3b4c23991f11ef60d1c7bb83411ef2411c1a78f810a8a3d5c15591f90bd614bc19684110a82050474680e900d201c403e806100c6345c68c857308160db42de863f072616ac0df8091006203fc1438f1f03b205947a3810903621b8c38b81e6a3ff016402b8015036207c47ab46df8daa1b7a8f8d1f9027e3b4c0a08e8d01d247c47c08f8706960eb47bb91fd9c5647ee746806100ba0e1c6e690fb010e04248e180a6a3e347e409f8ed300fa0cf430585810b860c7c329852d1eee47c419f8e2b1ef20ea40ca8f7ea3f311cc03b833d23ea3dec8fc8f7706963e0423a91f2a3f311cc8fa8f7b067a45647c3807d063e47de3058580a3eb0cf41a083471ef245647bb51f38c160fc28f8c33d07c20eb47bc8f87067e16042928f76a3df021c05c51ed83163b4a8f5c08d01be03028f4c6170c3e479e83091e59fe20b0a854c0412151478e7ef80650de61d8c08d8011064932c601a8037196147863d1867ea3bf322c28d51dd8c360b0a8edc0cf019a3d928ecc0db01a2389a74fc035007200dc74f43d587aa01741ed4797869a35f22b8c6cf0f2e15c28ebcc3d0aaa30aa823c353208d47563d187f6a3a706c40e351d1808200ec1c847e383c21f8a8e7c08f02a9473604a8154a397177435251c9830e38aa8e3c2d3051604928e2c2051fbd470e36c86e8a383089c16951bf8cb61a828dec0f9024146ee13e82b084ab085c12a51b98cae18fa8dbc5eb0ce60cc42a451b586ca16028d9c1c50c9a14728d8c2f90f3546be2c882caa35b0bec2ee86a2a35719743e651a985de086c3ec51a7843a098a8d2c21d0b55468e0e2829294eb16d42dc8a74a343111c1e0519f86d2177c1d2519d859e18fa84bd12f212d466e0f090b2a333421c2d551978e5e1dba8cac6730c7d464e1ef836d22d317ac8b451918caa149a7d9c2f51f65463e0468030a31b17c4356518b85ea09528c4c13d0239461e0e98528a30b1eac335518385d62ea2827c5df209d46062a8854aa2ff02d41314255816e177c12a517d82e605dc77f517b850242ca218c70b086145de1558680a14b046433690a4a2e70da405b85df07414506175911385020b125aec13f02452cf61b684da966b450459a86af0d722dc42588b5c966b450459a86af16da2dc432d9173200e0ddc59e82e30bb6444a8b8c3fb0839450659a900916de45045a947df862e1062361c6c30fbd43be0a382c4968f09142d54b35966a1ae48b98b3516da131c5a384cb16e2) (ReplayFast.packedGroup 6 0x16641c74107820e0aec29ec7430dd50bf619f82ff02120bf4187425b84b60c4a220c5c50a51078e38b81e3049602fa21cc59b0b520e4a211c1690211102e075815d0211018e031805f00b61dfc23343c58caa14b21dfc3bf07890f962f486ac87b715fc1d5c07d08ed0e2603b84768703038c1f8433d8c4a18c420e432d8b2a167c1c943138b92469217ec7510dd90a662a98bf48397020403c83f081cb03e486b4061868a1b2a02cc381071216aa010c203006e011c0968fde8027102c208863e80233d840108f7906823dec0088dcd067e004a010c0111b9a0cb47be80591ef600848fa843b088647ac3718ed28043346468b832d1efa01647bd83471eee102c20880111b9a0084030846f208e150431f853d0606014c0728f7f0076345c68c838307160f0c2d5808d037e00c407f80fb23da3c7a072c32d09fe3df2030c32d1efa072c19e90c700b23dec7bf84e900b23dec0088dcd1eda0e641968f7d0042072c19e8477084a110c1988ed3065a3df41a38f7708263a34074806100ba0cf418f85770afa17d410783db1eae1dac15586f1023501660088dcd065a3df40e5833d1a2e34641c3805907520eac1d6910107be11dc22086ad0d7a11dc32882e1087244ac21040598022373401080e3065a3df419e805908de47ca02cc1cb065a3df419e80578a0611da010cf81069e0d2c7bd8013870e3dda008c05700263d1c01f81cb067a0044015801f01ce0084108808300b238ac0708f7b068e3ddc29292070462075a02cc01f067a00fc0e582110106039c05080b501ca01647bc833f23f63dda02cc32d1efa072c19e805905310a8607f863e8533007c01f8211010600b415040218022039c02b80131e8e00fc1968f7d03960cf47c08f87069e0d2c7bd8f7723fa009400f80e1075a030c0419159208217b40f484410a95004602b80131e8e02841968f7d067a00447c08f87069e0d2c7bd8f7721f6008403c820d053238ac1d69159208211bc22090df07e10a667ab8f8106963ddc7c380571d1a072c030805d067a021c02c824f22b20e6405c86e102421b9c76981af81d20422010cf871f020d2c7bb834f1ef6014c01f81cb067a00840414059865a3df421d844323f23dfa010c0e11c563a341968f7d067a0f8c8fd915901d2110c769401180263d1c01f832d1efa072c19e82110022194c20886570afa3ddc01081dd03b240fc2978347010608c40d78f571ef6038438c401180263d1c10880571d1a02841968f7d0396018402e8063067a345c68c80111ef20d0419f8f7b1eee102c29290fb00b218fc0dc81d903ae0a3c118810d1eda1ba4375872d0e8609e417e82be80b316042be867307d611da008c057065a3df400886310a82110482384208023004c7a38211039600fc80d8057065a3df419e8d171a32004414780591eee0d1c7bd8313053218fa189c30708720a8619983e508ed0a6600982991e8d016602982111d1a00fc050832d1efa018402e8d171a32102c292830321f618fc08681b90dd2075c01886d904620214052401180263d1c108832d1efa345c68c80111eee102c292863f03720762008c0131e8e08440e5803f2036015c74680a1068e3dec0708e2b00b207640ea823121f6145c043806100ba029436b86e70ea60424008831280b3021c02b80131e8e02841968f7d00ba018c19e8d171a3200bc0d781b503723d5c31f824f087243ec19b852f014e15d40f2405780263d1c01f832d1efa072c02e833d1a2e346402b8f1f0112104c20684151eee0d2c19f834702ce3e047bc8f7b014e084402986d701061d4c02c8541054218fc1f3c29d02290a86108802b01ee0a8429181d8861b08340f642fd8bea0cf42b68f81042209ce292858080af004c02b8f4680b3073428b831305fa0cd41f3857e80af072c14f902880270cb47be805d067a345c68c823304e6181c74692031eee0cfc1a38f791ef601640098057081a10540548087053638ac31f83ad0a82110419c4057839640a49044013a4063ddc13982330026181c74686df041e3d5c0d8806300ad01669018f7704e608cc00986071d1a1b7c1078f570362017403180ad00af1b5c369871108460724147830d0396016402b81152052039c00a80891e3d1b7e01e832d1efa072c80d8f79067e104c7bb46078142041487d86068db7018402e8063038e1c4c37586db020e0024052400b80c20174005800f0dbd181e11980610c0e1ba49004719a3e238aa303c05d240909ce11980a1065a3df402e8f811f0e0d2c7bb841321f609cc36b80ac84e702841968f7d06963ddc20990fb1d1a072c03086e70212039c0748ed308860482009c23300263e047c3834f06963dec7bb80e11c56021c1968f7d067a104c38c8e8d01d23b4c22183e322b1004e11992031eee0d1c7bd80e11c56004c8ff82731eee0d1c7bd833f1ef201e40e18063067a07240d88f570a8a07342bf86530c0e14b28ffd2031eee0d1c7bd80e11c560cfc7bc8233067a145c0e6852f0a8a3d5c0d891f084e7021c050805d0e221b5c87d80a48027480c7bb83471ef6038471580870466017400987110dae02a2009c07924063ddc1a38f7b01c238ac009800f067e3de41198063067a072428b81cd0a5e15148f88f56839b01e42be4013810e0cfc7bc823300ba018c0e680a50dae1b6c36987110e5e09cc0e481af0026))) (q (q (ReplayFast.packedGroup 6 0xc92940c3f10b7a0e5293fc3530772456293ec03906923f7a93dc42d19cd49e66c084ef1b0549de04a906aa4eb17e468f52739fbe1ba4084527181be49be04680be8533143c2888bf905322fca664c1b1199149ae93586c8a4db30b4500526b8dca0432934c08d0185499e9338d5503f6351a933c20903fe34f2929c35724a5496e0468c8c9a0f058468347178b5e1c5a926c50f0a224932660c12b0262338c9168cc0a49b493492d92658ab6158c503522d827a48b2616c50f0a2227f42aa89fa984b30946118563185930962aa855b1849498e1d68334a4c3146468d525f8096011c66f525d8c5e18e4288851308b2115c1d48334a4b7143c2888a110aaa282292cc4f709ea35e292bc50f0a2a08440ec5255876247aa929c5110a2610ec19b52518556332a91bc03d246d493e69d8cc505223582926c50f0a22492e5058a190aa6284a924c36107120fc218ac0650ea20c52923c7f51fde0b12922cd2b02c205ac91c8d0b198a01a4814524382d605b46345241a48231c40b0816b18da458c634524182da059c0b78ce922c632aa91cc161247144de89b8270a47f40fc12f523d9a2a34341488caaa47735d46bf842d19c948e6685816b02da3314641923781e6023c83552358a1e144403f807d0af548ce2e7865b20c11c6632a87188d9b1b3423352318b2a166c131522fa07e489c2e28526a45b03c408a475b8eb61e02915c377078548a6078813d0241489e0da81d4a44b076481f82110a95488e2a7914b0a91487629682110a4d006e801801b050618f4316900b062e47b62109163828240a24a9c64523d91d168b1898512a61d144c0921d201225e290ec48f243948861b884888fcf18f43f3521f87ea11fa90ec6bb12f5486e3339060a43300ac0ec495385aa254a4b7c5110ce646e24a9c745130225bc35b89531309485e36090f092a7485c4c3849d24321fd43608ff505ae254a84dc105213546e61fd91b8a2c71d148b147db8a121f6a90cd1b112e1485e3a292158d6226024bec63d24311d164be921512f2100c4bb86310c7a1d144c388091016485c90cc481045a0b4a90bc1d30d5a0f942f7897f0d66260c4ba8669242e25ea299c5330cfa0c8422f845292fb25f44bc92158e8a261c35786b3130a123c4bd520d866246dc8b4845d0a9e435c10790e1805607b254cc4d30d5925f64be8a9912e219b44bb497d953225f4870921512f61d144c384d512ea0f342e8897703a6260c230914712fe14441b8902d12a616cc906867d23fe17ea90bc461228d48563a289870d5643864c1921521c225d290ac97d12f62a644bb84610e8a261c0e9914712fe484e33783e4a28f1744284855b228d48463b687e4a1db1fb43d885fa97eb01dc08e445b8bde116a54cc745130e134c8b5497d8e8a43b23f3c48d06fa1f9a3a2ca9912f648443a2901112f11d1654c897b0d7226142d881d30d2a173c54c897b0fca3f843a2897717ea48443f690cd12f945a6198867308a525f626686b9130a16c40e9836d07be0fec2379169083225fc185831f1f0e25f23a2c6650e89484654c897b0d7226142d885cf12ea13144c186b9130a074c32d920ea1b31b2c86c520d8aa2158c882897ca3f70f242a885fa97eb2fd4908849d0c56189454c897b0d722614329898312fa158c90684c512ea40444bc84b512ee11bc2298321066247ea906c5b103a648343d45211953225ec35c89850b62173c0e98bf5241f457434e520d8d821a52905c5630cf92a6654c82d9130940ae288902aa4130c2c28d52078fee1e8c33e5205a1721ff48304ff78ca63fda8d2d1a50a391ca6263916a814b035413880a50daa1ca2901d1a50cf94806830858b058547fe3d187bea3f71f0c4bf5187842207720e9d187130a074c35c897a83a747ec0e986af130d47f610c82c2a3f7461c4c241d38c82461c4c285c7130619140e98ff712f9461e321898294fb154488241d38c861914323898512fa25bc0e9895314fa0b6c4b951638d6e260253ec21905e61854307916312f20b0c85c87fd20c246fc2ed849d14fa41344ba51638c2a183c25186a10fea3fbc8b182ca8e2f173c32d85630e2e41828b1c145200605344bc50ed8d66261a80dc3df21552a4e8788a92833b0be40ce4aab8cae406a549ca93153216c434a84930c82190c56583fd20060dc48768145090a2aac24e82f31fc943b61fe8371090a458c56a4f799ef21fe2549ca990b621a54249864b05aa2a4a54bc31f0b8614b414f842095272a5454b8a931567194c8b190089533125427290ed1532123c4c1896f1566158c8c351e18f3a1ef28c3c65b12f20ff41b88485093a25c48d882b91eef47843fb4ab392fa194c18f89791eee0ff48ab842108e62aca876c5b10b9e195c4c1865b0c86123c4bc83fd06e2121424e869d0ff21fdc3d887a3230e15442b190ed12f947d62b1851d234a19fa8f8c3fb08ed47b62b1851a9533190c3258a98a34b1e743eb51878bf613cc33e501b83a617147fb47c78e421f1a7c3c5530a353de63d885fc9eef25f4892897897eb199c4b84abb8c961a52559c9792052400a53ec49d095212b42518ab315761dfe1bb90068e5b0c7c21047198b8a461a38bd0650bf51bc653e8c2c8ddb0a440e346e381fa03ec31f46df811a037c05991eb017e181e1b685f3062515d62f6825e872f078c363438f872e) (ReplayFast.packedGroup 6 0x167c1be837b04be014401845938bbe164a9b6c05100a6153a9b5c5a904914da639489e48f4f07843d353678b9a156c32e8534a6cb156c32e867ea6c7077c3f442258452089401853618542054a9afc3231fb54d762f08752a6b7100c31f5359805e0c6498c51f580fe01f42c0451d8b6607142b191f50a3a186c3d2533b8b5e158c2fd51e192a647842fd51818e4a1ec412985fd03be46023c8c5e90cde152a3c5c6890f161e443e690b90b1e0b2a0f5c36d267507060f581c0a6af484c2bb5355828e05344fb535383be152a9a8c029005a054a9a7c1831c914d361ae8504a6970f7c9a4c36d0725408e2de9022a68f19cc86f4ef99ed23c6c0c58ece9ca339447b98ed1032a38a2728ce511df2060c70253459cd23a540ca8deea68705cc779534186d211fa99fc1831c054cf60f09144a6770f7c1e1533998be31242aa8c54a66f158c62c438b87060e2c2d54f0986463c228fac5af23e94cd62ca90fb8b3e0e3273bce7702d643ea999c5d30bf941ce0149072a66301943b883d6a1f739dc0b28f1a9b3b43ec0b5816d1b3939de73b81611d110cbe029832f00614cbe07192baa65b1db43dd532b84be09742f9911aa65304fc09053278ab63112992c09d011e0e4a243c4870b521222991c63d059e122a990d03921ae117298fc28925fe0b4a293d21d0afe149a8a2c65d0b9a156c29a91450cfd4c762d98238a6370e3c1c9804106dd4c66296921d03a94c5e3d68538a62b0db42de91010ebe0e4a989c7250e7141de31e828720ee1232988c37d00614c3e203837b09094c362e48394a05b0dc481643e987da0fa23f8c695212a1fc2985c5631eee48ca7bcc5cf0b5e48cc2b18f78a613155433552ed8fca162c9765307843a16fc2d5474f897a053435186a10b16162430c874ea60b0d6419953038d2a416c8d853019fea416c8d6419f8bba131405b819f0d491ca62018728a5ff009c01581548e43085c1348ff522161c843f752fda2ba418297dc5b10c96457491952f9957642543e452f78aa619aa977c27f21dd47f613f91fca5bb0ae4330867e8003011c000512d8ca644b23adc5b125dd0d261a4875a8e87080c3a1528f867e4a3a001c04b0005041e0998106a28f19a48a3504b809a412a902c66724094ade1a892dca3d3196c95b419d8986067254bc0f12311195632a8a9687b70d941ed45878b0e47a28abc65322ad314e2cb8c528fd3174c3f452f385024bca978c5e925e1486e2e7921a87cb19c41f240ed825e03b236dc3510db54b6e09992daa3ef0d948fb423d81aa08f2946c35325194af61bd92bc998304e466044238262108a376c2030dd944ee25891b08a1b197489d41b38a1a06ca94ec21125394bd61d890d28a4b08442924273842209ca8e9c1f923a5254e2d789528fb7175c3ed51ef819647ba8edc0d123b5476606e91d88fa3198c3e84a758b6229d2892c65322491f0e33187c28f431a243d049738e8a25ca8f1c0df23c51d7e046875ea4d3037c934515986a64562821c1b5208541061a99040a06f00fc81b520585da481482a52f384320bb416152f18cde488a728c17b02fe3942969c28725a54bbe8ae921aa2e712ec8b952eda01a0b0a975c5830b0a479a974c0b70bbe0bec26286a50ff21c943b382570b220e921f2c5e907ca113c2a7452b8ca614aa94ec35f2539103e20784170c7d03b621680ed0235478e04691eb0be602fa000d1e300060004379811aa5cf011c09786caa32307548c881d6a5cb07fc28c81b103914b8e00680b8a5c303841d8911aa5bf17cc1e045258a4a076296ec20b02761b2a3a9c5bf0c191b6e09d867b08d9001e01c87530d96001c187400b80161b6a96dc29102194b668a88576a5af027404d85aaa5ab41f40f852d3850a00c2186c1b506194b462f2836d0b7a16aa967c14f0061432e14082b521960b0a3adc75b061d45d63489174a10f0a14143908688a7144c28886390c5e114c966c35506690e2620d84190cae40a2132c07b0711097613285a104b94b2e3fe86a2a5931224245840309c14ace959838ca583130c96052bf881212120cfd2bf033d4b1e2d78f868f331edc3cc84faa58b03f48de848aa587100c2698484a58346c40ce92bf8dfe1fea95ec029005a101c0a9848aa577023c05952b98b622aea95bc643241d4ad610d87d2a5671724059838e835f04a40d7496f92de0452235cfdf0f0211aa294c5bb0a514a2e199928b066d0a8608082a0a55f021c95752b18aee3fde2e18ff6a55f032c05352ad8dd2042a955c01f003205041b08082a5530d5c04152a78eaa0c3a952c355075a0cca951c67b08d14a861d880e101814a7e1d680c0a53b14942be475b8eb6119a94dc359066d148e32b8522a533022405352978ce2135c94252958e0606b2030c04b00c14a4e00b801d010514f629e810ca5231b8c941528f80960bfc8a4528d8606411c199928b8bd6152a205c1310815024e04880930b55489e21f9286841b0834913528980fa048a939c03524e54a1e09f91bc8ebf037c059475787f611721d3c3a7076616aa192c33f05fe0c9418787570ebd4a162f786aca4df0efc1b683bd065a17cc937423d846602a211ac2350b0a08f2139c35f04e5148e291903ea50704fc21f81208efb1b3c3a1c7430575112609a81090efa119a07ec44901fa04823acc3b7221d000e3ac8fdf0006)) (q (ReplayFast.packedGroup 6 0x1da4393520b9efa05ec72b52098dc6047274ec2811d3946be2669376a333086c16151698ba20f3499d51618ce64fd2292cfef20f21492889c5e5078117fe1e685fea177139435e4b21893a4022589c4911599101e2f08406961f18341c6855124112c0624789f294ff194c882831f0aa2458420c4a338bca4662517d2330fee1e8c38b84f3084d0a5632b8419083a0c7414a4525a35e11fa0dac1b50a491e26185851e8e27167c1ca458f8c8e4b72224c953084e0c2c22f8418884f191490542b186ba108214ac113010507961858420839307940e484270e2611243c482df145d072617682810cc2109c2c787a30e6e1cc48f382b90c8e4b7414a829305620abc0ff81c90dd606bc97784b127ed28be1768281133a051c25893f705891e2617684b121761fd47f79113028e25aa0e4c1b103911d360a2900283cb109c38984e508924bcc85c87fd2176302c22484270cc21c4c10c92050bb64bcc85c87fd21760794251849d20122f0a213c4490cc2109c389874d162e1a6c16f8a7125e642e43fe90bb2722086490285db03ca2f2a3a7c7891fe21d3a3c7c4c317c51d363a690110e26109c224878f1466053422484270e261d34808878f1466198414082ed058a42e42c487fd246642ec841849d145e0fec237916916420b7c53f4a33961e0b7c533478fa5e642e43fe90bb093a086490285d50b9e1d34808871308921e3c25a8a2f07f611bc8b486bb18a928be35d8bfa8f1f08c438984490d764fb23a6c6610e26109c224874d0f1e0bb458085db20c21fd47f79113162628ba3c7c7130892086490285cf0bb61aec5ea474d8cc21c4c21384490f1e1d341408a3313392c0658082df14a11e3e3308449084e1c4c3a682810f1d426e10e85e704bd1e3e51993ba8e9b0ff410c83712789162685c87fd0e9a1e3c1fa84b50d4a162423f4b13a5e60b7c9f9896a95fb115c339904094670b7c9f7896a945f2c3c0a5899c8e37410420f47138cc2190c9f144278c8e109a286c55b0fb507961fe83772789072638d871303ca14340e4444985c60b845198647145e0ff42244a3385c20b8c17682810cc2163c3d187310b0e0fcc84d865115fa28be17682810d721adc517821925e6481485c85cf0ffa2c4c58584a3217528be51789551466052c9239232a137198417682810b0e0fcc2c787a30e6219442248afd85720a5484d868088930b8417686610d6e11242c590610fea3fbc8898783828a4002224d205278a173c2ed837715f9109e33082ed0502161c2c787a30e6e1cc48f382b925ba0a54149868105620abc0ff80e902520d4421381b108ce11243c1871b03ca17549d953f7a1721ff485d53f5866211729cbc5e50b7a4e5a9f6ca67183208649f653f385da444c979814b14cd4fc62ed84bf0d494eee9dd8b00a7df4eec52853e385020bb4975869527c64f929f6c5cf24094fae2f0854ca56b177495a5193899a464a12ac26904a90c662e1836f063200c29f4c11727cf19cc22b431986320e328cfc0b7233d46ee15c91baa7cb4bac97e53e38fca162c80690548fd3156c0f087e8a7c3051c8aa51958a2246529efc69b0d794f7614082caa7b703ec09253d98b3e09828f0c56323c11d6e2e7875aa6a717a43379352a3a316f4020803b270e47429ebc6b1186d4f4e2ca93d2a7ab17c413153d3865a0e541ad83f0a317085c134918aa7a3010401d8394a6234c449195195880646529e2c2ed05021214245849d028a4f1435053cf8056054a9e1c40309a24f0c7fc53178dc604923bbd3170eed433e2f393c88f431e84867866a8fc7085c3f153cda3d64f2e9708392a7931d1c12f53c78d622812901c5632406254a9e2cff105954f0e339833122d2039422e53c183c24d9a809d12f1cb11f662c8858d20261f629dfc2eb050205343c5510b8cb61eda0add2d702b51cce17787c88e3b16bc13491b30e3a442a14bc1c523661ccc14b53bd85f641829ddc5db028e0bcc26292470d494ee617991fca76f09fc32d91e785e2177410d91e6a76b4b5c0a953b3828e0bcc9239060a32f081c138919707ad4ec616493afa01a1e7a988c7f51fde47f22c9c3690b254c3e9879311090948067f0900d24014eb62ed84c50d3914e62ea8538a1e708642dc90f29847158c61153ab86e24b0a9d4c2ef016e395a9d3c2ef25f14e96338863ea6c31a3c33884d3258640f42d1837d26c1123620184d309194e8e2f88a98a74313549424a998ce22a629cfcf611dda05ec724539d85a618cc356539b8ae646da9ccc4c317b94d963d19364a72f0f8430645878d0a161a8ebc5dd20c1089685a8225091530ce8eb8c32a72b0f849bc9388a727173c2d892fc8c471a3c2f390248b1f1d242c745878b0e188c3e690b90b1f1fdc90045878b1e161a9c8cc0b187d2f365e684c5097a2eea5e6cc0d09762f32851c5e721454c1e2f39306a71f1a342f890a2a71b1a342f89024a7170b442d5531587c24c52203c5730c1908962038409044a16aa8e8c075008200ec037928123a14e262de83e126914e1e1f0938586da0e429c1c1df26cd3f0e27b8fc2865f0cbc91153818bd215229bfc041007e14b29bec5bd26f70dc41c951ab8a1246aa9bcc75f078111ae1a8846aa6ef0f7c2825077850a41da9bac14d028e27e29b9c5f91fa54dc62e1839086231464188536f844e0b4c144828b2646) (ReplayFast.packedGroup 6 0x30f23adc21704d24c743ad8f2e8eeb175c11382d304f62d7c16a8b1505b230ec16b8a6f1fea1fac39b8a0103361dd435e85f104be077c859849317d62a6460447758bae089c16982d5162a0b6461d82d714de3fd43f28fe11402066c489890f0d6230f4159849d0fce50ea3adc15f1ec1175e5af82d91876175c61e943f18120dc416b8a6f121e244c0a7815120d6066c34882d105aa2c54325875b186a16f401192d1214617845e48ad50fc630ba37cc2d90d79175e35885d7287e4eac60445d796be0b5c53785d7186a2b54134819b17d6424408c8eec8baf0b54a1f8c09274617c411382d704c6097c3af820d17d6066c16b8a6f16be424408c8db31dda08cc77043cb8d5e50e218dc31b08410ade0e28d3085671e6c5af41c18bae415a0cdc19b05aa2c520cdc19b187a0be45af419b96be066c5e482d918760bd456a929717d61ac461a866d0bde28041b681c109aa50ea0e0c22705ae29bc909918d185e18bc9c78ff504be170c3f681df20da309a0cdc6b128862d7c17a8ad50be2097c16c8c3b186a2d7c17a8ad503be066c319918d0382134ca1a41c185ae29bc3198ff50fd61dd43f687ad219a463424e863b0ba20e64489890f17d6136c336811920ae323c61781c106424e042a891b30b86309a0e0c913121e10cc22f900a83370a3c16b820d03be0b6461d9443186a2d7c17a8ad50ba2192c53785b90336189431886590ce219bc5f58c2f0232130419190570f521ebc3ce87790866117c7fb8419184e0c2c7f4419b94020b4c0a2828f05ae08340ef85f1186a2d7c13e85d1073229bc3488913121e2444486918d093a3fd413187ed0fd61f9405a911b012a1d9c3d687370eea1be403d80c9092630240a793a3090612048358beb0c7e19b408c819b0566068c15b9057185e070401883cb06424e048a8852106110f2e2e883a308660f2c8645443844e2b5417a8b5ea8831274907543f85b250e2a1ec5f104bd50ee2498c08a87350cc61d5437811e00c2a1acc092867124c50053e58cce2d7a9adc68f26b54bb631086130b16160c36282c2a5d74bac9f292ed0d2950c632b803f007a0a8a278c4f11f9150be84a9198a3a738cc0c98ed883cf06c40f391d29993012466445938d12164aa16c5550fb546a61fa814d08fd1ee63dc878da12a43c22c9c4bb029a0da42c9874b0f1a46a4310847ea0e3197c838504f8a0e413aa15c217028e503aa11c37128460e541f692baa85306dc1175427828e0b22299c65d0a6550962de83eb28470dc41c65421895e2f12a0fc6b1166950762aa87c2a8373f8484553bd8bba4ef2a0cc5e507794d1e1788f7896af2e240e48b56a5d32e9c0e48b6ea09f16dc82745498bc24d1c2a481df25d1505e0798152a82b07244d954138cb6442c8ea8426a5d30c849745411896246b282dd05b0d45503e17782c6a81b422c5af4aad954a0bb4556540584324ff617982c6a3bb1a8c350858b23b9164e10d85928f171e2c23f53e3894a3c9a3bbc7f9235910d63bb84348c37051c97e861b22a941b63d6906ca41b0bb45af51198b9e1a8a803c49513893dde10c87f088631a2414081190cda10c237dc1190df531362488a1e9747199c9f14ba18bce008a5cfc5eb24192e762de90a2972f176c25c869c971b196c7bb910a9707156c2a98c4c96fb17bc1de4b7b812a4462599c5cf0986199434e49c1877a1e661ab8336833b50145c689c1033a12545d046c386ee135424244fb812a054a0cec6b7200e4ff45c18651280a2e344e081a7173a2ccc1e4819d26c22df45cf91570cbe11845cb84fb0d86109a0cec19d16660f249fe8b83173a401c3289405171a27040d383fd17462dec20e845f0f32196c5cf4b7b8b8e0dc480180f302a6023c1ca831d07e201dc1709028833b4ff45c19003028a40245ce9405171a27040d3819c966750149fe8b83200605142e39009173a19445c689c1034e0ff4992815301e610745bd819d9fd6503426a8b7d0ff62e8c37f819d16652dee07f9405171a27040d393fd17061a3c5bd83cd1a3e0a8421b86a909c150369fe8b8307fa50145c683771fd612145be84d50f6e2e8a803d3fd170650145c6849d095e401c1bb8b7aa8170ebc2d55409a24e081c104867ea7fb50149fe8b8ca80f1ac426f54058d722e8435d8b9d0b622e7c3598ba3280a173c8f454058d662e8c25e84c5170640445bd5403898a4262a00c653063e0e3c90e83e88f6f12a433287b6a7ff196c34e53fd892227029fdc4031ff50e963b383a4999307e466453f99b9605bc74551d186e247429fbc36d07c20e329fad0090a1e455c21b9124a357009403b8114a2f3089c8bc40ef81de46aa9f9c7b10e954fc60749272a6b347ac124474f85e61d3a851c69121450c461a58310a04b1a3c812531f8b864d62811c22b263d008e34790228037008c00d51579566455a203c5bb080d4fbe33293f0a3a343ac8e851958d1e465229cc6630a714e1e2de9386a36716dc8d9439780920e5a9f6c0790b011e962db91b3038a1e92912c573220906e60dc9224a78b04c493953bb8aaa312a6d2cda51d2a05bc6eb53818cde4e029c8c4cb22d54cee2d9855126754dfe17582ca8b8317049bf53778ac64cea8ffc563084e47fc99d50ef85020bac877533b8ba20f342fd52dd85d22a6a923c563141d1c9e2f4854b2702077c19082570746)))) (q (q (q (ReplayFast.packedGroup 6 0x1454171850f03b634c465c922d19b20aac6a091e50d6e359c61e8422a3cb144428a820f03e1317e62f8557224d4166078811c988b49446874a81838a34ba15bc5110a2a092c0fa91e5056d1e3691b806725750ade3c68511033a14442878c450a2a0b5416b8b231502076c15b4c338a22143c35b8c570aee359a3c6cc33241a1e3417182e120b148362888515049607d48f2c1e11a811e3614085110a1e311462e878d233141662878511188a2a0482c8b229867144428a824b03ea315c35d86b718663504287851103c2317424a8c08a2f71554575516b85d2438e0ce81e11561432e9168ce69a8b35146b850ada15a347262bcc3d0a1e144416593bb18ad1e5e3cb8351069e35e23cbc7971b0142ee1a283431b0135166be85311a8942b668785311a5541ee6478d2a8847312c2118b28a0db4b7457d5059a3664ebc8fe5057a52602ca630cc61133d3ffe7ff816902be329a7bbc50f0a223ddc53d4c338a1e1444619505598e234441198d0ca0932cbc4cf8493162107be10781eea01733b4677823318d93ffe8248caa997334c46ab829119713fa6288851308860cda7f2c5a30b2e0e327bbca8b0aaa2a02647d2611a1931864b681c5141d317e287851118bd041e148810698bf2c742a98b2297a317342e88bd098b7083c83d4c478a1e144403d80790af530f62888c3d0ac6154c62d4c3d8a1e14449938c4e987734ac93a8d108847071454340098012108a61ac0f924ed30be1b083f08e3b085c38e4c27a0060dc42de838d072a0fbc95d4c17965a2c742aa8b22981328845078555142d05661b081589037207c418848f10352fe61fd908e97d7055c0a983fd004e4c3a5e9c40322d50f2e1bb83ca979317bc1b683c6974b1794029804d06da42b25c8c5db27fd2db62f4866f26d92d7e1ab836107792b96027805308b928665af8a190e522b9425884c51fd62f1a5afca1915ca2d7c26184b117d12d7e50c8ae520222c9626184c5176d2b965928ae517f92c963948c39095e3fac5eb4b158c664c82572c4ab098230e48088bd68f871f0c0ce4a998b92406a276c4ed1ef528669d58a19095e13043598be89433286485e84ab176d286635990bd178d0dae1b5847e833f0bec0cf4a0180a64aa2488c5a90b364f423dcc36d070e0c0c1e0476385f20bec55244c9894a12c460f42cb94320b2c5d284c9092a0b6462f42cb943228043b18c171532100c3dc8c6106e2121424e82f305961fd47f78fff25de2442500c7b914012a665728c5f15321d8c60b87f51fde400c0a28b1495cb2a643fa86c10ec6305c8789157188d2a663dc8c6109922fe425482f30595280685d84c88f7328043dc4a83a1664c4c12b448d891a167c54c47b98f722b9410d8763182e2c942698bf9093a0bbc26a8bd3016e2db437dc2810df51ee63b18c1720062db43b18c17164a134c5fc82eb0232424466c86af18be4e348ab8a830f72311a592c7632012305a58ac2e305c22a0c82c8b248ec713242488a18864f019436587630dc24b8c19347798bb21de2264c4c905652b562ee869e89932b5450c84c90926305a264c4c915ab1ae462f44c98d663184804849d09922e9450c8a6f85e6051c7f244c985ae13243248ab3188d132654185b90d66318480484c917a6176c2638bf90cca5102500c1471431244654182e516491e76175917a8d4b1acc159458982ea39621e5c5ef078d0b2e3cd8b6c858f12d41fa85890a4a0b2c3fa858b0d490ace1ac8c3b03361abc61e419b83362e44906835918760f2c604819b17221e7461e9009200612740a282b30fea3fbc16382c5043209fc53782e516291e761ac89108b0f199426186a486b328040cd8b91079630242c3879d14de16e41ac8ad5028e0bbc9d387b9162a309c32b936122ad0d660cd8b9114021e7453782190b722d7c3d6835896bf1d2c3f694271227185434a43598796302480483cb1812161c9d18beb03362e443ce8a6f04321aa426a8bc916be0d6461787db0aa24414613855312250d661e58c090b0e4e8c2f8819b0a96153c1ac92bd06652d7e0cd8b9103be2d7c175866d0232432a0e0c66903811e762e48587079630243ce8ad5271a0874287862f27aa50f49d091eb04920b7c81f479d986a28040cd8b91028e4e9c4868b1521721fbc3ce4c358b0e16c4489c6b118691f8e2dc8f7687970f2c61e94331876066c5c882e314de086448987e31869244ea1986b7187524463578c3a921f1b14164490d8436503a3fec5110a1e15f23f1c5cf0fc51f9e14e84208fc748145af45879402161c2da8c270b7229bc5558b150a1e1f8c61a87e715aa188ca1d47e783362e4413f85870b6a309c3f18c35187a479c3319225185d161e61e819b172248343f18c35187a066c5c887e70b16175497685db185e2f245af82810cce41542c390b90c921fbc3fe8c271fda4e6c2618bea8fcf30f40cd8b910d3e1f9c3f28fe127ca41823f3c19b172208645378abb0f3a2c5234fc69f0fce18548f247e7a0c2183c34f47e3987a2d7c2e7819b17220bb433390610fea3fbc36092b9162a4bcc3ce8a6e8f5f16c434a479da1e22aac61343058a9e152c18293048ef30ba474e81e121c6094a3bac21d28791d6e10881d68baf0a2411582d283370b5458a82d918760b5c5378ff50fca3f843f6871f1402175c0cd877515aa1d6c61a86b1281a) (ReplayFast.packedGroup 6 0xcc065829f1a2a04ec36683511a564794688824920aa0984687824f1449302624e85a30c7212142298bb109ce348a5d8cbb1096e2eea5f1c5a30b2e0e4a5b8c5031fc9155e2cb85a3071a23e4281855691db18bc31c804f00a611623d4c8ed120e123c49b478d809a463a2abcd1b0f5232ec3c686390b46122c4488c9701e6155c314817b19ba4a0c20c4b1d828228d61b0847691f318e431484188f1b143c28888f90f1a15dc6b78a3515c7143c2888c24946b1e34288850f0aee35bc51a924c95bf03c4835478d8f1a168c2cb860b07191e3647c878d0a1e14446b786b715be30b42478a0d0aaa285256fc50f0a2212442498c310aaa30a2561c2b3091e313247cc2b311f21e3435b8ac3091e287a561c2b3146b12443c648f98f1a143c28882b30aee35bc248924c913f182c2bb478d8f1a23944f687a91976168c2cb8ac307291e362d18597113e1ea465d878d18f628d424a88f9158748dc67c81611a3528d668d881d0f5232ec01e8c7b246e33e428a8513146a02bc01880f102e6337251acc7b0f5232ec40e923719f21d7c0ba8c968f1b1ea465d82e31a362b0c63d878d19f2058451a4ac39a360b8c0b68a3585c2257c28789ef0a2a26440ed81c51a65155e2d185970aae0e52451c6b713ed155e6b688a319f211f42d18639090a1ea465d803d0c5e165c28885150a2628d4026808d0ebe00c4171838d01e233742ab8ac308ba0d549314ac397ba277424a8be2946b228c67c8d6d031e325a451c5a30c7212143d48cbb114631ec514d0f7246d24b62d185970729228e2d18597113f02841ca4891809a3362447c5150a2600eca1b48738a1e14543ad82df24ad21be10480608f5304143c4c6390c5210822abc4250a22144c215842f1ad61e646b44553809207fc3644537819a036464944238aaa154c16542b79a8205cc0ba8c86814b14dc15b8423014a0bac17a85571561029628782b70a6e108c3c480a50b3a16942cb851105d60bd45588afb033a42bc3d48249234e47ac51493970aa62ea23d4c2b7014a108c29b82eb15f6228c15c8bac8f130bac5cd4423814a14dc15b859d0b4a18ec287851505ae0b4c0ed82f50f52108c4968adf163a283c51487891856098c0d38cd924791ea628a80a50a1e076c29b82b70aa2155c4478a351535108e15b853705ea169431d82d305ae02942ce850f0a221ea4153886f0846224454d8c1719ce30d4131486f8a6e0adc15382f50b4a18ec1698515014a143c16b81db057225244a68aeb151607146678c3519711ea628a80a50a1e076c2888d2f1ac2305c0e28f768aaf16742d291e504bd02962888515014a07d43d48537056e143c561889f054a34f45b88ae310de2b7c4398aed040e18ec314829f1966328468781330aae154c8944b718a6e0bd415b489f814a143c28882b705aa14dc28a81f51a7e45ac56f8ae316e245ec44f4b718a2a2b0c28782df0eb52b0e15b82d50a22145405281f50a6e2b0c69f82eb21c52b0e15b85370c5218ec15185110a2a02940fa82a7054a2a5c66840a58a6e0adc2ce85a50c76144428a86290496443412f826303e21d1c8f281f705460b7c66c875f158602946aa4ac38a1e14446048f7720aa058480540a5911e342c6418d2b011208cc0af80a4950317f483387ae9453358492782a72195228e525850f173614540ed8a8115f51ea617087a8913f35841528d46911f34bc69d82a523ca34b23d4c51505c6143c0ed8537056e144435b857718ae34ec6b082a51a8e07c4039924518c114de514851116d6227c451850f16d214544478b770c921ea45ba85550cba35846aa8ac303be07d412590f11a561fb43f5813701b21eb43d194090a6e0d0c33e47a9911e2ddc2888b6b0a1e2da42a98ac30f5219745ba4ac39452355415b859d0b4a097c6a3824d15511ea62888b6b0b9a143c5b4855303be14d490b87a8911f28a42ce85a50a220b8c35b8a4516e2315c6aa82691552097c3a3888f1a7528a6287851114522ddc35b857694532b0c28785110d7615da15bc50f056e30cc5bb851116ea28a42bb86bb15872d8c24a89b49453144415b8b6b0a1e2da42aa8d66911f143c5b482e305c229140e28af48d8b311468a4423a862223215bc5a50b3a1b141318a290d8a0adc8578d571a962b0c6988fa3006e345c09b80d9111e0b5416f8422911f143c2888b23163a223c62f44238b4a1674362910d084618ec31482e70ebe0a8c54b8cd919ea48344e490b526e948360a38a4b20aa05cc0af8c6aa15f16742d28511279135066658187191933d667a8cd9807a1454289809501e600c265cc59d0b4a098a61ec5b10b6a312a561c59d0b4a097c8f28d6694530a3c362859d0b4a144428a825f1a2e07c43a3807d197240a49168cf502e633623c4c6bb18ad1b1621182b70a1e2b7c57686490b6a1e2416f82d715362ac44c386c525dd1e2615b842315da1e2456c8495130d1e263c482b70a1e261c5148a9b146a34c2514c789056e108c57685a30c7618a41518493159e42bc54b8ac3023233623c4c2b71452108c576850f15be16d432485970a2a070c0ed82d51562261c140821905861254249874b15b22b3c86690b50f12508a211c2e1084528d656f81c51451108e6ab82b708462a6c1718a3505b22bec140821905861d2c3d68511164616742d286b704be2ca49c18b2c8847)) (q (ReplayFast.packedGroup 6 0x42a411881f704f235425d9c06b0ff92ec606c80d318ed2de627a8c7e95c742ec6b983511aed28a609c812b19c51b6e36d925f194632746488c67190e32641a8813909ea0814069888f885a1b32425c5f919260e6c6a64781809601246a146eb827204dc6ae46db806e00cc63a46d9806a00dc65745539a1605cc67344e79b0249ec6bb44698762501c1f8439799ce0d1466f423d9a06342c33d8cf2821f26940e489b88157123c4c840018002155c31c8629191a02ac087823d111e107211ec5570002323408780ab06be1ff468a8d11040e347c06e8cab026600d4289835f009a01042d185970a2a083c1088d0f1a1a48f4024823d1a460e4c046803101ce042c37486eb1fbe1d0c81982ab1fd2332a11ec45f08a5043e28980ab009a01042d185970a2a104c691823d1a3e0e4c1a680df011a00c4078810f0222332c8549257025e07dc1078d0d1a2a343c6888037055606c406e8396847b143c055889119d2104c691835f0a220e1c30583d918e215ec68e8d151a221e040b381f700960d0c09d84688157154c1c384e71a1a18e43149055015632ac20e823d0db102ae1c384e720aa34ac20980ab1a29154e36d84130aa6348a36dcd1f0db631c406b8cab1a560d3c2738d0d040a00dc02680410b3a16942cb8d111876183482a8249109628a461a8ccb025242c2514cc711ffe259a36dccab0db604cc68a46db9a3e1b6c512c0dd1a211b6e69584e71a1a081401b8d1f069e1b6c36486e5009a144c28a8041011a00c40738cab247a042a36dc6390c52012c0238d1d19960d4c7f4841c89cf34ac2d1859709ce0e4c121875e8aa73454695867b0b3a165c61d860d0595139e28883d91a3a0d141c38c710066143c28a8d1509ce08c40ed90371a220a3c68780d5053e32ac11e8133021a1b942a944e79a2a082c28883d91a3a0d14025838718e202ac2098cab047a04cc688846981aa3ff2055c38718e218e43148d23083a0d4409d867b112233a48018167011202ac36b90d10db611a427284e7084a349c1d884da8db3104c6388a250dd21b6405680d51a21289665592db1a29223e1c3878118e2344406a84131956345411e8133015a1b5c373810d051e495c91e47818a1e1454118875b20a90f661d69040810f2b8c15940018aae00041ec80868dc316bc8f046d39afa0e6c6bb4559933610ae4c481c9131510a640a882f039220321ecc5110732410431786391a3a0e6c1cf8d1f1a4e0d6c1c38c710066032c95786d70dce43441ec84131a460d0c54b8ccb08b210b4973812f13c607dc23485610ffa34aa1ecc6390c5232ac20e81af09fa332c09f839d887e11da043c557010e34741ce85112082014c05a859d0b4618e431483c324a62f8c20e9237085233a21cecd1d06a6144482086390c520ea4693819519963fa454b841c810f00042ab839d010d02e609493f0810f347c1c38c710066021c06580a70dae1b4c36e80b904960f6462d8d0f049e34421ecc0451a560d141ec8d23082632ac68a813304161b2a1ecc045256e34521cec321068200042ab839d0b46167405a83c907820344022850f0a2233a42158299199627444e98817246e223c65580e70252114c1ae81af24e61ba40fb85590ec234ac1ec85f50af510ae1e48be2873b063468b4001816a155c2ce85a30c72143c288800119d20e741c38d1f0916059465584131a4613cc21483c11a3a0e6c0c78d27031a051c0a482b716f22eec5de8bbf245a48a416d84cf014a2f0c2da8649210910a605a859d0b46144482090470786113c15b439d99d2059c638411b82362eec2498bca823712542488bc2800748ec00184290856337a001cd73085e338a000c11b000202d42ab859d0b46349c655823d0786347c068839d0a22410468e8cab047a347c69385a30c7212140b784e918e21b8414c8ccb085e4d3428890412066347465586390c52107423780028533013c14c46e18c5e18e45d888c108ba0a6607c888e847b0e1c11e411b8002155c08d83870531046e00080450a1e14446558d1f01a21b84929922720663474665839b025203a4688811b0ed60f642fa86f38aee30ea08dc0350a1e145437386cb021607dc100828f03b23432001c0e902522ee400186e90de6042c08d82b91a29000e68f850f0a221d8400183d903ee15f461d46e18002114e31c862908390a66655823d82de31c2000c5570082165c20980f308a6000411e932520d508f668f8d23016a16742d1804f00a623b466583c121ba347209eca9708b10006209851106b60e1c0009041008a143c28a8d2318e2347404380cb0686345409d823d00fa04f408981d91996343421680210ffa1e049518d2a847b345409d8343006640a414f8d0d04061b2c36b823d1a2100061c3841307320f8469383a9144a348c6388d1d0066021c0658d15000204f491a8ccb1a5610b433d82988003345409d8343008a144428a9029237a0a7c6658d0d085a080c36580010dc20aac05c8d0f049607d2512c0f30c5e18e48c4845888a712742d18639090a28a424e85570826143c2cb851117c60f24512934b07d641042298d231a3a0e7c2148bb3176a2edc2d785cd23c22ee2512c4130a2228948208c09073e3472512c35b093a104c02280b5008218bc2ce85a30c7216942cb8511078e0f8c0299047084a115c09e922d010607dc6918c7109ce) (ReplayFast.packedGroup 6 0x6b2053c06500c2155c288904107c20f7c04340658002155c021841300c20e1c9218bb100be04c403292950002155c021841324862ec402f81310dca00240868c79051e0a4492b8c7480cb00042ab8043082601841c392431762017c0988c83252a002636a86e50012029a030c59700c202242d183930002017c0328275015a05ac0ae40ad80be0004056816b00960d0411e42758a2214540fb81f124cd08f6000805f0262021405c8d0b0532339a0aec59d0b2e0184306924c815b155c021835d000235dc9298fe90af50196021859d0b2e0184306855708260004032924d1af9018628785110aee0224000805f026200d42ab804306ba104c28785110bea4a742be806b03ee083c03090410f0202b437386cb02ba0d040328d5b25b634da0aec05f000234d46ac816b25b502b6044800100be04c4382816b03590226233800080c3000402f81310aae010c209839900c21c143b583d500ca353c06c81ac80c3165c2ab85a30726000402f81310082167437380610782023483580e706a20422030c6e70b2e155c02185a30726000402f81310082167492983c3011a41ac073816b0211017e2ab804308260d74000805f24a63fa4661817f1949017e00085570086104c2cb85a3197a01841c9805f047a0a64652808f196a036465f834109ee02241ee876f0e5e05ec64280df017e1d7c125823104e9017e2ab80430826000465a80d9197a018465f834109ee02241ee87710e121dbc39785970b460e4c0d6805f025609dc652824b0532329c0ba9271190902262ab8043082632d428785110bea17e42bb8cc480c300042ab8043082632d406c850f0a2a0e1c9218c6900c2331465b8137011206b438186d5015a08c4119875b195d02262ab8043082600041c3924318d232dc09b815d190a02241ae84e509d6330c1d891f282bb00042ab8043082632d406c92af0daa1c0c0d684eb02f605d42b08cc280c3155c0218413196e0d142ab8043082632d4104838718d200cc00092430096036409b806121b21b5c27592af02ba330c64292e1194d0f6602185570a221b6c1ec86d319f51b6e64c9253193d1b4e28883d925c235d22bdcd8302fe339a2b5c0d30816470c0ae4561994a489c65344e7868a3f7a236c10d0dca4a521a8c16b000108f62ab8043082608f4000415d82be4a62042c15d01d649ca021c001008602141a8816d16f10d46042800102da021431c862908da1074021800118fe04e40b08c6d1122319c02280cd07de31e463f850f0a22320c1a8867b04160acc86483eb1262108c491408588da02141f7c50f0a22227a044c3ef188d021600084e70272155c236835b0c7218a420e80430a2214545d8808503e207dc2bd856b011249748238ae324be1b4c4488560811318a404285110a2a07c403e863920b21072042c4e708da010c000857b24ce00040218bb109ce04e4287855708da0d6c31c8629083a0104288851500662a5c92e904715c61e043648ffd0daa08c405392af010a022436d906b022203cc0ed900a8db7143c28a806b009a075c36d456b8ad63552369c0330a1e3ff4365823104661b5c81b929919d915ee641856b89ea49341f5926c8ac300cc28786cb1ffa1b5c1188233255e40dc64844e78c7218a420e80010ac232740bd84e68ac318e4314841d00022244681817309cf2a5c671446d97c6010e0008557070e010c233c0db01b2353a021c6390c52010c20e423d82c205ac653406582d632fa021c57b0aae0e1c000859d0b4608f44488299246e014c47683c10086328c27386d31171010e029829914521e5c92c846d0dd6010c3b8878507ba35e46b88ce1085a119a021c0430a1e15ac2aa8561100201922b5c0430a1e144448f88030ad60192375c50f0a22158c2ad891e88db014c14c8a290f2e496437587710f0a11b46bc8c9d1ae60e6c1eb46eb8b46167402983c100a2010c14c8a290f2e165c288860d24ce01943ff88051006212c6a24553809e2b7a11ec5570af6000402085150a2608f43758553249a013c0788d0b006202340ba8ca28dd71f842ab423d8af6155c1c38001047a17d40b086ea847b00040b0857b0aae0e1c6858cfd047a0b2c2fc8cee8fc30e1c3f04553a49a154a3f0c59d0b2e18322a9c55300011bae6818cfd047a1f822bdc55706be15ec03e87fc852f193414b457b8aae114c000838724b214442bd81390dd6014c8209047246e0e648d784251ff22ed467e816102e627b4670847d089e35ea5dac34d07ae431423346eb800215ec09c855706be114c1c392590dd635c41a687fd00d607dc1078211246e350c69a8cfb009200dc0b090d88dd715ec2ab835f08a600041c392590dd61ff41a1804b027201ac0fb8211246e33b401b86cd084a10b49148cc68dd715ec000855708a60e1c92c81610686012c00081390aae0d7c1c386eb0ffa07dc1088bbb1a6d1bae1a1804b000204e4287855706be144437585f507ba1dac868857d253a119c0fb8425085a1b2c9148037199d1bae28785110aed15ee287855706be114c000838724b2168c31c85111af22ecc91b848b1a0605845dc8d7300960d045da857b03ee08443758d39177700dc86c4bb9800205842ab85112082411c8d789ed02e611f4671844f1afd2ed62fa855708a600041c3925906be2ecc91b8d031af20d041ee876f0e5e05d464e80df0ebe))) (q (q (ReplayFast.packedGroup 6 0x196c01e8041122a249c42888c90c8a12b45c887f90fee43343d191b30cfa41c4445845f11b6195c881430f893a402418740a586b2029432745c1807a00ec02085c08c9f015c01e803b00821af42e0c41b0a060e3a02bc071007a00ec02080750ca2106c210838f07f6015a2d6c07100de00fc020807300ea15442b1852b218102961ac85e70ad619444a780a508ce43ac47d857b891e24622b5c071007a010403a841b084243ac8f84561807e010432985bb0a59119e4888022873b0fd438590a486b30d642728071007a010403a846700de4a5c1ac84e50076010403a86b10739107e8a8913886b317c4038806f007a005c02080750d660d641138561238218b431e841f04c611dc94b80c08ac31acc038803d0032005c020807502aa4e8c233c47708350e5e316846686b30e5c35983590c86207c038806f0d2600ec00c8017007e01cc03a88a902a6051c29b887d05ce09fc10e90e727aa092448480c10b5a171494b915511fe160409085631d9205f47944397872e1acc3578914872f01c401e803b003201d427286af106225140d3856108ee048446d846109563a4c6ea8f7d1db23e5c0b181931e4a0e5c71945619062069c03784e50032005c03a929727461ac446488f702aa24f41f883cd02923c8a0c3c18f030e3b6a2abce35031637f229bc03d0082195ca1884678c7a1082206c6250c621082205cf1f23923b4a1eec1371d550f66456827511650f562da85b9108d0e761f8838e872f01bc00c8017239a0d4626a80c0858f0b1c47184ad11750c4619a845c861f223443e84a310f50b1e25184b9117d0ade46f803b00824e1c15b88b7119e12b4a1288d0856f0adc25a84b311990ade46f84b9116d0a6601e804108de106a13ac64f0b8102a625e84c51179003606a823325ca1c5438887510dae0c4400680a883c717e41a79126821b41148d381ec8207103420a863e815b04344de81e3139209d44db829913720c3c05689c3058e0adc0f189c9138a196c08186a0856f09d44db80ad1386179432b898b0c821fe43fa90cd0d823fd44ac86530b7e0db41f089bf0b6a2c3a056c1e31392271432b898b0c820adc0ce855b015a078c4e4810d137a0a644dc8275136e0c3e2518feb13750ade0f189c9021a26f42588299137209d44db91b70aa2078c4e489c50cae262c32080ad815a2e3214cc10d137a0a6423089c48533078c4e4810d137a12a414c89c3138a504c32989be8533271432989bf05320adc163c6b7138d0ade08689bd03c62724254848f056e26ea14cc1e31392199432b898b0c820a643f542b784ea26dc1bb85b50bca078c4e486571316190431486271fea25642df860707c225cc58790f523590a663d180ad0d0109d608689bd03c6272425689c51722194c32887f5137e485c4e3423da36e06720f1c1e3137604344de8651091e271a0f1c6b1138604344de89c50c82194c32889bf138e16d42b181e326ee42f44db41e38f7e1e8c83893ab1371043608681b18d662722086c9c50d7619444e386571316270c97d810385f22682056c2b91341017e000830b11f101762cb85a300020c2c1c6405b80020c2c2d18597071a010c0448103021a02b40648025016634440678c8d0486343411e91e51a1e06c4000805f1a3a0bfc02e805b0d8a078c953423d80860004185907b0002010c04486391a22033c64685a3091633a4185850f0b2e08f424a8493180a406c8f5423d80020c2c31c850f0c5227bc20c847d091e349c27e89fa815b010c6748089015a0ada086c10d01110576000830b0f11040e0448103021b000418586390c5204340798420821b010c0568c8d019e3442081c0890086040c05682b719d1040e31c85a301120434012863b0206122c02180c901660b8c6748001061618a420c92ab02ba090c064804300ba016c000830b1a1a34440678c8d00be347417f830f0eaa41ec10786c51a1e06c40f1415d8a1e2834608849108fa30a427e8d26821b010c5128d1e815b00ec28a85130f19029e317863908b20d5492e408980020c2c496405f875a017a032c66705020b1a02fc5110a264b32021c0d9176214dc06d8d4f00be010a030c16b02c232d491b8cee80bf05fc8f583b11aa5010e669829924aa33bc0bc8d528003155c000804317620e1c04440438002155c0218413014e490c2cb85a30726018402f81310a1e145427580ad00ca07dc11e815d0dae1b9c086828f03b20fbc927423d8412082c6a440ad814e017c0218001015a15ac640925318f902b600080a70b2e168c1c983d902f6155c021835d015a35d47f48ce4815b494c66f922719f50196000806109d6155c0218413014e490c03285970b460e4c02f8131006a012c19086c9068a02b42b5815d0dae1b9c0d783ef1a16360c913839682bb00042ab80430826017c2cb85a307260184056856b09d6490c95783ef1a16328c9708d82815b143c288889f1905029e03084e50002155c021835d070e029c09f84f709d60e746bd40a78aae0e1c030800109ee33840be8d6280cb155c02f80010dca102c0308009035e01941c380a7053213dc67040a780c2000427b8cfc80cb0184021800118da31ac275922719010186000805f026200d42ab8043082601841c38bb12486019405380ad0e061c140048c7710de31f2056c0010aae010c2098061070e490c5d8805f0262) (ReplayFast.packedGroup 6 0x13c27b8e6302f63c322e0c053009a3e4c71a839b1f1916b648d857b91fa124441b456b87be44541df91e3065908ae00b822b259d158607c8bf5227d14de11f824507770eec1db85aa8547195c151452b887e2d721ecc7690f890c3e1ca839306b603841f842b78b5e16c45b3429982660a4415d42758066032c363426f80f601e42bf4237868e0d3c7ea4235897e504a0cdc5af0cbe11848ff40a58cbe118421340a38f461cdc33082b90b1e0abc2a8935280eb025458f40718b66085c134823680df028c137823480af09f415c8274808300dc8e2403d845202f404f403b844e097a00bc53700de01d403882b7002e1acc01d401780e20adc0378075002e00ee1f8803b00820e3a00bc19b056e250400b80a50fd61e8c02b819b129e192c0cd803d00820a6420d894911be117c2d6865f0cf902960cd82b71282015c4a792b9002d01c60cd80a500e221c415b8941061e214c13483d9002d0c3e0cd807100ae253c41a830f092a2462187c03b00820f7c1b6830e87b3015c0cd894f0b62029443885d31fea1c843f6892b0f6214aa1eac5b1274d01ce15c82ca80e31acc94b807100ea11dc01e8041083500fe0c081931d9d00661488f44802f0adc44280a510aa015c445819b111a01bc00b80750d6621f405f801907e221dc1e680b7095e123c01f8e6310f6134c43c401983362234359887d00ae222c4448071003201d494b887908ee048423080730cde4e84247887a80e7005c052806f017e222415b888500e601d4441857f0ab63f4473281931e2500fe0cd888d0d6621f402b888b11120adc44285b1007e197c23091ff1fee22021c8d13d0b1d0ade15b82d70d62066c0208c27072223ea15bc2b7033601c4037807300ea158435890c08723015c0cd894f21d615ea15bc19b014a0adc3588870856f0adc02b819b0d62253c45a85b511424be2163c2a71f690ade0cd86b111190a4e10d877884eb19348d1419b856e0b8c0cd884d05260b1c13a819b04d20b2a13ac391033622240cd884d056e066c13a81c5056e00fc01d8ddb007a3a6416c83d502d23d1213ac2751249066e15b82d9056e196c1c8829307b2066c13482e3107e0f1441d43d98cb60b1c14988af078a22120cdc2b707220b8c149819b07b21b4c9a3883e87b301cc1638075056e09d42c08293033615ac1ec888105e24c422b5c03f0ac63de47d082f1038a21d21c8c2e1056d0c3e2e48390856f066c163893d052600f401d82b704d2214416b883111660bc46ce42b783360a4c4a282b7061e1eea15bc2b703360b1c49e82930bba17f4295856a856f066c163893d0b66214416b82b7116514ae2fe85510d890c3ea0d8898858f066c16386b7061e222c29586b703360a4c4188ddd05ee2262295c1c50ac2249a1eac29310224edc41643c584fe479a187c293058e085c2ee819b05aa226490288b2858f066c35b8851128a066c01d803f056e1f0445942b78cb60a4c0cd91e704fe0b7c4454293814a066c02b886a8337066c2fa85c10d264f7a0cdc293056e0f140cd90eb23a214aa0cdc19b21d6474418782f107aa0b1a187c0a5061d0f5601d803f0f81066e0cd85830b6a1c2c01d8041270e0294038806f007e01cc03a856121d6218c4618901095a1a8c3fa8fef0e0a1f04456419b833643ac43e848f23a221ea0cdc64b03364574384419b8cb6066a1e2c2b7007e22147fb89210b6a0f541e2865b05950f56052886705ee225a1e2c64b014a219c2ee92fc856f0a4c01f8041056e16f41e283d48a572104247884287ab029416a82df0dd60f5441c883d04362b5215bc2930db6225a149c0a5007e0a4c15b88671fee248432490f305aa22ba187c809092a217a15bc561014a0b5415b886310b2215c3248ba2856f16e4118869b0bba085c87582b7058e228434f42c79152123c45342b78082309a149c5b9014a0adc333829310ce221417b85dd0c964bf2149c0a5007e010438a819b061e3fd413e82b90fd61f9439887a31fc20a4c2c7908b038a15442958862833700ec020938721d6066a15bc897061e43ac7fa87e51fc21a6c01d8041270e066c449906917220adc24e8bd3058d0c3e2dc869b014a215444485dd21d60c3c8f447158c86192c444470b8ac22202384c0a5007601048eb90610bb64e1c42d470585e21f2236dc6db03921bae16f82d5107d1b6e16f884c8daf40347f084b105e64772369c85104ea211a05cc04701711b1601f80410a55193e131904504b915ae4938563127902962e080a488cf128c8854359895a2e42052c0a50d3601bc01d803f008201d47fb80570d7a179c87393870b7a066c1ac85510c1a119c47f8927091e239c1b8928088cf154401d8041270e439c01f8ff7014a15542b583d508ce231c48284ad0d89119e873803f1fee15442aa856b07aa179c01d8041270e144423380a5058e193c45d86c58bb647a2327c493103515ae2de85e70c1a0f2401d8041270e029448a88c9126a12b42ed8b910a221fe423388990ece23dc0e4836911660e84113917e8337015c4a2819b00de00ec0208075091e23c41b89281071d0d6601d8041270e015c01f8ff706b20f5432788bf0bb615ac488862900460b1c8f4464f807e3fdc02b803b00824e1c1ac86430cb600f4327867d08be106a327c03b00824e1c3ea8fe1091e15ac488862900460b1c5c888ba86b3)) (q (ReplayFast.packedGroup 6 0x2932418c49512c51a0615c86610d011d6e2b1875a905b41f40f6482784220a8a158c2b10839207e139929d0c02153a083d06d05da0bdc54840eb81d6041a377c653083903b602380ed06861bba40dc65b09461a720f1c20903c5204631987698d1e1da2404c2f123951df64b4899b23fa271237bc13b0ef91bd688092712711162e2a187468b0709a49994553822a00ac0ea430987fe0c2228fc08f02a508ee84a87ae83830bdc0e0417182e2240c28f86b9126505c6413855311d600cc01a9003028a08ec0d381708477147c499855311d6402424e880912721a2c01c8001006600dc37b86f50e3e3f84498865b06b2442c34e88c5125e162c2c192d1271208ec12088489013147c35789328aa7209c28f893309221ae4481451f904e147c24988ea8a3f209c28f891d092a154a28fc5b50c92147c3ae87eb0d29154e55989028a3f00dc01c86490a3d005e00b855282b3005c0ac4805802e2802401c01717d5200600b9400852b005c14a47ff802e28ca197c017065d0c6600b83188ffb005c9874225802e08923f0c01726dd0fa600b83e88f9f005c83b47c5802e421a3e0c01725a51efe00b92448f53005c91c47a5802e25f23c6c01718a508b600b822c86df005c1b743ff802e0ffa2bcc0170af100c600b80308107005c04147898d221a3c0ab4785825e223a0e0c1e103811e0655682f705e22cda0f2c63903ca00023bcc68d274907060e087ab27dd1dc682d87ae885b04bc216839b17691bee17586fa8013034c004476f8c7a2c523b5c03719911da632993f48eb719343d242978b6e0a5a36dc5e50db508ae04d822a860b1a448bc41f98b3e0c120f3c1f903cd170625b90a487f319142e0437981c24a7a01ec37900790dae1fc836a879713541e547558cae45d2397c5bd161d1c9e33787268e2b196c51746f18b3e4f4a36dc36d27291476323851c8d7f19cc5cf45cb8c8a480a2e0c65b2615161601c928e8af708749ea42dd8d823fbc13f8abb0b0a0b0a16dc017063e10041ff836f015e0e52054c04d00a602a41df849d0af61b6c26e837707824b7c2f285eb05b6242c43486f105f61f3c3fa8fef05ba24fc41583c505b222c21e2c14712190b7624a882a85b702a42bd86db00a601341df84dd06ee0f042f585cb25be127438a82dd11a6218448386bf0fea1b0416d87af122d0b6e469866505b621fc1e282d911550b7638a80a90af61b6c029804d077e13741bb82dd093a1d5485b87f9219a1cbc1c6830b258e170484f89288e5f12542d8838d06163e1c397475581521b6c029804d077e13741bb83c10bd617043a8c937092a20a238ac0a90db6014c02683bf09ba0ddc1e085eb0e2a1d442e089368ea31924351891e8e2b1854054857b0db6014c02683bf09ba0ddc96f871511a6218435f82fb0fee1cdc8cd88948e2b1c54029804d01520efc36d84dd0b82237432486a311a91c56029804d01520efc2bd86db09ba0ddc2e08ff3028a1c5441986490e5f1a8c4124715834e4b0424a889c8e1719cc9b64705a21643d44a946db8152014c026836d078217ac16e838d06164b7c5d2857b077e127436d890b10c2241c17d87cf0ff24334034806700d601b484f890112a60aca36dc0a900a601341b683c10bd64b7c5d28feb0af617043d48663213e01a4033806b00da1c1424788ef10ba23a436d88f48e0b21b4494893f128e1b6e17d8a2e8b8302a41b6804d00a60b741c98067003a17022bdc0a912361b6c7f5857a8db71c1436d859f009a014c05482dd071a17ac49d85e51286246c034806b00da13cc27b894d1fc611dc2ad8f988e0b1b6c2cf804d00a602a416e838d0bca17ac470893b1286246c034806b00da25347f184770ab611847ee46db809a014c054836d07810b762ca8599078102a605486db05ba254236dc0a91236125441b45c185c602ca172c4e1201102a617286db095a02a4029870506e24b2438585c109c213cc397839b1f16347438a472f8b8201346468e330e2b10f41b8868f00ce007c00e92b302a64c8c009470b85ca13dc38247098302064c76b470581520dc496482dd0db61c1405b82e500ce007c00e92b302a60c2c0008709173a1af2384c80b092a21b2382c6db05ca12b4054804d1cc61384201837105ba400435e85bd26f616f4028804d1c86326c033801f003a054c0598e31214640b40d3880d101617840f088288dd7189431584588db70b9436d88cb05bb02a4033801f003a0dc42e392c926f6054c16e80b28db7125440b46a386e2427a172c0a920121a8c27042db85b60b9441088ab201e2112369c65b240e4eb2351c4031182176c262806900ce014c028804f00d601b41b8909f12021a8c22c8673067a22541598907202a19142aa87f9219a1eb498486d310c216542cd825e8da70dc40348067003e00749bd838d0616045405982e5220e245a351c06900d6019c0368371213e2404262845f0d460acca09890a8d470dc480190090d1e007c00e85bd071a0c2c2088001086e16b616781528153137c2d680a90d46239446083690b821b4c84c87f70fea1e8c83c86db00a6013c0bd8f0707363c3236dc8e500a60144026804f1c8a383c0b9847f0c2618641fa88d308aa117c159917711291b4e026804f0d8b06040be8e0e8d471b1405486a3117a123c46546c581521a8c45e82d90e9e2292351c5c1009a) (ReplayFast.packedGroup 6 0x241488e051b624abc02290da801302e401a8dad1bfe011400486c8918f393c0be8e04918b01146fe48c3806a49aa1eec87b07b922c6762817d1e7107fe7448f531ed607fc45e43d387a6036c7b5856f91620aca2b3c133026204a4768455f8ade159c2af8c4084a706cc129818102fa37ea45fc2eb155122a645480d301b63792454cdc901ae3d92065c8a91c4e032c6e440cd819a230445f48bb917638c2460c0d701a2361a45fcdd3019638c2066c0d301b603346c748bd9eca3dac767834f017122ee3848f7a917305ec0bf8e4c916f04dc0958e6a885f10bc19248b5809a037c04148b3a3b6476472548b18ab6308a457c68b0d7911b6098846c915b13d47e1476f863a020a368c76f0da237aa455ce271d9e06547b448a981a603346c54875836621d2453c36508ed22967e08f6102fe3bb2450c5b10c862a0244fcad704d229c2436d0f10c92477a413c657104e40642bf47b5825a21b229ec1310f690afe099853d057d22767488e7f02ee3aba04cc22901320982446c0cf1c61211e1a08fda905b05ec76148159e1e05f47e6481389ee13d47ee480f9d2e39cc0be8eb28ffb0114704400b9bb2035400547e7819e03546c3400b9ea23b746ec82010466002c05c47d5868a02e2183d15906660c1c2104785808e1e123e8c18302f63c523e7c18302f639c23dac13502523b623cdc12b027239ba3b7c17b030239b238cc17d1c211c560bd81811e05139e02584e68da305f46fa46c7849a09446f8466b9d2e02e476e45c1891e12544fc45738b7a4fda2b8c3570886155e09f84768a7300e48a44529894a508228dc68d0d1e137214ec657053a18fa23dc049008a3892224c44908f608240fd8fae88f711247d481ff1f7511260fe820b040e3eaa180c4610b810ad6145876e84f719cc22c4267a232442c3b142539d823c7c0bd8e18836706cc0c68177031237f20d9c40b02ea05cc7034187833a061c0b981791c1d06760ce81870aad06767098eb9032a3c9a006ce271c4638dc712800d1c5903be0e48a1c81371abc510401585062274141863d0c5a005404d89be802b0a0c4e28643002a26f41438815050a0dbc4d087cf1392199c34188910c7a09ec31685070b6a06743cf87d50892270c1f585bd071a0c2c18b80ef0f8106763338fe10da21e6c24e847b201226ea077c63b0c6e146c4a98555138606741f585bd0bc2024c1c94015850600544df863d0c5a026e7fb831f0fcd005614188910f9e272438a801505060a1440a82870c7618dc2f3848f111a26ec2de8623184e4b5c045c3170061005614189a10f9e272489d87f90f6225cc04d89bf0ffa270c00a85510ae622040ce40158506026c4df862d050a1f3c4e48891134244ec3fc87b112e61ff44e185bb105a17743fb87370f5a1c943338683101e204c319827b21be1c64294819d12b2070c28481e10cd614e42dc821703661ed415a82af04a6095c1a283010fa204b4133808b0ae21b1c00a864301dd1ff62d88a7d0b062aac4ac409b92e60a0c143888d01360a0c44889a10f9e272431e828522761fe43d6889f033a16d424789bb050e1ff444684830bba211c2f0871593861c544e2489fa6122712423c7ad0c7618cc31b80230b56270c2e492f712b2211c0ce409b8136054a446c48f200626ea3fec815091e1ff44dd43a583c2130419183a48f9f0a0c3e786b313791f3e141888f050618cc3e785f10d5a132c4de86b1111a270a3e7c2830c664e844db89a1102a22441438973016e1f3c26584d3137a04944dc81191c0e1ac486989c3079a3bf23e7c63327420a1414192130f9e06740fa912f03c2390244ec2e1138d225688289ee9123224444a82f311330bac4da48959122225c44c889d112a0bac35789b2913b0baca0f489985d61acc4d4489785de0bac4b84895912218cc2f886ad05d626c444a89a5091e269c8ab84d51356066c4d1489589a6224e24789a691230a0c4d082f505f225cc4e486b30d621abc4de89c3111a271a447c48f137522364e2848f13764e8c85e89b922ae26dc0cd89be911708642dc8913058522262ad853280cb05340324885843a220e28785c50b551a7e10c869e91034614845473981e6473a1d2c0b70bbe42cc54187390b220e920acc04d02b121fe0db81d490fb18b431e841890f704d409c813b1d1521e62d1859d078121de04a809b04c50bf609482fc80e701cc59a418782ea061a43ace151e3605ec75e4587a5de3fc42c34871837a07c2437ce311eb2093c7b2486d826604dc734486b9e6a3a0c1488f2a90d309fc1408af48cc7199c33186651689219e134829290b321644de8149170121660a3814d13d9215642a885917de12dc606486386da21862f583c090bf3fc488c485d80a2083c041485b84324f7242cc4bd2731215e25e84c513990bde17b897290ab12c425584a517c9214e17c82fb151d214617782fb1671213655882f91539212e17582f915612126106825e908f09a410b9180908b199c15748439eda3d1c1488e8c90833b1c0bd8e1e907f192c5d1483589624462418c83114f228f441f8a7b14ee072416c8a46906328f441f8a7b106229ac35d8a7714ea190c981883f106a29ea41fc83f0d6629aa41fc6af106229e241ec0c7018a009c03c81ec907719c48c648398c7e10641858000906b12f425884c3098a29845358a5527f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2041d5410b826e1612007c70f0216003c07481c71d951e463e2890486af040c14d890482b71acc0ad85ef125e0d5c0a0892108ed0d5e1ab892f02b61e44337840d070e411c1b68b7c8f23056c497928486af056c2f7892f0f22050423b8b5f0b46166458e8357077e454c04082650d1a0b7c08a802b03e21dd46444791925e056c2f7868d0bea0574132836d0b92181c5af83950b5611dc18f83170446087c03e80690b0200c48708791208e32245e441ff8dba07fc47d85f9126705bc6e9416382c61b72497c15b125e24cc31485970b4600040f2830b163a0e32499c5ef0d1a0db4498c5c9048216aa497c15b09aa1aa42f7868d06da17244808395163a0ec4208815d252241fc495c157036524a60bb817d1d9121e69298878924f0db4986492582d61b42365c6cb0e5609c412682511c49248e0b68da092430db45af48fb91f63a2248ecea11e9605a46ef43e78ca6143c20983e70a5915be2b7891887cf050407b83e7020521d600e81528fab21d40ce431b87fe0c6a0adc68d0bea056c27f86a904ca30bc3ea84150826050416f81151fca03da48cc5f51231245648a816b02c23a1248ac6dd02ca3ca23eac15d02b61aac3468915048213fc12385ab06e2136a2b3c7d50acd15be46d84950add246e34682a127692466932924a922b056c27f8915122f400c26d433986ae0ce248ac2d704ca17d461781571227120c4804911847e2d1a486c1a70add242e009838e82c73c8c0b18dd2920b050489546f1a42617c49e4415b8d660b7c16b815b048e1bc4482922d23d606ca482c5f50d1a057448289098dbe06ca482c13f08ee232c1ae840d21f61ab2378d00902ad056e359815b048b104c58e838e82b71acc2fa826502b618c4242415b8d66056c3788265056211dc09f8905048a17d41f88393221e06ca482c5f507e2239c48046f18bea099431284858de21ab20adc6b305ae121448282b102b611dc07f8069100524161fe815682b71acc2fa82df05ae12140ae921307b6099434682b10c7e11dc1f886a700fa4414480859911ce0dc490c815a890b189431586ad0b3e12140ab490380260e32480c5c9072523fe0b5816d1b4d23f62fc8dc291f705bc6e441ff8dba07fc47cc16f1bb123de109825f11eb06dc0ed44278b5e109a04cc51100f2083c06080c50bda0262213c645234a109a478c5cf17a123be45e93568637194c18d803091db23b49c044418ca61102130c5f104c123b621d921291d70a2c01848e78b324daa184c3090061230e4618e9080333a2400c8f5e91c716c487692b891b72e0c99b8c4291873dbc1488f4a810b04c4042433f8256161215fc365214d07fe06a81fe801b00346c340d5857e035211bc8df046e3f6419f8fd6901f05f40bd8e548ffb012c3fe41a98da205f40bd80e90352396a2b3c5671cd204b474546e98dd205dc0b98eec8dd33cbc0be8ebc88db3d8476781931c4d0f4602580471e0906ae08486e50e06236a004c1ab102a4e0437482bf10e20124407800908da0f4446148db89ee06b245ec3650b024b6403e88e29153236c0c081831f951f463e88e67030a239a379c1f703e61122374c6e9025604dc77585f91df5157e2fa85110de50afe06c88a881ab22a406e80d51ba506ae45e903b0dba002c2fc8dd31ede3b5c06a82bf0ada02e20d4c56f0356157c36481a891d300d401b80331b2d002e7a88f751ed63a5c148800a87a717d42bb903b117a19ac06a83d31ba5236e2758e62916722cc0b981791e2922ce764817f1e8521d60c3887511b617e44594337877e0d5c19b48a5914a239447485f91f9605fc77e48e99fa6239e0bf8f0291cb3e042fc8f7a917b40ec36e8f65117a3722470ce3711c23b72471c357218d0bf617e86d0835315bc46f86d1035249ca470c1931f0108de1a0823685fb1c5417e48df8aca15b42ae8c4085fb384472f82fd1cb923767348e8d032637ba468c4f721b10ab61568fc51dfa0aac7d842ad855a3bd41528ee6855b0a9c1568fac84a70a9c1568f548367094c0d948cb86c2038c46583f08dd304ac09b8ef483f7081c0fd8f54878717d444688d1078615fc374857691b71f4471048d186ca0d8444683c2916722cc0b981791e191c2676785f91db91ba6329921c87870f0c36e46c9808e1b2228cc1831bf50f0e7c2903b0a321ba21bace0b0e123bf219bc5ef07860efc1ba833691673cfc0bf8ec28093011c024440b81b222ca0d9c40b0366384c0c98eb887a703741e946dd8dba3a42467c2a51d99223644688b283ff19ac0ff48cd9d7a05e477848b782e605f40bf8f3a8fab04c445b466b8cd63e2476b8e910faa3e52335c5f90cd5223606e888c91974a5c23b48c98412080410388c91f4910be06480d901ba033c06a8d871b9e36ac6e983f107320ec41d68dd7085e3742335c66b06823e3a45ec3c901ae22f2464c1f7245e1122462c20304163e8218ac04506291b7674485f91d2d14661e4866b0bf222f215fd03b1d223d2c14882be862b00dc28c834b062909d613a86dd23dd1ba67c280b91dad012602580491dc91b2602480451c0106be02388c480ab0a44765404180823ab41028e9a8083080c1058ea2801300241a786c905223bec0bd8e528013002402a88c900823bec1028ede808306bc374817b1ca6010471d48c98406082c364cee302f638fa004c0350172) (ReplayFast.packedGroup 6 0xbec179884c8623137c18843b391a2055a1d3cbcd096214a20acc3b302b20e9c644825911ed1c6647087150e3121d64758fc090bf024c43a42c590be0b12475d34f1ec1096e04680df116a49a43af901704b6084a472c96912b207244ab48df81c230ba468c691233923362b783c6917b36ac0b78e6880ab015473448b99b0e05bc6f748b39b5608cc76548ab8b92239c1ca44b9897222ac4ed84a3139922ae25084ad13f112e650289cf097227b2452ca05137a273c4f684b9200922361278de090f337cc72382911c7121d649880b290e30ddc7f9472d8ca61cb212cc2592061030e2c0857700f2083c2ba80c28f031e044388bad05d22dd2438c78115d516b60b585ac885310a441b482d85c61d7a402cfcb26e63f020f3c30b0002104c2fa81bd06121d7c06f86df04e60ce4118885d0a5e079a378c70f0f321bc436f480395321d7a3f3cf9b1ed217e47c9479182c205b43c88dbc8fab3c6c79485f91e4503ae7938f731efe3a547ae8f4f054a03aa0f3c1e702d6058465441e7995a059478e8f171e3e3c6414882a503cd1f1624a8b128f331e640b0816d1b811e6679381671bad1e4647e8db68e87269c0e489ba8e271c4c79381651d291c4e0b0816b1d051c3e6838d268de334a40b08d088dbb0b5c8b682d28cd7123c4ce45ad82da367a0dec1bd0b5a36d40b78e748b5b059c0b28d948adb15b44998e9088db40ec0ad866b08d9157647d83c70bf215742b6c16b1245157647d83c70bf224cc36e43159d6a3adc6fb83151d410c26184800c8a5b1f0417385d711d5149e2d785b3106111de070913e885f21d4401440b86ca149c2bb43db839e14b21e9c59d002606a21e3c8ff11f23a5a1dac56d0aba284a1d5c8b3125d06de1d588aa819706dc06543ab91724cfc77843a582d637aa1c9c70f1df106ae43f85aa808323440d5804085130a24018435d85ea0e9219bc08f0b5906ee0dd81ec84eb0dc459e406180c234420dec16b02c205b46c941b781b21f9a0d4c5950e25056e205888c824f049c0ba882c824f386c0b98e0a813f05840b68dc280eb10541ab402f80da01a423b400d801a24d4748400d82d6058473f4009801217bc3598265038e00bc1b0836d001a402404f815725fe41cc90982d10f3207c403a932b017e0f1a04fc00d0d6600bc2fa8265114a071c35780090bde056c90986ad07b618cc882809f0e860b9c15181d7004e06dc37880be813f1acc017836108ee04fc0d9400d8d6600bc00485ef0732056c34684d50d520ea41d8809f25fe055c13292bb06c222940e382cf05aa41740ea922303e63fdc2fa83db08ee04fc093815d0026003448c800b0e2a040e0d48e10801b1ff447d8d9d085e24942248f83001a0eac1288274813f1acc017836108ee04fc00483b1036500be35981c704ca00240178141100a49bc359802f028211dc036800904ca071c40284150bde056c34686a902061d7c49d402f801217bc04f802f037a41cc1b69213138106f635981c704ca17bc9158377227e0ef45af918d0cde1e6480f9351044e4caa017c15b0012027c2fa86b3038e099435785ef24261ab419b83db0c661f5417382a306da44141de81d7005e1e6204fc00909aa027c0ab86b304ca056c95d86a90d1a0b3c0b1c15d1215027e00486b3013e17d488e88bc813f0d74034807f0d52002435981c704ca17bc0ad868d02c60ed492983b9013e45b405982630f89027e1c783930872004c181928d2462027c0de90e10061058e1ae813f00121acc2f7815b27020db484f83c10ebe058c48c870907a5058e48a8309121a058a1aec6b308ee0d7413281c7100a00242f7815b06da4de41c7410390f20f043c88102904f1d5448247d58bde1d0a3e2c029004e1f123a1c6ad0c5e1a34850939d0b36322202cd16d00b11c264948f3d02e63c0a353c6a70d9f3dec76b81891e451a9e38485030bf223940c48f288a073d840c48f1a890b0db42e3839280131acc00441f99fee07e484f4339857e4ac20f2c68d0b2a167c3538902801317d4004815b04ca079419c80b306e6009495d81c70ebe427c8da93290fa90ce627f800902b6099495d891683ff17342e889d2801317d400481e58a064922004c6b3087217d449d81e50c6618c419c86570562209c206831f16ba0024804815b04ca071c15181d70de24bfc06287d483cb00242fa86b304ca1212004c3390cae0a3c0ad868d0bea13fc35484db04ca071c8ab9003185e0e3c45e92272236104c1ae915903ca24e423b828510e2049c0eb81ff0892246400441ff8892012406a88fb03fe23fc47488df0bf21b3c48e88cd055a1d0a47dc8fb02da05ac6cc4339867224ee209838f114b140c58e41f9841a07e219cc93b0d661abc0ad85f505ce484c1ed8b5d220a484c19c85f504ca30bc452891907a61f4488d88b2914b484c19c9009204609940e392130bea30bc4528da503e211240c281fe927717d43598265185e1abc0ad868d0d52136c1b8815d071e004c99182e69273456418f9150926f153c97881bd20311f463e888e0861339dc2fc891481170dbc045830883cb0794485493582ca3c8a497cedd1f36062c794465d8cbe198432e8b448ffb011c3fe49218096011c76a48cd9d5205a46f347c583da4a2a387c8cd02fe05cc79846e581ce4f121d5cdcf1ba2372c6e482070b09003e372800e838f)) (q (ReplayFast.packedGroup 6 0x245e02580451c5d245648a817702e63bf248acf3702fa3b0a487c17702e63c02458d17d1161242e4858f3902ea395a485c177030238723efc7cf1bf111261ff87df006110be72c8f0102f63dfa1e9c0f3085d0c6e15983d3063611242498b8103922d3a1edc5c507b5240e321930291df0f4c15948ed870a502a475c64b04fe243a466c12f11990166071805891bf25a4230895c919b04ec76848cb826e04ac77b48639e4e062476d424f909a218c27b84f31c66093c7ad48bf8bea1af23a3cdc70e8e3762456c631083122a61789062914b0be417989a08de7225c379489d8b8e4dea446c10f13cd1bce4b982fb0de52136456884d1ec9204e3328667134920164028812911716c42d9896a90df17cc442486390de22b427a8fb7049e3982426c4f31ecd210603d93ec902b198c34e4813a3062cd2402c2f916691ffe27a8f0a8b3b167427984f51ef51f9e4098f9509e63e623c8c17d030238323abc8bf1099041e429810715e91d1e2988dd08e1304b476c46f385ea26d2372c227217d1b1e17982fb12e508de2dc82368d4f16ac04994288b3b3f2427b8f7c8823271c2088a1e8ae33fbc360888a843f087c018455f81e64ed228cc68f211111b6324920e889330342498a0486370c6c5c9443b9d623f1c1488fa6882b38d40c98eda876b180c1da44138b4a165c288851503ea1d1c9ac8cb88673124424a833881df0b2c4e180ef135d1046a0a8a22881712542488c1886370c6c61f43d3940a0f464d481c9137909361e8824d04a236221e8c88d1b190f0e3638ea5049e37d21dac6090b550ece2dc83578432243a19ccc1d16ae308218dc1c916c10c5685c92ca859b0a2c16687fe862312942578bc085fb2e145648e9d16a5096e5c98ad7256a2d8212ccff1101108de2da8830840b009c9e741e7a19a3f9a0cec18f1c55061e0c3819d108205fc28c41e586da443a0dfc2050416112481f8f9c82b323ac6948ceb03223462081c26914950366000830b070224b205cc3b111bd026607c91ce80830104000830b0b4618e431485f5013242d496186bd05c247b204cc0410c5e1674238847302ba026494b86ad087e02e48b182d502ad02e62fa85a30b2e06cc8f5830e8133057428885f50a1e15dc31786390a261af4170922d20520c443ab81b30abe20b438487912499021647087151b21010602085f527561af48b282e105b201243478bd3087a10dc15091308093100c8004041820617d4024868d0ce201041fd8075010a4bfc0ab83b3059e1d54208865311de0b5c2ae88ed03b6023c36f81e502aa056c82e80f90de600fc2b380990bf224944704099862a05ac45d408580920104346867100ea11cc08185f5061206f447786df0ca6242a020c0490ce21a342fa83fb00ea010439688ee80830fec024867102064a5c47680410d5a021499a809908220eca04cc7e7100a05dc1e982b313fa156c7a140858132273c25d89ec808323b494b868d0ce201d423983fb08e210fc21d86ab0ace021497f815707660b5c3aa82cf0822194c11b891903b63a7c05c859902c6023c12d815502b61ff423680e70082205205cc08525ae055407381630dbe0bf41e140858d4e1ba438480d9041217e41da889d07a202e40428ec28133129425789cc8093040c2fa86bd22ca1a2c34c82e305b2055c024847107f611cc04c8159084200340f381b3087e15c438983bf179a12c425283cd178902661848413152e0d5c89181b30d4e19cc486875f013d01262fa86bd05b2055c17186990d16459408183fb08e602640758049037e0ce4339920922c106fe21f8414809302a4024886281d7102c50284bd13d901268db843f087a10ec21b81b30d4e0d5c3af83bb0dd21c2406a8259037e025c10483b5123217e4024831b0dca227204cc1030bea1af48b2869905b20fec0ab868b09be12e44318159084209cc465872d236a083c04c80eb04ba2164452897a81d707dc107809901d613dc45448cb8bea0ce2431c3d3100a281417989bc882b06cc3af93488817129425889f887a720143f3817709ee3cfa1d5c33110c5056620983570ce6102a081c1030bea0fec19c867307561a3494b88ef02b2170c1f343ab8bea0ce4339847307f60d8435e91650d160d5c0ac908107c621720acc1cb0e5a46d2081c5f507f611cc08181590d5e4a5c47688cb11be441448a84151199056635e91650d161a6417182e105b2055c0ac8902820711cc2fa83ab0d1a19c494b88ed1196072c46f910512322454316841507a61ab421f81b311c24bfc38a81f102052456338868d08e60fec1d9890a875711cc2fa86bd22ca1a2c34c82e305c20b640ab83ab02b3104c54b8115224606cc01288df01c205621d5c5f50d7a1a2c1fd8915236e245c21e844507561cb448c491788e648243abc1b307620eb43ab491588e617d446f81b3088a4822485d2090365240e210838703791dc62e7877087bb04c41ee4187828a061a032c2ed00c921b62da886c91ff12ec8cf45838b66160a47ec095282d0a66101829884b3025c12c433781fe0cda462c20711891e6e098879a9183036c46048f98ba64602393c5df0e4d11a607084688a9319cc2a4461b85e6186a0f1c0dd03c50cbe339832e844b1a3c11248f782fa3bba475c8eb02f2061467b48eb9aca05dc684403fa73e00fc701817d1c4d0b1617982c48a53) (ReplayFast.packedGroup 6 0x15ca109c1b910e20016270893f000a1af41098d9d17f201044024213800a1af40dc884709c224fc347851f01fe041e328843717f100160dc8847090624fc34786b704260b9c2df82311b3a23ec53c82070bea12740ae9307225e032c13c872b0e2224043058603078e4ed448880f911d2001422085670f02041c85885690cee0ae45988aa304b22da2109c93f108e06e4241868f02ba084c3018931265d084e49f84e1108e147c07c84730372057400f802b23d61adc241868f05ce090c88b893110061804109933501621dba465c43d0025211e0dc86ed80921382002c047008a00146f58dff0dda38121a7c34f069a211a239c47302851c2609c88cb0e123dc2076c6e901d915063a38541222524fe49f81b90d1e29d435b85c726f60224801902901e624541d793b494eb24fc0dc868f0d7a16f44a0916301e620e49bd86032769250680181b8927f06e4801890f81e6147a437c0410011219603f85528ddf0ffc37747c98f9236fc0b68f248f9305840b38dd48f1b17241f19348882f40bc19a43bb82ba2a720eec87f20be077213ac40f071d06e60dc84dd0d561aa4357851b02ae0eec0e382e704ea1e3403a81bc84eb091c13a86290b4600041858fe504ca2c744a043bb8372137435783bb082e136c1db83b10f2f240417344178776055c53a892a877706e426e86af05ce08c4358851b09b609041218247077649c41d883b9076e1b7c815824b10de00042298577127e00e4916879724be016c20b91370272330469144178aee352c6a48d111aaa243448743bb8372137435782e70d56105c22982758a3609d4498421d843a08320ecc865224d06e60ab81b903b206f4357868b0d321f2426f8839082e0eec455c3b108711f2621e87c8882f055c571438382ce37620ecc1b902ae07644168bf9087e06ca0ecc82d15c506e61c183fb02ae06f4173922d15f21af43468671252e1aac044807508b220e40dc81cb122a0454896912b0056105c0ec88aa837324041c788e7063e41040dc840e95f31ac49c484de921f01cc59a82eb15f10e0e18d86b1121e0c6c35582e7252e47ac3468157107224c41c1841b15c748b40d94ab19d6205a47bf4221844245b238dc62d07f61c6c81c4a6594ca09a4565410382062ac256fc1651c252b560b28f2095773a9c7dc82911f3d151627984f71ee107be2a281ee955f0fec2104a9f82da05ac6c24a259bc605b47b04803a2964d740fa4339944a2bb218dc33906351e6e301805883fb0fec22c40ed9ec637247b08f5f1ece3b3c78d8f5300660a940fe813901d90d1e348938a855b016c000827921621cac1a3873f055a32fc6ad82991a6d11ae3cd846a8d9705a4736447b88f61b2a0f5c38f266a200c0f5462b8c4a18ac22b4963954e124c54f489f92c6124c44f8c36955b13dc2798dd502ce3c9249acf1f02ca3a3221bc15d086d2336237850490f705ac0b08e7c8a7b00d401b8e8686ab03841aa446b8a7a24d40978e6887bb14fc137413387ba21ec0994139827223321aac3ad06a904ce7b88133026e3a4a186c30d20864172104c20908d5233e4678ed0921f0104205c40b121d0fc61a686cc86ab0d541f84aab87fa10720d5d1870422170c0d54a9d8716106a54ccdd502de3a4a340c4610d010c56230914685e30bc418a919890cf2eac54482cb15d22dcc4338c589523191c3404a25944a2aba547d10523f64472493c31f1fee090c4934a839e3e059c6e64a81804e142a1b9d159071a0dcc81a807b016529de53b816d02c236da53bcf1b02ce3722523ca7702da291a53bca771e3929ee53d816b02c239e253dcf1d02ca3a2a53cd3f902d605b46cd4a7782ce372a53ad22d037922862ad88a08473028411c4a6b8ebe4402530cbff05722d2a52ac6690cda2daa526c6430d2a124c2dc8a62948f05846dc4a3d8bda098a519c07f071108e62d98269042e08e2213c563084d236e46d9338945f190c33e48e38aa20f244714a299fee29fc0e782da944b2a9c0e48ae89403484428649fb8fea1b0454942db8b920b6a4b1cc07158a2c2452f871d1809028e13e80a291434f0499685828f9b09a4450450b8b86258a1fbc50b07ee1f324e9d32d0bf527063a585e911f125f6328915e92c70c7c329931892a7158c8d948398c5e20e24a8d0f10d2a16e4418494f89262b124a6ca7d13f525262f8803a928f4aec44e48a981a24cc2413c691104d1f26920807484b30bc412c87c883d307a42ba480990123fc445444b389662f1a1e1c5f9078d096e12d8c3e849b0f0c0b4824c928b124c603494389262e024a0c15d10be18d4210493f918a06fc7d282011f7524f6606814b172924ee16982e6921f301c2498c3690c7218c4878f7e9273062c78f81971d7124d63cd853d1d2524ce32b9316925f24bc74641bf841206fa3d2c3ff211d122e3d2848a907318a431d86391071245603f807707e11b3e48a86ce925f37bc0c68e74916322c47928f7d03123b62442c50f0ca60a8210ec885043a48fa48ec91d1c51242e4858f7d12163c940c68e328c1b3e5c0bb8fce8b3316642cf860c90c7243c431485d86be2172494d08f0d79214617a88508f231e448e9492386f200a49524589924605dc2c449239e76060470f490f921e22dc76381851d811d1e2cd85a10c1905c6019874702e1062e0c581911da5247678e818d1ed9))) (q (q (ReplayFast.packedGroup 6 0x1417086bd0b7a03b404982d50cae4aec997851f066e1e2404f82a101120cf2049c059000a0b5417080ed0cae06f40ab878901261af435482a102a602541938aaa812706f453c809302ae120c3c49351000a195c14786b1076a035405480fd012a054c3e082a1054607642689195219e44ba0ecc34509c219d42ca85bb0c0a0ee481b854c81fb17d447d8d9d217e072c128884b04ed024e3da9227026501662d085a7000a0b54076865701fa1d7c02c80930536243c2d485a70b360e340ec82130d52103a109c5a90b42169c0af91a109b9024e076800505c2169c2d0859b01fa024c8b6821300b216a41c682d505761ac4033807900f61d7c1128285050e14b411783190606107a112c5a10b4e01642cd85a9071a45b403382a30d4e09cc11282aa8577166c2d085a700b216a41c6916d00ce1d7c04980050cae057c1e087b90f82111c7f984dc842703b407e916d00f216842d3859b00b21d7c04985a9000a0b5432b820502a60cdc0ab8481071a08bc07c82a101121aa42d485a104ba44e42a3821281fb001416a82bb01fa1ac416785a90b3622ac18742cf952e06cc166c5a10b4e166c2af42bb800a0b5407e85a10b36001432b81bd0d52246a13bc20704ee435415d42a5826e0d6a0f1c025024903f600282d505c203f418d81d98b523fca07ec5a90b42169c2cd800505aa4b5c0a980f901e64f2c13c40ed85be0012039c3ff0839012e3479026800b01cc000830b0b4a18ec025800501da0b4c9978fe481db0b5c002407381da01cc02580050d221b7c16b81d90bae1ac4355805920ba078c91682a500f201dc07e900103da048c1f2826f05570c2420542a5800a012c03981d90d56078c91682d70d2245b436e838b072d078e348890883b3001416b807300961a4436f86bd0f36175c05485bd02be42ac2f293970db64b441b682cd10be0d7c116807909ba0eac22385210af9057e37684de80e701cc076c2d90009027e855838d0906137a039c04b000a1a4403986bd0d560b5c95d807720520b4404f84d3077621bc205409f8d220b4495d8077205209941dd4073800a012c34886b105a20b3c16b92bb265e16f49688077068a137c81490c30902008c99a85e10112410419e8458809701cc025407580ea0a9c1528daf1d76057c766407583c60aac6f08f5702be3cb2025c38703b2012c002869105ae0b641d286a900ea03b48e0862d2256012c91681b300ee1d6403f8ff314ee21f4234840b063e1b3c2fc91f5013e0e0c3ea40ed800a0e1c916804b0366175c0ec806109aa0ec41dc83b701aa4bc40fa80ed0d9e102c556909f069d0e9637c8004870f012c0de41d98d6207621adc12d02763b621a2c4dd20ea13821a0c341031205f478e43419da205dc75f42bd8dd2140c76741e39da636cc0af8ec083b34e2427084df0806012c8004163831244ca042c09d09060552025c04b00e7001434892411071012e025902903b203cc0aa91cd057a001416782d905ae1a4435e86a9081e01dc916840b15020e3c8fa901d270215bc042816d11c1012e0ec92ff057a001416c82d70d221af435486ab11f629e41a2856d01aa0d6c8e680f90ace058c04a8207083622140ed88e90096031c88d824b10820f1c2fc81e300e6221a025c399077205bc18e804b0682333496c83c282c70b3c348816286b723ec00292ff05a2098c19381331b3a072c12880450ada1af420d835b09b645c432981db11d2078c1e3835f25b2113c13c435b84a215b420587c5223a0d3e2fc889e868b4b84193841b000a0e141bf8346864f117c6ce81cb04f206049138a9883b30af400282cf05a20b6434884810906054435e86a909aa134c35588d1068e0764814840f043b01dc48a92b283b3001434883270ada076488d912f00f601dc132824b04be04cc10e88e911f6194c1c480c324fe0f1c0b7804b03c5076619388fb1b3a072c91880cb008a09442b68a79040e194c1c78163063a456409992d9069e0f1c2fc81d8864f245451a838508350af600282d10d220af435892d109bd0af600282d10d22120c156c3b526f909e60e58d9d0302064c45e424d84a2072e54f88b883733db41558f56821b396c38a8f8081130c2c00088cb04c9018606391ab018900164a081b90906001426a868f04f20224487851f23d6007c07c8567021a1abc35582e70462090c1208931110618a4288800100c21b6420985770616232436487bf055a243461d410d87020e1c1b0841a8113001435780890372120c3cb408984f208140dc8483000a1354269868f0396245481491bd01121abc173408991f629e4103856701124b8406582310af617241ca835b22b21ff40b786ab1b3a2444474810d25e215fc1e38345226e093423d42798d620012109c27b10c21382002c1b904f210dc35e889d0372084c49f8279086e1af41718481000a134497083af075205bc04486bd11f61a5c34c80cb06ee0e6434793b525ae16ac150802b01f208bc12e821d11d2092c2b38d9d009629e410389290e5a071c8fb83c7068a139c89391370e8219d42978327057a0a9c1d288b2857b0af42b18b3105e62da2220c5430aed05be2d68e8f02de374221bc2792712001213cc1b90426120400284d1127e09e495d8265211e0b9a13cc1b9000a09e417186bc84f309e435b82e684f309642f283770d1e24c212cc0010616) (ReplayFast.packedGroup 6 0x27e4c1848b12f625dc2308971023225cc44b843112fe19bc04f93a11dfe047c848890a813f122c4bd84ab12e60a04344874503a625e40ab814d1a02027a218c48b12f625dc4c18461095625cc4b882810d12074c284809f086225e41f9848b12f625dc23081d30d6226048a386c312e9122e4b986b3130e121e4b881c91305120e2dc869488fb17443d9447b943a1d3c4e14473902627ac32f8a2088d31e648148da488a73fd4223cc8b12a510fe313863508390e164fd830e843f2b745738ae928262bb20c7c223043d05e60bc8e951bde063c73a417982f237e40ba8e8282f3060c0bc8dec86ff0e141bf8326886f062c8a68190886b1544517431b863612f42618bde833b21443ab418b90c606740c5442d869e444488b441f8cc246ea11ec5510ab608f220bcdbb02fa36a2117d00d045d104e1878b331349012e070911a8003000402541dd8002077207ec00101f90b3600082cc835700040d5434780020d1a207c00122550fbe0008826853b000414e43e5800223b21e8c00117410ed600083b48787000428c43c180024ed21dbc00112210ec6000891a8757000448243a9800214da1c5c00107150c160008304874b00045ce439f80021de21cec00126b50e5e000907e871b000485143878002188a1c1c00125ad0d86000902486bf00049c6435b8002181a011c00100450d3e000930686970004968434580021d52150c00105410d0e00091b8867f0004371433d80021b7a189c0010625004e0008012866f000464440f7800203da193c0010b550bde000863e81b7036c1f842ed85da0bda192c4bd13e10bfe32d8667136109d613a82fe8637306c25b8bfc8633186c307861527650c3e17c921a861305249aa8b8880bf188402f430383023bca17fcc03096e3082112c6a1235a46fc11242f18232424476d42cf8be202d48d342bb80021a443aa912a855b1f7c9a242ab84ee27ac25b89f884ef12f426189dc84eb12f43c74273938a0bb44d842598d3614a20c5c863031624e445b8ec0845f2eb48778b74844b199455f419d830a24e20c8c19d044a06440c281991c2508960ce85891e4e063471a419d844a08bc0ce8f1e845f05e40c18e18844b16247bf4213956237a20fcc899139107de2e785db13a907ae1ef81ea83b3177417841d78916121a0dfc0b10f19062e0bc818a82bb0a049bf412b8aa206fa085c66514a902e627e80b881db44740fc409f8cda0e72043c8f51091017e334843480bb0344216405b86861e12021c5c3100100be2dc869e802f0bcc2c3400387a20aca000c0010616143c288851501da005c035805100a6027c00190ad1a56241c48f8c8f03ae0b8c3a84003802e143c288802f0006209441785551051000e00b80ed00b2000a017c017009e016c04f805300a200046738d770256499c2c2401780be00041858fe506c224b4071815d0282020c0fb80ed005e48dc67490b5163a084c695834b0072168c28785970a22144c0ec8c8f002e49344f788230ae611f420b8d271a3a10fc17f805b00ba452200bc001061600bc1098d2b02ba24b40ec8c8f00be3f940768b1d008248dc85a80430b46143c2cb85110a2612446078573082e005c5de4043805e084c6958001061624b47f2805f01da168c2cb85110a26021c936815d0ae62c7491b8417084a347419280179a3a03b4317863900b21c3c22e839f24b6005a017c00106163f9449680e300be0d8407685a30b2e1444289810b02ba050458e9237010607dc11784eb044a49342b98417008610fc01740438a22165c2d1851300020c2c08580ed125a057491b805f1fca2c741b0814101c6020c0fb822f09d608949268573082e010c02e858519be05cc67d422f884a010c000830b125a18bc2d186390b2e1444289808724da15cc02c8161044a105c67d845d064a161400b839f026e023464a422580b2341a085c04300020c2c7f2892d01c6017c1b080ed02ba050458e808303ee042c27582131b06494c21f8d77067e339a109c00106160fbc7f2410b80020c2c49680ed00be3f940ae9237163a0fbc85a87a91a1627b40b9847d19ce10fc6c1402f808600046ba810b1abd000e04f805300a2013c31786390a1e1444572802f0006236446988d511ae155493c90ac83b3143c28a8243053e076a076c05f00020c2c5b840d981f2147a053c0331b89027e0368bb280bb017468a812d19950176095813719ad0166002805d00b203b421f8a9708a5017602c805d00b2076404f8915042603640534213946a136c85a8001061618e41c440d986c203620ecc3b1013e001416a82e10d7a1354495409f80b21ac404f84df000a0b7c000830b184d03b691482df00020c2c31d85970a2a0a8c43992892321027e12c80588127444c2a0929b0e8d016602c868f0d1a001416a82e10635016604f800501260a6c02c82e101da2a5c0ec86bd0d52084c3af81b28427001432b863f152e06cc10991b907fa136a109c3b104e9076635892d102bd027e049800505aa0a6c32b81570f12120431f86a9012603cc0428789000a0b540ab890f00b20b8415686bc8127027c346809300b2001432b86ab07162abc07680930ebe027c002868d03b21aa449981b283b3027c3468093000a0b5432b851f0d520a8207ec51b0689027e00282e10d7a03b4049875f00b2127404f815f25a21b6c3f9851a813f)) (q (ReplayFast.packedGroup 6 0x14769d583a30ce203ac1fd894f231a00141a28942874719c41d186af15ae463402c80ea874703ac1d184d3056603ac32184930f5e2d3c3f2900d21dd0e8e9098671231a2b4415985cd0ce24634321855b07f614cc8778aa081d703ac4ff851d091226f41d185b105be0acc4b08643043214c2001c003140914764c983a301d627fc24492b90fca40344de89a90a3a4502298c7f1135114760a2848920062162244c48913520acc1d180eb13fe0b544c982b91fea14743f587a3129a163a1ecc55126c503ae9e380038a8e0acc00189bd0d360f644c98531280646fc84189cf01d6130c4fe93c313bd14c61d187f50d823fd4244c2d712c10f6600182d51379000e160800286bb173c2e88bda80e301c43e38582857715442b1836081eb03d454b83750d9e446c04a80770576054a02fc35d02321304191805e8747150c5014361a20a283a04fc88d13d6027c35889e4813f027c4ef888d0d6627aa04fc3d913d222344f583a3013e12244e585310be2279c321836122ae25744f0848320ce45a2244c48f217a27721d1c3d913d20e8c4e584890a63123c4ee4489911a27ac26a84892426278a244c377111a27ac26a89e71372156c4d287a1028a1222204c409006111f680482aa87470e8c4f483d98d5e14c21d1c9b90bbe11f44f585b10826277405b82ef0d66277c1e684af07aa263c32b89e71372086c2ef824b134a146c1fe89e30bd21c9c2d18551064217ec1ec83a288fb0bbc01783d512ba0b7c4c7441385de0da425d814d0b26187430886170c3e1e2a1cbc47d0f75043e4f3810f05b2173c4f4839712ba104c3fa86c11fea263c2bc82d5137115e6179802e872f27a434d84e5072e1384247900913b90e5e2d884b10b9e123c4ee90030d1e05141ad83e728221fe43d687b1151e27841cb89b90afa26921cbc397134a17ac97b89e28a6322344f544b98d7612e223ec68706d211f225bc4b72351019e0338e6109ee38ca17bc40105160bda0f4c22703d114264fd8b3289f30c843e144f19b3a072c0cc8da482f31bc4389810502f113be9f9820e889339ec49a443985e620d2214cfcb09ee3dfa1ffc7370df904fe2668331027d0fa62d0859b01c20cda00dd00302a2006c00e42c385020b0a07fc0830625007600e80fe877f00742cb436f803a28a20c7c01d031d0b6e00e86ee80e7007403942c7803a1e920ebc01d03ad0a5600e84488513007498d408b803a022a12bc01d05b508ae00e822a808700740214253803a0a52116c01d07d1088600e87c0837300741164083803a0dba036c01d07fd01ae00e8578806300740184069803a020a033c4f509e638c2028c05104a606e2028c8cf1da5013e0278fcf09f23f2a027c4ef09e101361108438803f224c4d9401d84ae400c00f801d02a601a402682d502290136034806700d601b402682d720ad0136028804d009e09e212bc01d003e0554026804f0365061e0bf8e2a82bf196c97540a985e6500a029c5c326f50146028883300a61abc214405380a20b64419405180a20a2441b84bd0986131440e88191fd6205a028c289106e014441585cf0b6247a4417405180a201340278187201243da028c289106e014c02886bb104202a441493eb0bc21544417870b0c86203440c913b23aa41c2054c6bb01522e94144815e81531aec24e8289106e42dc3fc87670e4a175400f801d009a054c04280a907922e9440b83a507ce02dc17d85090746164430582570a62396a144c2890d6220aa144c051009a0a2412e880a851320bc3218b6d105201ac2fa806d0afe20342ad8051009e078499e82c71dd1083e2e885fe81ff03fc1448152827f46dc1b29081041e19cc2f5936d07f6458409f80830b4a0efc05d86be8b4b0fec8b0813f236e19cc2f5936d06ca420410783e301050a4e1498a128b4719bc49b45978cae1f0417b4595892a0f9a2c6c4950b13123c4fa45858bc6008a284c4c50bb602dc284457d8502199c40445698ad22c348468569161a41bc159456993360ff42c28b2d0ad21f942be8b2b0b0f1ae42b7458593360ff49c8856f800a40222b4c5690add15f64cd849505662acc8788b1a8adf3f845784569896213141598ffb15fd115622a862b07f62bf48a743759176203c1ba455f8be64172299c74b0e921eb43d1853284b3069c0a38f268417081c10585fc81af034406b8e1323d636d20cec2590339155654b81b28a9b13cc36743ef9ec239240ba8f2e827b0fbc09e454385b21abc4774347868e0f02222c4450a860b6442c4445888a1abc502854301d63cec2a3c2f9135111160c8882d03162a5c0de4179830e2a5c0bc433f867e11145ae454385c6402402c85430d6e27fa2a1c49d056601644b086af140a442c3fa8fef05c20b644c993b913791506a1786948a6f4024297d0230a1514b62c6921e8a531894456452590ae27e425d89da8a430a6c17b40e991ca25b2010c0e900420a44956451f842e09a447c451b8ba6156c4e993c0837717ac840832720fa06ea28cc5f30bda410228ac66f0a9d144e29287728a23046420f433f867e435a287c33f024914261d087670eed13f60ef894889cf190c32d9392891712c417986d705ba1f943fa8fec890f0bbc17d89c8886307244c443e7813e261c243897283a744941f3872c813f027c3578985091625ec24793ab12f1027e04f80092429) (ReplayFast.packedGroup 6 0x7fc8048a1d01523fac4f286650592270c16c82ed22ae2822176ca1b0b72287424e864926062cd2164ca1d20060514804849d22cd02a60ff8a1d201212740fb89d50152286c2dc91e9059502a650e9003028a0b644e180a91fe25012122c5b708d907fe1fe93ab272203ac0ff812d048a194416482ed00122794004831514350bb680484d527560ff49c880eb03fe04b48ab82450c82194416482ed20060c1c0a8821c862b3fd43f587a3059611845488b3485db0c2c18e915922a20bb43f683151fce1e7c3b68ff513d228544ec8a1f0a1a286a18ac9e1141627445048315140d0bb618590cd0f5a3f9c17689e0843b400c1b883fd043a0e22183c2450ca207fc17342ed86160c748ac8fe722a2274450489190fb6281a164c2450ca219049d5915703fe04b48018145184e16141858317042a08ac056827f05921d2c85c90cd0fde3f9c2418a0c848b402480182450b7a309c2f18585062e08ac35483b0848b07fc12293ab22ae0ff49c8900909aa0fe455582b1060e155c17643f9848a4eac8ab900909aa400c8b1922d22be450c8ac82ec848b4eac8ab83fd272203ac80484d5200617d40048aab22be450c814915922a247d448a89190fcd07fe32b83fd27224eac80181ff22be108413292bb048907fe9d5915703fe400c848900909aa0c748ac86b105db26bc4ea89e51412454496c81191422108c78441ffa0064eac1fe90910cae4e44075900909aa17d4004912522be450c185915903fe279c8a892d913ae26c4509891902323c220ffc0090bea454496c865d03fe246417689e113a2281c230935e85db172c3708461079a272a13bc2ed13ee09dc35789f8879f083419b42ed92be0fe44f989f505da408c16a812d0a164ae422389ee85db27d4321895f079e269a13bc9f507f227cc4af840513ba0bb44fb82770c86173c32d85b3241d0bb617086b9025a03ac32387b723aa0bb2202c9f5080a27dc16c8742880b27cc4fa869b0d261af4890846f13de158c229812d0cae453c185886c87f31ac44fc89f507f20f841b6909f13de1b6c1909315093a101419889f1216e1eaca0e440587f21aec34d84dd26290fe6451895f0b72273435889f90bb627d425c91e8879f1f8c4dd42eda0e202942a88894846b1ac44d7412d815615a2003c235000d02ae0f5812c800f03ac00389910cd602ac4cc80eb131a0bb44cf856906b2169417187f9132a25543d8933b220907ae2b4800713220b644ce81eb079e26620f5c0ab131a0bb44cf865b000e264416c899d0c862e5c3fa86c10f5d02ae1fc898b01560b644ce40ab846a2664176899f0b9e001c4c885b1080a02ac4c78665096a483a055c0ab01d6001c4c8911f132a08d44cc82ed133e13340f58569061612f43824405815603ac324911f132902ae1fc898b05b202ac4ce43f985da267c2188568879f1aec0e04235846a0b9635d80ea846b08d4055c0ab000f001c2b483cf0c860b9407583f913323fac4c784050fee1e8c8388551272d1016176899f05ca03ac0038feb131e12a48d8898887f3001c7f582e501d615a4176899f131e1184254941322ae26521e7c99d0d72152c176899f01d6001c7f5898f095215a41bb910b0fea3fbc16c82e31316255410c8ff3028a4ff2172d011000d08d635b899c833f1ae407540078ad2001c4ce82d9025b0bb4215899e800f26340038235131e0b941b883a507ce1ca407582ed133e15a41ac87f70f461fe43b387250cb612b48018145025a067c4cb84f5086a1522172c2ed0ab2267a11ac2ed046a109417242358d76001e4c689990a9e15a4176899f0e52263c83487f90f6212fc27285b10bb611e45598497132a1e4c20282350e0a1c5c1fc846508c60f3c10580068a9f26644c682ed133e03ac2a789950ad216961ac906522d1153e1fe9003224a458c39642ed8ad21ac44cc86b301d61abc4ce82ed131e123c4c89157217a26540cd898c85db1abc35982ed27562642176c99d0383123c075412d87ce176c0a2898905da07040f0898f0e52067c09684f701d5152e35b899883570db48828ff7124e06ac2f58542887f1acc07543378a9e4c142a542a9818a179419b424d9b3a093447d412d816e414a085c2a90216198c5a64021825a00821f2c36d07c90f063c483c0853718b414d43e98b4e0fa217bc69105ed024e2d48092877710fc1dd4471a48e2882195c3fb08e20cac13d45a385f20bac57d459b85f60bd45ba440585f22622129c31f213e170c90e822c81f70474091840501f60e7a040c08108e2094a2cbc46f08a9164e0a481471709164604193708a8f1a3445743e386c60f8c03445438b86194c18f921d220a42ac2b983630afd06d614f81b48a671b44746451d80ee4aea207c40f0a3a05fc0c18db3067a381a28ec42f067a37a2207cf7f1da637340ca833d1c550a6e319829b081d117648e81770302385a22bc45705f20bd456c445795420bec5b143a381d601641d14437952e062a1d1c0eb0746092c9d58457252e11740628077086d117607583a304964eac0c88457a52e0fec338815720e644bc1a280052426115c54b851c88af0fec22b845d08e20cd228ec0f902aa023c33883fb02ae0d1400284f0874714cc269851d074603ac35889448a6720ec1d186b115a514761d186af27ad0e8e33883a30a3a03ac3578ad717264634298c2d50009)))) (q (q (q (ReplayFast.packedGroup 6 0x412001c0030d5e1ae416c8041171604164e484911729010616c82e10d721adc5d4804116fe2f4c00289c880831ae404d865f05b20b8457d8b9508c2109c0e282e31495000e35786b700060b8450e81470082161c60d4041943a0b6423c81570d7230e402c81a727c5000e16c809b0ac61ae417182e1043a11e4001814b07f601048478869020a1244055829712d9000e0018a73127a082c58c421d80160014804821d14d1052e2b1822b08c227ac52e8b070296082a115c4790a2e21549ba815709ba3d047a191f5114d08765889375041709fc4a982192761026e04d820b05c625a204dc20b0462026c23c800a8137026c10e82d9041609ca04dc20b01350876357820b14420b6410589f505c61adc16586b90566128c88c87f51fde082c170877c8417082c170856884171ae4159821d0922082a10ec6b9051e15ba105c6b9051e001415986af05b2055c264825905b22e1a0ffc01b07c6427a00bc01716ce082c0ff4017802e1adc5b241ff96b6005c35d8b64802f005c5b486af16ce07fc5ad820b892a26aa0ffc0170d662da200bc20b15de07fc598827f0b9e26ac00b8147058a1d3c5a184b1098a2d445ad93fb1675082e2e789ab05c22d9c15b831905aa2cc20ffc9ab03fe2d6c24a82d916cd07fe57781ff0fea1b0435c92b916cd07fe0ff86b916cd07fe4d58b331686124c3948b5083f3196c9de413f899a04fc28240e18d224444070838d055107de45281f883e7309415941e787f60e7a0edca9722e1071e0678207038d074e2fa8914838f094489b419fa6f64bfc144410f84ba478c12f410996222d6415c8c1e820f286418d40fda68a1f3c6f5817f0559039e21484e909d63dea027c04f1efa13b47bf40a5814a2f0424f8bb6814b129c2508bde81273e647c7805b1db902269058efe80e736346d9817b1b9900768e6809525fe03cc039401ba20a0c7c2e1909f072a0d8c1c04013803a002c00d80130d5e25b200ec0130d6625b2009c00b097a004c4b3801d12d6222c2e791e912d1019e247800a803b007441880890c9a019a044c01312ce007404485271062194434985cf100e25a488587050ac6504c5c687f9061604ec3d8914f0bf617f410588df01ba49f43ca849a811320c422f941312d100764b4801d0c8e019e170812c803b004c4b3896922161fdc3d1865b220a154453f867d07f6237c0cf401b838225aa009c2e50016123c4b582d911c9002e13b900906e21274054800b1062004c26590110e5225b44ad895d0036259c1f586b512d225ac3228b91046e1fe486687ad0e5e50b42f089648037002c13b90090026132c4b6901112b6176c0548831093a400c1b883fd003625640a889690b5e442c382856328261fe4185845f0f620e242fd807707924aca00dc00b04ee402400984cb12da02a4418849d05e61ae44b586490ee1004e13b80a9001620c480480eb0026259c00d896d003a13444ad85a512d10076005801b12da004c4b380eb014a257200dc00b0026259c0758277015220c480484d52756256c4ae819b12d1004e00580130d6225b2009c277184e0c5c2de800b20064024347869b0026256c2f283e127123fac1c192bb0126007404440138d3609dc61383170b7a03ac005900306e24024347839909c24f340738959074a006c11583e700260ed405b806681cf09dc2ed800b2006051407e83d1042a039a07ec3e7256a255a052c00b04ee02a441887b70fee1e8c052896881cf1f4c4ab400b84ee002c0738c27062e16f480190090d1e04249be932525760074044810681271d7c1fe868f09c2024c07e4107a00604249be875f0b7a4c94613831707fa1a3c0838feb0696024e1158093040a243c1df82c705cd041e801810926fa4aec03b81ff01d6402427090c320064df495d807700f2309c18b85bd264a00743af83710d1e041c079890f12de0e940f9824f07cd041e8018c27062e40241fe868f083a041c32b86eb20821784011822b05cd042661383170b7a07fc801814506e2402434783e10c060ed42708383042a08ac00e82cd020e004c5558657015a04b420885b911d5004e21e801281cf1aec005c00b0d7209dc0059003021e07fc0738729202202a40a29009093a11cc0f38a1d0212286a087c1ff01ce1ca48089009093a043c23981c703b6074c51041db8b9e091450f81d385aa254c09641c78f3e1d747f087eb21e2288c1ae869c821f039c8089009093a4da450e8a1b0cca04260fb824481cf02a4804849d141e28242e785b3059102a61fe868f1022170c0e9400b815209dc8019009043a0b8400584d100820bb48148bf8801709dc05481ff021e087417085c70ca21a4c801837120120ff43479157040a13840ed830715560ac49438265038e159c95d8581090a02e41d783470932039c3c986e7021214cc36888a508e2002a183d00320121a3c8b182cd121e25f41f2848485db01dc48a8946843b07fc0879003028a402424e83fd05ce19540f3c5b30822079c2e782ff048a0b220f3ca23141e26d44e4864905020d5a087c2d900361da40759009021e283c51190f10fda1fac3d887a3144202948b489eb09a2276a087c5cf00361da480181510b6603ac804849d0592043c2688041043a0c2c3828a1f21e20b543f681e70259043e2e7810f10261edc3fb87a3048a029450f42c9941a47a450540a984ee) (ReplayFast.packedGroup 6 0x1d602e801d0a0213fc26684e5037a1f2407881b301e2009406080c901ae29dc0788425010e011c09780751b6a3c8c01980f587e2081c78e407581e2021c0b381891b99017600e84cd00ba47ac03a80cd819a33ac0b38c7280eb133402e801d23d606f454b807501af05840b6841680eb0074266805d23d606f454b850107f6291c27f87c900ea10942728087008e04bc06b844d0082045403f807d00ee03043ac8029004e08a419a85ed064e29dc06a82070b92000c02081d512760aa431680f5006e0fc206bc01d09fe133402e91eb0f9206f454b8087025e011c2808a47084a13947c880d7053e0aa401b820301aa1b3206bc0030a0213fc7c8801d099a01748f581bd152e1bac3e48087025e011c03a824b07f6045422c827b229e01f403b86330182009c11486bb03e224ec7f1850301aa07ec1188171226d017600e850109fe1334272842500ba05840d281a302d6049c06b81b3001b2a5c135800d176a3a0202ec05d01af113c0d9405d884a067c7098f211e463c9406b839b00ba2ed475c8135152e39d20cfc1b302ca2a5c497416f9a0a0584692414999fe058469040cd82c209b2043ceb902ce36aa00ec0750a02131c00e80870e7203cc0cf91cd2461021e26384cd07f6055c113850109fe133c21284e50836021c07c825908d614641dd856d056e2ed4064911b1181021e0aa91cd011e03342b682b702662ed200ec4c70a0205bc03a8157044e41cc97f84ff099e1334272808707f61aec16a820902921bac12c801d039640a2104c15705aa124c11392ff084a07a42f6832b05ae075410f846b22e20eec4748653056e160453c83c711f6035433d88f30411087e079887702a905268208a330669021e263850102de052489084c700ea055c16a822725fe021c0799029239a072e03e864e810f000c26380750d760fec0ab82d5044e1e2428084ff099e133421284e508d6106c12c851906a60e2c82082d7010e36742b682b703d223a417c8a79069a160406a889b118a1b320b7c44f013203e454b816f0ada47341cd81ca8293000c263815705aa133c824912118a208ac00186bb099e318c63282b904fa1d6c16b8a8c80eb000c26784cd098e12742128149049a01d40a2829b159a44840018add15da139435d8ae9043e2b9c3228b910ac62e3438287f502760d2483c836a8537131c2668149049a133c24e8493159e176c8908ac70b6a47a4565424d80062ad42498ab880eb093403a426d82da31ba03ac00302921334263826d23d606f454b810512c620f403a426d8aaa09aa126c0b5036614042278a97001b02d4006839b10f62b5487e41cb952e072a093c00d152e049a115c00304562dda0a4c4cd098e05241268157152e112473b81bd04a247ac135424d849e2a5c1268099089239dc128826b857605ac56f424f8d2247ac062912f22de06f403b829b05a5052635d84cd058e0bec164849d235a1fd43608fef098e052424983c504d60b5c13681b3028a0b541278a4d059509b68f58d9d05aa0182135cb8509ce2e1a0a4c003058e0bec26684c70292055c1848f1f036605b48f58dba8293000c35d849d235a1fec37f87f520f21fe43b382fb099a131c27282d705b2213c5338a51150a2a240a480b706d223fc8b9826d04d617e40d0847f00b6184c36942d98006133c2639109099a09a460c8bd506d2413c8908c488593412c01f42c78006133c26684c7058e2f6c61086bb224231946318c510ac6141c2d78413175e0b5c5468583042e0e5a163c4c7099e124c8908c130c921aec1638c1b03862e2a163c4c7099e13345e285df0d76307c60d85630f9a0b5c53442bb9bde05846f641cb8132072a15bca9902d605b46d142ad856228ec35d8a3f0d6629140018a431482190c2e785b1055a28dc32f920f055a130c51b42ad80060ac451d8a430e520ab451c41bb86da1a4432985c30a860c140dd42b18006290c24a8956855b124c4ab409b8ca6026a001c6b900050aa678b81671b890a868d98016852f0dcc87c428988f2402402c800a84ef47e47154007892a13941ea8007091e125416f800a84e742041ec91b681373fdc98f83ce80d7026c7688e2903263db2015c02b004a0a8403541ed84fa191c343866102320fd420f873520f214b43e5402d8246049403e802d005607b419b42598a0a107437584e2849f173c2d891e90ad2192c95c920f0fca1864333878716aa4d0459f4245a5d2318a11dc17f0d9508ae249872916b1082e14082eb0415087616e8735083d082e1fa87d9096e0fd49df41c384760f120d5c5b5141105d62f8905c8297247422e8f3302ea393a082c3411e664d0c7b640ef830205dc70a40ab90ea02ac0cc81851c4d02ae72681811ed1026e463817b060501c600186bc8083195c290400380820b8400282d9000640240ab8445096205e2020c2d901360b84055864700061ae4075865b0d360b8c47286b701de002c23387f90fee43343d1895300e2118404f83fb14fe0102038c6470cb62a4433e8a7d135501064df81c91355000e357804100060b6404d868b020a0b8c35c86b705c2052c507896d143a44147fb81ab057608440e1820d10fe006c038859f04be0f9a0a5c47900b2055c2488444820b0b6434582e30d720b8400580052012055c6098c0d04b206ac1d3404180060b645cd804101522e2a020c6b905b2)) (q (ReplayFast.packedGroup 6 0x1fd48ee90951fd9036e16b80d381a60acc0318969092a0d1a069c6b300c62a2c0318969144e0d1c24982fb14ca40445279403016e13143fd86ff20061ca40a2801d20a20ab2031c21700c609a41f340c19e8e3b840bd8e3c80c707ac11c8217018217d4055803f01de3d8472480710a0213fc54b9091008a13947de8fbf1d4e109403180da818349c42fa8de31ec201c406984e51f7204dc0d687030e0e1b543b0824d0ac244bc23b80c11dda0e640bf83d71f820d3427f8fbe849b3d846f180d325323cba11cc7630b362baa10bc1eb0472166c1348217046228943af80aa847307ac575824d070a2a9210bc49d03d608c402c800d003a09b4134821704ce1d8c3fc8a250e3e08e2136caeb0a12093210bc00d042e48a447d8e770a3a46f210bc22b007e124c3af8c1f14ee4044897420f8456124c8048c1e83d7083c16081eb04d21acc15982310bea085c337826d092a0e2a136c2931361085e10781eb042e09a435982b30b6609b414489b113ae0ba427782c285131acc1598495041e0b040f5821704d216cc11885f504b20e2c17489c1058509b62f793a105120bbca1584950e9609b412c420f83d61acc159820f0562049c9d0928505aa0acc00282898b120d22107c2b3051209a42d9820f0f7a1b041648349138a3fd416a8568859309a42d9820f0f761c8c24a918b04b10ac6803832a8513275c24a834083d71acc0f582b284db16cc392851f0f4e09b2131c657067d07ae2ca824c803b279c0f582b3066a0a2416585b104c630042498be1003a19245598bf2851307ac35d82b284c707ac3524235824e116a0f9c127231907ae24a8334825f11249978d9c81df0fbc0778f1b07de03bc0c68e2680bf075c59a81a50372017c0b341278d661aa434681270be207ac0c582d104c60cf412f887705aa1ac416b812f091219bc144853702aa07cc22080f3078d049e09782d705aa07ac0c586b10566049c33782351ca219ec3e885370aed08d6093845f0c62189489f8077205210720f5c12f0ce218cc31280fb024a42440f08077004a470405f8190824f04bc159866f05ae07ac16482e1024e0b5416c86b10572191c18e91451142077c4a4822883d704bc16b81eb0fae1b0415986430f5e120c3588a6c83d704bc1598659145e1544882812f0cde1ac40f9412f825e07ac16b838906ba0ac41a9866f0cb212ac16a8391062a26b44c48ff50fd61e8c517855b04690e460d380591f2d0e260f5812f08c20d764d8849504b10d4e16b8671001207ac35882f1039507ae16b81eb05e312541da41eb8d521ac4097867103d60bb41a4800908c209ee33884ab02323c44848860d1e8107ae319812f0ce207ac8e084ab034e0bc20f5c6710956069c7bf82f5034a093400484611f2d04be338812f03d61acc16b8a5284070efc89782d283d71acc0f582d5044e17c4097866f0ce209ec5a082b317ce2c0c32182b90d622fa4874914483d704bc33786710d662d041598be7157a0bd43f486b117d1078602c8488825f04bc337867105ae1ac40f082ad14b6295c52c86430b62156c16a8a2d07221a520f2c55b0b624f0428d87ad0fba13cc51741e1825e125433889e70cde19c44f1812f0d62190c33882d5090626940f589e50fd60ae49b2412f8ce20cd416a812f0c8e0e240f086b103ad0786337867104060d7419a933d228a13f41a9405f83c2176402f41958b820aea052c0a5180e12cc5f4408d83ca0e3c04692b281b704c401a80da830f06540c343bf844e45ba1ddd0110eb2446c7f943b580ce03aa1d8c045115109163478409077d000e0018244803f000c00f43af800610421cfc00325d109d600182748737000c2054397800624ea19cc00306710e3600188da8717000c43343898006298212dc00304b50e0e001888a8703000c3e2437b80062b0a08dc00302350dce001935486d7000c605435d80062d2a1abc00315c10d4e0018ac08693000c50f434780062a221a0c00317b10cd60018bfe8657000c5d5431d800630da18cc00313ed0c5e001896a862b000c4d94309800627a2183c003138d0c160018a148607000c4ec42ed8006286a173c00318390b8e0018b2685c3000c5b042d980062c5a164c00318610b1e0018c3e8577000c51142b780062a9a154c00316ed0a6e0018b9284f7000c5f6426d8006316212cc00316e509360018ae88457000c632422980062b5a10fc003157108260018aec8407000c5fb41fb8006300a0f8c00318b9075e0018bfa8397000c5b741b980062f520d2c00315cd068e0018bda833f000c631418980062a320bec003174d05c60018c2082d7000c60c4167800631520b2c00305cd05860018af2826b000c597412f80062c12093c00314e103d60018a4881e3000c54240d180062832060cfbd11ee3d92018c1b90bae075c169837b06fa0a2c018407581d613dc0be87fe80973c0466d818b081e3b4c0c1816d09d6381c075804b19b6103c769816d1e0213ac075850508de1acc23e404b87be012a02ec003117d007634a87e51fc22ccc1878b48801b140427f84cd09ca007403a91eb00ba06940d1816102d6049c0d98425089e003202ec0d102ca133400e807523d60174060892e81a3133403a91eb003a140427f842509ca384c7918f25008a03440788e75006a04d407a8e7681e30074266807523d60174060c0f10365) (ReplayFast.packedGroup 6 0x194c052806d00be045448a82430b2101b68828ff7042215fc3378070804f00a40168ff7220a0844013806d0afe01c433785e9013501b67fb9105042200b443240279fee4414108802d005221947fb910504220c7c2bf80270a5205042a940279fee441410881d5004e0c7c04d80ed03520fb4059405f81e603dc17b868d000e13642c98d08805b3fdc0e8910504220c7c2e1802d0e5a106c31a840100da0d94041909f072a038c0488069057e11d48158914805b3fdc0e891050422194c08881130106094c0ff4029a24201c48828ff70ca60c7c016914f057e19cc3468028805b00b41fd8ff7220a08442bf826f010100b60168ff707f619cc14e872c805b44842a3402987f60c7c329872d0756453a001c2ed000600a41cd40038d66067c165839f0d66067c00182f90395000e17681cb0d66067c01680cb0fee1e8c39b8003001a0b2c89083fb08de051c2c7841f27d20e32016c02902d612f4252819f0d660c72014c003005200b400184b1095e067c94b81b8805b00b40cf80c705da017c00184c70a61031e1cf82ca80bf00b40cf8b3500061ca418e82f905da069c7bf402d800619c4269918d034a2cd417a90bd091a425c0dc40298e520c72001c1cb03ae05740cf86b3063a12ac014817d00060b2a014c15d033e1acc01480f103e500a60ae819f0052017c09386b3063a4e840634029834a0bd40ae819f0d660c740eb8119005200b426a80c782d61244176402d83ae04640ae819f034a0bd411a80298bd2069409381d70d660c7425581b9005a02dc0b38e0f018e20f4014833682cf136c703912f0061057617c81d709860b2c0ae82e30a221cdc3fb80ca82bb0b2c16a839e828f0b5417140f185aa00141764003966a0a0416081d708c206b4001816b01e2051c17640f185020464336815d08660c8407881a504361bec05a80b7079606e2078c32105d617c40d080f10432216c37d8749016a1cdc1e5879d0372077c191851502cd068617581190af61dd405a81df03420ffc3ce415d89560bac08c87730ef63fbc380873b20c605740d0879d034a085405a81df04c106b617584ab07ea0c040a6851283571acc1d1419b91663b3a095c0830749009601280be819744648df82ca813f0c6c7fd8b25013d01be06a92e10195007651081ab001a007427f819b04561aec1658493183e400c054909105aa2dd4336822b189e19243418569257209f43f583f7045615a495c87ed0e3e4334627894b05ae2a2c8d98fe7038a04ac384856500de14e20d5c20f1441066e510822b0926307c0548c4f21e208bc3f2417b8b524f6205dc0bb0abd05ce09385310d59029e04a9092813f2ff42608bd6800f001c04f4037806e029a08fccd519e205cc689406594420aec00a864305be25b410c84830fca40344da81f70585001e0bd80071442019415d8015136a07dc08c821d023d05ee00383af00ca005445284c3026e047e16f812c80cf05ec1a4406580ce047c00a819b00ca002a0cdc0130336001c23d800a8337047c00a85cf0af1019e35d8066823f0054003896d136a0aec51086430fc5019e0758067000e0eba032c0650629001e21f819b003e066c18a81ad023e005400383e68337047c00a828105d606ac2d881d907ce082c00a81d9036210fc1f384ab217a086c0cd89d68363005408f828105d606ac0ec83e70b621acc0d8820b8c8615020ecc1ab023219b400a82eb0d121acc0d681b10c86087410587e3025a0b7c4af41b186f627d20d6c47906be002a0d5c119002a0bac212811f00120d2435980eb0956118477f8fcf024a424409180251e72242c03b835106e5066e05b874d0df5047e08f86b105d9047e00a8689023e507c33686b1059627cc321820a823f1ac459a811f07ce005435882cb0c861f8c1af8966823f10fc08f86b113aa42f40cd411f802a02dc1cc84e505de092c21286b10596118408f8265018a30bc71584f71ca9047e1cc824b2752047c89788b083371ac458040ad8b6206aa015c27f25f216d42478a0f13de2c840ec4015860e2714321801501d602b44e1802b136e1ebc3f28fe10336027c83481b083370c1c05689c3138a190c00a80eb00561ebc3f28fe1136e1ca44dd84bb172206c2015c0ad1386271400a80eb005627240cd809f047a13340d689bb097a442c3fc91930ad61eb427c41ad802a1ca4075419b815a270c01589c90b9e271432d83070b62190c261920e815b0054172402b887e005611281ad1392066c34680ad049a085c4dd84d504da027c3388ff9073a00ac1028015051909b60d689c90336085c4dd84d5138a1a34056842508c212ac00489a104f604642878f10849b0db40cdc9c5136e0c1c0cd888e844b09344e1419b860e06b44e48225013e09340cd89c2849b06b435889c8844b0dc40d692c3139106b64e28307091e002c32d83070c8608943fb87f50f461b0487881ac844b0c1c11289c3091e442c59089ba844b0d644db8307111e0e1c8048feb093a1b1c1124217891e0c1a058c0b100d1066e004819a835b0dbc4df419b891e066c4dd9125137d05fe329831f07b6095c20c417b860a156c0bf817b060e06b41f382d5042e04b418184c5171a0ae418a421782f60c1c2ad82d50be604b40f587dd0b1e0c520f5c7ad26ce077c01d41ad91020c520bfc647025a1a6c16a83ae82f7072418a413785ba))) (q (q (ReplayFast.packedGroup 6 0x9fc0fb83af0c9616c495c91550fca4dd417f920080bf0624024c00700be100c0968015016a012415d84d30ce246341a483e70c8e0bbc2e987330e961d243d687a311120c140518314809304b400a80eb08721fd47f782f3000e01240a29134816b001c02f8403002a04b413f864b016a40042d88015028a07dc8aa40b5a756001a02fc0eb025a0054003805f016a122c1ea83e7091e20ec4fc40b5802a055c07583730632129402e8015000e19c48c683e705de3cea02fc49d01d60054096800702ca065426b80b506e60c0c18c805f0eca3fbc89a82eb0629017e1b483cd0ba245cc02f82cf07cd02d634692b907aa1fb41f387670af617c424780b5139a1744189836700bd06560ca827f09160dcc16241898e52001a07ac0d3067209a415681c901e9061e0c48269041104ae15082ac803717d400d40098bea0022001c12b00050386070800282ff1bd4001417da832000a0bac42d000505ce2fa91f482d717d41ee41678bea0d520aeca6b0005051e2cc800282831d1c00141378dca000a093c5f51081049685f800282430f0c0014119a72e000a061c5f5018502e62fa80b8822f15cc0014115874a000a089c5f504dd04463978002821b101c0014107a136000a080c6db000503de1c380028047008c00140f1869e000a076c34b0005038e3a9800281b7445c00140cb8bea15fa063c6090005031630180028163179c00140af8bca000a056c5bf000502ae2de8002814b0f84001409f8d62000a04dc5f50b0101d635d800280e3190c3258568803f1ac4004401b80e2002603a8009242615dc09386ad0b3e4a14359801a8013007c35980090a620f9a03ac01f00120f9c03a80030d66016416a921305ae026c04f8063144d027e9098495043e0d5c0d384af0ab63e6a04dc229156e0e8c54a82b3157a2b4450092b880eb007c35980090bde05cc1f3401f83e61acc16a80050be2000c43782d703c205d401d812d041a026c43b92e1013e029c8e6859d00ea03cc46184f30a8a007c1538ed8813f07cc970812d024e4e849d1814f06a2167403b8121022a01d446184f3079a151476c82a71345026e80181f30d660b5c8e0828b0c5a175c0ba875f0be20784001886f044e1a4414a803d09b621f40ed837f0a9a22c2048c3e7070208a40138ac480d31c64086400980060024359812700d2024494286ad0b420b5c04d82d310de03e40018269055a049408e83a3122a0bd4027409b824e484c94286910c5a4f6c19f8a970e350246001800904d20242034c24b0006002406d806904d21acc0938091250a0b5416b806b055a0bd415c842f146212bc51540918d660b5c298801280d3000c00482690d66092c09380690d5605cc16b801280d3062c942912e80131acc1258127000601a404d803f057a44bc26a84d7239a00240808345000a024204dc0690496049c1c981b708b644ba034c24b013601a4055409b8d66092c295806901de42448619297074624544264019957600640c08878812303ac97a884c80d3009494b8203018a18b403b80fa804b048c09280770049017e1e684af0741015e13480128087065c0c3402d89ca0bc2013c48f092603aa001c003004e00b424980571439009e0018043005a009c0568b35097a240c16540578d6600b400181c1008700b42498002805b010c016806900ae0784804405780d2015c01680030596190c02f8b35171e0a0417593e1000d01a602f800300da01a4040c2d70015015e016807100be000c2da802717e22cd408c80432006424411b90bd06be44bc5e78adb05ea02dc7034043805a01c40168c0700be2f7c1658b350006190c02187eb0f461a0458582d5170a015c3f18a6280af0b2c001802d180e190c02f8bdf166a010c3f587a30fca40343408b0b05aa0bf45c287370eea077c3ce402d805a017c59a86b31836041c8d887f50d82010a016cb3501021acc01680030596190c0138c4b05ae2a1c24187eb0e62015c16a8b28805b2cd40408a1923620b2c3fa86c10006190c16b802c81032cd4359805f07fa027c40282cb000602040e491b10fea009c36090f11731020659a80030596190c02f8ba90502001c9f08027187901b624a800680d31254001405f80be01a459a806d13e6020433886b3252e0e8c002902324260c448c68c1503ea3ecc5644081966a0b2c330805f00da2c2c1fd8c1b05f2010c3f587e50e6e1e8c7f0841f15221a84841811708be12749f38c1480db0b54034c05f00861f9480689f300be2e148778b3480bf4eac39480708087000c8788027181d00b6001802712a100a61798136804f009c0148ff7039e095c3964029804e00b40148ff7220a084418f8043081a106c23a82bf045a03b2021d105005200b4021805f06e202947fb821103aa009c03492ff09b61c4a034c3b50005017e00d8043a23e0db40168ff7220a084402185430bd601b2021c029223e0db40138ff7220a0844329804300fe15fc2f583b70c6a18dc02f40439fee073c88f910504220c7c2e188a707c60b6c0579384804f009c8828ff70422010c2bf85eb223e0db4016806900db151c0ee4069804e44147fb8211008606fc034814102fd017e80c80708087009c88283632239009e882802700860d940bf40439fee009c0e7910504220c7c329805f04ae10640a080b10085017e7fb8027039e00a48ab802d063e) (ReplayFast.packedGroup 6 0x6495c87ed07060004004805723d2017424e900900ce149424e90090be607ac1924067893a40240048067055646dc471813e80cf127480480090a49015e00c812d25721f947f0830f13610066000800905760d240338317019a0f9c06383e7025a000400482bb0cb61fdc39b82fb0032015c18440cd825a0d2400080090576019c11383150aea09f415c81df019a1fdc39b82f91089033617c9232818f422c18a4019a77a0bec3fc82730e4a09541814013800e089c00c8013018b0b4c9ed81b280af144418a401980ea001c00484e308f202040034013800e157c00382d707ce404497f8075000e015c54b91bd05aa01f409681d5002609a400c405780ae00fa02dc16d0466066c7a6805b1e9102e617d82f9056d02760048157008a02740d586b309b502760048157008a1a3427283cd09b61244338834311223cdc04e80b904c606ca04ec6711e6e074c06281fd02ce06ca036c06d013a00240ab8045099e1634159406d80121acc159806d013b1acc04e40b582ae011204ec2e7056612441a4409780860272022c159032210dc0228097018e11bc000865722e1025e0c5833d019a06f402280c7207a1acc16b809705160a0c15a811d025a0eb403e852522b610ec87f817710d5025e16b80b5089611441bc8345012e0e5a066c045119a031a022c18b008a031c5ae8504808b03340008923008a471c0c540cd867a06f416a8006818f031c00086570316033454b841d22e21c32067c0c70002195c0c580cd152e45c400340cd818e000432b818b02b20cfa063c191018e062c01293db2381031e063818b152e089c1698191016a110c84e40c78052007c0c58a972442031c0bc81bd074e01740ae40c7803e03ac3798191003e017407380c701c1031632b80fa817f04c40948ed2816b0ad416980458b4216a41df822707d20ef2021c045008502263c88088815b1b4446e40438086381c0c18ed28143215426e809d80c210ba048d22d212229ea027c4ff0285012e2178043009501264298af505ea2a6a01cc375007e00ae2fc806880530b7c16b8000804303d40c3400f80ea0012000c021001e000401c802900550086048800f000200e401580210a0213c40ab84fb22224afa010c02b0072055c0b28001001e008427f80299b3a36942788197030a2dec45e402192261412007c00f0002059401c935102ae1e24015922d2052458c07982cd00fe01f427d8153013a00840149011001a0ccc024803f06ea17e403481730196220c2e286530a7e14ec124881f22bd01260148501004100a6048802187a600e2007c039005601d400283d3004200ac03a8005013e00040b28231007208140ab87890ace003c04a8029225e02fc23b819d02420ddc0be80c90426103c11f814103de08ec7a3884300221dac7ab4029807205940568001040a1e2487280b1020e05d40718523207e043496a400f804200ac03a80050002059406d800f01fa069c0b48049005208a41778072804300ac03a8005013e0594056803926a2051407c8b7b0782063c09280c501ca0674027802904b5003e00780450829003e13b8212800300e40b282430f120cf406c890f046200ac2b3803f00d6081c49288dd000238ac6fe8e23054e0a4414c800f0e79000601c890f01b21e2419e802b02ca08c4050824300d602d449288dd048e055c12080010d5600fc06780cd002203040108ed2819b033c103819304a23b2c02a82710b461cac39f8298816b103c02280618d8a1052022c043030a06646fe4039807201140ac833d0321011601c806124e2092c0158091008a0594359868f00be14040a4839909ca08c427f816f069a0334916811f016a0412066ce7714f602d606e919680c300ac048804500720594359868f00be14040a4839909ca090c27f814b036603bc4858207027648b41a68cb1076209aa022c0910a0200e419e802b012205941188243036603bc916844909fe052c099890b04d6060429e8045031a071c1a68f22807300ac01c81bc808f0b1c2528170807348b40d9922d007212740c540398056033401587990056016401581bd245a035c28086cf14ee291c10384ff054a03543e486b302ca00e447380b51fe60ee402f4039805606f491680d7010e011c27f87c90a021b3c1a68a7700ea17e45238207054a03543598165046208fc1d4806100be092c7f991370b3e00e4019825f1b9e06d46ec40b589ca239c01b8ff30732017a01bc34d124200dc9984091800a00aa02fc4df001a138a024c29b00530124015802900be02d4584809f0c9609fc2d893e105d62d3a02fc049005615bc5c0402980be01240158091016a2e040148c0c816b15bc015409195ee29bc58c405f8092017c05a8091161102d602f83a3009202d45c08c0d107e2d3a05ac05f012312745e9405f893a01240158b21170221645848bdd10aa09fc32584c10d1a0ecc08d8a5f06b602441ea817e8093124c015c015025a09fc01580b501e2192c02f80490381017e4fa805f13f10126024807481e30ebc05ac049013d00ae024809f002a04b402480a3000e1ca407580b507ce121c054802a816b001c8048049025a0054051872901d6122c510864b0d1e005413f81f7136a0b743f1866105721cd43eb896d055e19fc07881df0aa20df40bd92a1028d028e04f83ae80bf0bcc0af40498092017c3598015025a)) (q (ReplayFast.packedGroup 6 0x5600280151b3a000a00bc005002e06cc3488003067a035c5414017952e001422480028027012c01f80690a0217e41ba400b8006044c06592bb00fe40a46ce4005803e0014005800708ae12540014007803213fc2808075093a1394002801f0006003400582390b62005c848800724e2004c8e680f311f615b416a8a790bee47a400e4007803e001400585b10472000c16b8375007e124c2fb85f905aa012495c91e90fd61e8c035858f02121a8c0034017803e00140058003093a0b54018804900be4ae43f28fe104ce005c00181b3012200762498108802f0e6493883b9004a03543e486cf01ae021c09c81631769001e156812b002e1d7438e87eb15262aa2002c003000e0b54002801985aa0114001802900322a5c84890c300ee4aec27880a7209a446a00cc0970ebe006200ac0950029006604b80950006006400ad02901e601dc0aa877f2235001e0148007201201140118003002a0254053815501e600660238185032e22f200ac029000e402402280230006006454b84f0800f000c014800705aa089c00f8691093a003403a850100e21ebc3f687e50f5a3f84013901100620544848801504ba28f401f837500d6077c47885f90216205429a801d16d60ae45914015a0221d7c88d807b00ee40a400a80530185009e001800d003e017c2f980bb0abe00f4053802c800f00bc0138007003e0b54021822700060b5c00680450046013403c807d2656430c8148469041a00ea026c027005e000c0068045000e007c16a804305ae008c811822703aa193c04a80a702aa03cc023803b94f206140cb8054805f009c003801f04ea00bc01e9091012a0b5c3af815501e6011c27185f3017600b6970809502aa03cc00186910076003c00a804f0059003e16a800e808f3694001403d844e007c02282d70bae0b4c3af84e3051600f41dc808a805f089c062801f000e424404b855f09c5009e003801f004e00bc0239091014100be0238007004e0254026801f005e1374001815501e63692026c007004e0b5c95d822700f2037c811864e808f000c003802705ae008c16a8007003e00bc01385311b4a2a5c8b180f30032115405e8154804f089c00f8691008a0b4c001805f09ba18b4319863d0abe0cf41dc813d0379001e00f8007004d010e09a82f902c100be1b58046805b2174046402784560be412c402380061d7c04c80198086007c2af805f00c10056001833d25421572003c007003e002e05c800a8027000c02e9011049d001e80482d5000e1a3c0018005202200c4280801300060b5400280310a02053c0428151098e089c00382d7002a02cc087807720ba4b140b58038802b001c00a849d00060b5400282f90a02014c1c7830b0e0a005a00ac00305aa00140188501003e404426381a3002a07ec018814f010a054411382d720ba48c412e8a3d065a07c419d80b30ab60c8c03b816b1cbe3e3c9628714802b000c00290110a021a3c009c33d223601dc814856d11f617e41e380a9024d001e0118007003e002e10482f50551001e17d82f900460ada001c00b000e0d24003802f05760c6425e80270d0a00b418b80130cb6013418185db06d2006407584df103601143fc87f70fea051497f87a320f211fc00a83f30c2602ac53f80d1209e0f9c08a800301f2115422f867d026e15440708146802b001c18c830306d200bc15d84bd0612138c00a921e809b001c01782bb009a0be418a404d8026001c01782bb063212f40138691009a0514022801909ba46fc3fc80ed219a004c0578007005a0c5c2d4805701a216dc32280a50221015e0dd8026809b009c348802d0026015c0808117014a03b4026811906520cc418f81cc80af015c0968007005e0aec18c84bd061207b418a405785aa009a017c013013d00b6009809f000e0b5c1d740278026001c0514015828a0112003c015000e0b5c00c83b4802b009c009801500ea03aa00ac02d09621a6c01789a700c6005445282ff0d421fd42b8805680c7018c16b82ac80c700b4258801305aa04b498083e7004702c41138022805f00b425891b10fea3fbc0178081002900be01681c925e625a44fa8403002600b407b83e70f0615f2016c013013e002c4fc8027802601d4013400b88f200a4005401980ea004e0178009000e1acc075868d0032004c32b80630d56079c142828700ca03fc0164065802600bc00480070cae018c26981e7050a0a1c041868d00da1aac35980eb00320f9c247800b134e1724330832703ca088c19789f080c700bc00486b300c6055c0674063805e00245e98006805f004c01782d5002900be0098019058201942e782f3005e015e01480e88033006402b86b3075d015e00c800700ae0aec94b830300c60f9c0758015002602dc17784af00ce0c6424684d32025019e23c814d0139018e00c8007002a004c94b93a306060c641b9809c80af1a6c02e401985aa004e00082d7025a006495c87e51fc2004c1f3805721160ab402b801307ce04b400c92b90fca3f840fc806280af004c1f3812d00324ae43f687b1000200244b685830aa21c841b040138002002402b812d12da00645108453141e017403385c3018e402439487e106e24f3400940c780020024096896d1442114c2978a0e80cf04b495c87ed00020024510896d08a6283c80885f3204607ac50b81e903aa3fda02bc5cf025a) (q (ReplayFast.packedGroup 4 0x3400880290166078c0d94011803206f2002c00907da00140de855d0016049c0298156800b01dc03c807b001222d40028045001a048c0d940058012001403b90c300f601e445a80c90012004c0ab9351001a404419980290002023c9a8822102ae08141228009002613fc2728375015a2494035803f00220a8c01a82070bf201442c58092801301740048014803300a43af40119f220004147890f0ebe036446e808902b6245c0358011007d005602c8013a01202d2008c207006a1bda007c017001e00143488003067a016400a400f85ae001400b800300b2025c8618a9700ee4aec278400b8036001616b80170032000c00690910a02001434882d5001601dc8148d9d067a0dd401f80ad124a00d405f81af001e00ac03a400f819201e403d801109ca01d47b6820701364cc42e18399052d002e16a80170032000c00690910a02002c002913f257609e481480f300ea004c042909f02e5002e00b82d50032000c00690910a02089c27280050d22002c03b90291b3a0cf40878375015a00fc51e830d124a00d405f90210182004471590f904020ec2005c019002e000c16a800f001a42440148227000a4aec6ce902900fa009c1dd8013147a002a00cc0170032025c54b80e50a0a0b5c002812f0005005616a80148033005c34882d5067a) (ReplayFast.packedGroup 3 0x3001e005403a8007000a2a5c0d980090d66001c022900300be0ee41cc850109fe001454b84e500520af43af8105002e22c4367870901ba081c06b8001053e00da003c0090d661394003878921220014014800b0002004c0ab890f059a23f49a8829f0a0213fc808848100de00fc044806b00720dd438493050082081c1a687fd0cea28f40ce80d3004201cc27386790066016c08181c3226d001e0028a9700120034237850507be165a002c0072012001405a40078022002427f80050002055c32b8aaa800b0044002800905ae001c95d8d9c8023001400481bd008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30230 : (runProg 6 (evenMask 217) (s30230,get4 s30230 0) p30230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h15 h46 h64 h78 h79 h91 h94 h96 h102 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30230 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z4886 u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5815 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u128 Z2890 128),Z6904,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z173 68),Z4290,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z5186,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6018,Z2334,Z2334⟩,⟨(R Z3075 u64 64),Z7063,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4652,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5371,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2488 128),Z6273,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3467,(R Z7262 u95 95),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z713 15),(R Z4780 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u102 Z1954 102),Z5559,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2718 u124 124),Z6682,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3729,(R (R Z7459 u80 80) u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4024 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u106 Z2187 106) u110 110),Z5837,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 Z2928 57),Z6930,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,(R Z4366 u91 91),Z228,Z228⟩,⟨Z1334,(R Z5215 u91 91),Z1334,Z1334⟩,⟨Z2403,Z6092,Z2403,Z2403⟩,⟨(R Z3234 u64 64),Z7089,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4678,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1765,Z5410,Z1765,Z1765⟩,⟨Z2600,(R Z6328 u80 80),Z2600,Z2600⟩,⟨Z3534,(R Z7300 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4799 u78 78) u91 91),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2001,Z5579,Z2001,Z2001⟩,⟨(R u117 Z2745 117),Z6742,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3776,(R Z7510 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4158,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1110 94),(R (R Z5099 u91 91) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2223,(R Z5854 u124 124),Z2223,Z2223⟩,⟨Z2946,(R Z6962 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R Z329 u79 79),Z4528,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1447,Z5283,Z1447,Z1447⟩,⟨(R u15 Z2419 15),Z6150,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3331,(R Z7179 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z587 68),Z4718,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1825 4),(R Z5474 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,(R Z6414 u95 95),Z2647,Z2647⟩,⟨Z3585,Z7389,Z3585,Z3585⟩⟩,⟨⟨Z859,(R Z4821 u78 78),Z859,Z859⟩,⟨Z2026,Z5728,Z2026,Z2026⟩,⟨(R u117 Z2784 117),Z6776,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3829,(R (R Z7657 u88 88) u95 95),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4228,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1178 u88 88),Z5166,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2248,(R Z5870 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3003 57),Z7022,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4620,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5305,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R Z2452 u79 79),Z6210,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3385,(R Z7206 u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z656 46),(R Z4761 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u68 Z1862 68),(R Z5492 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6526 u92 92),Z2675,Z2675⟩,⟨Z3647,(R (R (R Z7425 u80 80) u88 88) u95 95),Z3647,Z3647⟩⟩,⟨⟨Z935,(R Z4870 u78 78),Z935,Z935⟩,⟨(R u102 Z2059 102),(R Z5793 u124 124),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2833 117),(R Z6809 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3982 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z4890 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2128 121),(R Z5820 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2899 128),Z6910,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4302 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),(R Z5190 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),Z6036,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7070 u80 80) u88 88),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4658,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1706,Z5390,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6284,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3475,Z7276,Z3475,Z3475⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4784 u78 78) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u102 Z1966 102),Z5564,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2728 53),Z6718,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R Z7468 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4032 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),Z5072,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2194,Z5841,Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R (R Z6935 u80 80) u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z251 u38 38),Z4394,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1348,(R Z5221 u91 91),Z1348,Z1348⟩,⟨Z2407,Z6108,Z2407,Z2407⟩,⟨(R u128 Z3243 128),(R Z7122 u92 92),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4688,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1796,Z5414,Z1796,Z1796⟩,⟨Z2608,(R Z6340 u80 80),Z2608,Z2608⟩,⟨Z3546,(R Z7305 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4806 u78 78) u91 91),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2008,Z5583,Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6748,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,(R (R Z7567 u88 88) u92 92),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4169,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1125 u88 88),Z5113,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2228,Z5858,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R (R Z6973 u88 88) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z334,Z4546,Z334,Z334⟩,⟨(R Z1472 u30 30),Z5288,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2429,Z6172,Z2429,Z2429⟩,⟨Z3352,Z7186,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z603 15),(R Z4726 u124 124),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u4 Z1833 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R (R Z6450 u88 88) u92 92),Z2660,Z2660⟩,⟨Z3593,(R Z7404 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z887,(R Z4825 u78 78),Z887,Z887⟩,⟨Z2030,(R Z5735 u124 124),Z2030,Z2030⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z6781 u80 80) u88 88),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨Z3833,(R Z7782 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4240,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,Z5171,Z1186,Z1186⟩,⟨(R Z2266 u42 42),Z5958,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3013 57),(R Z7038 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4628,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,(R Z5310 u124 124),Z1564,Z1564⟩,⟨(R u46 Z2456 46),(R Z6234 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z4765 u78 78) u124 124),Z663,Z663⟩,⟨(R u53 Z1885 53),(R Z5498 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2680,Z6602,Z2680,Z2680⟩,⟨Z3686,(R (R Z7431 u80 80) u88 88),Z3686,Z3686⟩⟩,⟨⟨Z950,(R Z4874 u78 78),Z950,Z950⟩,⟨(R u102 Z2067 102),Z5798,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u117 Z2843 117),(R Z6853 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3994 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z4894 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2176 106),Z5826,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2916 57),Z6915,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4312,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1302,Z5194,Z1302,Z1302⟩,⟨(R u46 Z2352 46),Z6046,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7076 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4663 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1736 u42 42),Z5396,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6302 u80 80) u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,Z7284,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z721 15),(R Z4791 u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u102 Z1973 102),(R Z5569 u124 124),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2735 53),Z6729,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R Z7474 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4042 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨Z2212,Z5845,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z6940 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u102 Z270 102),Z4408,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1364,Z5234,Z1364,Z1364⟩,⟨(R u15 Z2411 15),Z6116,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7142 u95 95),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4697 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1808,(R Z5425 u91 91),Z1808,Z1808⟩,⟨Z2623,(R Z6366 u95 95),Z2623,Z2623⟩,⟨Z3566,(R Z7340 u88 88),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2012,Z5718,Z2012,Z2012⟩,⟨(R u53 Z2755 53),(R Z6753 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3799,(R Z7599 u95 95),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4182,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5146,Z1137,Z1137⟩,⟨Z2235,Z5862,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6989 u92 92),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4594,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u94 Z1481 94),Z5293,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2438,Z6182,Z2438,Z2438⟩,⟨Z3359,(R (R Z7191 u80 80) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z645,Z4732,Z645,Z645⟩,⟨(R u4 Z1838 4),(R Z5482 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z6474 u88 88),Z2666,Z2666⟩,⟨Z3613,(R Z7409 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z899,(R Z4853 u78 78),Z899,Z899⟩,⟨Z2047,Z5746,Z2047,Z2047⟩,⟨(R u53 Z2809 53),(R Z6786 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3841,(R Z7789 u95 95),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1203 u32 32),Z5176,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5970 u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3037 121),Z7050,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4638 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R (R Z5324 u91 91) u124 124),Z1568,Z1568⟩,⟨Z2463,(R Z6248 u88 88),Z2463,Z2463⟩,⟨Z3425,(R Z7235 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4769 u78 78) u91 91),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5505 u91 91),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2692,Z6630,Z2692,Z2692⟩,⟨Z3696,(R (R Z7439 u80 80) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R Z967 u91 91),(R Z4878 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2081,Z5803,Z2081,Z2081⟩,⟨(R u117 Z2847 117),Z6888,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4016 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R (R Z4898 u78 78) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5833,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2921 57),(R Z6923 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4362 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u94 Z1319 94),(R Z5205 u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u46 (R (R Z2373 u38 38) u42 42) 46),Z6074,(R u46 (R (R Z2373 u38 38) u42 42) 46),(R u46 (R (R Z2373 u38 38) u42 42) 46)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7083 u88 88),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4670,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u102 Z1744 102),Z5402,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2576,(R (R Z6316 u80 80) u95 95),Z2576,Z2576⟩,⟨Z3500,(R Z7294 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z725 15),(R Z4795 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R Z6736 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3758,(R Z7481 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4122,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1100 u30 30),(R Z5094 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2217,Z5849,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z6947 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z304,Z4520,Z304,Z304⟩,⟨Z1398,Z5266,Z1398,Z1398⟩,⟨Z2415,(R Z6134 u95 95),Z2415,Z2415⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7173 u80 80),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4705,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1816,(R Z5430 u91 91),Z1816,Z1816⟩,⟨Z2639,Z6382,Z2639,Z2639⟩,⟨Z3577,(R Z7365 u95 95),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z845 65),(R Z4817 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2021,(R Z5722 u124 124),Z2021,Z2021⟩,⟨(R u53 Z2762 53),(R Z6768 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3823,(R (R (R Z7634 u88 88) u92 92) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4198,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1167,Z5161,Z1167,Z1167⟩,⟨Z2239,(R Z5866 u124 124),Z2239,Z2239⟩,⟨Z2999,(R Z7006 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z351 4),(R Z4612 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5297,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2448,(R Z6198 u95 95),Z2448,Z2448⟩,⟨Z3376,(R Z7197 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4754 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u68 Z1854 68),(R Z5487 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2670,(R Z6506 u92 92),Z2670,Z2670⟩,⟨Z3635,(R Z7417 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z914,(R Z4857 u78 78),Z914,Z914⟩,⟨(R Z2053 u38 38),(R Z5750 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u53 Z2819 53),(R Z6791 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3860,Z7821,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4278,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1208 u32 32),Z5181,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2295,(R Z5986 u92 92),Z2295,Z2295⟩,⟨Z3068,(R Z7057 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u15 Z1572 15),Z5336,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2472,Z6262,Z2472,Z2472⟩,⟨Z3460,(R Z7245 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z709 15),(R Z4776 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u117 Z1913 117),Z5534,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u124 124),Z6654,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3722,(R (R Z7454 u80 80) u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z973 4),(R Z4882 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2100 57),(R Z5811 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2878,Z6898,Z2878,Z2878⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3954,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R Z4887 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2893 128),(R Z6905 u88 88),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z174 68),Z4294,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1268 121),(R Z5187 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z6022,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7065,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z436,Z4653,Z436,Z436⟩,⟨(R u65 Z1689 65),Z5383,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2497 128),Z6274,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3470,(R Z7263 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4781 u78 78) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u102 Z1957 102),Z5561,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u53 Z2721 53),Z6702,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3730,(R Z7461 u80 80),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4027 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R u106 Z2188 106) u110 110),Z5838,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2929 57),(R Z6932 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z242,(R Z4367 u91 91),Z242,Z242⟩,⟨(R Z1338 u92 92),(R Z5216 u91 91),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2404,Z6094,Z2404,Z2404⟩,⟨(R Z3235 u64 64),Z7093,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4681 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨Z2601,(R Z6330 u80 80),Z2601,Z2601⟩,⟨Z3536,(R Z7301 u80 80),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4802 u78 78) u91 91),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,Z5580,Z2002,Z2002⟩,⟨(R u117 Z2747 117),Z6743,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3778,(R (R Z7513 u92 92) u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4162,Z88,Z88⟩,⟨(R u94 Z1119 94),(R Z5100 u91 91),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2224,Z5855,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z330,Z4530,Z330,Z330⟩,⟨(R Z1469 u30 30),Z5284,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u15 Z2420 15),Z6158,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3337,Z7182,Z3337,Z3337⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4720,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u4 Z1827 4),(R Z5475 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z6422,Z2648,Z2648⟩,⟨Z3586,Z7395,Z3586,Z3586⟩⟩,⟨⟨Z864,(R Z4822 u78 78),Z864,Z864⟩,⟨Z2027,Z5730,Z2027,Z2027⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6777,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨Z3830,(R Z7673 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4230,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5168,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2250,Z5871,Z2250,Z2250⟩,⟨(R u57 Z3010 57),Z7024,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4622,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5306,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R Z2453 u79 79),Z6214,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3412,Z7213,Z3412,Z3412⟩⟩,⟨⟨Z657,(R Z4762 u78 78),Z657,Z657⟩,⟨(R u68 Z1863 68),(R Z5493 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R Z6578 u95 95),Z2677,Z2677⟩,⟨Z3651,(R (R Z7427 u80 80) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z938,(R Z4871 u78 78),Z938,Z938⟩,⟨(R u102 Z2060 102),Z5794,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2834 117),(R (R Z6820 u88 88) u95 95),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3984 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z4891 u78 78) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2164 106),Z5821,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2902 128),Z6911,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u1 Z188 1),Z4306,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1280 121),(R Z5191 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),Z6040,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7071 u80 80) u92 92),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4660,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1712,Z5393,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6286,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3481,Z7278,Z3481,Z3481⟩⟩,⟨⟨(R u15 Z718 15),(R Z4785 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u102 Z1969 102),Z5565,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2729 53),(R Z6719 u88 88),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R Z7469 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4036 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z5077,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2196,Z5842,Z2196,Z2196⟩,⟨(R u121 Z2933 121),(R (R Z6937 u80 80) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z253 u38 38),Z4396,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1349,Z5229,Z1349,Z1349⟩,⟨(R u15 Z2408 15),(R Z6110 u80 80),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R u128 Z3245 128),(R Z7123 u92 92),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4690,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1799,(R Z5415 u124 124),Z1799,Z1799⟩,⟨Z2610,(R Z6342 u80 80),Z2610,Z2610⟩,⟨Z3547,Z7317,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4807 u78 78) u91 91),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2009,(R Z5584 u124 124),Z2009,Z2009⟩,⟨(R u117 Z2752 117),(R Z6749 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,(R Z7576 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4175,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z5114,Z1129,Z1129⟩,⟨Z2230,Z5859,Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R Z6976 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4548,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R Z5289 u124 124),Z1473,Z1473⟩,⟨Z2430,(R Z6174 u80 80),Z2430,Z2430⟩,⟨Z3353,(R Z7188 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4727 u124 124),Z609,Z609⟩,⟨(R u4 Z1834 4),(R Z5479 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R (R Z6458 u88 88) u95 95),Z2661,Z2661⟩,⟨Z3594,(R Z7405 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z888,(R Z4850 u78 78),Z888,Z888⟩,⟨Z2036,Z5736,Z2036,Z2036⟩,⟨Z2806,(R (R Z6782 u80 80) u92 92),Z2806,Z2806⟩,⟨Z3835,(R Z7784 u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4246,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1189,Z5172,Z1189,Z1189⟩,⟨Z2267,Z5962,Z2267,Z2267⟩,⟨(R u57 Z3014 57),(R Z7042 u92 92),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4629,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u15 Z1565 15),(R Z5311 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u46 Z2458 46),(R Z6236 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3418,(R (R Z7227 u88 88) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u46 Z665 46),(R Z4766 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u53 Z1888 53),(R Z5502 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2681,Z6610,Z2681,Z2681⟩,⟨Z3691,(R (R Z7432 u80 80) u88 88),Z3691,Z3691⟩⟩,⟨⟨Z956,(R Z4875 u78 78),Z956,Z956⟩,⟨(R u102 Z2070 102),(R Z5799 u124 124),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2844 117),Z6884,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3995 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z4895 u78 78) u124 124),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 Z2177 106),Z5827,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2917 57),(R Z6917 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4326 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1310 u30 30),Z5200,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u46 Z2358 46),(R Z6054 u88 88),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3158,(R Z7077 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u106 Z482 106),(R Z4664 u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5399,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6304 u80 80) u88 88),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3495,Z7285,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z722 15),(R Z4792 u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5570,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u53 Z2736 53),Z6732,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3745,(R Z7476 u80 80),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4044 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5084,Z1088,Z1088⟩,⟨Z2214,Z5846,Z2214,Z2214⟩,⟨(R u121 Z2938 121),(R Z6941 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4414,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1365,Z5259,Z1365,Z1365⟩,⟨Z2412,Z6118,Z2412,Z2412⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7143 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4701,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1813,(R Z5426 u91 91),Z1813,Z1813⟩,⟨Z2634,Z6370,Z2634,Z2634⟩,⟨Z3568,(R (R Z7344 u92 92) u95 95),Z3568,Z3568⟩⟩,⟨⟨Z833,(R (R Z4811 u78 78) u91 91),Z833,Z833⟩,⟨Z2013,Z5719,Z2013,Z2013⟩,⟨(R u53 Z2757 53),(R Z6755 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3801,(R Z7602 u95 95),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4186,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,Z5158,Z1151,Z1151⟩,⟨Z2236,(R Z5863 u124 124),Z2236,Z2236⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6990 u92 92),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4596,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1499 u95 95),Z5294,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2439,(R Z6186 u88 88),Z2439,Z2439⟩,⟨Z3372,(R (R Z7193 u80 80) u95 95),Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4751 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1848 68),(R Z5484 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R Z6482 u88 88),Z2667,Z2667⟩,⟨Z3620,(R (R Z7411 u80 80) u88 88),Z3620,Z3620⟩⟩,⟨⟨Z908,(R Z4854 u78 78),Z908,Z908⟩,⟨Z2050,(R Z5747 u124 124),Z2050,Z2050⟩,⟨(R u53 Z2810 53),(R Z6787 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3854,(R Z7794 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4251,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1205,Z5177,Z1205,Z1205⟩,⟨(R u106 Z2272 106),(R Z5972 u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),Z7051,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4639 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u15 Z1569 15),(R Z5325 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 Z2465 46),(R Z6250 u92 92),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3427,(R (R Z7239 u92 92) u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z706 15),(R Z4770 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5506 u91 91) u124 124),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2693,Z6634,Z2693,Z2693⟩,⟨Z3718,(R (R Z7441 u80 80) u92 92),Z3718,Z3718⟩⟩,⟨⟨(R Z968 u91 91),(R Z4879 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2083,(R Z5804 u124 124),Z2083,Z2083⟩,⟨(R u117 Z2848 117),(R Z6889 u88 88),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4018 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4899 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2184 106) u110 110),Z5834,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2922 57),Z6926,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4363 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u94 Z1320 94),Z5207,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),Z6078,(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨Z3211,(R Z7084 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z517,Z4672,Z517,Z517⟩,⟨(R u106 Z1746 106),(R Z5405 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,(R Z6318 u80 80),Z2581,Z2581⟩,⟨Z3505,(R (R Z7295 u80 80) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4796 u78 78) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨(R u117 Z2741 117),(R Z6737 u92 92),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3762,(R Z7486 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4126,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5095 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2220,(R Z5850 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2943 121),(R Z6948 u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z317,Z4522,Z317,Z317⟩,⟨(R Z1415 u32 32),Z5277,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2416 15),Z6138,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7175,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1817,(R Z5458 u91 91),Z1817,Z1817⟩,⟨Z2644,Z6394,Z2644,Z2644⟩,⟨Z3579,(R Z7367 u95 95),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z4818 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2023,Z5725,Z2023,Z2023⟩,⟨(R u117 Z2780 117),(R Z6770 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3826,(R (R Z7641 u88 88) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4210,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1174,(R Z5162 u124 124),Z1174,Z1174⟩,⟨Z2240,(R Z5867 u124 124),Z2240,Z2240⟩,⟨(R u57 Z3000 57),(R Z7007 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4614,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u94 Z1533 94),Z5299,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2449 u79 79),(R Z6200 u95 95),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3378,(R Z7199 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z650 u78 78),(R Z4757 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u68 Z1857 68),(R Z5488 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R Z6510 u92 92),Z2671,Z2671⟩,⟨Z3637,(R Z7418 u80 80),Z3637,Z3637⟩⟩,⟨⟨Z915,(R Z4858 u78 78),Z915,Z915⟩,⟨(R Z2054 u38 38),Z5752,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u53 Z2820 53),(R Z6794 u88 88),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3861,Z7825,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4282,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨(R u46 Z2296 46),Z5998,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3072,(R Z7059 u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z427 65),Z4646,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u15 Z1573 15),Z5339,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2479 u64 64),Z6266,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3462,(R Z7246 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z710 15),(R Z4777 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1914 117),Z5537,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2715,Z6662,Z2715,Z2715⟩,⟨Z3724,(R (R Z7455 u80 80) u95 95),Z3724,Z3724⟩⟩,⟨⟨(R u4 Z976 4),(R Z4883 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5812,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2880 u64 64),Z6901,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3958,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R Z4888 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2125 121),Z5817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2896 128),(R Z6906 u92 92),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z175,Z4298,Z175,Z175⟩,⟨(R u121 Z1270 121),Z5188,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2342 u110 110),Z6030,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7066,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z440,Z4654,Z440,Z440⟩,⟨(R u65 Z1698 65),Z5388,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6276,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3471,Z7272,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z715 15),(R Z4782 u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u102 Z1962 102),Z5562,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2725 53),Z6713,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R Z7462 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4028 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),Z5066,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R u121 Z2930 121),(R Z6933 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z249,Z4380,Z249,Z249⟩,⟨Z1346,(R (R Z5219 u91 91) u124 124),Z1346,Z1346⟩,⟨(R u15 Z2405 15),Z6102,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3237,(R Z7098 u95 95),Z3237,Z3237⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4682 u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1787,(R Z5412 u124 124),Z1787,Z1787⟩,⟨Z2602,(R Z6332 u80 80),Z2602,Z2602⟩,⟨Z3540,(R Z7302 u80 80),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4804 u78 78) u91 91),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2003,(R Z5581 u124 124),Z2003,Z2003⟩,⟨(R u117 Z2748 117),Z6745,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,(R Z7520 u92 92),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4164,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 Z1120 94),(R Z5101 u91 91),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z6968,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4533,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1470 u30 30),Z5285,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u15 Z2421 15),Z6162,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3341,Z7183,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4722 u124 124),Z599,Z599⟩,⟨(R u4 Z1828 4),(R Z5476 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z6426,Z2649,Z2649⟩,⟨Z3589,(R (R Z7399 u80 80) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z882,(R (R Z4823 u78 78) u124 124),Z882,Z882⟩,⟨Z2028,Z5731,Z2028,Z2028⟩,⟨(R u117 Z2786 117),(R Z6779 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3831,(R (R Z7699 u92 92) u95 95),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4237,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5169 u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2252,(R Z5872 u124 124),Z2252,Z2252⟩,⟨(R u57 Z3011 57),Z7029,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4624,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u94 Z1544 94),(R Z5307 u124 124),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2454,Z6222,Z2454,Z2454⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z659 46),(R Z4763 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u68 Z1864 68),(R Z5495 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,(R Z6592 u95 95),Z2678,Z2678⟩,⟨Z3682,(R (R Z7428 u80 80) u88 88),Z3682,Z3682⟩⟩,⟨⟨Z940,(R Z4872 u78 78),Z940,Z940⟩,⟨Z2065,Z5795,Z2065,Z2065⟩,⟨(R u117 Z2835 117),(R Z6823 u88 88),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3992 u78 78) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4892 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2166 106),Z5822,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2908 u88 88),Z6912,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z202 65),Z4310,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),Z5192,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2347,(R Z6042 u80 80),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7073 u80 80) u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4661 u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1715,(R Z5394 u124 124),Z1715,Z1715⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6294 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,Z7280,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z719 15),(R Z4788 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5567,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2731 53),(R Z6722 u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R Z7471 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4038 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z5079,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2198,Z5843,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z6938 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u38 38),Z4398,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1358,(R Z5232 u124 124),Z1358,Z1358⟩,⟨Z2409,(R Z6112 u80 80),Z2409,Z2409⟩,⟨(R Z3263 u95 95),(R Z7126 u92 92),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1803,(R Z5416 u124 124),Z1803,Z1803⟩,⟨Z2611,Z6350,Z2611,Z2611⟩,⟨Z3548,(R Z7323 u95 95),Z3548,Z3548⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4808 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2010,(R Z5585 u124 124),Z2010,Z2010⟩,⟨Z2753,Z6750,Z2753,Z2753⟩,⟨Z3789,(R Z7582 u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4178 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,Z5142,Z1134,Z1134⟩,⟨Z2232,(R Z5860 u124 124),Z2232,Z2232⟩,⟨(R u57 Z2955 57),(R Z6979 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4550,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u94 Z1478 94),Z5290,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2432,(R Z6176 u80 80),Z2432,Z2432⟩,⟨Z3355,(R Z7189 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z615 15),(R Z4728 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1836 4),(R Z5480 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,(R Z6466 u88 88),Z2662,Z2662⟩,⟨Z3595,(R Z7406 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z890,(R Z4851 u78 78),Z890,Z890⟩,⟨Z2038,Z5737,Z2038,Z2038⟩,⟨(R u53 Z2807 53),(R (R Z6784 u80 80) u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3837,(R Z7785 u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4248,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1192,Z5174,Z1192,Z1192⟩,⟨(R Z2268 u42 42),Z5966,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3015 57),(R Z7044 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4632,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1566,Z5312,Z1566,Z1566⟩,⟨Z2459,Z6238,Z2459,Z2459⟩,⟨Z3420,(R (R Z7229 u88 88) u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u46 Z667 46),(R Z4767 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5503 u91 91) u124 124),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2683,Z6618,Z2683,Z2683⟩,⟨Z3692,(R (R (R Z7435 u80 80) u92 92) u95 95),Z3692,Z3692⟩⟩,⟨⟨(R Z964 u91 91),(R Z4876 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z2071 102),Z5800,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 Z2845 117),Z6885,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3996 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z4896 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2178 106),Z5828,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2918 57),(R Z6920 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4344 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1311 u30 30),Z5201,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u46 Z2364 46),(R Z6058 u92 92),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7079 u80 80),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4666,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z5400 u124 124),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6306 u80 80) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3496,Z7290,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z723 15),(R Z4793 u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5571,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2737 117),(R Z6733 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3746,(R Z7477 u80 80),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4046 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1097 u30 30),Z5087,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2215,(R Z5847 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2940 121),(R Z6943 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,Z4418,Z281,Z281⟩,⟨Z1367,Z5260,Z1367,Z1367⟩,⟨Z2413,(R Z6122 u88 88),Z2413,Z2413⟩,⟨(R u128 Z3304 128),Z7146,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4702,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1814,(R Z5427 u91 91),Z1814,Z1814⟩,⟨Z2635,Z6374,Z2635,Z2635⟩,⟨Z3574,(R Z7350 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4812 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2014,Z5720,Z2014,Z2014⟩,⟨(R u53 Z2758 53),(R Z6764 u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3803,(R Z7603 u95 95),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4190,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1153,Z5159,Z1153,Z1153⟩,⟨Z2237,Z5864,Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R Z7003 u95 95),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4600,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5295 u124 124),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨Z2441,(R Z6188 u88 88),Z2441,Z2441⟩,⟨Z3373,(R Z7195 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4752 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u68 Z1851 68),(R (R Z5485 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,(R Z6486 u88 88),Z2668,Z2668⟩,⟨Z3632,(R (R Z7412 u80 80) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z911,(R Z4855 u78 78),Z911,Z911⟩,⟨(R Z2051 u38 38),Z5748,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u53 Z2817 53),(R Z6788 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4258,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1206 u32 32),Z5179,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2281 106),Z5974,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7053 u80 80),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4640 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u15 Z1570 15),(R Z5326 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u46 Z2467 46),(R Z6258 u95 95),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3451,(R Z7242 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z707 15),(R Z4773 u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1909 117),(R (R Z5507 u91 91) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2699,Z6642,Z2699,Z2699⟩,⟨Z3719,(R (R Z7442 u80 80) u92 92),Z3719,Z3719⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4880 u78 78) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2095 57),(R Z5808 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,(R Z6892 u95 95),Z2859,Z2859⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R Z4900 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5835 u124 124),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 Z2926 57),Z6927,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4364 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1322,(R Z5208 u91 91),Z1322,Z1322⟩,⟨Z2401,Z6082,Z2401,Z2401⟩,⟨(R Z3232 u64 64),(R Z7086 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4673,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5407,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2582,(R Z6322 u80 80),Z2582,Z2582⟩,⟨Z3530,(R (R Z7296 u80 80) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1986,Z5577,Z1986,Z1986⟩,⟨(R u117 Z2742 117),(R Z6739 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R (R Z7501 u88 88) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5096 u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2221,(R Z5851 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2944 121),(R Z6950 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z323,Z4524,Z323,Z323⟩,⟨(R Z1419 u32 32),Z5278,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2417 15),Z6142,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7176 u88 88),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4714,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1818,(R Z5460 u91 91),Z1818,Z1818⟩,⟨Z2645,(R Z6402 u88 88),Z2645,Z2645⟩,⟨Z3582,(R Z7368 u95 95),Z3582,Z3582⟩⟩,⟨⟨(R u65 Z851 65),(R Z4819 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2024,Z5726,Z2024,Z2024⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6773,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,⟨Z3827,(R (R Z7654 u88 88) u95 95),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4224,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5164,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨(R u57 Z3001 57),Z7014,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4616,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u94 Z1535 94),Z5301,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2450 u79 79),Z6202,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3382,(R Z7200 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4759 u78 78),Z653,Z653⟩,⟨(R u68 Z1859 68),(R Z5490 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2672,(R Z6514 u92 92),Z2672,Z2672⟩,⟨Z3641,(R Z7420 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z916,(R Z4868 u78 78),Z916,Z916⟩,⟨(R Z2056 u38 38),Z5789,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u53 Z2821 53),(R Z6797 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3862,Z7835,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4286,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),Z5183,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2299 46),Z6002,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3073 u64 64),Z7061,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4648,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,Z5369,Z1659,Z1659⟩,⟨Z2485,Z6270,Z2485,Z2485⟩,⟨Z3463,(R Z7259 u95 95),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z711 15),(R Z4778 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 Z1917 117),Z5554,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2716 u124 124),Z6666,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3726,(R (R Z7456 u80 80) u95 95),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z978 4),(R Z4884 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5813,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2881 u64 64),(R Z6902 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3979 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z4889 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2126 121),Z5819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,(R Z6908 u95 95),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z176 1),Z4299,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),Z5189,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2344 u110 110),Z6034,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7068 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z461,Z4656,Z461,Z461⟩,⟨(R u65 Z1700 65),Z5389,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6282,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3472,Z7275,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z716 15),(R Z4783 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u102 Z1963 102),(R Z5563 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2726 53),(R Z6716 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7466 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4029 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R Z5070 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2193,(R Z5840 u124 124),Z2193,Z2193⟩,⟨(R u121 Z2931 121),(R (R Z6934 u80 80) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z250 u38 38),Z4390,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1347,(R Z5220 u91 91),Z1347,Z1347⟩,⟨Z2406,Z6106,Z2406,Z2406⟩,⟨(R u128 Z3242 128),(R (R Z7109 u88 88) u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z546,Z4686,Z546,Z546⟩,⟨Z1788,Z5413,Z1788,Z1788⟩,⟨Z2607,(R Z6338 u80 80),Z2607,Z2607⟩,⟨Z3542,(R Z7304 u80 80),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4805 u78 78) u91 91),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2007,Z5582,Z2007,Z2007⟩,⟨(R u117 Z2750 117),Z6746,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3784,(R Z7536 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u94 Z1122 94),Z5109,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2226,(R Z5857 u124 124),Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R (R Z6971 u88 88) u92 92),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4534,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1471 u30 30),Z5286,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2428,Z6170,Z2428,Z2428⟩,⟨Z3351,Z7185,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z602 15),(R Z4724 u124 124),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u4 Z1831 4),(R Z5477 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6442,Z2659,Z2659⟩,⟨Z3591,(R (R Z7402 u80 80) u95 95),Z3591,Z3591⟩⟩,⟨⟨Z885,(R Z4824 u78 78),Z885,Z885⟩,⟨Z2029,Z5734,Z2029,Z2029⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6780 u80 80),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨Z3832,(R (R Z7702 u92 92) u95 95),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4238,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1185,Z5170,Z1185,Z1185⟩,⟨(R Z2264 u42 42),Z5954,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3012 57),Z7034,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z387,Z4626,Z387,Z387⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5308,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u46 Z2455 46),Z6226,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩,⟨⟨(R u46 Z661 46),(R Z4764 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1871,(R Z5497 u91 91),Z1871,Z1871⟩,⟨Z2679,(R Z6594 u95 95),Z2679,Z2679⟩,⟨Z3684,(R (R Z7429 u80 80) u88 88),Z3684,Z3684⟩⟩,⟨⟨Z941,(R (R Z4873 u78 78) u124 124),Z941,Z941⟩,⟨Z2066,Z5797,Z2066,Z2066⟩,⟨(R u117 Z2836 117),(R Z6833 u92 92),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3993 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z4893 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2171 106),Z5824,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2914 57),Z6914,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4311,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R Z5193 u91 91),Z1288,Z1288⟩,⟨(R u46 Z2351 46),(R Z6044 u80 80),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7075 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4662 u124 124),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5395,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6298 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z7281,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z720 15),(R Z4790 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5568,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2732 53),Z6725,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3739,(R Z7472 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5080,Z1070,Z1070⟩,⟨Z2207,(R Z5844 u124 124),Z2207,Z2207⟩,⟨(R u121 Z2936 121),(R Z6939 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u102 Z264 102),Z4406,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1363,Z5233,Z1363,Z1363⟩,⟨(R u15 Z2410 15),Z6114,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7139 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4693,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1805,Z5417,Z1805,Z1805⟩,⟨Z2613,(R Z6358 u92 92),Z2613,Z2613⟩,⟨Z3550,(R (R Z7334 u88 88) u95 95),Z3550,Z3550⟩⟩,⟨⟨Z811,(R (R Z4809 u78 78) u91 91),Z811,Z811⟩,⟨Z2011,Z5586,Z2011,Z2011⟩,⟨(R u53 Z2754 53),Z6751,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3791,(R Z7586 u92 92),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4181,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5145 u124 124),Z1135,Z1135⟩,⟨Z2233,(R Z5861 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z6983 u92 92) u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4590,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u94 Z1479 94),Z5291,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2433,Z6178,Z2433,Z2433⟩,⟨Z3357,(R (R Z7190 u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z644,Z4730,Z644,Z644⟩,⟨(R u4 Z1837 4),(R Z5481 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R Z6470 u88 88),Z2665,Z2665⟩,⟨Z3596,(R Z7408 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z897,(R Z4852 u78 78),Z897,Z897⟩,⟨Z2040,Z5739,Z2040,Z2040⟩,⟨(R u53 Z2808 53),(R Z6785 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3840,(R Z7788 u95 95),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4249,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1198,(R Z5175 u124 124),Z1198,Z1198⟩,⟨(R u106 Z2269 106),Z5968,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4636,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u15 Z1567 15),(R Z5321 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2461,(R Z6246 u88 88),Z2461,Z2461⟩,⟨Z3422,(R Z7232 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u46 Z670 46),(R Z4768 u78 78),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5504 u91 91),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2684,Z6622,Z2684,Z2684⟩,⟨Z3694,(R (R Z7438 u80 80) u92 92),Z3694,Z3694⟩⟩,⟨⟨Z966,(R Z4877 u78 78),Z966,Z966⟩,⟨(R u102 Z2072 102),Z5801,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2846 117),(R Z6886 u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4008 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z4897 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2182 106),(R Z5832 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2920 57),(R Z6921 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4354 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1313 u30 30),Z5202,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6070,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7080 u80 80),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5401,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2560,(R (R Z6314 u80 80) u95 95),Z2560,Z2560⟩,⟨Z3498,(R Z7293 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z724 15),(R Z4794 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5572,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2738 117),Z6734,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R Z7480 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5093 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2216,Z5848,Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R Z6944 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z301 15),Z4518,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1396,Z5261,Z1396,Z1396⟩,⟨(R u15 Z2414 15),(R Z6126 u92 92),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7161,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4704,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1815,(R (R Z5428 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2637,Z6378,Z2637,Z2637⟩,⟨Z3575,(R Z7364 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4815 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2018,Z5721,Z2018,Z2018⟩,⟨(R u53 Z2760 53),(R Z6767 u88 88),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3806,Z7618,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4194 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1155,Z5160,Z1155,Z1155⟩,⟨Z2238,Z5865,Z2238,Z2238⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7004 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4604,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5296,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨Z2444,(R Z6190 u92 92),Z2444,Z2444⟩,⟨Z3375,(R Z7196 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4753 u78 78) u91 91),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),(R Z5486 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2669,(R (R Z6498 u92 92) u95 95),Z2669,Z2669⟩,⟨Z3633,(R (R Z7414 u80 80) u95 95),Z3633,Z3633⟩⟩,⟨⟨Z913,(R (R Z4856 u78 78) u124 124),Z913,Z913⟩,⟨(R Z2052 u38 38),Z5749,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u53 Z2818 53),(R Z6790 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3859,Z7806,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4270,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1207 u32 32),(R Z5180 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2293 u124 124),(R Z5982 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3061,(R Z7056 u88 88),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z422 65),Z4642,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1571,Z5333,Z1571,Z1571⟩,⟨(R u46 Z2469 46),(R Z6260 u95 95),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3455,(R Z7243 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z708 15),(R Z4775 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u117 Z1911 117),(R Z5508 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2713 u124 124),Z6646,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3721,(R (R Z7453 u80 80) u95 95),Z3721,Z3721⟩⟩,⟨⟨Z970,(R Z4881 u78 78),Z970,Z970⟩,⟨(R u57 Z2097 57),Z5809,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2869,Z6895,Z2869,Z2869⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4022 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 Z2186 106),(R Z5836 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2927 57),Z6929,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,(R Z4365 u91 91),Z225,Z225⟩,⟨(R u94 Z1331 94),(R Z5214 u91 91),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2402,Z6090,Z2402,Z2402⟩,⟨(R Z3233 u64 64),Z7087,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4676,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5408,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2585,(R Z6326 u80 80),Z2585,Z2585⟩,⟨Z3531,(R (R Z7298 u80 80) u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z729 15),(R Z4798 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1995,(R Z5578 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6741,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3775,(R (R Z7503 u88 88) u95 95),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4134,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u94 Z1107 94),(R Z5098 u91 91),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2222,Z5852,Z2222,Z2222⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4526,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5282 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2418,Z6146,Z2418,Z2418⟩,⟨Z3317,(R Z7177 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z581 68),Z4716,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1822 4),(R (R Z5461 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,(R Z6406 u92 92),Z2646,Z2646⟩,⟨Z3583,Z7385,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z854 65),(R Z4820 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2025,Z5727,Z2025,Z2025⟩,⟨(R u117 Z2783 117),Z6774,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3828,(R (R Z7655 u88 88) u95 95),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4226,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5165,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2242,(R Z5869 u124 124),Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z7020,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4618,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z5302,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R Z2451 u79 79),Z6206,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3384,(R Z7204 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4760 u78 78),Z654,Z654⟩,⟨(R u68 Z1860 68),(R (R Z5491 u91 91) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,(R Z6522 u92 92),Z2673,Z2673⟩,⟨Z3644,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z917,(R Z4869 u78 78),Z917,Z917⟩,⟨(R u102 Z2058 102),Z5792,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u53 Z2822 53),Z6800,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4288,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),Z5185,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2321,Z6010,Z2321,Z2321⟩,⟨(R Z3074 u64 64),Z7062,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4650,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R Z5370 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2486 128),Z6272,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3465,(R Z7260 u95 95),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z712 15),(R Z4779 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u102 Z1951 102),Z5558,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2717 u124 124),Z6678,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3727,(R (R Z7458 u80 80) u95 95),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z980 4),(R Z4885 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5814 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2883 u64 64),Z6903,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30230 ok30230)
