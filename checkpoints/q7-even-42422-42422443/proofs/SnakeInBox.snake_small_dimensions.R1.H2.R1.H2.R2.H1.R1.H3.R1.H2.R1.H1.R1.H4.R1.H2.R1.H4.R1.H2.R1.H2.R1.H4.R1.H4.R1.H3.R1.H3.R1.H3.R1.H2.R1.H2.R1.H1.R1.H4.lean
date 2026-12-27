import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30186 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 991329) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 837764092583575580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100906021037) (lf 8265123247394833252438) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 7969822183543728963604) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1812045835) (lf 3375413) (lf 1812045835) (lf 1812045835)) (node (lf 26941055082509) (lf 9297978762848117375020) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758931139) (lf 1022418280549646358) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132901) (lf 990876586591518746) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013723795) (lf 3391851) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 9298194936729743179822) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162573) (lf 1044959920871243838) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 972868785286086694) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944730714125) (lf 1026920779524898870) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651826838) (lf 9372080996614564446262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443482261) (lf 8117414146134136815628) (lf 16443482261) (lf 16443482261)) (node (lf 7852564533) (lf 1044939574134685758) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 1135007169977434140) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705591) (lf 1008926171352268890) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034775) (lf 6789122477532624715798) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 1008900882584829996) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023060679) (lf 1022418281220735008) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 7305739403486046912544) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10256777027746147745798) (lf 3219847) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 9298086853637220974644) (lf 1482805) (lf 1482805)) (node (lf 52232238784583) (lf 6789041407241773760524) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 8560136023695180660784) (lf 8523735087) (lf 8523735087))) (node (node (lf 85837127663781805736280084) (lf 113258758340686) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 833265998702641304) (lf 9371927876426256826426) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441748119) (lf 6936723447322287325198) (lf 119311441748119) (lf 119311441748119)) (lf 7986798647))) (node (node (node (lf 122887) (lf 3326231) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 113257751363612) (lf 7046766629) (lf 7046766629)) (node (lf 516157) (lf 9371981942711529554020) (lf 516157) (lf 516157)) (node (lf 53332690018385) (lf 846759199626461206) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13892722831) (lf 3457359) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943850287122169894) (lf 7896026214343152943150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973286981) (lf 1022413883576811558) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 8117540257918819696672) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410069) (lf 98964972404764) (lf 3825410069) (lf 3825410069)) (node (lf 6936804533563976614036) (lf 9372080995515052818484) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553310987325458780586000) (lf 5903651734897633214476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15973810352) (lf 8117423177522647384120) (lf 15973810352) (lf 15973810352))) (node (node (lf 104464343318670) (lf 1135026961791287386) (lf 104464343318670) (lf 104464343318670)) (node (lf 105015911276715) (lf 9298122895628379537484) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438467608) (lf 972855591146553358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1024123))) (node (node (node (lf 1253511) (lf 3309861) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 1144037459110920220) (lf 3959791659) (lf 3959791659)) (node (lf 401441) (lf 1022435872064864268) (lf 401441) (lf 401441)) (node (lf 123709823844512) (lf 7010555466210603302938) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 9731956877) (lf 3473755) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 927837188803641390) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893214411) (lf 1022424879901212728) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 6936768496512700645414) (lf 1941707) (lf 1941707))) (node (node (lf 1269787) (lf 1135002772535476270) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 963870383869182006) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 7231862344203410636812) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 7969876248729490063420) (lf 2023651) (lf 2023651))) (node (node (lf 8338730055520019054755) (lf 1144039658604183652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723570860085) (lf 963883578008715342) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 6936696429023057936404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2089087)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 8412526040113757855876) (lf 1144008871808172060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 138551150198964) (lf 8486511197877514797142) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718491165) (lf 8117414150532183326740) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 11476770955) (lf 3424567) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 9297996777246626889772) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15369609413) (lf 1022405086678351898) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041039229092) (lf 6789140497428692369440) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 7600878312461798129716) (lf 3691405347) (lf 3691405347)) (node (lf 112713566560397) (lf 1022438074846249028) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7231952435987167510576) (lf 1941677) (lf 1941677))) (node (node (lf 51129237069837) (lf 1144014369836744758) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339772813353) (lf 8265069188806141919290) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269854691476) (lf 8117450174931155845132) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 107758448410692) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 102262634922012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325111) (lf 9298194960918998990938) (lf 12819325111) (lf 12819325111)) (node (lf 69825498701911) (lf 6789194535126662774806) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 774698310208405636) (lf 3195205) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 9298185928430976794668) (lf 130304812884133) (lf 130304812884133)) (node (lf 127008023109831) (lf 124805307826208) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 828750298675085344) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14429659287) (lf 3441021) (lf 14429659287) (lf 14429659287)) (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 5903624713299868942348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958095) (lf 8117450194722365145136) (lf 1958095) (lf 1958095))) (node (node (lf 10805797015) (lf 981902375437156438) (lf 10805797015) (lf 10805797015)) (node (lf 34638710399003) (lf 9371954898024021098554) (lf 34638710399003) (lf 34638710399003)) (node (lf 118211661586583) (lf 6936804512115580141582) (lf 118211661586583) (lf 118211661586583)) (lf 17114783927))) (node (node (node (lf 1171591) (lf 3473693) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 1008923970718318620) (lf 11342766245) (lf 11342766245)) (node (lf 4228259873) (lf 1135033558257041510) (lf 4228259873) (lf 4228259873)) (node (lf 6510338081) (lf 972859989193064470) (lf 6510338081) (lf 6510338081))) (node (node (lf 7600842263877932630150) (lf 3260753) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 9371765740242601426990) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047159881) (lf 1022424878693253158) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 8117315080136474017828) (lf 893027) (lf 893027))) (node (node (lf 5973155865) (lf 125353251864604) (lf 5973155865) (lf 5973155865)) (node (lf 9002857884217955877012) (lf 9297996782744185028662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 6936669403027247153164) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 882806688343162936) (lf 958515) (lf 958515))) (node (node (lf 2214830105) (lf 1026943867054456839) (lf 2214830105) (lf 2214830105)) (node (lf 9224227824150620029098) (lf 9371927886321861476428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272279) (lf 6125012668180596998164) (lf 15101272279) (lf 15101272279)) (lf 2072827))) (node (node (node (lf 1253509) (lf 3260711) (lf 1253509) (lf 1253509)) (node (lf 3154468875) (lf 1135033558256893980) (lf 3154468875) (lf 3154468875)) (node (lf 13356277955) (lf 1022418280012775438) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844512) (lf 828746999200677914) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 963865985822670894) (lf 1450033) (lf 1450033)) (node (lf 13893198019) (lf 1022438074040942648) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 7010591501604692099110) (lf 1958059) (lf 1958059))) (node (node (lf 12550627475) (lf 819754097153851444) (lf 12550627475) (lf 12550627475)) (node (lf 101717107859607) (lf 981884782378696758) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352149) (lf 6789194529629104635916) (lf 14564352149) (lf 14564352149)) (node (lf 2056403) (lf 972880879913992252) (lf 2056403) (lf 2056403))) (node (node (lf 55528894308389) (lf 1135033558995271782) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094074925) (lf 981897976518230094) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 8117288049742616723476) (lf 121510733373595) (lf 121510733373595)) (lf 1148555360443678910)))) (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 1144009971319816220) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 9298185951520720978006) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8117459186528457113620) (lf 14832853197) (lf 14832853197))) (node (node (lf 11476885643) (lf 3277113) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511147) (lf 9298086849239174463532) (lf 103915728511147) (lf 103915728511147)) (node (lf 56630687948871) (lf 1130506870898262042) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 6789194540624220913696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182728842672787832836) (lf 3424627) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12148170915) (lf 9297978767246163886132) (lf 12148170915) (lf 12148170915)) (node (lf 130306960629901) (lf 124809065988176) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 8560118009296671146032) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129505521685) (lf 1135009369605242938) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639543) (lf 8043744288718243676218) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 8117540246923703418892) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 118753564754000) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 106501) (lf 3195157) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 963882476215304220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325179) (lf 1026943868396666976) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 7231952421693516349462) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 918828891648401540) (lf 3162439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707655931444491223180) (lf 9371981911925203976236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466157489772093574) (lf 124805307940896) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 846764697184600096) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14429905047) (lf 3359103) (lf 14429905047) (lf 14429905047)) (node (lf 101716973740197) (lf 8486511179185817124916) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855776895174) (lf 6789068428839538032652) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040911023) (lf 7010609525898806263864) (lf 16040911023) (lf 16040911023))) (node (node (lf 12819112087) (lf 117656670634070) (lf 12819112087) (lf 12819112087)) (node (lf 94905178115550791936065562) (lf 9298194943326812946490) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1108004270019068054) (lf 828740403070435342) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1144050110474928310))) (node (node (node (lf 204817) (lf 3211553) (lf 204817) (lf 204817)) (node (lf 11879653541) (lf 1008926169741606940) (lf 11879653541) (lf 11879653541)) (node (lf 4094107681) (lf 1022398488668962828) (lf 4094107681) (lf 4094107681)) (node (lf 53332555735073) (lf 6936696432321592819738) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 3288473615) (lf 3178841) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 9297996778346138517550) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270277) (lf 1022418282294476848) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 6936804524210208047140) (lf 909387) (lf 909387))) (node (node (lf 14563877015) (lf 139646903238684) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930775) (lf 9298077847537477845046) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586579) (lf 6125039685380314759180) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 101161378644024) (lf 811059) (lf 811059))) (node (node (lf 15100813465) (lf 1135030260326170720) (lf 15100813465) (lf 15100813465)) (node (lf 9224227823600260169882) (lf 9371954907919625748556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622509721) (lf 7010456383720266088468) (lf 123709622509721) (lf 123709622509721)) (lf 2072701))) (node (node (node (lf 1384593) (lf 3391789) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 1144052852273938460) (lf 11611234443) (lf 11611234443)) (node (lf 14161633475) (lf 1022407285298987028) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 8117414153830718210074) (lf 1892579) (lf 1892579))) (node (node (lf 1543675923) (lf 3391845) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 9298140893534214635566) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698504331) (lf 1044959920468590648) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 7010609516003201613862) (lf 2056363) (lf 2056363))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 14698373275) (lf 14698373275)) (node (lf 105015642742935) (lf 9298167919530025418806) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832836805) (lf 6936804511016068513804) (lf 14832836805) (lf 14832836805)) (node (lf 1728691) (lf 891817185193279550) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414891845003001860) (lf 138547525812344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8389107757) (lf 1008919574282502222) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 8117306064141126238228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8523849849)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 1135006070465789980) (lf 96218610196643) (lf 96218610196643)) (node (lf 4228309039) (lf 1135024762164019286) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 990873288190951444) (lf 16980386013) (lf 16980386013))) (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 9371909854331165917228) (lf 103915460059277) (lf 103915460059277)) (node (lf 98531217821735768226848774) (lf 124804905287706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 792721501656055840) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12147957909) (lf 3424633) (lf 12147957909) (lf 12147957909)) (node (lf 12282388627) (lf 9297996781644673400884) (lf 12282388627) (lf 12282388627)) (node (lf 1062970472097464460) (lf 124809334472796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523735143) (lf 846773492338098224) (lf 8523735143) (lf 8523735143))) (node (node (lf 33537050976269) (lf 963883578881130574) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974313) (lf 9371909862027747311674) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232641372183) (lf 6124994650483552600078) (lf 52232641372183) (lf 52232641372183)) (lf 8523800679))) (node (node (node (lf 1155205) (lf 3211543) (lf 1155205) (lf 1155205)) (node (lf 3825541159) (lf 1135019264605519900) (lf 3825541159) (lf 3825541159)) (node (lf 17114325167) (lf 9371981940512506298464) (lf 17114325167) (lf 17114325167)) (node (lf 12913288357932668993614) (lf 7010609507207108591638) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 9961593089371192508422) (lf 3375437) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994343) (lf 8264952088618760306734) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436416071) (lf 1022420480512458788) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 8117459193125526880288) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2214797335) (lf 3473791) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071970524325265550) (lf 666609716973174796) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15973843176) (lf 846777891324133432) (lf 15973843176) (lf 15973843176))) (node (node (lf 12819062927) (lf 1144031962022789206) (lf 12819062927) (lf 12819062927)) (node (lf 105016045559963) (lf 8043708269816829296716) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777753) (lf 855762000834707470) (lf 1777753) (lf 1777753)) (lf 8121032761))) (node (node (node (lf 598041) (lf 3178789) (lf 598041) (lf 598041)) (node (lf 15637815465) (lf 1026943867054456860) (lf 15637815465) (lf 15637815465)) (node (lf 499745) (lf 1022420478901846028) (lf 499745) (lf 499745)) (node (lf 6510288929) (lf 720660609083113498) (lf 6510288929) (lf 6510288929))) (node (node (lf 5435957261) (lf 3342681) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 9298077843139431333934) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302231115) (lf 1130524464560963632) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 8117414159328276348964) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855638) (lf 9298086854736732602422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 7010483400919983849484) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 855787288662622268) (lf 2007267) (lf 2007267))) (node (node (lf 11208532131) (lf 1144037459110920199) (lf 11208532131) (lf 11208532131)) (node (lf 4094124061) (lf 1144026463994839116) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 693635712783958036) (lf 1794139) (lf 1794139)) (lf 1139548161054703804))) (node (node (node (lf 1646761) (lf 3408175) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 6862999537914772619308) (lf 12550758563) (lf 12550758563)) (node (lf 11953832472922519257092) (lf 1022438071625023508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731139018789) (lf 8117423161029972967450) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 9298167915131978907694) (lf 11879686313) (lf 11879686313)) (node (lf 42336231399437) (lf 1130524465366270012) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8117450189224807006246) (lf 7315693645) (lf 7315693645))) (node (node (lf 18143888236565) (lf 963870384875814966) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 9371972910223507357750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564237461) (lf 8117396131735627300876) (lf 14564237461) (lf 14564237461)) (node (lf 8121131109) (lf 8117540274411494113342) (lf 8121131109) (lf 8121131109))) (node (node (lf 125906229436579) (lf 1144052852743716988) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810909) (lf 9298194954321929224270) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 8117360107336654782484) (lf 68725987057755) (lf 68725987057755)) (lf 1040481))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 1008900880973791260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971885) (lf 981902374564741206) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725987057741) (lf 8117396136133673811988) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 1812062219) (lf 3424565) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 9371765739143089799212) (lf 33538124849165) (lf 33538124849165)) (node (lf 125907840311491) (lf 1022420479572934678) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 8117540254620284813338) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161207443) (lf 3457387) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1135002771931463726) (lf 3959857203) (lf 3959857203)) (node (lf 51132458639373) (lf 1022425980218163268) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941733) (lf 990883183795601446) (lf 1941733) (lf 1941733))) (node (node (lf 33537051025429) (lf 100064484589622) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653868811560468630) (lf 8265060181606887161914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443285653) (lf 846753702068322316) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 891820483728162884) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 3326221) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 1144014369366392860) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216705583) (lf 9298167939321234718810) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034767) (lf 8117288050842128351254) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81000834017446539126980612) (lf 3473729) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812916909) (lf 9298167914032467279916) (lf 130304812916909) (lf 130304812916909)) (node (lf 118211393151171) (lf 1022420480244023328) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 828750297735561248) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 84023517546404981246148614) (lf 3375485) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 9371873829932193398836) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 8117206980551277395980) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8117423173124600873008) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736280076) (lf 1135020364721520718) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717040758936) (lf 8486511182484352008250) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804250415303) (lf 747675609777618958) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 1135020364117164060) (lf 3825606697) (lf 3825606697)) (node (lf 4228325425) (lf 1135032458745413732) (lf 4228325425) (lf 4228325425)) (node (lf 6510338137) (lf 8117423158830949711894) (lf 6510338137) (lf 6510338137))) (node (node (lf 11745222795) (lf 3178833) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 8264961095818015064110) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028805) (lf 1022418281623388198) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 972865486751203360) (lf 15638241449) (lf 15638241449))) (node (node (lf 5972893717) (lf 98965106622492) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759972) (lf 8264979114614571089974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396576851988690042896) (lf 6125012663782550487052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15839592624) (lf 855785090578890808) (lf 15839592624) (lf 15839592624))) (node (node (lf 104464343285902) (lf 1144034161046044762) (lf 104464343285902) (lf 104464343285902)) (node (lf 105015911276699) (lf 8265123241897275113548) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 6789077440436839301140) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1040507))) (node (node (node (lf 1384583) (lf 3162407) (lf 1384583) (lf 1384583)) (node (lf 3020251147) (lf 125352379449372) (lf 3020251147) (lf 3020251147)) (node (lf 11806195463340117327904) (lf 1022438071088152588) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 123709823844512) (lf 8117360110635189665818) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10805715087) (lf 3490139) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 9298086850338686091310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980291) (lf 1022425979412856888) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 8117360117232259432486) (lf 1941675) (lf 1941675))) (node (node (lf 50031738724379) (lf 1135002772669693998) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 9298122883533751631926) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 8117306059743079727116) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7969885255928744820796) (lf 2023635) (lf 2023635))) (node (node (lf 1351717) (lf 1144039658134208519) (lf 1351717) (lf 1351717)) (node (lf 33539064438813) (lf 9298122896727891165262) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584816600607743361050) (lf 7010483405318030360596) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8523604031)))) (node (node (node (node (lf 286731) (lf 3514795) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 1008901980485435420) (lf 1368103) (lf 1368103)) (node (lf 138551150198956) (lf 1008923972329013334) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305051) (lf 846758100114833428) (lf 15101305051) (lf 15101305051))) (node (node (lf 13624254603) (lf 3473719) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 9371783753541599313964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8412634141899923931268) (lf 1130491477735243802) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 8117306070738196004896) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 8043600170231632674868) (lf 3691405331) (lf 3691405331)) (node (lf 121509793849485) (lf 124807723860036) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484325) (lf 7969822198936891752496) (lf 16980484325) (lf 16980484325))) (node (node (lf 51131384569883) (lf 1144014369970962486) (lf 51131384569883) (lf 51131384569883)) (node (lf 66524279136309) (lf 927843785873408058) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098997070428668052) (lf 8117459182130410602508) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 1044942872669454404) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1135009369000722460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866551) (lf 1135026961187274842) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701903) (lf 6936768487716607623190) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 918813498284261508) (lf 3227973) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 9371972904725949218860) (lf 130303739076749) (lf 130303739076749)) (node (lf 7896134315035445444742) (lf 1022435873407041568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 8560118000500578123808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12282159251) (lf 3473789) (lf 12282159251) (lf 12282159251)) (node (lf 33538661720085) (lf 981883682867068980) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644899552838074382) (lf 6051198665889813790732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958063) (lf 990888681219424304) (lf 1958063) (lf 1958063))) (node (node (lf 10805797007) (lf 981902375571374166) (lf 10805797007) (lf 10805797007)) (node (lf 94905178124558541550665770) (lf 9298185936127558189114) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804116066455) (lf 7305739393590442262542) (lf 135804116066455) (lf 135804116066455)) (lf 16577781975))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 117655797940252) (lf 11879653543) (lf 11879653543)) (node (lf 516145) (lf 1144040757646000230) (lf 516145) (lf 516145)) (node (lf 53332555800657) (lf 6125039693076896153626) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1187857) (lf 3293521) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 8264979110216524578862) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512069) (lf 1022438072832983078) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 6789194542823244169252) (lf 1007725) (lf 1007725))) (node (node (lf 10268893333) (lf 126452897726492) (lf 10268893333) (lf 10268893333)) (node (lf 9002857885867424645268) (lf 9371783759039157452854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 7010456379322219577356) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 891813886658396216) (lf 974947) (lf 974947))) (node (node (lf 2214830097) (lf 1035951068523839584) (lf 2214830097) (lf 2214830097)) (node (lf 9224227824150620029082) (lf 8486511192379956658252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 6493947549655459119124) (lf 14564384969) (lf 14564384969)) (lf 2089211))) (node (node (node (lf 1384581) (lf 3309863) (lf 1384581) (lf 1384581)) (node (lf 11745468587) (lf 1144040757645852700) (lf 11745468587) (lf 11745468587)) (node (lf 13624713411) (lf 1022424877082640398) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 7969822186842263846938) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3342687) (lf 11879587985) (lf 11879587985)) (node (lf 3288719405) (lf 9298122879135705120814) (lf 3288719405) (lf 3288719405)) (node (lf 14698537163) (lf 1130524465097834552) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 7231952430489609371686) (lf 1859787) (lf 1859787))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 14698111123) (lf 14698111123)) (node (lf 135802102669479) (lf 9298140897932261146678) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832787653) (lf 6936768482219049484300) (lf 14832787653) (lf 14832787653)) (node (lf 2056371) (lf 8560262131081817030716) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 1144040758115811430) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 9298140911126400680014) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867820241098) (lf 720657310548230164) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 140204511772862)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 837768490630152220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341815) (lf 9371972927815693402198) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 990873288056635412) (lf 16980353243) (lf 16980353243))) (node (node (lf 13624369291) (lf 3309881) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 9371873825534146887724) (lf 97318390292621) (lf 97318390292621)) (node (lf 98530627489893313900199942) (lf 1022424877887946778) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 6936768493214165762080) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182836929063844724740) (lf 3506547) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 127558583386192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484269) (lf 7010609521500759752752) (lf 16980484269) (lf 16980484269))) (node (node (lf 33537319477261) (lf 1144016568860000314) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 8265105217603160948794) (lf 3825639465) (lf 3825639465)) (node (lf 52232775721031) (lf 8560262104693537964044) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 1044953867785797712) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 981896874993221660) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 9371972933313251541088) (lf 12819292335) (lf 12819292335)) (node (lf 69825364418639) (lf 828744800177422358) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1171471) (lf 3227975) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1135001672419835948) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8486466157489704943750) (lf 1044959918857977888) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 8117423164328507850784) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7896026202252887867526) (lf 3383707) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995733) (lf 1008905280631341108) (lf 103915996995733) (lf 103915996995733)) (node (lf 1071970524325265550) (lf 6936642381429482881036) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 846777890384609336) (lf 17114718415) (lf 17114718415))) (node (node (lf 12819112079) (lf 117656804851798) (lf 12819112079) (lf 12819112079)) (node (lf 94905178124557991190806554) (lf 1135009369001230394) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 7010609502809062080526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121131113))) (node (node (node (lf 335889) (lf 3244321) (lf 335889) (lf 335889)) (node (lf 12416524453) (lf 119854821228572) (lf 12416524453) (lf 12416524453)) (node (lf 499769) (lf 1022401787203895308) (lf 499769) (lf 499769)) (node (lf 6510321697) (lf 7010483408616565243930) (lf 6510321697) (lf 6510321697))) (node (node (lf 5435957263) (lf 3211609) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 9371783754641110941742) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012101) (lf 1022420481317765168) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 7010591500505180471332) (lf 909355) (lf 909355))) (node (node (lf 10805780629) (lf 139647037456412) (lf 10805780629) (lf 10805780629)) (node (lf 31339772698647) (lf 9371864823832450269238) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761491) (lf 6493974566855176880140) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 972878680890736696) (lf 679987) (lf 679987))) (node (node (lf 15100813457) (lf 1135030260460388448) (lf 15100813457) (lf 15100813457)) (node (lf 1548349) (lf 9371972922318135263308) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 7305604288900155785236) (lf 15101272265) (lf 15101272265)) (lf 114852565098911132447113276))) (node (node (node (lf 1646737) (lf 3457325) (lf 1646737) (lf 1646737)) (node (lf 11745452195) (lf 783720901215895596) (lf 11745452195) (lf 11745452195)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 846761398649716762) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 9371927869829187059758) (lf 11879702701) (lf 11879702701)) (node (lf 8043708269824413548682) (lf 1022421581634715708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 8117414160427787976742) (lf 1663147) (lf 1663147))) (node (node (lf 120409073868947) (lf 1144013270459334708) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322663) (lf 9371954895824997842998) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482329) (lf 7010591487311040937996) (lf 16443482329) (lf 16443482329)) (node (lf 9224480056518695862450) (lf 891817186132803646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414894044227608580) (lf 139646903238776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8389107741) (lf 9298167932724164952142) (lf 8389107741) (lf 8389107741)) (node (lf 1126020317460381850) (lf 8117315071340380995604) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1040509)))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 1144013269854748700) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341879) (lf 1144031961552978006) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 6789095455934860443670) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 42333143965709) (lf 3473723) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511141) (lf 8265123224305089069100) (lf 103915728511141) (lf 103915728511141)) (node (lf 118210990497987) (lf 1022407286104293408) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777063) (lf 6936804522011184791584) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 3449251) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 9371783757939645825076) (lf 12550824099) (lf 12550824099)) (node (lf 8707854107422429315212) (lf 138003474006108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7969840213335401267248) (lf 7449927759) (lf 7449927759))) (node (node (lf 51129237020685) (lf 981897977390645326) (lf 51129237020685) (lf 51129237020685)) (node (lf 833265998702641304) (lf 8265123232001670463546) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215151174) (lf 6789077437138304417806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800663))) (node (node (node (lf 1220741) (lf 3227927) (lf 1220741) (lf 1220741)) (node (lf 7046766631) (lf 963883575726948380) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 1135030259722158176) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 7305757412386998288406) (lf 1843297) (lf 1843297))) (node (node (lf 9961593105863934074886) (lf 3391821) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 26941189316623) (lf 810743598491795502) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973286983) (lf 1022424878559035428) (lf 5973286983) (lf 5973286983)) (node (lf 15638257893) (lf 972865486348484640) (lf 15638257893) (lf 15638257893))) (node (node (lf 3825410071) (lf 3506559) (lf 3825410071) (lf 3825410071)) (node (lf 134702591025317) (lf 9371981916323250487348) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412365) (lf 6789077436038792790028) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723297968) (lf 8560136028093227171896) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12819030159) (lf 1144031962157006934) (lf 12819030159) (lf 12819030159)) (node (lf 103916399648939) (lf 8265069198701746569292) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 7305793436785970806798) (lf 66526963769431) (lf 66526963769431)) (lf 8120901689))) (node (node (node (lf 598057) (lf 3195173) (lf 598057) (lf 598057)) (node (lf 15637881001) (lf 1035951066443415580) (lf 15637881001) (lf 15637881001)) (node (lf 3825606689) (lf 855760901658624012) (lf 3825606689) (lf 3825606689)) (node (lf 6510223393) (lf 8117315074638915878938) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288604689) (lf 3359067) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 9371864819434403758126) (lf 131404458745999) (lf 131404458745999)) (node (lf 5167996995) (lf 1044959919931719728) (lf 5167996995) (lf 5167996995)) (node (lf 1958125) (lf 846766896207855652) (lf 1958125) (lf 1958125))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 14563942553) (lf 14563942553)) (node (lf 93696104730989123407757334) (lf 9371873831031705026614) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698602707) (lf 8117288045344570212364) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 7969849227131725791292) (lf 2007251) (lf 2007251))) (node (node (lf 12013838499) (lf 1144037459715145824) (lf 12013838499) (lf 12013838499)) (node (lf 8389107771) (lf 9372081008709192351820) (lf 8389107771) (lf 8389107771)) (node (lf 52233044189211) (lf 6125039689778361270292) (lf 52233044189211) (lf 52233044189211)) (lf 1139548161054572732))) (node (node (node (lf 7379454317793767374980) (lf 3440943) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 9297969755648862617644) (lf 12550758539) (lf 12550758539)) (node (lf 97926681079912863791333380) (lf 1130524462681915412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 855768597904474138) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3539303) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 9371954891426951331886) (lf 11879686289) (lf 11879686289)) (node (lf 51132727140421) (lf 1044959920737026108) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 891803991993270310) (lf 7315693613) (lf 7315693613))) (node (node (lf 18143888236557) (lf 981884783251111990) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 1035927977907241014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443449493) (lf 828739303558807564) (lf 16443449493) (lf 16443449493)) (node (lf 8121131061) (lf 972881979425620030) (lf 8121131061) (lf 8121131061))) (node (node (lf 99517413531813) (lf 1144052852273938439) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570745373) (lf 1135020364117508174) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555816989) (lf 6936804515414115024916) (lf 53332555816989) (lf 53332555816989)) (lf 8389599329))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 94566053412892) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103916332548268) (lf 9298140915524447191126) (lf 103916332548268) (lf 103916332548268)) (node (lf 53332555702301) (lf 828743701605318676) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 9597722763) (lf 3522869) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 8264979109117012951084) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15369543875) (lf 1022424877619511318) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 990876586725834778) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013756563) (lf 3506539) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 1144009971320422446) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 124807723745348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2072813) (lf 6936804530807277813808) (lf 2072813) (lf 2072813))) (node (node (lf 51129237069845) (lf 1135007170581987382) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 918836586618650682) (lf 1515577) (lf 1515577)) (node (lf 1098999269854691524) (lf 8117423153333391573004) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 891820484667686980) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335435) (lf 3162383) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1008908577555300380) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672815) (lf 9371954915616207143002) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 6936723451720333836310) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112711552835723) (lf 3547567) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 127007486173379) (lf 1130506871300915232) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 7969822190140798730272) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10256777044238889312262) (lf 3391869) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538930286629) (lf 963869284357554228) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784527) (lf 639588119208902668) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958119) (lf 855780692532379696) (lf 1958119) (lf 1958119))) (node (node (lf 85837127663780156267462668) (lf 1144027563976278094) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101716906541208) (lf 1008908579166224442) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441649815) (lf 6936768483318561112078) (lf 119311441649815) (lf 119311441649815)) (lf 17114783975))) (node (node (node (lf 319495) (lf 3375389) (lf 319495) (lf 319495)) (node (lf 7046897705) (lf 1144027563506122780) (lf 7046897705) (lf 7046897705)) (node (lf 4228325409) (lf 1144039658134372452) (lf 4228325409) (lf 4228325409)) (node (lf 6510338129) (lf 855766398881218582) (lf 6510338129) (lf 6510338129))) (node (node (lf 13892706443) (lf 3211601) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943850287122137102) (lf 819750797746552878) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5973352521) (lf 1022420480646676518) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 990879885260718112) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825475609) (lf 100064618266652) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424759956) (lf 8412553067204515938358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632502292496) (lf 6493947545257412608012) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958563) (lf 882806687403638840) (lf 958563) (lf 958563))) (node (node (lf 104463940632718) (lf 1144034161180262490) (lf 104463940632718) (lf 104463940632718)) (node (lf 105015911211163) (lf 981896877006602316) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 8117243013746342936596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1007707))) (node (node (node (lf 1646727) (lf 3211559) (lf 1646727) (lf 1646727)) (node (lf 3154468899) (lf 1135032458745249820) (lf 3154468899) (lf 3154468899)) (node (lf 1597507) (lf 1130524462145044492) (lf 1597507) (lf 1597507)) (node (lf 15101296800) (lf 6936804518712649908250) (lf 15101296800) (lf 15101296800))) (node (node (lf 11879456911) (lf 3539291) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 9371873826633658515502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698520779) (lf 124806918438968) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 792724800190939174) (lf 1958115) (lf 1958115))) (node (node (lf 10404224881745549475850) (lf 1144009971790233646) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105015777091735) (lf 9371909859828724056118) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836819) (lf 7969741114352389636108) (lf 14832836819) (lf 14832836819)) (node (lf 2023603) (lf 891816086621175868) (lf 2023603) (lf 2023603))) (node (node (lf 29140078370853) (lf 126452763656294) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860077) (lf 9371909873022863589454) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 720657309608706068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 548875) (lf 3547567) (lf 548875) (lf 548875)) (node (lf 56628003266595) (lf 95665565057052) (lf 56628003266595) (lf 56628003266595)) (node (lf 1135011022429913260) (lf 9298167937122211463254) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890977997) (lf 8117423157731438084116) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 10403045515) (lf 3522871) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307602444) (lf 8265060173910305767468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 7969741125347505913888) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1044959921273897028) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 8117396151526836600880) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143888187405) (lf 1026922978548154426) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825655849) (lf 9298086856935755857978) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269451923604) (lf 990868890010124300) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 8560262135479863541828) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 1144016568389681180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325103) (lf 1144034160576233562) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 8117360108436166410262) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 1035922480349102124) (lf 130304812884109) (lf 130304812884109)) (node (lf 8486430125394151096454) (lf 1022438072430329888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 7010609512704666730528) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3506557) (lf 14429642899) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 9298140896832749518900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 113813078204559) (lf 6124985642184786214924) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718439) (lf 972874282844225584) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819112091) (lf 1008923973201428566) (lf 12819112091) (lf 12819112091)) (node (lf 94905178124558541550665754) (lf 9371972912422530613306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270019068102) (lf 828740402130911246) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16577781943))) (node (node (node (lf 1368199) (lf 3522845) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 1135024762163740700) (lf 12416524455) (lf 12416524455)) (node (lf 516129) (lf 9372081023002843512934) (lf 516129) (lf 516129)) (node (lf 6510321753) (lf 6493974574551758274586) (lf 6510321753) (lf 6510321753))) (node (node (lf 1140973581) (lf 3342673) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 8412553062806469427246) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564270279) (lf 1044959919260631078) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 6936768495413189017636) (lf 893003) (lf 893003))) (node (node (lf 10805780631) (lf 9060679708) (lf 10805780631) (lf 10805780631)) (node (lf 1499191) (lf 8265060179407863906358) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 8117261023746805940236) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 891813887597920312) (lf 974931) (lf 974931))) (node (node (lf 6509830173) (lf 123154228772960) (lf 6509830173) (lf 6509830173)) (node (lf 9224227824150619963546) (lf 1008918474770874444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 6789095454835348815892) (lf 14564384921) (lf 14564384921)) (lf 2056411))) (node (node (node (lf 1646725) (lf 3506473) (lf 1646725) (lf 1646725)) (node (lf 11611234467) (lf 138546787581980) (lf 11611234467) (lf 11611234467)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 8117396139432208695322) (lf 843875) (lf 843875))) (node (node (lf 792721505079378060) (lf 3514795) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3288702993) (lf 8265123225404600696878) (lf 3288702993) (lf 3288702993)) (node (lf 13893197963) (lf 101161714303032) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 8117396146029278461990) (lf 1859755) (lf 1859755))) (node (node (lf 12550627467) (lf 98964972961844) (lf 12550627467) (lf 12550627467)) (node (lf 135802102669463) (lf 9371927874227233570870) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832787605) (lf 7010555458514021908492) (lf 14832787605) (lf 14832787605)) (node (lf 1859795) (lf 990895278423507004) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 1144040758250029158) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107765) (lf 9371927887421373104206) (lf 8389107765) (lf 8389107765)) (node (lf 1126020867820241050) (lf 7010501419716539875348) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 140204511707326)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 1008905279020367900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228341807) (lf 1035945570093285462) (lf 4228341807) (lf 4228341807)) (node (lf 139103053766861) (lf 81370169344020) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 963864886311043116) (lf 103915460059301) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 1022438072027676698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 7010555469509138186272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182836931263069331460) (lf 3539315) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12550856883) (lf 8264979113515059462196) (lf 12550856883) (lf 12550856883)) (node (lf 990904631520952460) (lf 1022438076188426328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906480301) (lf 7231970450385677025328) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129505521677) (lf 1135019265209892940) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 963872582892437562) (lf 8120639541) (lf 8120639541)) (node (lf 52232775720983) (lf 990868890144440332) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147479) (lf 120952588042320) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1008918473160097820) (lf 2751782949) (lf 2751782949)) (node (lf 140200551833775) (lf 1035951067651424352) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913153249393756520526) (lf 8117396137233185439766) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 43433863553039) (lf 3260743) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709974640019669132) (lf 1144008871808794668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 855771896439357472) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 9298167918430513791028) (lf 103916265447589) (lf 103916265447589)) (node (lf 130855776895118) (lf 7010429357724455305228) (lf 130855776895118) (lf 130855776895118)) (node (lf 17114718383) (lf 7969840217733447778360) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111055) (lf 1135024762768031830) (lf 10403111055) (lf 10403111055)) (node (lf 105016045559987) (lf 1144016568390189114) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108004270018969750) (lf 7305766415188206534670) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8121131097))) (node (node (node (lf 598033) (lf 3277089) (lf 598033) (lf 598033)) (node (lf 15637749925) (lf 1135026961187029020) (lf 15637749925) (lf 15637749925)) (node (lf 4094042145) (lf 1022405085738827788) (lf 4094042145) (lf 4094042145)) (node (lf 6510288977) (lf 720660608143589402) (lf 6510288977) (lf 6510288977))) (node (node (lf 2214731789) (lf 3227993) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 8265060175009817395246) (lf 105015105904783) (lf 105015105904783)) (node (lf 15638143177) (lf 1130506872374657072) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 8117396144929766834212) (lf 811083) (lf 811083))) (node (node (lf 12416393365) (lf 1026915281966759980) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 8265069186607118663734) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 6789122472035066576908) (lf 1794259) (lf 1794259)) (node (lf 111830139851395718072385586) (lf 990893079400251448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 1144037459110920197) (lf 123156108083344) (lf 123156108083344)) (node (lf 4094124085) (lf 1035940072535146572) (lf 4094124085) (lf 4094124085)) (node (lf 15101272217) (lf 693635711844433940) (lf 15101272217) (lf 15101272217)) (lf 139104664395965))) (node (node (node (lf 1384601) (lf 3506477) (lf 1384601) (lf 1384601)) (node (lf 12550791339) (lf 9297942734051098345516) (lf 12550791339) (lf 12550791339)) (node (lf 1613893) (lf 1022420479438716948) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 7231979445490303877146) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (node (lf 11879702697) (lf 8412724199592309817390) (lf 11879702697) (lf 11879702697)) (node (lf 1679437) (lf 1022424880169648188) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 8117423167627042734118) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868939) (lf 837769595174993974) (lf 120409073868939) (lf 120409073868939)) (node (lf 135802505322647) (lf 1026920778652483638) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832836757) (lf 828739302619283468) (lf 14832836757) (lf 14832836757)) (node (lf 2007157) (lf 990896377800818750) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499043) (lf 139647037456504) (lf 99517413499043) (lf 99517413499043)) (node (lf 33538661785629) (lf 9371954909019137376334) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 6789194534027151147028) (lf 1810525) (lf 1810525)) (lf 8523817057)))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 1008906378532012060) (lf 127005338443943) (lf 127005338443943)) (node (lf 8523341871) (lf 9372081014206750490710) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 7010456384819777716246) (lf 16980353229) (lf 16980353229))) (node (node (lf 42334217805837) (lf 3506491) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 981879284820557868) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211393167559) (lf 1022408385615937568) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805324288199) (lf 7010591498306157215776) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 8265060178308352278580) (lf 12550824083) (lf 12550824083)) (node (lf 1062970472097415308) (lf 127558583386206) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927727) (lf 8117414165925346115632) (lf 7449927727) (lf 7449927727))) (node (node (lf 51131384569877) (lf 1008919575154917454) (lf 51131384569877) (lf 51131384569877)) (node (lf 101717040857256) (lf 981886981401952314) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038389123694614) (lf 8117261024846317568014) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800631))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 981897974504865820) (lf 3288670245) (lf 3288670245)) (node (lf 4228358201) (lf 1144037459111116896) (lf 4228358201) (lf 4228358201)) (node (lf 53332690051153) (lf 7969840199041750106134) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 96216999387275) (lf 3457357) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637904994319) (lf 9371756733043346669614) (lf 34637904994319) (lf 34637904994319)) (node (lf 7047028807) (lf 124805576376356) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 990879885126402080) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893719) (lf 3539327) (lf 5972893719) (lf 5972893719)) (node (lf 103915996881045) (lf 1135006070466347060) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523155985) (lf 7969669056758351577100) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723297968) (lf 855785089639366712) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 87971266216078) (lf 1008926172224684122) (lf 87971266216078) (lf 87971266216078)) (node (lf 103916399648923) (lf 9298086866831360507980) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426882121) (lf 882783597659455502) (lf 66526426882121) (lf 66526426882121)) (lf 66527500640313))) (node (node (node (lf 79791760605869320014184452) (lf 3227941) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 123153356161052) (lf 1400875) (lf 1400875)) (node (lf 466993) (lf 1022424876948422668) (lf 466993) (lf 466993)) (node (lf 123709890961569) (lf 6789194537325686030362) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5436088337) (lf 3391835) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 8043708253324154880046) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107537483) (lf 1022420481854636088) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 8117423166527531106340) (lf 1941731) (lf 1941731))) (node (node (lf 14564139161) (lf 1008901982968873006) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730988573316399126) (lf 8265105215404137693238) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134467) (lf 720652912501719052) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8117423179721670639676) (lf 2007219) (lf 2007219))) (node (node (lf 11476983971) (lf 125353252028516) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 8043744299713359953998) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 6493974571253223391252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1139548160517701820))) (node (node (node (lf 1138699) (lf 3457327) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 9371756731943835041836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953940559313576148996) (lf 1044959918052671508) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280612) (lf 8117450182627737239578) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3309929) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 1026916380605972526) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535388872717) (lf 1022424880303865918) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 990883183661285414) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537319477275) (lf 981884783385329718) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361651925142) (lf 1135007169977974838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443482309) (lf 7010609501709550452748) (lf 16443482309) (lf 16443482309)) (node (lf 8389566565) (lf 990896377935134782) (lf 8389566565) (lf 8389566565))) (node (node (lf 125905692598437) (lf 1144052852877934716) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665325) (lf 1144027563506466894) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605901) (lf 7010591491709087449108) (lf 68725718605901) (lf 68725718605901)) (lf 1024121))))) (node (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 1135001672419213340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1135011022429913260) (lf 9371927891819419615318) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057693) (lf 7010609506107596963860) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10403029131) (lf 3408183) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651620) (lf 837764096744439852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758963909) (lf 1044959918186889238) (lf 13758963909) (lf 13758963909)) (node (lf 9003074085041039229124) (lf 8560280126788628873242) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 14161240211) (lf 3539307) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 9372080992216517935150) (lf 3959873587) (lf 3959873587)) (node (lf 100344827939107644646129676) (lf 1022435875822960708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941709) (lf 7010591507102250238000) (lf 1941709) (lf 1941709))) (node (node (lf 33537051025421) (lf 1135007170716205110) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825655861) (lf 9298077849736501100602) (lf 3825655861) (lf 3825655861)) (node (lf 990910679371776148) (lf 855760901323079692) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 972885277557784644) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1026922976333217820) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309487) (lf 1035947769116541018) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001999) (lf 8117315072439892623382) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552868493) (lf 3178821) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460010125) (lf 1026915281094344748) (lf 103915460010125) (lf 103915460010125)) (node (lf 127008023044291) (lf 1022424878290599968) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 8117396142730743578656) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10256777044238822162438) (lf 3416479) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 33538930286613) (lf 9298122882434240004148) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232104501263) (lf 5682263784414951669772) (lf 52232104501263) (lf 52232104501263)) (node (lf 2089199) (lf 7969876242132420296752) (lf 2089199) (lf 2089199))) (node (node (lf 85837127663781805736230924) (lf 1144027564110495822) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 9298167921729048674362) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 792711606051405838) (lf 135804250415255) (lf 135804250415255)) (lf 17114783959))) (node (node (node (lf 581639) (lf 3391773) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 981902372551442460) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 516153) (lf 9372081021903331885156) (lf 516153) (lf 516153)) (node (lf 53332689952801) (lf 82469680971798) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13892968591) (lf 3244369) (lf 13892968591) (lf 13892968591)) (node (lf 105015240155307) (lf 9297978763947629002798) (lf 105015240155307) (lf 105015240155307)) (node (lf 7047094345) (lf 1022421580158320678) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 6789149506826970382372) (lf 909421) (lf 909421))) (node (node (lf 5972959257) (lf 102263641554972) (lf 5972959257) (lf 5972959257)) (node (lf 9002839869819446395028) (lf 837769594302578742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632502259728) (lf 6789095450437302304780) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958547) (lf 7969876246530466807864) (lf 958547) (lf 958547))) (node (node (lf 1318945) (lf 1026943867054456837) (lf 1318945) (lf 1318945)) (node (lf 102816351084699) (lf 9298140910026889052236) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987383320) (lf 5903651739295679725588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1007675))) (node (node (node (lf 1187973) (lf 3227943) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 126451891093532) (lf 3959808043) (lf 3959808043)) (node (lf 4765294659) (lf 1044959917515800588) (lf 4765294659) (lf 4765294659)) (node (lf 15101264032) (lf 7010591495007622332442) (lf 15101264032) (lf 15101264032))) (node (node (lf 10805715085) (lf 3277151) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 8265105211006091182126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1022435875017654328) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 6936804525309719674918) (lf 1958091) (lf 1958091))) (node (node (lf 10404368996933625331722) (lf 1144009971924451374) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 135802505339063) (lf 8265123229802647207990) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352197) (lf 8117315066942334484492) (lf 14564352197) (lf 14564352197)) (node (lf 2056419) (lf 8560181066288524214332) (lf 2056419) (lf 2056419))) (node (node (lf 55528357437477) (lf 1135033558861054054) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570860061) (lf 8265123242996786741326) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 7969714097152671875092) (lf 121510733439131) (lf 121510733439131)) (lf 140204511772910)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1135002771930857500) (lf 56628540203047) (lf 56628540203047)) (node (lf 138551150149804) (lf 9371954913417183887446) (lf 138551150149804) (lf 138551150149804)) (node (lf 139103322218715) (lf 855765299369590804) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 13624270987) (lf 3178809) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 56630687899719) (lf 1022420479841370138) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 8117315077937450762272) (lf 1892455) (lf 1892455))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 819754096281436212) (lf 12550840499) (lf 12550840499)) (node (lf 130305886822541) (lf 124807858077766) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 828759094768107568) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537319477269) (lf 102263507845178) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825655833) (lf 9371873833230728282170) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854576788) (lf 76972122832908) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 990910671452045392) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707362447494) (lf 927853678659469340) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551866543) (lf 9372081016405773746266) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 6936804516513626652694) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 918828891447050372) (lf 3342661) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709976289488486564) (lf 9298194935630231552044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8486466154191170060422) (lf 1130524463487221792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 8117414157129253093408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337364) (lf 8412724202890844700724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131405532684431) (lf 6493920523659648335884) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 990888681353740336) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805764239) (lf 1008923973335646294) (lf 10805764239) (lf 10805764239)) (node (lf 94905178124558541550600218) (lf 1035930176930496570) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 972895731106496662) (lf 7969822180245194080270) (lf 972895731106496662) (lf 972895731106496662)) (lf 16577650871))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 1144031961552699420) (lf 15637749927) (lf 15637749927)) (node (lf 4094107697) (lf 1144052852273938552) (lf 4094107697) (lf 4094107697)) (node (lf 6510321745) (lf 6789122479731647971354) (lf 6510321745) (lf 6510321745))) (node (node (lf 2214731791) (lf 3424599) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221927) (lf 837765196256067630) (lf 131403519221927) (lf 131403519221927)) (node (lf 15638012103) (lf 828759095103651888) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 8117360116132747804708) (lf 892971) (lf 892971))) (node (node (lf 12416393367) (lf 138547525812252) (lf 12416393367) (lf 12416393367)) (node (lf 34638441930791) (lf 918834387595395126) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586627) (lf 693631314737446924) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 972878680488017976) (lf 811091) (lf 811091))) (node (node (lf 10625756950164750401552) (lf 123154362990688) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224218816401005428890) (lf 9298167931624653324364) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 6936669407425293664276) (lf 123709622509769) (lf 123709622509769)) (lf 2056379))) (node (node (node (lf 1253521) (lf 3375405) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 139646433427484) (lf 12550774955) (lf 12550774955)) (node (lf 14161600707) (lf 1022405086275698708) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 7010609509406131847194) (lf 1876195) (lf 1876195))) (node (node (lf 1204243) (lf 3375461) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 981880384332185646) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698504387) (lf 124806918553656) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 8560118003799113007142) (lf 2056395) (lf 2056395))) (node (node (lf 14698111115) (lf 1135006071070359604) (lf 14698111115) (lf 14698111115)) (node (lf 105015642841239) (lf 1008906380142968886) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161584277) (lf 8117360102938608271372) (lf 14161584277) (lf 14161584277)) (node (lf 1859763) (lf 882809986878046270) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 138547391594616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094009373) (lf 8486511193479468286030) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820175514) (lf 7231862348601457147924) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1148555360443678910)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 98964099989532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8523341883) (lf 9298194958719975735382) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 8117540251321749930004) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9298122878036193493036) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 1130524463084568602) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 8117360113933724549152) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12147925139) (lf 3252619) (lf 12147925139) (lf 12147925139)) (node (lf 12282388643) (lf 837768494790950964) (lf 12282388643) (lf 12282388643)) (node (lf 1062962225558880396) (lf 1044959922616074328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 7305757426680649449520) (lf 1957999) (lf 1957999))) (node (node (lf 51131384602653) (lf 1144026464464650316) (lf 51131384602653) (lf 51131384602653)) (node (lf 94300641405253634983526424) (lf 9298122885732774887482) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106488855) (lf 8117234003248553295886) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 1044953867785846872) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 565253) (lf 3162391) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 112158239719452) (lf 3288670247) (lf 3288670247)) (node (lf 17114325175) (lf 9298194964217533874272) (lf 17114325175) (lf 17114325175)) (node (lf 12913288357932669026382) (lf 828744801116946454) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 9961448974183116652550) (lf 3342663) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 8117450185926272122912) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1677910037) (lf 3441023) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 9371954894725486215220) (lf 103916265447573) (lf 103916265447573)) (node (lf 130855776862350) (lf 8117234002149041668108) (lf 130855776862350) (lf 130855776862350)) (node (lf 16040714415) (lf 8117414170323392626744) (lf 16040714415) (lf 16040714415))) (node (node (lf 12819062935) (lf 1135024762902249558) (lf 12819062935) (lf 12819062935)) (node (lf 105016045559979) (lf 9372080998813587701818) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108003719927611542) (lf 855761999895183374) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121032793))) (node (node (node (lf 335897) (lf 3326241) (lf 335897) (lf 335897)) (node (lf 12416589993) (lf 1144034160575987740) (lf 12416589993) (lf 12416589993)) (node (lf 499761) (lf 1022418279878557708) (lf 499761) (lf 499761)) (node (lf 53332287299617) (lf 8117288053041151606810) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473613) (lf 3277145) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 918829989548884014) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663051) (lf 1022424879364341808) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7010609514903689986084) (lf 811051) (lf 811051))) (node (node (lf 14563877013) (lf 1135001673023848492) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855654) (lf 927841586850152502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 6936696424625011425292) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 1044936275599802424) (lf 2023669) (lf 2023669))) (node (node (lf 2617548835) (lf 1144037459580928096) (lf 2617548835) (lf 2617548835)) (node (lf 4094124077) (lf 1135019264605880396) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905540248) (lf 8117261028144852451348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1139548161054703836))) (node (node (node (lf 1646745) (lf 3522861) (lf 1646745) (lf 1646745)) (node (lf 11745452171) (lf 9371729710346070769708) (lf 11745452171) (lf 11745452171)) (node (lf 55530505150531) (lf 1022424877485293588) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876069) (lf 855768596964950042) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 1008901982096457774) (lf 11879702673) (lf 11879702673)) (node (lf 44535388921925) (lf 124807186874428) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 855775194974240806) (lf 8389501029) (lf 8389501029))) (node (node (lf 981886983751221386) (lf 927841587856785462) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 135801968320663) (lf 9298185933928534933558) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443449541) (lf 7969822179145682452492) (lf 16443449541) (lf 16443449541)) (node (lf 8389599349) (lf 104459913527358) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905692565667) (lf 1144052852273938437) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570810925) (lf 1035941172046774350) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555817037) (lf 6936768486617095995412) (lf 53332555817037) (lf 53332555817037)) (lf 1040505)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 100063611633692) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148527) (lf 8486511200076538052698) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232520908) (lf 8117261029244364079126) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 80999653353768227677749252) (lf 3522875) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 127007486189767) (lf 1022413883174158368) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 7231952427191074488352) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10256632912558071889926) (lf 3187075) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6863008549520194945170) (lf 927840487338524724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 6493893502061884063756) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 846773493277622320) (lf 8523735119) (lf 8523735119))) (node (node (lf 51131384569869) (lf 113258624122958) (lf 51131384569869) (lf 51131384569869)) (node (lf 101717040857240) (lf 9298140900131284402234) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441748167) (lf 6789122473134578204686) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679))) (node (node (node (lf 1613957) (lf 3293463) (lf 1613957) (lf 1613957)) (node (lf 3825541157) (lf 1008919572671741980) (lf 3825541157) (lf 3825541157)) (node (lf 4228358193) (lf 9372081019704308629600) (lf 4228358193) (lf 4228358193)) (node (lf 6510338141) (lf 8117414151631694954518) (lf 6510338141) (lf 6510338141))) (node (node (lf 11745239183) (lf 3490125) (lf 11745239183) (lf 11745239183)) (node (lf 34637770711055) (lf 6863008546213539004462) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416069) (lf 1044959919126413348) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 87967239110688) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214797333) (lf 94567060045852) (lf 2214797333) (lf 2214797333)) (node (lf 134702322458773) (lf 1144013269855305780) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632502292552) (lf 8117243009348296425484) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15973843120) (lf 7969849224932702535736) (lf 15973843120) (lf 15973843120))) (node (node (lf 104464343318678) (lf 119855828107354) (lf 104464343318678) (lf 104464343318678)) (node (lf 103916399583387) (lf 9371873843126332932172) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882073) (lf 882783598598979598) (lf 66526426882073) (lf 66526426882073)) (lf 113643491687329514818043960))) (node (node (node (lf 1187975) (lf 3260709) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 1135030259721961500) (lf 3154485291) (lf 3154485291)) (node (lf 466977) (lf 124803965648908) (lf 466977) (lf 466977)) (node (lf 15101296856) (lf 6936768489915630878746) (lf 15101296856) (lf 15101296856))) (node (node (lf 5436219409) (lf 3440987) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8265069182209072152622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107553867) (lf 1022421581366280248) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 855774095462613028) (lf 2056429) (lf 2056429))) (node (node (lf 7969822190145161576596) (lf 95666438078510) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091763) (lf 8486466144289054965814) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134419) (lf 6789140486433576091660) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 855787289602146364) (lf 2056439) (lf 2056439))) (node (node (lf 12013887651) (lf 1135032459349426276) (lf 12013887651) (lf 12013887651)) (node (lf 33539064504349) (lf 8265105228598277226574) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961242) (lf 6789122476433113088020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9335178535360133824700))) (node (node (node (lf 1006739467) (lf 3522863) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 819749698234925100) (lf 1417261) (lf 1417261)) (node (lf 11953940561512800755716) (lf 1022413882503069718) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 134706081112293) (lf 8117459189826991996954) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 9371972905825460846638) (lf 1466419) (lf 1466419)) (node (lf 51132727140365) (lf 1130524465500487742) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 91265773994022) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129505521691) (lf 1008906381015384118) (lf 51129505521691) (lf 51129505521691)) (node (lf 9076626847213796245654) (lf 1144014369366933558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832672917) (lf 7969840193544191967244) (lf 14832672917) (lf 14832672917)) (node (lf 8389566517) (lf 8560280146579838173246) (lf 8389566517) (lf 8389566517))) (node (node (lf 125906229502117) (lf 810742494416699420) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100906021045) (lf 9372081009808703979598) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398229021) (lf 828743700665794580) (lf 51133398229021) (lf 51133398229021)) (lf 1024097))))))
set_option maxRecDepth 524288 in
private def p30186 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43fe13083d7206d43f601c803d05e609ac15850ef85d643ba87dc301070e0d5a87cc6e90e7d43de43e889aa087102415a4fd99fb21d52162c71d0f42083c82182c4a1eb08d466650f385920b441e84eef8e521ce2775c06700d60bf23f4c7270fd13b1e01e803f1d8e3bbc33c8eeaa1e31c9435350ef84be0b02876c7ff13ad23ce48588f2a1d71c643494815922e205402e4857919a073c4508856a1d3151c864d0c900b9433602e90cd03d90b2e165822aa1cf234441bc91f106d439647c88e0a19f0564867490f924e243c3aa50d9839e436441d4831924220c2871c7f30ffe276a1f0ca7d07c22a2a870c0f102412f9687086210c4618945f250e1a1c22fd43168c0ea1c318bc3188bde980f2f9c3198c0097db301c3138bec97bb18a43158bdca1bf105c20a8b069113246c4444a7b87d60fbc53d50dd8f02244648d89110ea9235648b88d4904b247c41250db839e235486cc91710a5431686c90c518094366317863317d5435e20b841b16914356462881d92422072869c13106fd43460ad90cf81d601ea866c85b1025432e44b8886902f017440b88d6a193205448b88c6a18f0124173485d922e2172471c15d00f51b4e3cd862f0a9a177c47188ed113a24ec1d786d30fc943163188be2a1870a8420550c185e642fe39582e28b1f0ebc85c85e48b0f161c3ad858ea17b11bc2348584a1770c7418d9050a173227c45288e4a16f1f2c3d2872d0fd140ce3e69032a0631f2481848cf9236233a7cec5551f393f863e381630bfe3f8285ac8a5113d42ce44588f9921623e281dc6d92076226a36fc6df0db610dc7cf50378f8e104c81b50b18a9a18842ee50ab8f9e42aa857d04f0de940fe336903ea15b124434950ab87921d743ec50a98e0a1f62853c17f03223742852c2570749428e2708512a143134c03d4843923e210a84fc81700b9427626a807a912723a4449509b8b92420284cc6a10d89203e407886ea12f1c1c39c50958e561cfa849c9030db1424639387e6a11f183c3ed875b0bd5414e3e7877106360c7482985f2924b1584017480990122492846c315208d422e13a86f4a1131f3c13a842f0e6a1fbc3b283d0a10f1384842c0c70a69420e2448512a103154c2d8507f8f9e09d4217873507921d943f748db9266236a83ec7270fd941ee3948ffca0731f3c18a9038a0f31f3c18a8429079541de2ab8559005d41d63e784310fdd41ce0179071894614c2837c25920db030417e506b84b20bf2834c6e920cf1f3c21887eca0cb1e9c831c7cf08621faa830c7af02620e0a2dac7af070516be2da87630b5d417e27684e9005d1a663368698a0bb1384825505b8f4e1f9a21ac4350fd141663388675045523fe40788ff0db1240636c82c11202249c43c480b9016238a82bc92711b94156049817320a713bc017505189ce138c0174fd19fa22372238c09308e2041c017493791ee24da827c6730cea00ba45ec90b117941360b4816d005d412e38a8ffca093031c13a842d05c5411e3d7813106f921fe3b885b6901b203443f5045889e0d5a821c69510f623de48d88f6a083099c160503f89221a6281ec6d911c240ee4858902a07310a41e44fc79f8e1f9281bc307075540d62ad87af026216da819c7850c261f5a818c6190f0a1f5a45cc5dd0a0a236c49988b8a05f05741d2502d91b624cc491487d921621f2815c2290e6208b2814c04d04521cc47f448179212205a813c4690959409601e824903b208121a5c36507350d061a0875d0695408e07581d4a043013412582cb045102a601c82a10151407e418892110a140762ad85eca03703f407d8772a0330c3c1e450178e5602c40548707011609dc37a5015861a0df27d0c7ad1f41404e3b287710b59404601d815500f53fd635084cf1fe9403e3c58344a01b0764101500b868a0d043c582550d8940263c68344a00f013c23684e109554016026826b04da08aa801c66f0ce6122a800c24b04920aba7ffc4cb0a253ff63e7826f0de93fd60268ff49ff70134126807a9ff303e408d4ff781f2055408d4ff5845a00b42574ff3809e133c03d4ff18ce21f2c3d287729fdf03e419c811a9fdb3fac0558715055d3fae01c80a890b7248442d4fe7809a3f9a7f4c249009a07641164fe7845a006403d4fe5809a092c1174001801a0014000805d09262044458c91f11613f8e3e086cd0bc20eb446d8749101e248c3e946cd8f82225444e880f1016248c47185df0bc21d1c36687d29fc30ec43a985e29fbf1f2438587830fb13f767ed87d31246203c44a890d07561b5c3aa4fdb8d921b3c3aa83ab1fb3244448d88989f73155430587cd1f713f5e39b85389fab05ac0b7802e9fa724cc44a4fd1901224d27e7c13103893f3606381c49f9713642824fa39f4617ca7e4c4a3005d0a2e380828a9f8f3ecc1d74fc5826216c27e1c1bf05a206f2343c66f0d0d3f0641d891710513efe3d787729f7b078c7ddc2e9050d3ee627585ea9f5b1f347d64fb783fe3ed633784890d193ece49a8897924e225a145c09d05153ec618183aa9f5f209448f88c29f5b13ac7d5c55b0be50e7e36c8935124e24021cec39f00ea0e727d4c315063608b2498c93312613e9e1f7809d1aad3e961f7809d03453e8e2b08563005d3e863388731044e1aaa7cfc7a90fdd3e7630985ea9f37189c26c84910a513e66133826114e5) (ReplayFast.packedGroup 6 0x450a8b1c5530b0902f613b80bd05c545861278228a2bf0fe43e9515d88f222bc02e467b8ef219ea8adc27505cd456601584aca2af095c1cd5155902621ac108515385c60b94139822ca2a3166c46788dea29f09d41e4514da036046a7abc7bb0f6e3d5a7cbcf971ea5452e0ff83428cd3185c334502da05a1f4a8a4c4890b09451e0919145906e201a841c4e10e1a185c84151438e221f5a8a0c4e10a6123c62fb84dd11e1184630891338aaa17aa893c73520b5424e2fb9092a22f1c343c484890d0d43ce38886150fad246e29d891aa1d7230447050e18e221f62867c73320b53e5e3dc8f96a1631c4430e87d6a15b15342fe909389ba1772847c60d0bd5405e26f85dc9fdf156c2f54fed8dee1f4a7f0c26707653f7612f88fc9fb711a42574fc58e661f9a2c7c7c70b1d22e63e288b89f471f047ee4f9b8cde449a6edc4dd1fc11b4e3e386d298bf00e480b49338f9a3e8a493c0391fd91b2e3658fda858b19b416249218f3e42b248fc7cd211d246e38d8f9a923319b489949178f5e3f123f4c7cb0fd110d63e58434922b064488b49138f9e43ca477c18f11dd24363e38dda9217010c87049098cda43aa165c04d0595241e12b90ce920b1f0c62f48f18f8a42c21a5c14f069523b60aa8fee8d2f19b434b43af8f8e0eba33dc66b0cf5043e019810e8d2719b434941ef806a07ba0f8c03503e107b601a81ec88f700dc23d4479806e11e223ec03708f9028e01880a2813f00c404f40a180620282091c043024504860218120824f010c09341258086049208fc043023d044e0198112816f010405b40b9808202e205dc0410175084e0228212842b011410a4211808a084208ac033022911fe01b847e83e700d40f94217808a085a088c033022112560238494892f011c24b4493808e124a24cc04709311a56336869490e3249c4384847924e211a45dc9271175232649388f0903724cc40d48ad921222b2434c90910d1217e484885e90432424410482b921220aa45ac909119122ce48488b49157245c4554867922e219a41dc9171075229648b88b2911b22944464885914a221243bc8a510ed2136452884c917f23b445f484b91da212a47ec90b212523ae48d89189107246c44148a1914223aa457c8a1115d236645088d8919b228446648b7914222da474c8e911f921ae474886a90c323a4430480592422012454c9211151200e48f880290c7247c4314755922a1d52436c9130ea9206e48687548db3241c36c4819920a1b62123c86d048d017640d805c9027206402e481190260172403c81100b9004e4038012900b20140094fc788461c843e1816304ce3f1a44fc89f114a24f43f248dd926a249c46e85e487571f1c1d543b38f8e0eca1d6c7c707590ec63e383b08fa71f043e947e58f861f922f0c7c50bc117963e285e48bbb1f142ee45df8f8a177a2f1c7c50bc519f6335867ca263013c89851258e124492878c67121e144fe3839106a2171c1c88550c184d6430283ec7cb20f942a63e490a8a1231f2c848505b8f96416a814c249205140ae026902a815303a40545027809e409a824c73720913eae3e68faaa03b1f3480e50198f9e4062806c24920193fde01d8ff69feb093c7fa4ff980763fe2114c04d045108ae026822a845b01341164231809a08c2257c04f095d12ce02784b2895b013c25644ab809e12aa258c04f09611fae3e587ea8fdb1f2c3f647ef8f961fba7cfc7cb1f3d08be026822e840700f41014fa9809a3ea22f7c7cd0bdd17b63e685ec87a31f3c1e845f38f9a17ca2f5c7cd0bd517c63e685f09f3b1f347ce47db8f921f6a057c039015d02ae01c80aa83c319d40f044738ce611ca08dc03b0235032602480c88d5719c43554133809604ca056c039015902c601c80b08d1319bc34446a98ce21aa2353c6710d4d1a9633886a4840300f41004209807a0822102c03d0409081e01e8206891700fc24543c98f9e0f221e5c7cf07950f363e783cc879f1f3c1e7468b8cde1a2a346c66f0d191f7e3e487de8fbb1f243ee47d98f921f623ebc7c90fad44ae3e0912aa1fb1c2487e5059809a4162801c03f20051f9e3e587e69007200c009408f811e1bd289ec4af0ce611bc3b9513b8dda09ec13c87730abf15742af802ea2731bb43758095209d44de7708f0506a638aa89ad1351d361174749513588be118478251338e321a52898c46d095944be024804d05c10a1e37d81eb050d44b618a842920c144ae3e287c3185d44a602785aea24f19d437682050561449617d9106a24711742308ea8a243117c2308d6902f6397288fc7210e322c0288ec5530b15446e27680c5012944660ad81d4a22f05e40c68d4ca22b05741cd51138e5244462708534a21f36e47bb85231ee54436025804d07052256336871d0f42083c34a480f901e2252439c90b10e5442e01c803f0a39343e2488d0e9f6339346ee81811aa514de39485369d8f106418083870cd61c743d0820f1d8e0d5c356888d0d2a229447d4ee9841e3ba2725c267206d376e1338fb09aa3392c6a881811bb5442614886f4a20f1ca439f47e988561fa262fc54d0c5e177a460c90b1181240e4778d5703023942477c179031a352227cc59f0ee513de37c87810cd61f1c13383030756225444d8933121623bc481867b0db213e427b8c5ea20b0c0c1965103863e1dca880d0b321f5)) (q (ReplayFast.packedGroup 6 0x24245f892e1181618cc68752e18ec21b943b6866f0ce21c4c2d684d525bf1b1417c873e92131b943758530858719c461a87190f321b94375873b1a3a0ba41798af7121a226c43e88f905862424059848d0a4e14e45f852dd88262dbc2088415082e2bdc61e87351f3d4b6e3998f9ea3471e2c8d152d98c5e18945c94b91972218a45cd5099899e426240bc8170b814b5e36d86e305c542661279098a5ab22b446b52d389d614d22d5c5a90b561dca968c24d04594b3e0ec8200a1631e1485852cd81d23faa965c2bf1dc1166e2a6859aa5930c6c13c83c8a58f054c08d51618d56458435252c58d1a095434352c382ae3fe2960c04b0092071295ec17120a64af2499c933079d4afe272860d0bdd4af60b8893307a1414e3b8905292671bcc13c827b12654aee0759118a54b28343fe8801254945ae270916aa57319c43d5902ca56f162c2868588a3931c14856c3ff238140b62a991c88eab42b42fe902c8e8707ac3aa47418e861b6c3a049218cda248295ac73320e94ace921807322314ac63d387eaa0a717cc2789052a55f18743ee52ad810e0f328e5c7cf23954aae2728faa9f6b1e247da52a984560dea953c25105f94a96505929b141d4a8e09885aea5430c343d7837ca20b0e54882529f862a0f2294ec6bb0e4a1ce294dc705206117460e885d10ccd4a66393905aa52f23fc4374755a4420c043aa52958f961ea4949c30d0ee54a4613083aaa51f1ab488b528d8f5a1dca945c1d904513ede38a8fb6a5131d941a1528789121c34346833d0b194a1619e8586a5071d941e752818d0a162a93fc5530bad468e38791a2a4fb10dc099522b831248aa8f6c32903d9401e25784ab200e47b293dc13324f3040c0808772a4ef138439b9246914b034c050881f114a148c24952758e620b7a939d26b100d49c607881128a3b1b6c37385168a2b147437085148a23144428586f490af037442b8540a4df0c6c13c83cea48b12dc2338111248a11e2010c25b004149b63878688a4d720dc08f52698062036440352678d3a168c257509d81aa00c402180f1102220c49334021804200640ae909ca4cf0634088526581e605e408852638e061b12930c46708f1497e20e841508322d2a109c21310b1208e23c88af1045497603a85d6a4b715943b9525980f2495e03b83a2a4ab01bc2eb5253823e003c10848278106209c474525182b20752927c1ad0fd518462728610a49b1ccc888524b8eae1d8c2c452498e6a10e43f652478e2a46d2922c8af1069490e0ad85d6a483039c88c523f897a205243fc7af026221fc830523d8f5a1cc411386a687031c4c3c387de86f30e043b28378a477050c07885970245159e2b385770ee548e618c83130741084e4318212a46f04143b9523581e2044219fc2550052406c19f92338d060812918c10f0012027a917c69d0d890d861b683610ee5209e41380a291cf20ac473522d810e02aa915c07f01720284413c81d104d48a63b7876106fd489e27585f29f93157c90685ad025a3f22912c2510409488e82f91eca4430c041c3832c946b17f43008a34a14300fc850521f818e10ea90ec55b0b61166e3ca85bb0c42166a90dc7a3060e3e8a90cc0f5023d3c9e0aa8337074923a604180b88a8b131425f8f268a7f14fc02a8544919723a4465521782aa0d2290ac81311d21ae2909c3652423053c1d1520fa41e2acc1ed8a86a41f0fc41eb8bb2a41b157c2d8520b8eca48263b885b08587099c1614fdb89963f6a903c203069148160eb81eca4070a74101520187aa0fa41f58a00a3ff0b4407282fca3fb0fc41ed83ed14f11676246859ca3ef09bc8fb91d8a3f71f3c18a8fbea3f309bc1e651f78eba0f3a8fac09d034d477e18a91dea3e7039c05851f1821e47be4188838a3db1cbc37a51eb83c60a2a8f4c7210fc9479e441832ea3cb1e1c1ff830f0fb21b8c1e751e3862a10ac8e791d0a3c30c0c1ea83aca3bf109c13a83d0a3bb137428351db91b621128ecc71308021f628ebc2270705475606c854921ab435405151d383fe0d1a8e8c7a908561fba8e7c6e907a14736133858ea3970c543b951c98f1a1dca8e3c72f0f5612a435251c583d61e0433e51c3860224428e0c7870fb110d63d48735086946fe3c98910a37b0c5c11551bb84d60aca8dcc26b05c546de3c58772a36b09ac37a51b389be1c8c29551b1877a1dca8d7cfd10bc146b682f86f4a2971e2c8a5513ba2760f3a0bac7eb0fda1d940ba516b8e5e45aa8cec77f0dfe46728d5c6ad112946a620887eaa34f058c369515f8efe457a816c6fd2059469618783cea34707fc34451a1841e0b028cfc7ab0d4d42ce8598356a33b0fdc3e9519b861e0f2a7eec7231fb9466613d83cc9f6f1e247db481b9036248a8cbc81510514656234858aa3270c1c1d651918d9a0eb2442c0e70a2d1d564428754a15f093411741758dd20f220b9c17502e60f14857518f8b9246362a98588a31705641d15189890216128c3c30f06890aa615486f4a30b07fc8c1c70f0d1946061ff87dea2ff0f5c8bec261075d45ee13783c8a2f30c3c3b950c9a192150a8bbc26f203145d613c827b20ed45ce0448feaa2e307d4157508f89ca423a8b7c5ff0bc145b642581a2a2d712a429851699f3a1b8481951678f4a1cb43f3431f804a0c7a8b2c5550b09076e0ed8200a28711a4255461b8c36) (ReplayFast.packedGroup 6 0x481e2aa85ec80430084715804b1e323c7c32e8f1d0ba617546698cd524264c141d283a31e2635ac186836d0fc613fc2b387eb0a2a265c0e9807a804317542e485d30e82096c78c8f1f2616334c66a932907464cb439287ad240e1cfc0168021044a1b8407186ab0a6a12aa996c25b24c6441c2588f170a4216645f087fd17c5481e186878d0e4a1aec3d6873f0ee61c242b49206a6571ccc3f6532984b60e9291fc3610265140e281819508f20034050433b808e48fa00ec017003e01ea00ac015003a01ea198c33b06621dca993c4b90a421502655c81d19554c96037807324fd4c8e235848aa2bb011c233915ca643027c0048110a63f096c362531d8e5e1a9a932c13f24c94c6e19b8ff6a633022404586f4a62f1a1424553158a4a02e2989c0dd01a6367a967c249259d408629180b886e30dc48105311857602da864c03321914c3e0198143098a4322986c4670d221252051c07f09fa028a985c6190fb71e143ed530981c23faa983c5530b6d4c1601c80e700f5435625f80d309fa01fc86a8542a6071ccc3f7530187aa1054486438188060e0297fc7031ddd0b4e296852f0de90b2616482d30de94bf625a8073114e498427a80aaa5f7165c090428d81e60ca40874285850a1b3c14652f98d06409297bc23503ae07c2976d1ef02214b9e0c8901f839e407c08852e3806e130484f52df810602da477c8ef1a4e05f4699420d8e261d6410687d8a4630abc15a80e90155115622a8cd308b6337222ac45108aa3342912c08d209d325664a92e298e7012c026922898e331c465b8cdd065631ca90bc13721eb03c408f4d138ec21dbc0d981af070533a66748d0d097e344a68acd1521ea32fa880c32b240943361b4822ca193427c4198110a00703547cdc081013d31d63378675244931c67cd8c75064a31c27cdc327065232e268cc39d242e0e8a68ac241047632d2678c037006a32ea674c4c709863412673c1d7219932ae4189230993300cc01b8c76992b007402f80aa98df0ce43594c63810a0322630c83d0241315647e889b0761314e038806f0749314603b807907492cbe68c817f19312c761d681a11096227257ac12121ce17024e4c14b01ee046a4e3c45f18a90b0e29090c8841b08343899030841b100c33786710e260b0c801820d138e272457a8ca119662c7436284d50f7632aa58ec20d0e26100c1619003138e272457a8cb304b24b9a57ac66f0ce219d46318f9b03aa01dc03a814d02a608143628c7918de33c452cc391161927264e3820d20060b0c20187130d5a27246508c631f36446468b49c98cde19c44e486af072a2cba4e4c3951661271e20186e50e261ce435ac66f0ce2096c36280770749083616184030dda1c4c58e8c95041a1acc88082b08d6719bc33a92ec841b0b0c8018c5314b2072c0e48c95038e100c3388c5119ce136c2ba829b041a2cc41ca8c57031a31ca106c66f0ce219d413f86af0d661ad459789c9138e204417c82f3072a216c1158af5196e07bc1068cc294b319bc3388a5b0d5e2962628c1c718a233a40ca8c610f7a315a674cce90f7a3452629cc95163a0b0c201871318a64b7c880c257074a01dc0ae8ca92201314e376866f0cea0ac49768c52992b2c7438982a10dca1cea440cfd311012c7680182c308061b94375866f0ce21c4c3568c950d8a01dc26983a50e7e0a84179851725f21d8437287ef0ce24bdc5e58b1d15aa13dc21b8b4ca5f34bdc3fb8bd0a5ef117c97acce519c213f462b52f3804602aa978c679194d4bae09c8120a5d322b441e52df88be33c2880c76d0eb2345c793858a9a2f345c673c7b70f72339a68bccf10f76345a801c8010585344626a86c494c7030429a49419282298a66dc255040932b6310854d0bbd32a6858900294c732a432a8caa92871354269858a9283196432d8d1089ef1e8420c8895041e4402197c941128601ea161c2c30802100c1e987610dca19c4389832f142e28a453387f914de1fbc20884f70e760ba41798a0d04ce1c74486889b10fa0b041078437143d13de3388a670cde298c1e986e50dd61ab464a86c509a61cfc15082f30a2e283451b871d09ed3256038807505f2096c0ea84da865f1c4c20184010586073496f8c950dca1db433786730eb20cbc3fc8b3f195a2dfc66d92e5074a3c9c03b815d21624baa972c2f904b61cea66dc4db05360be49748c79029604ac08d4cad869a0e1c1ce8ca0865f1b943378671065e318c7cd81d500ee01d40a686c518f21cec179843b0ff22cfc5bf83870826337a64ac7f91769322601d92e498f31d843b786710cea0df41bf8433045531be65f8c7d065233c2631c06700d20752629ccf108b6336a628cc51195a318c0c6817b18f24b0c64a4c5198de31540bf819118a64b0c6284c6f832a06240cd8c89258631ba197c32f02b2019c0ea52ef82de05ac82752ed84a60812975c48b0b15301e3f08be5180d4ba66508c9b065231ba26dc4db25cf328422e8c9e89b7117c2308cd0865f3e6c928430585e61cea086c10d060a0cba23bc6f908ee136c28352e581f24b8e043904e9f3701c407580e71f354b863ac87d6a5bf1d8437287e69a1f239485a83ac9213137c2f042c38dca1c4c16186ad0e710b0e3388761212230f42008ba525ba100c59983d30dca19bc38982c31212133c96f49098ec2424461e8671186a))) (q (q (ReplayFast.packedGroup 6 0xc643b9469d852e1444055469b8d361cac115436b8d3a3c841208ecd005208cc3518201040a1c3c1b5823b1dc208a413582b3222e008c1d0806f01551a8e119836b00521a74790823b1dc208b41208ecd003e005c011907700b6015c0778cd319aa0c84189811706624ae46fb86a302263c5c4178833115a445478d815d0042175c03984d11e2a3c64233847909ea25ec9095115906e0db4715805701de4bea34ec01f002e00a4011907706d608cc0158cd319aa4ce46fb93431e2e133c87a8ee1046a3b3488a878d06621a7493392810d89445688a820524664a0299cc11726714d0e9a1832106d60e729a1c10b06d60db47158057046603bc089882f106e4d0c78a923925f63c6a91cc4d319aa057499e8577222a48e41a492b9268b1a14362534381de015c0898833115a0dac1b68e2b00b608cc66a8467268211f478d867702ba4cf426a91150d8a48e495c53418b2e016c02b9271105e20cc41a88b1115a23649a085c0a67305541d052d5a5aa170287ac6a1045919fe9088e2a8afb05741d1436b8046007c00b80290056334c66a831926723b3411a82411dc23c841b5857d0d42133c256933f0abe1dcc84c867f220d15f678b93391d9a08d4770836b04823c8418c834d06da38ac02d8057046603bc011801f002e00a46698cd50afa057426a933d0b22157c0918773107a15dc4598f1508ce125c34786c521ea4ca22becf1726723b3411a8ee106d60c641a6836d1c56016c02b80ef0046007c00b802919a6335478d8597024620e441e8841106222a445988d920ee17043b985b30f121e149a08f150b0615f46fb8f1d022604440f4860718214d0602d8467092611e429d8f18a6730d341b68e2b00ae03bc01593390f5a0dac3d78ee104763c8499e8f1b267e3c5c2cb8123107220c4454934106420ce40898df6a683016c1198029040a19dc3428f1508ce11f299fc4cf095d4cf60ae84d5267700842eb5339863208cc0148cd319aa156419887730f120812993c1811ad6039c97cc50d01554b9e09192118b2a3c7a1b6c23319a6335490892e71e0a0da41b68ee1047608d479091b71d994b9e90892e719a6335411c823f048a3b847668f2106ee4c9a908c23325f23c140a7921107354cde23c8d6b266b13d4999c0e701554be6119802919a6335411c823f048a3b847668f21045a1a7c93c878d25f14cc62c98f1ea65f05e47495327a5f249e2973c0f7242204048045211a4223c84973823319a6335499383690f5a3b848db82351d994c9e0a78233074523364668da4a617039c7f55211846608ec1228ee11e0a0da490852e7846600a49738f210476091477090cd1e094b9e19080f71bee016c02b823301de008c6698cd5261649e43c592e70d894c2e07b810104661d5c1a2814f06da0e8a973c073099e134c78b8f191e2a044c41988ad24c248fe27a84fd242702ac6b551b7820600a493c8331246543d618691b68c6f034c292863d0bb602e44738636a1b3036427e80a09f831e9c9814a318972124a4bec13921b204824bdc4ff09fa3c744bcc5711e29224e449883e92ef134403d48cd85ae3c4a42bc65b039d13ee26684aa80433c7c46680211d2617242ea863b09f63c742ba85710c16185c6fb8f191e2a037442b8d6b12ee38ac4bc8e5f02f203cc80f4979810e03fc057813302ee09bc81c49779d2603c480f81791cbe48b4463c0f100e2231c089832118a644d2463c82f106e43d41a683a3226922ae04288aa90af12fc27e818d1466215c3168a309157038405544fb80423a4c27d836781ba3c621afc36706be1dca281c42d18c513ee28180211d26233431d84fb039d140e28185f500423a4c2e985c90baa06540bf81911ad6397c6fb8039245a03e404385791ff218447f581770e2a0c3c13790a320720f244938133085a0ce40fd928b226e01ec455897889f7140c2fa85c900423a4c46685d30baa213c41b84fb032a05fc0c88d6b1cbe37dc01c922d01f2021c2bc8ff90c223fac0bb8715061e09bc85190390792249c099842d067207ec9458e2b226e01ec09288ab92fa18b44bb44fb89f63c62416c2551fe513ee4288831109e20942e480211d2623342e9863b09f63c542bc8df70222499400480f11cbe4c5471581b51b4913ee42a88b510a222a425f84fb10ae11e4993851f08ca12ac78b450380423a4c466863b019620b40708d6b1e32065427f81cf10a22074050800925ce37dc2bc8f15097e20744548502905b032c0108e930c76369478c8525105a06446fb85791e2a12fc27d8541118e230c455882508f2003405c482d919a0084749863b039e213c416882509f602e478a80090af24b9c6fb482d919a0084749863b105a02e400492e710ae37dc25f85791e2923360108e930b9217546698cd5027e051409c8df71e0a38ac2b4857b01ee48fa416c82d104a2334427854100b2073a010c5d30b92175432e802103a63c1478c8f1f1e3a4c2c997897b069a484c0d881b3035a38ac6d28e5f027603d429280d3023e3f044745213a4263c12997c5550bd64cb637086e70e7d25ee78f8f05265a25ec3a0532d8bb6397c0d69213888e3c4a4bdcf05242625ec0d881331e2600741a7824f1dc125ee7159137049e25ea909cb690ffa2daa4bdc11d242644dc4be897b00f5484e0268fe70d4201ec78b859913510086010825b0e81) (ReplayFast.packedGroup 6 0x15cc4bd85710ee63c542d184bf22ba3c5a1b5cf19019604dc021803300ae03bc262909f1066044c190832918a63c120f9cdf70042016c0568e2b071235ac09b80431d9a00cc02b80ef02b6056478d8f050652044c419885f0a8a07cc90286771dc20dac84c8f168a8b015c04c909f08fb131478c4389826e3b3402b80ef0046007c014930501ce3fac0ad8159124e09fc78d8f0504d60ca4089882f106620dc42f92051dc208a4802834d0d4248ec78b436d815a38ac09b80570046007c0c081851ad63c7498280e71fd602ac993815b02b209fc27a8f191e2a3c142a2832924e220cc42f88ad03da004423c40ad803e03fc72f817903023a4c6b5814d2609016e03984b5099e13542698f171e323c6c78a814300b638ac07f805d265e397a02dc4d51e36050c2678f17096a03bc19f805a80bb00cc02b802301fe397c0c08d6b035e02ac6d284f508f900866fb803300ae008c00f805d1c5603fc72f80ad00423a4c0a6838906da06040c28d6b1e3a4c1407381af01564c9c2678da509ea3c6478a8f1708fb034c8ae436d9bee01747158389025e0084749814d015a015c0778023002e0db48648f1501963fcc78b8f19248a036427a92128713334c66a814302823c6c78291b70663169c99e412f805200ac023804506623c5c770812f099e1a84257436d80ba38ac0108e93029a02b46fb805701de007c6698cd508fa428478b80cb008e4322010c0211e310cc602380451e2e43d4770402180ba38ac07f8e5f1bee03741228f1b02a21354010424581ba05e409f80ef0cae407a010cdf700ba38ac07f8e5f02f204fc056805701de008486485d7008e169478b40ad99a633541c48f1708fa028c78a405d99a633541228f1708fa3c5402e80a3897e3c6202eccd519a6091478b847d1e2a133c6fb8137008600cc02b801f005200ac02e9267015a01bc0658807102a20dc40f83310d023a4c98280e31ad63c646d280a304fe08041018313201d0cc6011801f002e00a46698cd506da4cf41a6855f06620e82056c137008600cc02b80171fe61a0c41e80ad213d1a0e0ad8e9302ba1a06077811d25d6047c2c8834d1fea44da056c15b1199017666a8cd3048a3c5c23e8f15099e37dc0148f1b201619dc05682010d063c1402e86810cee133c09b80430066015c07780230056334c66a922f08fe229c45488af106e234c408883524e248cc14b80ab200e1644091838b0b8548ce34f8d6aa45f008c27a80ab2485017609b80430066015c077801f0196201c02e909f106e2364457883308fe49c491c8e931e32047c32b838b0b8d1a0e33b8137008600cc02b922f100e017441b88af08fe13d4341806f246548e60379305248548ce09b80ef023e0d341d04683826e015c01180171fe602ac0ac8d6b213a3a4a056d00b0d0619dc6fb8cd519a6091478b847d1e2a04dc021803300ae008c00b8321062607fc9388345106622b484f847f019613d47f980ad02b235ac06a8e92a017091478b84cf1bee04dc021811d0066015c0778029040a0c841899271105e20cc41b909f245e402c350913725cd48be00b80cb1fe60564466c3671d2511f62678023003e005c014868520ee0814189878d245e1dca122cdf7026e010c019805701de008c00f8017005200ac1c482451e3611f478a84d30d0a4c5c83b820506421e3408992b7106635ac84f869f81b23c6223ec13701de00a4233836b24e20c84102867708fa0cfc453436b81de20bc19fc83725f509161c482451bee00a426a833f1e2a233434f836b040923361a6811d003e005c01480cb00f605740ad8f05226e3a4c1a88229019e233234fc67708ce04dc021803300ae0174457847c871312ec25b8f1b067e3c52122cdf7026e00cc1228f1b0712125e2cc8f1e87130db426a804300ae03bc00f8017024620f484f80cb00f6056c89a436d89aa010c02b80ef02ba007499e80cb0b22451a1b5c31309aa33543c68345267a4ae4362433f89aa00a46698cd50d0a08141898567201248e43d686c4848b04dc0778029247620e441882451e2a1a1410283210225091691d8839106204dc91992710cee0c84102405b826e010c02b802309a63c6478a926925fa35aa02bc0290466016c1b68e2b06d63c1411f82451d9a3c8424b84cf09aa134c78b8f1b1e2a015c6fb934106420e2410286772465015e1b68e2b06d63c141228f21092e133c78b84d51e36165c2698f1508ce3c6411f8ecd04723b8402d8057046603bc0148cd319aa0cfc34f822d069a048c41e88b3092649962908f1e892f0dac78282451e4208fc76682391dc20db4715805b00ae014c11980ef005200ac6698cd5092e03e407e833f1cbe1d5c34f9115045a0adc1a687af0d8a12bc33b86851e2e3c54233811f107220f4454882b08f64b7c27a8da51156490e6b584fd1e3148ce233923b25d211f2351c15b2609125e1b584970626402224bc01f002e00a401190771bee0dac78282451e4208fc76682391dc208cc6698cd50402081491986810d0a162c2c680210d460acc24b822d06321dcc3d7869b24aa1a7224bc02106d63c1411f8ecd048a3c843428f150cee007c00b8029004641dc11c8ee100b6334c66a868f0d421a7c78b877308ce041423e8e5f114e22bc4588835092e49942c892431d254456014822904560c6494646a380524014135869f0452)) (q (ReplayFast.packedGroup 6 0x3ec07e802101ba015c40380811e2e03bc07c8e5f00b635ac00f801701c2028c78d8157099a01ea051c0ef00ae000407b8e2b000a3a4c01580fb01fa008409c804301ba201c41b80a28103000407b8e2b01de00147498139106e125c0904021896a131c25c8f2100423c5a02dc17b010200c406e81390086201c84f8811066220dc4218855103a047c090816702ca073c80180a10a9a43fc85c90928043334c66a84bf098a3c5402d8f1a800b000407e80fb003e00ac6698cd502a63c64002801d260a35ac01084c7097e131425c8f211e2a3c6c78b805b8aee499c3b9402181f2397c07b8e2b01c6369404080310196010c02b805b1e2e148c810802110523c7440a813d0aea3c6a02dc0f91cbe03dc71580310086015c077802b00b63c6c09e8807104a20dc47481210a3e1644255405b81f2397c78f8525004215d478e402189fe48aa002c0051e36001e26a8740800b12d478c800101ee38ac0028f17099e3c8490880f71c5604f407781211082236478f864106d5001600080f71c5604f478c80ef067e03dc715813d096a01cc02180570046230c9348d6b01563c7c27a85210c8214fa000cf19048a19fc1b380ff1cbe008479080011e36132402d8df70066015c0778023005200140568181030a01cc6b58f1d266606bc97c84f51b4a3c54020909f102220cc4548205022500161b38245029a19fc0108f2100023c6c264805b1bee015c0778023003e005c8648111008e0104002800710663c5c6d28821115a038c03d84cb1e2a436499b424586ce03fc72f80011e3609146fb467f86ce151678c80dd01a63a4c0d78da48a874cc478b449581a63c62122ce93048a3c621b5c7b70b890d9e71580211e42000478d84c900b637dc78c921106cd081623f83210cee19e41028ecc86cf3c7c32085c111a220dc48540a3a4220482000c05b00423c846fb803300ae03bc014802b00023a4c0518f17099a3c6406e84c706ce02b47158043100e209441b8121023e16441a684ab0a3e0dac11482b70176031c6d2436ba26e057499d436780423c8478c84c700023a4c06e80a31e2e133402d8df70066015c01583670956147c1b58e2b01fe054472f801d0182119e6d28041232e23a21b5c03300ae3c7c198c0dd06610d9e06e85a51c563c7c198c6470086427c42a81ce8147028c78c412f8a4e3c7a051c05700423c8402d8df70066000474980dd0676214c0518e2b01fe397c0bc88568147011c0108f21097a37dc019805b00ae000474980dd100e20dc24b890a80033c7c0978f17014638ac0108f211e32131c0ad805b1bee1664290800109a23c542338493116e210448540018a4216640218057003e005c982807b1ad6032c0719269000236944129020825f028c715804300423c8478c84c702b6016c02b801f002e1334982807b1ad6032c07192691b4a209403f93151e3d028e0ad801f002e028c78b84cd0b4a01ec0e985d6814700847908f1900b637dc07f8e5f0066015c93281af1b4a034c19d882911d1016e6fb813500b204dc0a18e2b1e3603fc72f805b1ad60604040812f1e2a0cc478b846701463c62198c4cd08f904be0808cd319aa13442b385a72675028e27e882321b1016e6fb81371c56050478281431e3604fc749805100b204d40108f210046007c0149305099a134478b8f151e32499499a805b1162230c2a1405b88ce4c3424a8ee10d1e4332010cdf7003e028c010813f02863a4c02d8f1a8043028c09780211bee00cc02b80ef003e005c1988f1b09aa0d9c03d933b019603842c88da51e324bb44858e2b01fe169472f8f17010612e48cb902086cf007c02d815d22690cc6051812f004237dc02b80ef002e0444417883310c622b41b3836b09ea0cc478a84c125c6498423f84791e2e19dc00884cf1fe642643628ee10d1e0854466814d02b244da1b5cdf7004204bc05192f306cf015c077836a866303bc088883511b204bc02b801f0a1a3c7478c930f098a192c06580dd0b824284749814d0cfd028e6fb8021025e35ac19880a31e3603bc02b869f06cd0dae0658366814704bc02b80ef003e005c26a85771e2a0dac7158137022220bc41b854500f6032c05190c88a8b04dc02b815b0d063a4c78b84b721390dae26a812f00ae03bc00f801702a201ec065836b219212dc78b847d8b4a4cea1b5c0ff1cbe020400b84d5003e054403d8059027e05047498f052472038c99e8f191b4a16442d28f1708ce2292198cdf719a633541b58137028605047158f1b1e0a0cc493c436b9ad61a7c01080ef1bee04bc02b83671bee00846b5836b1e3625ec78c438994be1ff452e436b825e03bc02b90c9096a044441988210056334c66a80a10102397c08381050ee60dac78d92671e2e12e478c436b81de015c1b3d30f1e3104be021812f1c5507ce0ae932880b71354351402180423b346fb805b015a38ac0f98e93031a06446b58f1d06d63c6c1b3847d026e010c019805701de427c419883d0226047c1908329069a0e74782436b9d2604dc0198057004615c478a83891e2e1514055806f06d515ce2c892ea8a8b12dc27a836722b90e2609b80ef06d61a0c0ae88391e0a20c41b6c32902250dae09b88c7003907ce6fb805b015a38ac09b80211d9a00cc02b8cd319aa0db472f8107020a0e246b5819b1e3a07cc00e80cb1e320dac78d865d0bae) (q (ReplayFast.packedGroup 6 0x4a7a1b3c31306cd195e3bd91048ca30bcc8dd464b8f52424231ac6310bc1171e2a6858e8b873f443f245838f5a1aaa2bbc25711c515be39886a88a8b094410045438b4e04ca2a0c90f110e0d5a29fc4d3268912662b785830ee5048e2cb80f502450b66021813d1029023e13b82d9011d125e35084ac892b1b8429a447f8e121cf223ec0e9015911ee7d7854088f31ba4379853888cf021c9168feb209605da1b6c6db0dd20aba1b5c09301221bd21b3c311005d0d7639484e10e0e1bd219fc30706ba432c1d54331a5aa11e2172c7cf22f10b7639a84390fdd0a36188831320bd09168af83011035085e0399254840b0b9437482dc83df139438885eb0eb61f7a0b3d0190f0e059637187de80af015c289411183ee0782083c315229d040e1ef83ac8203039c056c0871fd5028638382592142144a02ec2710129015e38a8feb0a29011e09b923480434ae408d4005a13e235c2e24001808e1644000807900ea041c01080470a86011c2c880a1000a38ac07b8df7006603fc72f800100f2015c01584ab0a3e0174233805d000202840028e2b01ee37dc02b80ef1e323c7c32080ad0222432441a804511b23b842e3824d049e3c143de8f20815b001471580f71bee03fc72f8179035e3a4a02ec0050a8a38aa023c0a1000a38ac07b8df7000203bc0238f17004202b4790825504b601747668f051e360ca4089883511b21eec2e140ad815a3c5408181011e36008405080051c5603dc6fb80ef022220d446c85c11e3e190478c41278e061a22081c0051c5603dc6fb80ff1cbe00040388023030a060478e92f91ad502b60028e2b025a04040028e2b01ee11d435680471e2e040c00080790056049c056812f8eae162a093c1011e36001471580f71bee000412682491e0a3b341a087bd06522c92080c04700ba3c5a010c02b000a38ac081810100423c6202ec0051c56000403a807908f9011e0028e2b000201d403c8cd319aa011c25d84b71e363c542bb933b0b4e49e2023c0a1000a38ac07b8df701fe397c00080710046011c0bc81851d263c749938f1500ba3c62023c0051c5603dc6fb8001024e3b841268f0504923b3402380a1006603fc72f8057051a20cc84f8495025e3692093c1271b4a011c097c0a1000a38ac07b8df701fe397c02b80ef035e3a4c0bc88cd2191049e09780470142001471580f71bee00cc07f8e5f000201c402b8023024e12643488f2104aa096c7668f05092a427c409883310c20a3410281811ad5049e0028e2b008e028407b8df70066015c4588495100d02860028e2b01ee37dc000807500f2050c78d812d267500160028591000201d403c80a1020f4cec78d40fd872e224c08f40ad89564c7425740a3820e48da050d2110009015603f805481031c347da405980ea01c40ea4055819a0282002cf19000a04dc09d8df71e0a015408b839c80ab001409e8f1b026e37dc09d8f0500b20154077834d024d0156000825b1e42094c7668071004620e445485791e2a19e491f847e800b010c000807100ae03bc011802b00aa37dc07d80fd00420014090883d108220dc02d88d924d23c546b592f91e3a15e478d864b0b81004614b86f4800b00ac02a8df701f603f401080f91cbe0004038805701de008c06c80d31ad636947f588ab1e3e09fc38a84f5024220fc41c884110c222a445080051dc2092412790011d9a3c8413580c90a3e091478e92f91e2a19e423d801103dd001607780d31b4a03646b580551bee001474981211082228446c883f10d606cc7898f1f005603ec07e802101f2397c1aa80810a3e091478e85751e3619042e04081800201c40118feb00f2015c0158c63056e09ac10b89270d1e0954256808080ab0014749800100e201e402b80ef0056015405180d901a635ac6d28c6303660adc0908f1f1e2620fc41c883d10d620c445981671dc20d5410b82110d1e00442568f170a4228c2051c043121620e441e88310066015c84f800101de131c05140558066010c000805701de02b402a890b213e20e4263883101473c8412a825b02c901560028e9301a6369402a81ab1cbd01560698da501b235ac02a80ad10be22cc28f800100e203bc01181211072210441888a11e3e091478e92f91e2a028c0b38ee08147000403880231fd609fc28f8cd319aa028c76682550d3a3c84297930d1e2d028e000807100ae008c0eb820503de3c1433c80a2848b18f42ed8634840b0ca4902827f1fd5059e00080ef049a09240b2cf0506da3b32056c83d1215028e12d8f20800b010c02b80ef005604e40028e5f020e041407c8df700663c6406e8021213e20f49754005800a3c62040cf170d223c82002c043027203bc975883d000a015c06e897d0cae194478d8f1d12f2016e01b84bf213d0016000807100ae008c015817902f637dc6b580fb01fa059478a80371e320374010909e80033c640028e93000203dc71580f91cbe03f407d805701de008c01580dd0042016c6b58081006e3c5405180e1015a3c6c32b8165242225f20b2c17f25f23c72056c01f002e055c4bb40a3800a000407b80f903790206015800101f603f401080051d26037407b8e2b027203e472f804300ae03bc0148807104a20dc08f8121069a16440408f170146369447492df0a3e0adc255822900ee44dc08b839a8147000407b8e2b000a3a4c09c80430056) (ReplayFast.packedGroup 6 0x1c6638c8698a6f74cc403d4c558cda3152940c31725013c7e1358f1e8f0f1e1c38984030fb14de63738faaa6ef45e439f53758f4e1dca9b9c7050fad468612f82eb23414dc67f786e720b54dbe3fb8a60926324c4437536d807a00ec1a4536b813a35f29b4c78725254d9e8b38c36a6cb1d943f749018cda1c741078900a6c71c9c38287d90eae1f9a8e3c6bb238d3f3e2198fcea6c30fcc1ec8ba6a6bf05c4807535d841e1a62878c7ad21e14c5e98b9342a6b710cc80a53599fa2405a9abc41d15954d560e181bf011a0322845c72b211530fe3fb87fd187d28c63958a308abb16c42d7855d09594d4e40d81bca6a3105c20a8afaa69f092c17e534d8f061a329a3c3d5268d4d2e0b1858ea693096439c534787b22852984d30907a14816218817124094d161df86f4a6871c1c91f50878e4e421a9a0d21124654cf62708516a67710dc7cf4a35880228d28f8c0f1026e47c2930c7c70f2e104c1839261251549d61b59274a67306646a05337a42249428b0c4a722c14cd6200917a90ef21dc472442f885e453a8dac713041a46d2998c03f007a1a3252cc39514b14cbe39192e4a37f19b48df4fbd9f7a1a22993c7af21a54c763b083150852409c0b6910d02d2413a98bc81f0a654c5612f82eb24752b6e54782eb15b54c4604e8d8107723612987c6eb0ee54c3621492bca61309bc20752fd8e5e1a9297dc3670ee54be636b875107554bce1e883cd061e103a976c4451e194ba60c08d5aa5cf0c3c80752e589b223f2971c72311f94b6e026804f0d554b6637982b0a5ab0844434c86910791e2e3c582e4888b111479152c5943e10d450652bf83b208aa95bc44308b63aca8f8d1f1023d3c8618b8f20a20700ac0169102a55f13ac80f4fd98f8e0c1c87f87a31fb14ab60b19290a53b10cc8804445888a3a5a948c41504ce0eba076c0bf01d94a361ec826124760f6404e917f0892068a945c41323254a262ad8772a50f04c40df4483805a120c83d5281863200ba93cc08702ed49d6051817690970a240d1884b10e9499e46d85e2a4cb05e47365261876622642f186d51221004e4308012924b4afc847816f02d6249278ac3111e290ece3e388df11ca244485a86d707653c561368f14a4ab137c2c7524584e6088c0f0524387b20f5c50351d38f16474a91fc4e10a31470e3cb91c2a3ef19b48fb523b813a1c04144523980ea01bc17e52379c1236040c68eaea46b1c0447e523384ae0bf2917c19903363aba915c46b09e5488e137830f07fa0f3a8bbc3fd22ed484e26f85e4a42301c403783a2a127424c59e838716f9424e1c89092a40b0f4437486f30fde37e63b185f28a1f37e473181811add1426284850f0de9480e33687a123ef083c2a051ed9cda3a9c0bd8d78a3af13742f151bba63202aa8dbd231010e0ad28c2c4e1203d45e607480b0a2bb1b6c3738512a287095c1d1416582ca0f3a6eec3ef07d629f2213d1431bba06448ae4107884e041a8b8c42d1f2d45766ee81851c9937766e5817f1bb9450e74b8df902f2398a89ece031cda06046bc50f5a1ea2cfc1c38b7ea2772e0420c8b06894f013c253802ea26f093411551158dce17ca882c22724e944063d691d6a1eb0e541c88b12a19b0acc45591b8a197012c02481c2a1932c1420c8b7ea15730b45fe862d18354276095802ea1270e54588508587460d1a83dc68d258a0802814c8f90d31409e18a842907a140861799048a03f1cdc842500f84ea10b41e8500d89c21c1c889881f0a311b6626e86d911fa42d44708ddaa017226c44e887310960a2423081a2a00f021c05750058e121cfa801c267060e083c800c357058221f44454fb58eae4a227d7c26d22e13e5e13a90188183030429b493382e224ca78fc72b05e61c2439d82af0d5a078c78f4f5789ca1c1c0b94f2184e608840f04f1f8dee1df433e45ef89ca17ba2b1c5ed0bde158c78dc4f1005d3c6611281e08ac3158427785ea9e2f34641a14f1583ea0782770c70709ca423c3b686f49d9b1ca429a4c5584ce1c7462a4e938e0a1fac3ab87d898ab1f1c62a465787aa07ac48c88810cad38ae1f482eb04be0a1a66ac6f90cd607ac12f83f511fe21bc1454cd3870e10647984c95841e42cc357889498c71cac13582f30e120b7c81282ae9723156c48b4a3584de4a7a518c26b0e121bd24becfa1247a25ee26784aa92f31c24275907a923f156c84747dd8fba1b8448f4977815e022495649218e2609bc855491986060f74948490f8ce2488a485c7cf227505ce3e781728663130419848ed827e407a07ec13b01f9238e027913c9173137445c48d38e1a4a7231bc0830c6d233682c9114918f020c98848c3a5b22e42413c0cd104d22de3c592868d033d5c7cb4615860e1a02091c13d024507be30a81ee9163034c98a469b849e1a6a457c235220122b601c8c9491531c2497248a7847e47b2452c5f91469150e0a885428a7f095429f4497899e125a0b3c3ff02cd140e07085029143093c87a4893846a4812443c71b1241217e381929c90af10048fb484384a2480a41ac7991231208e09b890a8597092c1654821807623b23f4c7a90fd1207e042930884930924945481b81c2318a3efc43725b51ef63c591848d471c44957469f8996450a34ec1d920511a4626590268d1f00f480646838e6e031c173468184c210841d5467f8856))))) (q (q (q (ReplayFast.packedGroup 6 0x427a930d0cb1b72070c930910f099a169403d801b0955498605d80b9056e01fc93082fca68f215445a884f104a05747bb82570a3e4d1c6dc85370172133403f807b0072361a9a3c51f0aee3dbc25f8546a50b113432d8f76a4c30a846c351eb8fe61fdc53651dd987e30ec3f98c3c8aef134401f804901ca15da8a4c257229246fe7938e0ea29305e40c68e7b1b0e23b6150847c81ab39140e381c301aa4524476818d103e361a8a4c0dd1eed23b607888ec81ab03c41508d8701aa0634476511789ba1c0404e8505097e162285dc171240d402e0a98ff89f7b3ef4400929b166d3ef63fe8b409f6b311c42f8c4c9ccf01bc08d4d7f8f0a4762494c707201e1dbc85d908a921346741fb81eb273e24a23dac46d09e51ece2a6862d202d1dd603b81d48eab182c90345ed82c617ec31189088b1317fc8ee432d8102122494241f183e230fc0f8832d0b121fdc7dd8705100242c48198aa517a2309413090ff02c6195a2c4c7f706af2004530432d83e21fdc196877b10021e1c59b432d8e2608343c287c903e20e4420987f7060e0e9c3cb834d100242c43eb8787206629849a385f5073a2cdc612810302c622649308883111215341968357181e078c10583ad08762bec73393ab0f6630e21d6c72b04d60bcc3aa41f18722104c3fb8307074e1e5c1a687fd25364f6c53883ad0eea1d1c3bd87790f6a2d0462387030b12102c55b826121fe226c44c887311f222242f683570d761b0c626939b160e1cac0f88bdb26ee02746bf8d710baa0e8a0f8c61703e1195e380809d0bfe402a0f8d149230a07c22c4c70323461aec7de43ad8fee1ff494d8a7127b60e442098307074e1e5c1a683ad08162adc87f8899110622241ac8357023a082c2c4839d16823cc432b832d0876311c0f1872b0e0602049bb8bdb0d1302746b845898ffa4f6c44d887304c229c42c48c2f0c161584305855513fa27e490385eb211e05bc7ea86f317b60d9c8f54589913621cc44c82610ffa29c49ed87c702c616242fa861717b61c049f545898f1a23ac3448c470e0617b435686bb0d861efc62685b9237e152c2a685890b0a307408c86850b620e8c7da43ad8fee4a6c9ed839108260e9c1a683ad073a1024798843b0cc71cac9ef43ad8ffa1fdc94d93db0722104c3cb83ad0fee1ff494d870914e24f6c1c88413060e1e5c8c981631136226447c888906b20d5c08e820b0cc617d4930854b0a9a30742e485b10f563ef6626939b160e1cac9ee466391d61fdc18387c70f2e1a2462391a30d761ab462687bf112a16e4583872b04d60bcc9e0866303660b82344c66b122215349e28c1c8bdb1a2488b81e305162f6a1d6cc2f0c160c1c4fc89fd185e15542b085ed02c23f541d68f15273222627ddc3d907ae28223d9c7250f5649d23aad39705c11b2e31687548d0f1c0c9c386bb1f7915be383873e83e32ffc1058c1d056e07c43bc87b3188e1c0c4438c4d0d761a1c34f856e83e309843e389110d9646fc3358c4d03e2311c7dd9386a7df137447e41f1846a07c261fc801187d422e3e7908aa6d310c495e53158f924da2917c3ef26291c360c6922e89071c34241524387b6490a463c0d1118d4ec63cd93b08f1719bc3c547198f321c6299ec707267946d63e491b4a63b1bb498e4f19862e3c628e2c6fb238924862008920a7db011493942458efe09128a4c5530b92452253ec3df07c629f29d5c7971c964e6c44d87b927554e6e183939b1c954fae04e900aa077099c81d8e4aa7d3008c06446d791be239448890b50dae0ec2050c7070e72028439f43dd87ba2ada9f3c727212d4cc63859330a7cb1aec34553e3a00e02bc2788faaa7c3031c7eb53df8e124f76179873e8757099c1d553db87b20f6c53853d985e610ea9dbc7ab276d4f1e0f193c687ab0f5419653d78e264f563c287d8a3270f648c953d387b20f5450c53d188d2122a182c7090e560c129e7c555244d4f2635d8bf8a35b1ca48d64af5827a2bd2009c03500264bda243c78d0b0a162424393c88207058c08152e58dfa4b929e6c66b0df21f1c390826711f94f2e21d81c0a6b34ecc3189358a793046403d50cd84d643329e3c6ad0ef21be433e51afa76618c48d753c58b92197a9e1c78521511f7630787dca78309ac39582f305bd47ae8f581e08da342d449e889d1016153431787e50da217927e5c09d0e023f2a9dfc5b10f561a429dec5530b9216bc2d887570f56084e348858a83e3075c10981f0a74f154c2e493a6a327058c8c953bb8c26481a9dcc16323af17fc8eb53b7895216da9dac729212d4ece38f86310fc94ec638f86330fc94ebe39093aea2db1b84373873a853f45b444e428f851e0a7c37a53af8e3e2b8a354c7250d514e661059398a75b1c0c88353ab91f222529d4c6bd0f561c9425086a4a74f1eac2d84133829604ca9bcd37920b54e9613782fca7471e947e253a18e4a1eac35d86a49bf313ac6fc8fc4a70f1c949c3539f91060cb28f3d1e712514e763ab87eaa737083c44c939991120d5a9cbc8ab05614e563818738a70f1c0c9c352358f8e098426c9234a727093c117539187fe406437190aca71f0dac0bb52fd8f5a4bf29c6c08726654e2e80f86f305c54e2605982e6a70f1aec39d52e389be4b8a9c2c7a90fd54e0e06381c2a7031c0c343537f9036070278dc5611e3617aa9bec7090565) (ReplayFast.packedGroup 6 0x4b4c0b98aa105d6097c1e1907f139e2734439887d1c5648ec1608c31179a082c3c188d3090630d41078b6f204e0de413d827921393ba68258ed1878610c4768830f20d20f42768c3c316663b448f1839c9da30f0c76891e316dd3b46218817315422bdc175907f069a0e1c78387eb0f4a30d47f28ee899a72bdc969817315420bac1e1907f20f22dbc768843107963c4c1879239214a334c5994ed1878641e45b7926f25a605cc55082eb23b62ccc1ce83871e0a47742a28fdf1da207ac61851dba3b64772969c17315420f0c1f483f11666479461d51db878647928d7c4dd23b50f0e1e193faa0e7138c5d7446b8e064b24845914f08d61d7483d4d198686093468c47e18f1a0d241a2825323150f0e1e18c3d08620f0c83e8c3c88fb35cc6fe818d1d390f0e3e2817315421f84318862f17e2302c52e847d20e62f348038701013a13743c2855314ba27344e7816902da413c83f817315420fbc8d783c3077a35f28d7d1fb16de41fc0b98aa10f9e1dcc3d58c3523522bdc216914f07fe2ccc1ce83871ae546a612f82eb120141ce4e689cf02d205b482787cf09c21ca41ae827920e511f63f08a5d0c5e302c3188bf10bb205cc5508c3b07f6180423e900d14ba41fc0b98aa1179a401c988447d987627344e7816902da413c83f81730c3e13842a992d3186a11f449588f9235e2dbc89f8707276a444c84582e90d5a02cc1628af688fb138452e8aa107f61bfc3e9877d186244fc383848908fa145a3f0ca5d0fc205848ee91a9269b1374a0051a98fc247748e48b330e0a05cc550940107de1c042ff809d23b6178423088e1117a21cc283828508ea078c0f5934d186141fe0b98aa1139a46a457b907f27ee0c548ef816114ba4fcc61e935f263a30849ff840f089a1f8c382908b09ae476ca00d0b11799476e2ff85e123b63e929ffd3f320fe4ff61ff91dca7ef2dbc20d8c3d27e746a49248af6a07f1c6c81f53d7889a355283fd1a915ee041c5b7841b20fe30f28d4c41d187a10645b787a923514da631792bd184146be09887af225a154c2db820b276e123438c8c348c6b137c31a4c63890a41ea0b9c1731862318c61d84011fbd3d5e30486fd22bd318e3e891dd0cff10c483e41738cfe100461d86f702e62ccc52e8c63184218048af892311b61f043358f57086242dc9588c3518161e7c3d9854d17e20914856c7df16dd3d5e33f840123b9318e33f8401139e27349b491dc8cff19fc9eb91dc8cff09bc33f8b6f0cee05cc599839d14ba0fac2188cd318c62bda78fc087005d05ce8bb91af27ee273c38483fd139a3d5c0b98c21244609bc3e791b703ea3c7c3188bf102d205b482791ac9e3f0c3c3e793f7139e1c241fe89cd1eae05cc6108bcd14ba17fc911826f236e07fc618816127e613748bb84110bc2238440588f312761f943908af7215a3c7c61d53f794ba488c9fb93fb82e230829fbc727187a1c9461a87990e522fc48bb84112446058426f8631276624d482b85e10bfe4fdc5e64f57a2ee3d5c8d7c43118793d5e18787cf27e646bc61d820d070217d47ab51af8fc2412e3e891dc9eaf45dc91189cf139a3d5c610841102c209bc3e7835d20962fc426b91aea7ef0ff43518c3b27ee30848bb84112446058418787cf0e4e1ca461e8bf127e6137c31893b3126a415c2f093f98c0229729fbc17124454fd6390841d0fc94fce3cc879b186a4ae460552898c3a2f327f0c7cd2511227e3a9874d0846227c7f053f1a7e2104c5b753f1886a105457b53eb837e02340e153dfa7b628b41f98bb6a7bb1e3401e803b068d2fb65f28beca10b1e34035803d007601a484252958f1a4cec3729294a75718843138bea8aef01142bb5115a22a1fba9cfc6af110d05ce0b99222a72f025c9a1538b899e12b2942c66b250919463848650a68f0a4c966417382e645da971c6f30a254b4e39784a9276e06d429c50d9844e4362951c7290a614a1637d8fdca4c31c5428952538e5646fe179856ea2932b142108acea1b31bcc29682e6a0ab099c9714fe38c020f9c7f14f818d8a1d027bdc72925a50db6384836d0e7d0f163ad87570b6d05ce1e28173236e07d482a4f77894616da5d7c7072115241604e8d728b8718bc2e189049747133425748b98bfe22e2341cbaf17461a0c81887050d0522e6380809d11712ebe4008bae976313ac7ce46838d062ec27b9c6010f653dbe2aa860b0bd51a0e3fe8bae81430744050421b82621ebc39b80c708663f3c0e18f6f0d06088410d8f73241a4a8c2d88091093a1dc4171890706f93dce0ad807b099a14da341c43310fe418434184a304ee4a027b7c0c70e6e03ac9c54ce7893a14da42ac5c910a3154c48b484f8db640c22f3c025005205da2bbc23519cd0cee41d886724a5045603f80b681ab1dcc05185e702ed032e230844d08b2117c0e38f251e863d7c8a4928501aa01cc06580e901ca361c7bb8db9038201fc98d8e0f027e073c4278851104a207405c805521b2147c88784f51ede11a4348885f091503568a482571eee037419d8f7b028e073c42888311e4e383c08a8321074a053c06a433b84ae46fc0ae8f7701ba071c865914904ae00cc09f81cf109e214c42a8825268e49842bb8f6f097e4e5c26a84cd1f023dcc19d824104763b7c77b833527330a6c9675397802a01ec064803d059a3b7c77b8235008a)) (q (ReplayFast.packedGroup 6 0xc5498e87cf205930fe8ee87f9187e1ffc6274e2b84f605b48134df981d648ca669c87110f130ee20790388db74c241e544958db61252610cc3b0fa230848938bf1187b1ff44f94c3b9842041c893912d085242341268069074a0ffc5f889f8986b154c3c291fa984310a48468019225a093411590b7062a01a41d2878d26da0ffc5f88c0b93e61ff44fc4bf18fee1fcc4f7483591f220d25e6d1e70fa52e969408fbe96df018403285d70f4e154c52e4b338e5a1e9496d4af7a03e41b22b1c5611faa158a416c03d10592a860b893ba94bb012c02785b6939f06e46fc49cd82e248143b287712229222e05580b10e124c62444c723060e104c3d1820f075a23d447d8897101a2234725904520810a7e1f1809d053e1f0a081c30302051f0e1f1917c8f33082c9c446d189ba45ba160c71d05811a1e3cd86d087f71bfc1fd87d28caf0dec0db837e8b03137c3d990eb0a55120e49188db23ad0a362a6921282e705cc61d8705051a40cc610417394ba05cc5d283e720964fc4325924922ce2dbc57b8c3504ce1c743d082c108ba4e6a1d6c79f207d0eae3c687cd0dd613c497d43198f9a4c3c2f943178f424e6a146c3ab18761e1414683ab215230ea146c173174a29740b18483187a105c3438c0b062e30d43d5828d1666478444c90b5111224f418c93b317e212a439786ab041643ec5b78131260d0c663a68173174a2974445880b277216045e6428d8d0e302c18b8c350f5619c42418c3d075630ec2018aa1051a1e745b7855326290a360b98ba5090630f420b8a5d02c645fc85a893d27662fc43c683ab18761c143eb86871816471c61886fb0e5e12a43d5867114ba0eac61d87c9111622fc4e789cd0bea45ac5e6875309ba02742a9902d06ce141c146847508e50c5e0b98ba514ba058c1ec8483187a105c1d58c3b0f320c5c2018aa104c245fc85a8657127a2f349d98bf1222644fc9da80c720dd0c5e0b98b33080a120c61e8173174a105c52e816323c242d449e879927662fc444c888911060eac61d8713041a1a1c60587c91116202c4e789cd0f0a154c8588bcd27721d1c1d68b6f0f5e04c43b985b7062e0c6425191ad04e24a021d6c173174a29741ec8387244243ec9cd81e304160eb457b475389da031429c468794ba15341d58c3b1116202c0b98ba527725002241c3ab18764d342418bf10f864a64605448382e62e943438aa1075630ec3c38b3306061d4c3e390cf1816153424187df1f8a2dbc8b392490f1e0e1c61a91f715ed203e3c287d68f87222c4058173174a153431687c30bc91a1e3a98173174a0f5c13083ab1876334c325866b0cda1b245b78c31186a43fc3c1880f0d0d33563c2937299a705cc5d292990c96302c5b7854d1fb11d4e445880b02e62e943a385810ea62f322c0c3ab216230ea1d5d3f920960eac5e68173174a0f6c445880b0e4e4a6460585810f661dfc3be8bf1166630c42708a63227e421c9da8fb720d5314e3a787450e961d447d143ab98a60eaa2c0c54d0b01314e0b98ba51116202c3a38753a77229721d5c5fd0dfa05cc5d283db0fa6248c7e98c530ea6153460587a7224e1fac57b84110755314e37e8173174a0f6c2fe87d312463f4c2c08c0b0f4e449c3f58af7086e392c5b745819116202c0b98ba50f662fc42c087df24362dba4bdc6710cde1b12445c173174a29744bd8c3b11161c2444e878716660c0c8198c2125ba040a4bdc173174a22741ed897b206e2dbc3e8864b23b925ee0b98ba504ce2bdc3e8924923b924661f286ff04c22274496860102c61f4c3a483b0920b1be43be85fd0fa5206633586f909b22062445c89d154205cc5d290ff16de0f5c43a826111162bdc3958435187a477420b8705123245fc599878d14ba058c61090f3179a48ec174873e911722740b98ba521fe2dbc1eb887526024a44599878d0c96477452e8163245e30848798bcc8d4f1aac353846d12f51f0e0b18a5c8b031044995448382e62e9420990ac8583107c725820f21ee0b021e1c25504050d6618d827907a105ce1e1835923be2dbc807830f16660e1c1ce842d20fe05cc55089cf139a42248ee8a5d0e0a24a43958bcd26ee24121acd07f02e62a8457b825f05d64b4c6698ed1187a1c841ac842916de1e748ee83ff14ba2ccc18083872002083c61a848308c6228c4398e2b247630c44698bcc89072bdc6698ed106b210a45b791dd187a05cc55083ff16661c14390825f20fe0e1c3ce82eb060240041078c350ce21f3c3928a5d09060f0c4458e610e7e05fc6698af71da20d642148b6f23ba29743e783c302e62a841758c3d0f3a120c1ff8b33070e1c14390825f20fe0c04800820f186a19c4392888b1cc205e40e383b70dea135c3e1923918a634c48f6811b0b0215fc8588029179a41ec66a8c309cc339746a38c53a63202a2445c1c706b210a45b78cd31da247741ff8b33070e29740b98aa109060f0c04b8195013a4a248f64483a7fa0e721acccd302e62a8457b82eb078641fc7748c3b07fe29741ac839d18a6409c919925104f6398474a8feb02f635b21acccd31dd230ec1ff8b331da230f457b92d302e62a8417583c320fe120c44588a312723c14605908d16de0c041c3879d06b2118c08e81c7037d3c167688c3d15ee273c4e6879b26d24fd2241ced1187a334c7748c3b07fe2ccc52e8af70e42) (ReplayFast.packedGroup 6 0xc661c381eb196d0266338867506ae0adc118815519860e4453786710cea0d5c15b823108a205546618099244643d204cc4db0ede1bb422883cf1faa19c433a8357056e08c465a803502aa330c1c6838f070e0e441e982e90cde0c644f18c4116722aac38e87a107fe097c8778c4710f621e437f88f710e2225434c8289097a026490a43198ce219d41ab823102aa330c18c845f19390c6691c83570ce219d411887610eda1dbc33786730eb203ac17e81d5063201e412c8ccd211a122c94d86171996410462744518ce219d41ab82b7046205544f68cc3198e0ee40d68cc508a232724f6c2b706ae19c44f6820f13d62c6a26dc2b706ae19c465f89ed041e27ac58d81550dda1dbc1e88cf719a20d4c63f81b109b533de3b786ed07a219c4107815505760bac558922316760e1c6348cc18366136a65fc6710cea0d5c15b8231198219c433a8357056e08c40aa845d198531f63d0871d083e400a35acc4b16fe083c58241558d6a0d5c372866f0ce6055484b8c7d00ee122a659c6dd206132a626184c91a0d326e65d92f71991323e338867525a131f637286dd22861cea63ccb1b201d055635a86dd0dca1cec12b83570afa1ad436e86e50e76095c1ab876d0eb20e8c0aa858a93db262c4f6820f12cd319e64d8cb2963705a40b6904e945b118465349c781d649424b2c3570dda1dbc33a867312ca2b244b3841315a641341e8497b966e30e457d84f716e51ad6338866f04b60d5c92b86c486e303a400a8fea86af0dc435a835714dd250e26a840687cb2004537437186e24a6c84e86e50dba0f9439c840784b225ea1f2c3e5080e250c1b8820d0dca1db436e875900f21f6439c84d512822a94858858b22f22f44793809d138e4bd24a1c3710dca1b7465484d30e711ad694d837089ff19bc33a8fbe880f49440ea814d00ea31e21fbcc5d09fe34121f2c0730ce219bc03886c520dd0f861f083f707ca2c6a1b8d06f1286101c1b8876f0cde19c433a875904b61ad43628a2d00e6135484e884318fa319c1a44c7d93fa3224793876f0dda0f3c5db876d0eb2161453893df191e30fc0b1860b185d250e203837120fe250c376876f0cde19c463e825b0d8a28b4793806509aa322462c83cf191e30fc3fe8bb50eda1d642c28a6f0c16058c6164c878c2e02c263ec6e50dba31f412b873a98fb3c9c67d83f312a63166376876f19120f3c9ef4a2d8cde19c412d8a2c9287250c62c840706e242240748c67854223b491991df08153166203907f0dca1dbc33786dd0cea1d6467d83ed07e6286c1a488430e75250e2038371128631641b8825b080e1b9433786dd0ce21ad436283fd00e602b48ef92330e7d316620386e50dba3164861873e98b30dc420389438dca1dbc33786dd0cea1d6435a834910861cfa203c3710ce2412c203839912860ce462c853f190d31661b8904b080e250c19a8339064241fc6338c7d19f606642208c58990f1db433786710eb23f643624c59869a31f4680836523e2321a4a1c3712096101c1cc907f0dd619bc36e8671128634547938cbf0d8a134c28b90f7156e2edc5ed83d718b233d427e8cf6a1ef1bac36e85171516316467a8cf709fa41a63fe8bd895170f6c1f88a8a997f319c65f8cfb05062adc1ed8a8a9a2b250c82584070ede1d641a4904b081528b626986c492870dc4825840707321db4376866f0dba19c43ac82b5066e250c5164cb98eda1d642c54c6d8ffa2ed2516c6ed0dba412c20382b506e20cdc834827f064241fc1a68c67197e333468a8c7d1126075c42c883710c6084465c836518da340420a8a2d1a2606346594cb9869a485c643440786e241fc37686dd0d661ad48218407197247f467d50f3960e42a63fe8b04a0db43f44ac504b98164c724a1c9430d893f6626a858a98e31ff453746578ffa2ad21b8c37109b60dc432b906d1fb21d643b78343139231c450d8b4107e642a46514fd98cae1d843b7904b054241a41bd84290ede412c32b8fd927ba1022825d04b081542b69a482fca0971dbc20793dd26390dc63388675213a41b4856824b04560bcc1b8840b0352477a1b8d09d215a19c433a824b04560bcc83683710cae1bb43b7875906864a7c65c91fd19ba111c6794cb98cde2adc5a08bb707ae412c65c50ada13a41b43b0876f03620dea32bc03d0ec21dbc3378675213a094410182f320b2195c1bd50a988be337284ec6e50dba1cfa639c6710ce6169425746578ce219d4165906d18e61d843b7866f0eb231d47ea8843068a03dc0dd86572271423665a867919913f6663987610ede0bcc17c82a120b23f641bd50898dca1b7439d508793d61abc4f9507f8d5a41be37286dd0e7141b63b0876f0ce219d41be82cb2451326e9788c9a9fb31d84376876f0dba0ac483482f305f20dfc7ec812b037644e2834c6ed0dba0ac417982f920b1412e62381eb156d1a563cf8694a08b031429a50418c0230b281fc24f20b140ce33886732715400609581089fb31d843b786710cea08ac32b4c9f81ee44e222ac455194632842278c9e9fab19bc33a829b1f7f09441014f8f81fe4892636cc6d1a020afc6664f058fee05ca3fdc9f313f21fec4eb4ee99dd2196c32c8f8e9dd33b0432a8ebc9da32cfc59c86af16753a5637186e90e75398621492b118424c74896908d049a39841d285d1186a30fa730c7af1842))) (q (q (ReplayFast.packedGroup 6 0x32ec0eb832904222194431885b111e326c1cb805110ce201c35b8d0c88ab08e463a8cbb03ae08444318cf1008a115463b814100a20bb4403445598ea32ec22f8ca708aa08e40eb821110c6223c4e48c850276123c1cb4455865211540a98c7688ab0c8463a8cbb065231dc0eb89c902363214077835302761154434811e891f123c433c40709aa1eec68342ed896a101c67440039a0a08e40228397111e224443182110006075c84f8cbb19d212e401e82511fe6340a028c23910ce32ec0eb845d19ae117c0288ca710c6115444a821080a32164176888f10ce32ec028823908be329c4388c6b019a317443c92cd0046229c1cb832106524b1c63b48a786a622561a78c8510f706c467e487984fe0a84449832519e921c622f8ca710b2219c65d81d70dda1dbc024887104fe083444988a706420c9463b8cf50d6a10240d983d090e3012422f8ca710b20bb444788671976014411c86ed0ede06cc67e834f087a0e5c67a8321065231dc35a83d108090bb617688679076335c06880d7089e31ac62e8cf510bb0a9c40f483b9faa114c67a42ed872a32ec449827f05da335c68280d918ba14cc0698c6a8a670214966448f8f723432245c085015111467ea84ff19ea09fc0c9809e801f31ac06680970082003c1c78533036e06b46428d0b194e03c409c8c77091e20a4433848b08a23322247c07f11623412245c03110ba123c2458ce0891f20ec3b0876f0ece19c43ac823906a6085440a8125096a164424788e31a0514ce0778c9301e603d463b8c850076012c89c448ba63633d44108ff719760c84141889288ab08e41a9821088a30e3c07780970ce219d4026822d191e14cc0358ce119ae44e40d6845b194d0e3e67e838d8ec21b941abcd0b0fde1f8c04c431988362afa103c6710cea0adc15f8231199105563fb87f91861026604c838d06320d5c04c841112ca055410386ed0ede0f2426d90fd081d0d5e1c68419013105561c680990832055404c841112c9055604c841106ae1b94376867102aa3fa416f82f309fd055604c841106ae1b94376815505e621c416f415586ae05541c78533211105560aa876f0eb20d1c1a182070132104437286ed05be0b9c02486b508a1081e1c68099040e0c66209848a840f083404c841102aa1dbc33786752722081c22a831910f6136a245c099088e0e3404c841102aa0d5c37286ed083211342258ad31942334429982e7198606bc1aa8c8088ab0e3404c841909150c66376876f013210441e8838d02aa115418c895b12b22c6a22ac66f13c2136a228c91308150e361ab838d0132104437286ed06ae1154299845115920b9c3378b7902aa1dbc3ac820d150613fc44a8cb703d611345898ca1068e288c40f815310f2315a44ac447013121e604e90230c362d4a22ac09908220d5c37286ed0dba114456482df071e1cea228c3571312262c04c84110dda1dbc92f8b1b07a102662288357013232cc5b9880116fd11461ab809908a22e021c6c38d170111461ab8099071b1ff45bf409990f202641c68ad303e22c121c6c87908a211541c682f3081521e637286dd0e72114404c90f308aa101c03684da8a6719c433a824b0459136e44a804d0dca1bb421690c7112911560aa83570dca1bb426d88f70a6621e422a48f78d5a422244ac76f18f121ee9ee897090f30d5c438c38f21111ad601d86750ce6023407c802e8ca30ee420445338dca1bb416f838f1a01136e04c845121e5122e53b866f15fe055433a820706322af2228c48b071a11441ff820d07a60e445da8ab514de098487f889b10e641bc84e866f188a1bec37586dd05d2101c144923b09a6025c28b8bd889170e3422881550dca1b7466f873907fe0d5c1c7843b02aa1b9437586ed091631a4170840719ca133c2998ce30a462e3c0f88bfc89170b4484e445599820b82228c451041a1b743ac87d7156a200430c8aa488a319bc10681550cea081c2288cb7013211542458cdf063210b45d681f11889122e57f81eb14ed11567de8b3e88a30e1c228438f8ce219d4127822c871b0e341c78cf288a30e4459f438f871e320c0aa8cdd0362117c65143e18ede19bc33a875927ba0d0c1a28843193d0e3e1c7815519ba0d5c3b7866f0ce219d43ac8353198a08b47f4824f06863b4467d438f82aa0e1c66e438d871a0e3a1eec3e1176e0f745a0438f871e08346ee8a1b07d228221c7c38f16820fac538438f87e60fb450d438d86ae19c43ac81550ede0d0c7f480990dca1bb43378675071a018c024896704060bcc170438d82aa1dbc3ac834501321bb41c683cf071e1f441ed8a8b18b21944569438f8ede1bb404c838d079e0d5c338875902aa0d0c7f486e508a22b4c5db820d09fe115417081b305bd0e361c6838f08a33eec10693da871f05543b793dd071e2c6c569438f82aa1dbc9ee8759068a03e4827808d06ae19c41a18fe90dca1bb417082e709fe08342168bb6871b05543b78759068a32241f983f11422194450440998ce20d5c33a82b70462026421d8cc702aa0e3c66f409982aa1bb43b7866f0ce2136c22883cf07a602641078c4114d60e3410682a12446313459d877d0dee0c041c38c8d18ae06240c08bcc871b114426d876f0dda0f3c7ea8099041e19c43378c4102aa2ac418c8b3b07fe0e321c7c3910d690e36338820f189a0d5c15b87fd0d69) (ReplayFast.packedGroup 6 0x3e402a807f18ba3224043804b009e29740bb8c850a7241d41768be5135501fe0018c7700aa025c37586dd001e146c6358d091a161b94682853507ee18f42928bba80fb1db43ac858480ab012435a4053800615d463b400f9a16000c63b810f013e329c0078c9300a6321409c80cf1082236402a807e80a7027c653800f1926043c0018c770076012c07b904f00a6021462e817b00fe341406e814721b60152029c00318ee03dc01d804b209e01f404f8ca7021e341468586e50dd631ac29a8525116228fc41485750392235402a8d06801f027c653810f1a0a342c0018c77007603e42ba8d07028e014c02a88d1104a20dc007804b1f1e03cc827400f9a0e051c0018c7701f21d843b68c850b624bac09289af069a014435a800e813f043c6828d0b000631dc3b086e50dd61db4338867302a6075403980e3013e31ac29a8c930a4a12b40d48d030b6e32142cc8bde821f3414685800318ee190403f400f801e317204fc00318ee3414685803b02c215d4683809f00aa23444128837019e321402580f70176413c04280f380fa22c463540cf81ea0bb409040bb8076012c07b81af2271027e0018c770dda1b7409e8149190a33844e48c6f066e32ec67a809f18ba0ad40c382831405027e0018c7702a6039c0ea407f8aea341a02acd051a16000c63b84c50b820bb402980f71909014e685800318ee00ec37286eb0ce219cc2c882ed0b263214681804b0966411482740518cea19cc01c8f1e800b22ac62e4003800601446534003800a33840a086710cea000c66b800508ba3382001c00319920b2c1c74051800a117c670400580aa335c516838f00a2332402a8cd7046e001442d8053008a084401981ad192606c40d98c8518d604dc8cb88c680ab001442d80511992014c108881d006602ec63580cf18ba01fc0798ca702b20e3c0878055013e0fdc13f8d0909fe37e465d82b7046a408c0d8865d022a321468382d91051043e0c081ad192503ce05d8c6b019e317403f800510b601446648053008a0844682881d006604fc228818d1976015411a881510a620a405c853b039d033e05d8c6b04ae001442d80511992014c022821100661b94376866f0cea1d6442180e9197608d406782a111da0bf464982b705ce020c0798ca7027e205441480b681e705640ea91f3085a186c20540cf8cea19bc4218cbb0176095c0288cc9000a216c418810b0dca1bb43b7875919ea0d2419588af04fe4b340438c9301e6060c087813f026e329c6428df906960b9a05dc00510b601446648053106201240678cbb0176329c09f81ed0072021482780ef091633d4195818f021d07b60288cc9000a216c02980cf042202ec653813f1062207462e818d03da09fc99041ed997608d4072825705fa47fc15b8cfd068a0d341aa8c85029e450a067c04904ae001440e866f0cea00f4359820310860cd4190827f18ba33d40cc8cab1f3604dc6498f8f190902ee12b800510b601446648053042232ec11a80bb23fe33f401981ab035e324c64280f3026e0d549f640bb999232ec11a81d702b2095c13f81ed0642344c1cd40539a0a19bc33a80df01a6036466b8c6b18ba122c421853319ea32ec13f88ae80a30844682824d20b2014406f80d319ae0b34635405180a6323c1b48c85026e0d8c67e80510066427c41e821506ad014e1269059056e19bc33a8053107a20ac0678cd7059a31ac08a80bb18ba147c29188431a0632ec81982411a19033e647836319fa19bc11e8cbb204a0cd421f8cf4800b20e40028053840e323a002c0331992011402980cf190a04dc00282111022341406f80dd19ae329c12b918a842312d4337867106c9033e0678cd7029e014c8a140cf819e33f410880db071908466648237019e33f46648045006619bc3388397102212d4108931f1a190e5e09f838d8362329a1b2d31f19d10d5e2258cd6819f10441c640538ec21b94067836506ae33f2002c053046a08dc11d8cbb19ae34347ea8004819f0d3441c80ce85db164433886730b2a16646838ba31a05085612b86710cea08b4103c369069a033e90b8c8480a301140218cc906d23212002c10b19ea00144628459194e056485280eb02b234143b7866f0ce21d641a4931f05da13fc41684d505e6340c683903f0caa151c2918d1318d5001612b8cf508b2462c6534003800600141a6835300a23212002c48f000901460d881af19fa081c6354005a0de101c1cb883b1976075c67880eb00060adc11c86e50dd6133c26a8d051a06341c32a805118ba00140698c6b010a14c40644005808a204c00290e910d6033a028c04524d20144431800521d2033e248821480a30364682400380a2033c247845508be329c0758153000511560a2813b194e32143b086e51a161f9c04c87e310f50d160228cbb19e2075c8aa40cf868a014401d8239008a1bac376866f0cea0d4c1a78c8519fa012c07b904f114e06ec0db8095194e31ac6498843028a033c96f8cf1232d000e68283850ede19bc33a875908aa0c8400180d901a63174635884309160d0a1a2c385041619bc338848f068a32149148353072e34345ba86b116f50e5e25a8406868b12d410884071a19033e06781bb18d50146028845f194d084625a8ca9097a31cc6814051870a0844453805084231dbc3ac8fd5068a31d2028cc770282326411c820b008a)) (q (ReplayFast.packedGroup 6 0xe2140c7d70e26101201cc6b322ce00e403583d30d664a6c24787d100da1b1438287270e760ba41608281097a263c4b589750d061abc27b4281850225fc400898285834a6c00d895d1002257a140c06713ca20044e5406784ce0b0201cc06b00d20e94359801b003200e43d491d1062a10ac39692a880734a6c034806703aa006c2008eeb00d60e9424787d1007200f401f806d0d6a1b142ef86b708c23a447448d551d3e0a0433c83dc88c301ac03483a500361004775929b00ce0754036848f0d6a1b142ef86b708c200ec01c803d007e37d46b48f091d96063433c89488d6f3aac2308f108d6b459c359c6272536275c40089f28d63083c1d64345868a36f46df85211b7519d63e286d88c7b1c14393873a8c6f459c36242878df60a1a313cbf10bef1fdc3fc929b02e517c6335866d13be14cc4f345e98846099c9a5459b8bd205da299c703007a00fc9f243f78602180a1eec957091e25521c5c7030d15006e1c5929b17e2006a1d0c043228d0e2e00d838b0ff205ca1c5c7f70037492431389e100361e343c2897113f218dc1c589970be217f44e1438b8bea442a00dd2490036265c1c5910b0c2e1fea1c5c069007600fc036929b0c3a161c93f858c8037492483689f300d201ac31e89f9003626241fb897107420e2c1ee401ba492189c4f085f1138618f44fc929b13ae17dc26e906d21fa27cc034803900d601b400d88df11ca233c85a85330aa626e42eb85bb0b3612347d089510d8a421c04e8d928a671f2404c8069007600fc036858b0bae30d43d7895113261dcc98a8a7d04c2058c17f83b0803701ac034806700da006c92485e102c2477c29989928c7b492461e4637a49227cc31389e10ef241b48ce892b11e647143569087247a2624180838b1211189e01e803f0f12186e381868c8be349242f889f90aaa41b401d803f0c36182c2c6878d12e207ac4a88039007a182404e8d628be3155401d803f0f0a17c230dd24921d9180e33590dc8be3184c2c645eba10a1d943f345df8bbe25b41c389828bbf0e441ca89688bb70f6c9e9457b9a1e177a2a3cde925d2395a299c16312a114c66998de102f6373a28dc1451c0113fe3d3921c897b26342478990881b2604247898487ef27cc4c4908503e20c3c4c943dd807200f424789e112a207ac04e8d5e8037005400e83f700f60f74063801b18423f3c95781768037006c0638737086614dc80f90d9095d0a1e33588ff10de0a1a1eec3f700f600ec1ee840d026212f49de851a897b0fdc03d801b086610340988531206a12b43388532881b0f741fb807b086a12f427f840d0a8e2664314899c8a8f18ac31989ac881b00ec01f840d0c1615542c68785133e1fc44d1440d807600fc319860b0aaa16343c289b10fe226d21eec3f700f600ec01c801b007a00fc21a89a50a8e25f425584bd137227ac4e18627092215544eb8f6f0eaa182c37086f302e216343c687890f0a410c36289e1081a0f748438f668a8f0fdc03d8435134a0264219801b02621ebc42a85530a62275c2db8623095a270c299d23d09664ca228dc51b137a18ac4cd45318f5e0df41bc8771044e12b42db451b8c4a18c44ce44ff935218cc4cd44bd897a18bc31689a4897b26e4318899889671ebc3c6830d1fc1123e3c1933087ef10d4024804f07ee123c4d38fd70866122a247c04f086a0fdc026843310fe26ec313862d13b627147b7848b809a012437986e705cd0fde21a845509160fdc31987f71365122e027804d00961ebc2db877108660e0a22ac04f009214da228c78d0e061b049bd43f793421fdc4d3439789964f421c7c169063a403a1c6c7c90f9e10221b4c5690af61dca1b2c29322e50d5e3fe8a2a869720045144345868a3e242918f84868b149c2928f8280a7135402942838506000a176c7f30fee2cf216cc2a1081d0a0e23a875905050b2e2ca8240856b000c23a8cb885071db42c6411fa5aa047a092c04b0249090607a8af4846b01840ea421584b64042001c00303db07b4108c05320dd081e3fb894c83db134c83740cf8bf6027a03ec07d177a18045dc407d8bfe18245f540538dca1b74203873e80a32f74603400f809603fc02840058bea197a001c7610dca1bac3b686dd000631dc00780531a1201f40028c6b019e324c07c8d0b0bd617248188d050a2614d43f38525115a02641fb90c51772180451740cf80a6342468585db0eda1bac0b085f1000a31ac37286dd0eb2341429a87d70a4a18dc5f487f117d5001668580cf00a61b7437585130092000c63b86b5192634240c48004819f014c6848049000631dc35a8c930bb61b7437585130eda17c445583f7146501f603e805380a6329c1c781b103da324c0078053194e19746838d05098a1d8437287e70132342c31d8c8505da04f4067884111b21fdc2e241ed80a6329c0d6838e80a7014c0e38667001d049607b904e822b22940928114839f054c81141258bf617fc5e74115914a297c2fb8a38821f22140ea40f394aa180c519407f8c0a181c5e340558dba4b82007c6eb0eda342c0078d090bd6015464985db00fe31740c4863f14a101fe00786eb0dba01fc28988aa813f30045238607180901fe37286eb0a6a31ac685807f0a4a341203fcd0b001e342402a8c930bb61bac3b685eb17ce18f468240558dd61db400785eb1a16000c63b87610dca) (q (ReplayFast.packedGroup 6 0x2e2456f831716a925c65058889143925be6b48df5030239724b6ce1b1b86060469d44b79aea36b47a88f4b1e8a37fc006c4b70a4e00324b5c625148d0d2e1a58a2492d3120401749678a9a45443d9496583a60bf2473c78d0ce21eb494940cd8aa6172c2c5400d819a0032120c4c50481051e0a181470292377a286c50d24590fde1fb88e692c31e348c0495f83c200ba4aecdd11ca606346a5495b9d6638340bc8e788af7058c2bd49599af613f47a8495782fe05e470c4955949218bc52849518052046a492c3031249252673a8e7709fa352a49bc18102f6378a499c0e500f524a64948d951a7206146a7492992523a140cd8dd8925306040c48e18924b0c045a1491b809a093c03d49138a9a22e218fc0a30ee60c7c0bb490f8c5e18c451d46598cb619647c8490987c62422018c037006a00c46b0490b82c618842a6857a8b8f18840b184dd0b8d01465f28050802b005400e817680a3014435b8c24921309843808674920f2d141078acc82cb1e3418783ff02c923fe76b8f310652381a0efc1df0de9239e55387fd1002239c55448f784ce108c1d748e7a5362a7a1d5c4ef075507b63b981ed0b09238e18e81690795236638e935c91ab382c1948eda867f0cfc2cc869891a3095412d8346918f1ff40b948298606180a113c6bb270104ae113812a8b8b17240b9411184da04422c1c7af0f5a3f6a25dc0eb05364a9a19dc7050e4e1ce2091c00b06860c44114411f8086048c25d914480db04f42e290e700d902de1e7926f0ede0c7443c400b861a0d0a004c237067620a405b80090016047a0bac43102e912961ec8e4a82571cbc2c184a5018e10cc173827704e621ac017812b2539231621191e8916713742ff85dc916309441a147c382c61f0a457c7c90e4a1c1437a421f843e1afc87848ad8f0a162a44ac3fd1129229e4008c1a914b1f149f7489f900e11ca019c031006a00dc0198df11a5614346f7489583fe3edc137870f236e488a342c685068d224620d93588b131c042c4488f88364ec2212c1d103a601ea171c42505c522163999066824b045403f8c22802f005c09244db802e136a440c01716350eae00b83aa90ff005c5d24563802e158a43dc0171251121e00b848690f3005c8d64871802e4582435c017250121a600b8f1a90cf005c9864865802e4c72253c017094d218e00b892490b7005c95e4853802e24ca1b3c01706cd210e00b92ee9083005c8ba483b802e414a41cc017121d20c600b8fc89057005c4854825802e48322afc0170abd11c600b8470903b005c4834815802e417a409c01720a1201e00b90768ff7005c7fd4783802e3fca017c017005d01ee00b807a8b871c842e142e3841e0b8a39bd149084a108c5a3472d812613ca376c77d1fd90e2e3e5937485c70eb449b93b08437005c394838b0436407c06386f305c60b9c29b82f505ee12747f381d10252070a36cc1631fc5160631685808aef00d42bb46b78c762fb22e1c79b0b851ad63e290548d671dfc4844013808a004a31bc7290c6d01fe2fd807e8d4f1b9c35346958e42227a345c4e114c519de2ff91168c9f19cc839463d8862273231cc60b21750d263c6918685cb1e3417243438f1a0d0a122c78d0691075e3e082448027075c009463789c24c5a313c7a11929119e07384668bfb1f0497245f18ef6470a222d2b7088917ae3e68ee08bbf104c8c945b7802e135412c90d081e30cf49cc400d826e03c42cc800d18c114ce22684471d3511861f9846089ef13f475b44d38ca6193c75f44bd89a6122436244b191e243ac48d43478f1a0d1a249c30d0f5e40b2247c03d14da30ac2ff8bd6807b00f430485fd14a511861f683f113fd02e64df894d0c0227c2006c82b116602e4006849288571eb43d787630eae3f6c25884cd0b0910363e7830f25710f761bc91bd06f90e960638737085a456a1c5c0170e6e1eac25486ab27c21d4c111905f0abe04b42db437b8e3a1a520f5c027005605da090c61102ed01b609e812080d71f8c05c88e70c7101a68c990b923ad00fe236933e807b28dc3008bc480771c1c01cc7250d7a1ce200bc0390c9600e401d80168073189c61e80390c4e27e432580170072189c4fc803b8e4e17aa00dc6f30a2d005e00b896d0072005c3fe896e802f00e43138017181500662a685e2802f00f401f8017071601ac03483a500761ff48b389e50032006c115895f0e4e2774763933b1305005e0358069074a00ec3fe86ad002e01b44ee40178036257c0348017003200f401f806b0e0614cc346822b13ca1d5c3ae84f703d6260a036c06b00da19dc31b403b80d601a41d280390036005c00c803d007e258401d89df0e0614cc345868d0456279c35687570eba13dc20681eb86fe0dec94c927c807700e44f783950be2006c4b0872700d601a41d281eb12ae1c241ee89910f8e4c04133889b0076425c777899513461be4997403b807227bc0358069074a006c4b083dd13224c0444c83030f8e1ab401d9299136900ee475877b072a00e401d803f0f2a180c3df854d100216e44e089d10c16161a1eec0390036258400c806b0fd208a44c28ec722ce279a1eac303260222041ea41eb803600f413f82eb03d63bac7654039a7861acc8b38039091e01ac03686c4862f104c18b42c1831a05e46a240398d6600e400d84031dd618f201cc6b30c96) (ReplayFast.packedGroup 6 0x2c26657817b18c90f5659b8ba915f60e543bd83d491432ea40f88b728e7b09ac39582e105621cf40ec88a1204a4e847f44aff9c1a39e40c08d8495cb1fdc5384adf97a217fc6124add97a202745524abf957e37ac6ae81811cb128f63248a3c959b2c1438e8c4a957f2afc6ec817b1a712afe0c681791a9d272e3928abe888b11144e58ea6957f001c7c04abd8e4e4012558c15d2149272e22289cb25d9273613583050e56273226ac4d50e7914e63948538955730ac554c7f7185d2a9e1c8839516112a7e1c88b429517313c5db81f1170129f63d7935a8c2b2acc5d9861516f91476383851c90871bac4218faa94f3032c75a431d94d6103a18dc31b063a0eec43c4a7785ea0bdc03d4a6f881629ae17c82fb00f5298e175806694bf448c787845f1d3122463ce889094371c0450d4a5783860ee40de40bf8e5602fc8dc4a3394661b84883451d8a3a1cfa52ac4a31459293e7d988c4948f1cc493a4a45894600ba51ec6451d7928ee4d68ade947312fc2bb49a182f237fa056c81f015a071248ac0f525d5167e2cf89a08e6f0da43ae87368a3742bc48a413f827e146a2cdc0930b3528ce3948a6289a718fc2694a2f826e49c2457c671115d28b6394914088d719bc235445184b211421f0c04b07c1286e20c91a890e31eac438496b98f625ac65749a7a632269a503c1c3219603fc01749ff81b6037479549d181c607524c0c9810a4a27fa076c0ed139b246c16f44cd899a12b24dcc7cf236126b64d6862b0c4a2b724d6caf30c462b924d3c9b91fd5015e270805692a71bcc0f088148e6f1dac3b789ac883f1cdc4a98bb5083e2dfa4a9c7371609081e1038952921f269c4878a3d0c66291a4d3ca4f14ae18b45224985930a42aa284c47500060b6c16a8508930b2614318862f17c126165f48633180525ae0c88179192d07f60fe89a68657281c195817f032a353a195ce5903123572178c1c1065606f2177c2f105de01ea1b7c1c1037a0dbc21d495592aa29844c28a4e92ab25544c2896a832f27344e88e59032e3a124e8c17d03163b124e6ceb11ce605fc7b644e7943627342738de902fa375a273c4e70316371a4e6ca1b13a2063c4e64a1b943637842738e089437274475781791ce1255e50d89571cb206146f5495792ae06446ec4a1b9d0a38640bc8ec494232cbc6584a079b2a3a140bd8ec49407280c0be8197192d280e67c817f19212456124823106220d0a27bc4f71ab5151e2a38915140635040cd8dc6940706240c28d289403472c420902689db13b402e49ff9b2e348c0c08d9c936706144d949f9804a077449349f3a4924d4a4f7c1ad0cc927b62aa85f29323102c20482a7068d07de0fb868c88a7264422949eb83662672140c2810f0a1022140c2810811279e21889e5a0c61fb43b291ce93c72fe426f8c2888a7114c89a49c1938205ec0bc8d3093c342c420449df86ce09124eec0d901be034c68f439b80e20e6a4e8c19d09ce061472843f1a48628041f88a2a8453077411449b98e2a0a6437a42c185823ec248ac9150a8e05fc0ca8d269367066c0ce8d4885671c541594459a4020fbc53c445388b2114c74847978f2e2742092c19313723aba07dc11b01f626ca079c12501e5275e03280610bad23be3b281088f2f23bc3cb8de493870a848bc48ef938627420edc25503b5151e477854693a33a0470981791d79270e0c8817f1ba926f6979840a9303384c6c681811d01139e0c8819702fe373a004c13b0011006e371801a812b139c04a4193832626f46c0817b1ce1067e0c5819f1a81064e0be8197032525a61f983ef15110b064e182c102f634ba13dc27b01910fa62308a0707d2286244fc81312d2227a08ad2c911c62602079c11501e62942092c07f024a18243008bc2939b060c72b4797830a3952099c0f702651e4e3ca87970f262d7a008d00906821dbc008400986a60022227ce971d5e113c75349cb88923d02481c2a3221123be48a8dd702f634da298c8ef0a62240c99c8dc693870b046e549c19a8e06346e649bf80f249724dec19502fe35224d6c369066626b2499c2591265064e0c98d4c9373356c0c38e56936b057462885d6814b0294053805693673fe436d8408935f028c1dc938e8e1b0a4c15286f4855326bc154870d1a52067c6f449b194da0f6c51449af935e064c0c781971a6d26be91b8191032a34ca386c19d0e1a356a154cd570e1a378214ac295055126b60ab914c93570e1c5ab49a98cd619b462049a78f1249b239ac73522a50aae7178f3106aa3b9a008c2ab0021269637092d8913f227c017499d8a6e13344ce49a386a20d5477649a18ce612b24cfc6e325c519ce339910293171ea43ef80e1010a262a020c043008126763998535133714dc27484ae808b149c7a54041808a01046cc46598c92196228dc1470a3524ce024893284a3094412b8340933310e40e149978092038403d499584a2095c1a3499389aa175a4c8c4572269263e39892da931b013c265807a93170b7406449898e0e428a4c2c6290c42295a023c82323de011a2d2c4cd0b4a05442eb498389aa1ce22a1c7690ebe135426785ac86eb1da43af814d02b616c2195c3750a850c9e193832b1da5092e166824b045126068cc802e91df14c40c988ee92ff480450983d713fd240e0c181871a5114c6481853080130aec004497597de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1406581731e0a303c6188bcf184a1534450898f0d4618740818aa5080a0cb4619866b0df60a242558c390d5e1bdc4c48fdb0c6d0a2613083d917be2bec3e182eb113621cc35a8289272e2fd2081c6a307b2303c612854d179e026427d87c908062cdc181877b0dae040c93b8a3100a22cba081cb3717be0f5408181e3113202044148c32931f0f646128bd115be475c47088e510e6213485a928d25222a943318afa92bb17fc8d3490386061dec36bc7c70dad23360b1828c89571eb47d0923d131e04ac26790bd09551d4e2a693b8817f10cc17980bf13991bde6078c250a9a2fd402884df110e43942f2461b8cd61bdc0eb45a591f246aa26ac31708ba019a0f6c76103d9127e5868ab9062e2cc21d9c20b07590cfe44d88f9067d09f624f92fc8197032c33f827c85e310c485b427d82e609f40658a2505e21c149ea864b07a6287483e843914160e4418b916714b50bc61c4827d819619fc17887850196085c4df8173256609f49b985750c3a192c1d984390afa1c9c3e590910ec2222c1418a590f0e0bf422e82c0850727045f8427d85e21e1406587cb02e60584393870526e64f542fa86130c3a192c1e985e703d60ecc21c81b92122459c3b0836b09aa09f437a84d70a260a0c5ae8ae705223022289cb9b16862b2c5c18a850d061f1450d428395862274405801915360a0c1758aec89ab459c5d190910ec21c1439387cb0a6e1352034c54d00d1135639689030e7d0ece83e80ca86df222c38482a1265a269a178c0cb0cfe0bc21a2cc230c5a2fca18dcb9b0c5a2e22178c0cb0c9605cc9b0907d0872231c5d38b7115f20e4418b936685230e4418b428395da2d9c0338c1e819705cc9b783450c36032c10b89d7137e4acc1418c3f0f921c14602895d0522100417e84db0636403a148d2b30196186c1418c3f180a085c4df829105fa2574394870502e61d4c0a885a5037d0a464ae87c902e60bcc106840305222f7c1ae87f709f6303c5d48c2517a22cdc5e7854d27721dec18183b28507186c06592b305e21f3c61f870508020a0c883895c85071c1410b89d705050bc630d80cb02e64acc61f870505e2257439484d50bae05740ab82c1224211743fb8bcf1c9d0bc661f87050f92085c4eb82f1050702c47f591730c3a00940118513050621e462042f1987e1c143c287c9042e083414c82f10c3a0d742898c4085e302ac455888b00461ca4395805105e20dbc92d8a108c37032c9dd8c3e89f71e445bc40cb81960d169e18c3e859309d49d240cba56630fc3c2870505920d143eb870513ae22044df821708020bf439583ff136a0efc0b487850f9205cc2b289b90ea605440658879074a088411187b081970ee40b8805114ae02340658a591d510d1661f82c907723142164cc3f0e0a1e143eb82c9037230c40f58c3f13da300c3c28217137e05cc95985710aea18741a2872909f616962198c5689f71c143e483d302c20bf421d829b041a100c30d89af12061eb426b87f717522f4457d8b37186630e418186f918a90d162fa85b900a213ec5dc87f7181e30945fa8bd10f2a0d144b3852309fa3492164cc3f0e0a1e143eb8c3103d6179c61f89ed0e0a1f2495985650c3a0b2439485a511991d4e4c987388b4b031c50393830b4a1d4a466c7850f92085c4df817305fa0834201938f136a03fc46642c98e5a317439587391326250c0a882c898bb01445ef8a7893db30fc62e87052566001c2eb815d220e27b262ed32d1f393166395881a98a31c1410b92b3000e175c0a8910718a12336466837918af1fdc4504c51a12a4d52618d169187d2f7e6188bde8a2715e42894c4180a2255a4aec05112b930f64e5873e8a274cb42894c3584462052561d29125162b0a465cebd1d0205ec6c646b9898e1ae4465854898634d449ab4c218812139a527c423149e24325d2cb9317062e945cd45fd98a617f2605d049074a013453b4931a7ea24c49174c0785f2005247bc8f72761301685889c2980723b407486a3245925761958575157d235646a8f38926f257449b8d5902f234d2164c2c903853006204840b062207d41a34bf19bbe35540c08e4e9773363c70a818d1d7d23de7d988f69423065c4ab8a110e6d27b60288a5e81a33d0c0688e44811b023407281b517720322045c611245a02ac04589ec91bb23749fa40d186a63bda004c0d100110afe15e82bf1dc92fbe5f78f4308ba3c925f7c44b088e3c3a05ed02b01792fb637086e70e712fae377853497cb39bc70381811af92f8696b909497bf2bec20a8ba897bb35c46fd81811cc92f3e612816317512f363e686e10dce13948dd4bc390820f420f6c7590ede1db40f641fd872e07f44c64659979a19645e14bcd8cb23b0c3228eba978f1b0c360807a84ef4dcc61f409584ee02525e2c30d20112f0e32a86431d7d2eee4039189005d14e6991853897730b341bc4ba58a9a22ca387cd57031239420fbc70f03ed2de63ca8c0e96eb1c3440f45858ec6161229cc3970a712d7e3c69292968b35dc69e83531ac908a6126822895cb1fdc5eb4a6d95ca29b2414c7c7105125a617990cc8c9b193477443f187e2490c4b44b3b84da00ba149c35d26861ba414990048c9b18fc326465382d246dc0fa88788c9b19343298ec2965f135c2f243299c1e3d0c1948ede96372c0c2118bb29627207c057808b0a69) (ReplayFast.packedGroup 6 0x4f7c95645558a3e058c862855517c62bac26f869507b217a22aac79b0aaa0cec2b0c80b1276105c9d8455595c60f647e3451f8fee30aa1d5c5d50cd10aa6065808d05520eac289cba117322e3c5da93df0c021ecc405892d0dda2eb442f851f0d050eae1d585eb0c021e6c2a687f117162b3c20e935887571fc45ce42a98fe609cc15486d485c31d3c3a587510dae178a154c1630c020f9c353862d0d9a1ff49568b0484e71fcc04682258ffa30b20fcc6fd0ce902360fc83af03f209cc545808d044909ce0fc863703f20894046860d21ae4ec449a889704e61d543058f6f0aaa0aa492187f70c290aa637586f30dc205bc39587cd05e644bc2b182a903720b8411181d90f6248c41d58408811b09cc3aa860b011a3dba112c1f9075e08940fc8a8b0c6e1cc430690d7276224d444b84a508471fdc5be422583f208941d7cbb705e31fdc5d9422583f20bc458393df17fe099c20a87230c222f6c5ff84d913fa30743e387550c1608940b0816f0ac2158c62683af10d619b444d923511fa23e455b86f9075a144c62342f18c6e1e4c30693af0e620f64319879b05e20bb44628935112e136449c93cd11f2108c97c92350fee310c55991a30d5a1aec4438c488f27184457247318fee2c0a31bc7f7183118363fb8bfa8bd71fc45ca41f983f213963f98c6c8637306c0f88b6483f31fcc18d82730eaa182c7b785550ffa07e2154d3c104460a32046c6f302d610cc046863683f31bcc2b0816f02c20f9c4fa8bd90ac618240468b7f251642d44978f570dda2cfc62283ab06ce07e492287b0811b1cac219808d04423c849e082e71042102c80382a884e71cac3e68707211e139430685eb0eda28c428c827322e6017c43142a983560aa218dc31b0fe61b563fe8c1a86370c6c3f990a886371aac1f387550c22058436a83e7082a4a4444d87fd06351b5621188f68d571fcc353c7fd17f9001600287b287132b1c5788ae30712177a0ebcb6b16b215340b181d68bfb2fe44f18c29160215340b1862d2399144e1058110893f3d947b185951c75023611082df011a0b9a112cf6f0dce1eb496d87ad0eaa182c7b7855502d621a411286a687bf1cc411186aa871342e419dc62d11990c6e1f38b0517b2099c39186090bf90bc61ef8a4e8197032c07982f106362214512431b8fbe28741c4817307221c148b3924927aa296c50583d3062d0bc60798a49019628fc19d863d14a21f142a6817305e2296c336849f0e0a1fa43c291c90fae287418d8a14893f03cc1c4433b81e628fc52480cb144a21d452d907d086e10e44b840f3819619fc079432d883212aa123c4190e3a12aa0f2c301072503ce07980cb0e0a192c0f28fc52656459c92481730eae10449b987d90bea0f4c5d8824717262d0c3418acb153e2e6c2a690b10f8a2e0c26e85130f0e2c543bd89252405091e4148899113a202c123832d0a9a2d741c8887a865b058c3e385e327721b5419d83910be2127c3c390b1065a2b5219dd0b11699091e60f8b6705222bb20f2c0cb01e6091c5c98b8922d207948588ba511c223e48b38683110e1ab419d431b8be217d446f87b2848f032c325916707b205cc1238b5d0722492443d4247819603cc0b9916722d2192c9248246851b0bcc86093c1146222ac7f489a4848f1e4c1ec88290636227440582470bea3352123c85b0f660e444ba40ff81fe4e3a0ebc62d24a903ce0658875118e30dc0eb84312656259c5b880cb086205cc31e8c23181a1e7c393824717e6137c248871b072225e457c827501e6238446088f90a561e6434c40f397e6032c31e8c2313a6303414680f30f6525e638d8419041e0e4c1d6830111f62cd4406917723422a8a4b3c7e90195075e9b088c710ea032c393933b16e205cc1c8924903ad23a699e8fdb14590c6e60f8b6717ce0c6c57684910e36083c814889a917f0c54886886514021e3436d487b9726302418b8ae681e7058443d80f290eb459c065485b96ba1ecc5aa48298636058c561451f8c0214162a687950c5a124480b896711c223e43db888687271e8c107841921660eb21a2c11702110a36123828c86372bb47258b66848f0d1460641e586362e4a0ebcba715f230dc18b8b708197032c0e5cf0514c1032e06590b1187d040e3bf83f90fa6075c49186d524cd032e0818c3f23923c140f280cb0206303c61f8829154a2b7459b81cb0e0a02644ed87cf02e60e541238275071e10b439591df06b24ddc1ce887900a235ea123cb3702e60e545e88c2509ba303c2a68adf154a2b7457d922f10de21d446d88bf23ae177433b80510e522c4c39f9239214a408c6bb82830596272469d41e58196040c7828c0f187e20a45528add166e4eec0e5c3ef17a21c04382809913b227540b0816d02e2309456f854d09ba475c47088e5101622f4439884d0cee1414283922f1f4a069423a8afb03960724085872b21161e142c5855709e6147c1d290490e7243a410582e90d5a0e4c0f282469053040c6bf8c3e8f87137c81e87b2851b3034611828d17e51a8e26d838f085a1a8c84546f789b60e3c2168baf2592122c40946a386b218da2cec17112f21db4913411d823a167223dc0d308f623a21c1d137070518de27884ef091600ba27dc1712582216a255d22f19a64682196cb4d1796298c546410382063c145d442898bba05fc2f24103987e)) (q (ReplayFast.packedGroup 6 0x40e3069359083a1cc200cc389000a08ec08187f30daa0c3c807816d02c245c41e9842d22ee1e3426d86010bb200647b9880b125a1bb439586570dfe0fec19d8777188a312c381822711a60eca00cc6010032202c49683f88033153400c91d709ae2ebc5df4103800a08ec216838f04ea0e2430087f3075a4bcc207846102c205b4083914f25920bfc0818b2913762a645b2802f070e1acc2358c128207453c17f92c9020e18043e2854d02063dcc405892d0dda0fd44b98b3908d600ba1fac92d084246743d18a82820715343008b2315262d6c37f87a302050eb6331823b871208ec3f9848f0daa1a9c300862d1ee6202c4968657075a0fd2247c0050d4e137c30085d9112a488c0b0848f18260fcc376892311b617843fe8984891f18047b9880b125a0fcc3fe86ed188911be20c871d23410fd61fa8b0487f32a4c5fe83f58eee0fea1d6c4df0c021f1437f83fb07ea1d1c470901684770e243f986d504761ff459f423b8d4e18047b9880b125a457c36383f90dda238447c88c10efe1b2c3fe8c4510be312c58280b58c5a137c2488887075a46cc294823b016a1ae2215c6e30e1230ea210c92d0efe457c364886c87eb0fec3a28fdc8713001406583890c722aaa1f3c7070a310ece915908a875f124446088f90a561e641d64389800a032c3f9863904490d6e929840f0ded00fe1ca803e867718b43e2871b06750cfe18784291c5622fc21583591786227c08b900080af015c459431b933e40e218cc709236e13cc124846d0d5109764fe8ab7168210a47159039020e238c964802f04ba1b8c583872305d60a1c623878918c50b160b8883b10a50aa639287ad0dea1ed4352408d8f3a023213ecb2707ea2a5a139cb3f0efe313a095c62f126101f6130923b10de236c7e98dda80af21dc917403f96560e1c5b4403da52e48ba002c0cb2536001200dcfa112fa11bc47340058196001400d8733007d006e00d83af000a00f439980cb007f459c9958057036614d429b803f17d9015e995845500fa015c39986670ba617544ce8575115606e4298840b14de401204dc09b102102ce394888b11562faa050cae517b500f60658005003600f2034c82d056100f67dc803d230a04ac5458aab15ca17fc1ec81630fee30641548b7c807b00f430b8069145a3f6c4c44069807a115430b84e10e5e1a2c0508664807b3ee401e80b3155210541ec92ad00d21fdc60e40b387b22c1c5758af115b2105c4ae4069913a202c0b186870ea62f6a01ecc19189e2c0c2478c2b1636058c2e1401b8196001413e87cb0e661f7c848924922ce1d84034801b007a1ff48b3868320fa104439987cb0f822d1c5c28acf173a1bf438e84dd09562a1c3848abd1dde0ba43568901058a097405986f5007e14da03ed16720fa197c4f58664803728b4270911306ba44fc7ed8b75003501a683e89cf1ef500f683e841122ce49243ef8fb900ae1ff41f3803d04e6314c03e829115ae01a457742919c96227440584d517aa1d4c613407d87ce2d3c5b48ac500fa2dea02bc7330f96493430b868b22821154062805708ea12047ed80030f4a42dc0d981b90cc2159c2bc8367184109f63f98c6d0fe600140658fb904fa4614095831b0ffa2dfc6168bd9082601a60b1806884fb3ee41f386d504fa1ff45bf8c2d083e075c18387a30c0215348418fa30efa311213ec6d504fa3ee41f387fd03af2f646168b05255a15340eb412ba03e031c24a853708aa04ac14842a988421b4a148c03f1ddd09f622a87290e0e28b427086170d163ffc8518fdb043e109403d85d50cc107e635e827c83af42e49dc411d883a0c62046c79116c101f6133871d03f10016065807d21224924325907d22ce1d5c3b1878f0822023408e8b97171a2b445d98b490d061c6c248820f07221a641c988f511f623e43a4830120ae2324406888d123a2c648d0835b15120a445d586af0f7e16e40eb8005173d075e84781d7170d0a463de91a30d3e1ab436187bf045e165477d41d78d5e1be43df867b0c1616e423a9164823b04745758b631832305c1c883d9062d047620883d9023a17f41c483d904ce0aa414881d685532fec4448b7c811b459c3259249011a0aa43fe8b9485531ff4139c3e715d22d8426a8c14811b41f420890910f1e459c32592490e4e09cc19f8601011a1a0c1f982a91ee61c6c24888e1101623e44968699110e1bb448386ad272902362a683e702c6023426f862d0db21b3c2c7408d82c60f9c30083b3060e1ff4046919087671ff45ab433f867e1ff45ce433f867e1ff45778b691112309a19fc7fd17d10aa63fe8b8a84e741f408ec7550c1627ba046cb5715c22fdc25282670e3a083c19f407d81960234154827300fa30745ff8bb7185e18b446688e5216a04742ef8b80823b2edc31688cd11ca42d446f88cf11c223e40b1854d0e5610cc9ef8c4f0f2a240c5a0830d05e22adc13083b10ea20474626871b110e2424356909717b504767d0811d22010bc613582f32782441410583ad189901f603e82f086771244336854d202e16043e188e10166097447c83b305cd01f628f8637218a01f42b088cc80fb058c39583d9082e469c343917f00fa46fc5484273811a09cc3f9851284e709cc3f986d50d4e3dcc40589190ffa198c55a42a985520ebc15480cb011a15545838c1d17fe30bc19d88e5216a) (ReplayFast.packedGroup 6 0xe9480f85371fea2fb20e4d0a9000a006404080cb08aa04341f980990ffa2dfc55a84191f7230b430081c912561bb462281e510be41a456684ab189507263fe8ab5013221cc91781e520d1043691188810e521f3c13783fd24461c2482e865281732bcc20c8b6c816b22ec47a4081816a032c00c80050172020418a84290db605a4432872908561154777910704b2069437984e9102a40e4207829b1e324cfc29b81ab0cce174c2ea8a6a8103023431b9093073a1ca408680810fee0bb45818c2b07d61c8420e854d0c5e3ce43f28cef081e24d482e905711662b9205cc0b5019600640028099183a27f405c8429062a219c36d8c2f02c205a42a687290856020439c873f160e1ab412c81a50de6138440a903917b6103c14d91d71e32254c4708c4d041623e41bd40b99682313c3bd8795072a27f404c839d17023ee48958c2f0a9a1ca40408b07017231340f281c90e12401477782f90d7a29ac21285d50ccd079639487072226185c82e881f247d07265ed8b4107d6103c55b8b130d11043622a81c8816b006400287f301321ca422a80810392089430087fd18362cfc1398b050a9a02d45bf8429062a10ac36d8eef220e058412c810d034a13845ec40b58f821e8c05c8c4b10be186c622408188aa0e3c1d28081016900fe01f8b0b07222caa0e4c59d081e0b12046c79b0119069629a8ffd15ed044e3cf8795189504362418f56817319b4180820f070e10642a040b5885a408482483a5081e0bd47d4914e81371ca488988e920ba207a040cc35203d00ee33f80048037306459e8bfb160631245be909303c90066002867f000a1f3c1c4801900760e3c2168081183a2ffc4fe854d09be18b404d830f22e245dc80783d3156e05840b685e511c223cc47c872b00362f6c3279097005e1ab44438c4d0d76491462780b5188d006e3958c1d0a9a2ffc31684df0bca239442688e110e622f446f832113f627dc3e285ff013a1c0445c91af0cee0cec0d2853d0392313442f801b188e2e04627866b0ef211dc3d1891106160c24089882f1066200c84f826303ce0a2a04dcbff183a10b426d835b16820fac316854d04ea1f3c5ed85ff1166238447288f9109a026c55b840f25e602744bb81611afa11340d1409ba7820bcc8608a3105e222ac14689a5270e4092040c0190c6e00ec002838900320204395830f201e058421685d9218a09d43e7854d0c1a137c38f85e511c2202c1d7893b0766006c04d40b583c61bec3bc867c8137223c211408180320e242ec90c5000a00ec21680810cc609f454b840f020e1bdc4bb8b6301362f02040c42d04ea153405a85ff0102137c331840f25e6041c37b816116a217947e8888e8103153404040b58f361534216827509b61f142ec80810f66237c331840f25e6041c8a786f702da0bfc05c80b50c06224458840b98e0611ac279908a816b22445bb4081885a136c3e78b2107d602042078a91020e1bdc4bb8b59177a026e20d936a8103494c9e0830505e643045188bbd04161ab445589a5116640944708835279100ee00c83890f8a0014065803b010230745ff89fd160e153426f862d01361ecc45985e5051217d45ed8161031602d419f8ab717020bac20c8c4f0722118c451887d250a11bc7da409b97fe2c1c31684df0a9a1f142ec88e111f2026c55b8057250a2f6c623885f189a4a3c443409b91c223e44798b0713fa2ffc04c826f22ee0ff444a92230e1210a4623816d17021ac462687251ffa313c1d5870917b648c49e383188103026c31b87310bb243142ff80b90c1a137c3cd854d0f8a4fd449c893510e6415c2f2818903162b9408182eb250a0a143fb81e30102310a081c7f7156502e62fa80b5a2ee27bc911409ba75e1764862809b17c62bac20e80b5152e02e438086fb044e2f04608854b0f16217c30b8489116e0c6c3d840b5883a137c9118161044e17843a6823a813715343cd8102807700641c487c5000a032c01d8c1d16822ffc58384df0e46026c2fa85ff17b60fac05a8ab7081e097c175825d050e2e0462383870602217c1c98c4c816b307431684df160e27f413783ab189a1e7c2488c4f072a02d481381e5170102d62a681610cbe17942dc915081372ffc391862d09be15343e287b311c2230447c809b156e015c9428c4710be313428280b48137026c5ff89fd0756313c2828c4c81372ffc3d988df0c5a15345a087c5189e0e5404d8b81073a33b42f8409b872a1c2413783eb17fe1ecc472884d11c223e4479880b11be153404c87c50bb21f3c715902702c2026c6238505189a1aec154409b91061dec086879517b61c2413788eb17fe1c8c4fd89f701321f3c37c8819273e180c1348265189a1c941548ffd0d5a13cc3df867d08ca16f42df81e90646201404d81a48077006401d8636844f4d643c88c188173097c26f87c501721d343a7839f276502e626f87c5202e4d64470874b1fb900ee00c8389000a032c11387310bb243141d6841d081e17fc2ec854d0c1a2b9426f93b1126a415c2f2828902c206240c5907908460b8c1d980b90e4a00ec2b790972472096421283711aad0eb62ec90c50c1a09bc1d685ff0bb21834572842305c60ecc1d580b98fee02e21d9c7f718910eae392803b0ade0be4535842507550eb626f879b0a9a409c0b088dc8477202c49d93f4844f1e6c1c4854d0032))) (q (q (ReplayFast.packedGroup 6 0x7644fc411d84aa0802088c4170239025611080950abd02de1f580b681ab3aa40c68d7a814719c41b580a301aa21c42cd81de81ff27242ba85b080ff3a94700818d1aed01ce262881680af0f6422c401b80e61dd200ccf371cca06146fd400d80ae003400c863d0c96001400d8269073a073405b8409043d006e848876320fa1c9c31d924922ce192c0d685f3244e1b8413981e910021ffc00d401980ae006407f8019001a015c3259167249241f4382843127aa42c41e98801164a2c3c58b82911575006602b82a900fe00640e6800d00ae1ffc5938b2d0c4205d405b8eb080ff044416283d300fd0b16088800d00ae05d405b807e855319fc2044111803218ec02c811100ad0a26183828885173da42cb8e4084fb4b2c6d2425d9ce6382c0c08d82844f2a9c58f41ef81d20d9428841d797ba041c2218be481030604704400d801a42c402b864b03de00341f58019039a075c83e86510101075e0d6907c81030e7474d80810c22075a0f7c00d00ae07bc4f389e083df015c143827d039a192c12e800d07d63ac474d81750a6620043ff863f212607bc113428793ce001213ec057001a18ec02c8111a5661c1c393811104e7054c811873e822342443b1875722ce044212ec0570c960e7210fce9b0ffe424a088c58b097a4f9a084c1532299041e6fb8d6b0302397a006c057020e003407fc0f3000a10c442787ec801b015c00681070c7a09a2006c8010c76041c02b87cb0e0a1c9c325839d043e3f14995916724921d5c3b287630ec2104421893730fb210142fa91251116089c00692b3035a06cc0d881d509da01dc03a806102a608bc45681090a721214088802e801b015c2189167039a1f2c75486431d4a15d42b8828301fe0032113c3eb070e020401f828b168d00367548d550506377c74f8e2103d606e45d18d9f001a3a8210fc0570c960e7440081cd0c76459c10f8227256608d47a886431e9d08d632286551ea5089e75482238c8a3a8a10fc387007e2d3c5ab8b7b096202020f4d24922ce192c3828727212241f439f87570eca1d8c0d681b101d63f943ec85f30212075425d86f309de13c4030895e83af0e7475882271d35041e1f580570032073440087ff00fe192c8b39249003618f4204864b26564f3c1ce9093035a3a6a03fc0190ffe200431d80570c3e01fc0838c190c76187c9d581d7086210247b641d7a16e30ac5fd8bd709623122083c7df073a424c6158c190c423d5205cd25102b20e6a040c387072a2d8202bc057010218ec61f40b787b20fcc58c405782061fe414387f9114e0fac0eb87f9039a041c10f8cd50c3a02dc02b86210589015e4008c2d17b22c1455a854d00ad02de38287c9080207a413790f5073a3a6c79c86b70c42271405c80b7035a3cc210fcaa103ad079e02f82348227060470b410787d6075c3fc80990e0a1f241c7842d04ea422c13984d7091642c413e821f19aa1e14083825d074a21e4967822104460d6408987b102c226e42b5868d1352079c15482c5900230b212ec6b7100230b45ec8bfd04ba2ad2083c0992116122c13a8107259243d41ce88790d6e3ce215bd23920450aa60e6854d0c421f142ee91af11be0fdc54141e797922a3c5a98bd30f8a15343c0874283af1fe414387f9114e1fe415483eb04d242c43fc81e71002075a0f3c7f904d20fac400866303cd0aa64008bb485170c0c48542898a9a15ea143c801167d0a065da8415160909f63958705080225a2139c1710d4509a6309826585021f6a12fd0b90bd9097629d8912847710c495a87652669089e310803e83cf30b42fd81e6819f18ec06741e7985a2ed40f38ab4843f18142fd8bc883d310a451a41e7860609840b183b1217232b20f2c5930b3238f20d2c6070bf630ba0cac1a503ca06540bf8d4483cb398c0bd8d6e834b393474b81891aa504368f6810d032a05fc6a3410d821a393a095c12b034a06440bf8dcc834b4994701412b9c9e3a9c0c28dde821b06246aa403d8e02097c01e410381964a6c00cc08d0032026e4428004811b032c00c80050102026c046842909f645dc89581e9039204ac0d2810d223e040c398841d0a3e2b9412f809d0e0213749178c5b252d04368958ab7185e31345ed8b0709ba04320d2c45510ca1f3c0d2410d8e0219b412f871d0079023606580050032020404d8455021a072409581e509f6087c04681e715d62b1c53a8ad915e2106c04e862f1b0d087e5c08ab7189e2f6c1c8809d03f2079c58341f9856e0bac20c8d6d268235ca0f2c455021a04ac21681e50e623ee4046412b8c2e4032046c08d02061fdc5728c19025630aa0f2c42d08aa04340e4809917022c1c55b8c4f07220bac7dc8c2f03f248e48a1821f03ca2f6a10fc2eb07de10442ff922f013a21cc6b88d7911460ee423181c7138215d433341f98e520c3c883856f0dc612545ed81b30372027416083cf066e35a204dc7f3013507a63e781e883931ca440f91131625026e0028019039221943e784550136069613a838f018e0e94110849510f1026e00c80cb000a02040e4842922ee13ec43287cf07e61ff411281a5156a2c14622860103d21bfc12f866b0dda026c566892b114a41a20f4c455043e07e447384250cca159433341c98fe607220d2c7290cde4bfc381885f0d861b0488381a5247224cc4cd41c9803200140e481e7818e) (ReplayFast.packedGroup 6 0x7e00084f101d613240e881c7001a18ec94c85910216426c805811b0eca1e3c3d785c90eaa007c07785af091a4f142fa857f0046035c1e98409081e0c7407d900f04fe0a8c25a84cf093a124420887390e2e041c036814315ea39ac7a78f471b5e35dc27e8525104d050e7198e311a76366c29290d480db1a047a9806d1c6d041e87a803f0326064426f87e526b224e449a87471182415c40488470a5214ac31a81a70106475428087d32125035e26484f103a2046c00f800d0b92426c3d5900b000203ac06b8463020e01e412c86e31dde0eca06bc4f10afe132400685c90b5e074408d80ef003e402c3aa909b0f5e1eac31d92990002164405b8143093a109453b825908760c0406b81d7088e107c79a87b71e75075e7378e3905963d6a0a1d00b0b220ecc25a80d70326399479a82cb1c5d035e7b48af51c8101a617d8c068003003426493c500021024207826f001a132427881d303a2197406b80690352050a034c0d709e2132432e80010812103c137800d03a607440eb81b10db601a480941d781ae13c4264865d00021024207826f001a074c0e881438b5e01a638480690e81035e000840903ae05a40b884f1271a142c00684c90cba06a42d7804f1102119c2fa81d10046103c153803309ea074c28681ab035a0ab473090650c7616443a091070e4a12142678783095a0104134823308ca050c22580d683af1324278865d001a000420481d703621b6c809804b025a0e343b7840f06b211b40e88023055a441c392821282873cf46fe8f071e7e037c0a1807284d3064c5f741d7801a132427881d10046000420782ad220e4ef206bcf091e160e4c1984001899213c40e9800d000204c44e481a9035e06c4958846b01ae00640eb83f703d209a423b41e99c0e39bc0c28f5c81af13c400081a9036211ac4e481e901ad09a60a283cc83d3132427881d30002012c0e88741178e185c3a0933323e6009466d836c828b09bc8b940238236185c01193328003000426484f1001a4f1432e848f020e06b40b692c907921d9419d41078b5e013c1fc4001864610ac26484f1001a00040d681ab278a4a640e981d10cba16bc0a2874117c2133c48d81e9083e04443fe913a80030c8c21584f1001a132400080d7820e2f72000c5c90cbe17242d781d102360004077909b0f56215494c81d30c7616442bf932d0e82133c48d882d0f060ecc0188233203e10ec15580d71cca38bc79a82411e65035e21d84771afa38e47ac80d7027609a41d04323899213c40e981d1001a0c8c00693c509910c8e277865d0b5e1d04247848b105a1e0c26789270d7e0c8a0cfc00d203a067c4ab44f1801a12ac26444ef903e22ac929913f1035041e22e810689d30c0c87a86250c5600fc7d6819089b722ac89f8c590e7d132600684c3a53230fa235c0b723f20a42155c46b055638e41a98ef088fb03543f1847c8983154c19391950b5d12f6315862517d112c62a985af072e22b2109c75d0aa6084c80942318ce21eac084422f845e08c403a895088db0ab498c836508da00ba178ca7f150e29cc0338aac81471c143e487ab0e4a0bc405144ab8b92199a248c11b0b96008c2d7849d019112161fb8484891f1b8c87c448b8e52125439f4489985a188c5fe44858e7e1d0439293928907168c2cf447982f63642231c2c907f34a0c1fc40e981d2118a07fc55301fd11de08890f4833311dc0c381991b9911de69881831a8d11ae1558351069e3892231c1ef23751186202873d087511661ce832b07ea043222ac5530b1910ae05b829104de4df2211ca3b135a2bb43188afa88430c9c8c644158e622c1a1fcc5b1064e1dc441543f7a18245cc85f43f5807e43d4312830394b205ca17cc20d271a22ac043870503d60c0c17c872d0e560eb21eec9c90aea06f40df85af099e40cc840875f0f5644c425686f5004e00ac16a8e6701910ece4e48575258e45642d743af9d4a39ac0bc8e00875b46d47fe843a81ab035470243ab84ba064c5ee41df8572077a0f4cf3103d23c4a1cfcfab10862f321cdcef11e260aec6d943958f5e0f721c9c149027a38a21c4d2ab27c50dee2d785b10f5612b21b8c7cf26890dae3d78e6124e906360c68d5086cb0a6415686f4822b4b0408a83cd094611e21adc02f0abe3dda19fc455148a14da19dc5af009e2092184c4a3018a0b4c1368308864f1d5c3ad85b0810336040408e70864b3cdc70181831cd90c8e01384ac814b145440980a4844f24a40c9819ba27a066c0c481851a61066e6a3819b1b99050613581410561067e0958193844e00fa092c1250326067c387431b9ca606146f143198b4613e2113c1910c6243d20c8c227154e26aa0bfc319032205fc6e943199c2205e473f430383860704096927886030c0c1808f9309863e1a097c553025e426a0c6c18d1a5a05ec6e4418d831a05e46a14303898a0c0a0a3ce6913423a8a0a0d1b90d3a081209fc13f028e0502185c07101910c262af883111de00ba154c02d005212b403b811a828b1ebc15441419d4a05040a28de6860712fc2638f8c860313042648f8a85f307ac2f3843b140d0bc63388a4685c710ec0e242c59d5a39bc0bc8e06857b206c9e5405d838a04b402e802e855304c490490468523118453d4269898a12fc7b0421f864e37b41928dfc83d336cc71c80091de1077e15e8da082eb)) (q (ReplayFast.packedGroup 6 0x4cb2034c001001a1c1400e85cd0b9645a409f803f00ba433c0418729080a08348928069002a1cec12a89a5075a028a00ec13f00020034382805d219e020c01f90b1003a10041dc819101ae01fc23e80d50c86041a00ed1692162154c39487c9080a0834892938f025a03e42d7815f115a12c424e801d0d8607f202ec00d0002017401f81ad256206ac03792bb091e2f843a0932d22d222bc356814710021fe42448bee80df0034000805d007e06a4805812a80bb00fc000800d0e0a04fc02e916720b64ac483286e5036e01bc9b887d703d60c9c26683c480df1e9c3ea87c90aa645a418f405d827e000401f805d2586003438290b122d2172c2e6806f08020ee41df9007219603ec0698a770e5603b439c40fb81ae073411180d480df10140f5820d0e5a01bc01140a381ae03ea037c7c9080a28c4035405d801a000401f8705027e203c037805d0aa642c48b482b5115a028c200816d077248ac845865901a70c0c06a847d08462dcc5528add03f1028e000800d007e1c1409f880f00de154c45682b522d242c43ea87c9080a07ac051872d0d2228c42d7843b036a04ba037c9c91ff203fc2d7916900ee01bc3b087ab095a44c401381eb2116032452b405d8faa42c48b4900723b20be201fc001001a00fc02e8705027e034c08dd2bb14664462069c11d01a6046c202411d825206bc811848a8237441c15b842d1f99034e39482730106433c0f387c9041a215c89281d5025216bc184814508760bcc39e405d801a4a6400680010e0a00fc08d813f03ce006c02c87c90f0a1f5c0698141257644642b8873f01c64c9410887412162272c392872b0d5a1a3402e8405023a076c1ac83190362035c4b6896f096e050c0a3c1730fee25ea0a1c7f910022ff429d8ada80bb1cfc392932d0f92215c0fb848308c211cc02e40d3801a0004382803f027e006c3e487d70282034c2028143025206c4811848f265a0f44457821281a70034000803f0e0a046c09f8857028604a40d881af20464cb47d580d28287000400687c9007e006c38287d7028204ae2d790810ec61eac34888ac8237079c00d805924824c1409483270b5e1c143ec814301ce046c202930b015a10b401382b7003d046e3e4820d10ae0a841b784db0e560b8a01fc0010f92003401f90cf1f5a1c140418459023604ac14183f5157d04ae4e480ff0aea06fc0de87610b5e487c1db82d28237000400685310fb21d5c07f40838e521f240e4820d224a46ec89f81ef052500fe006811b139200fc041811b139200043e4800d0256168409f8705028e101440f90650382067c1da87d50ee61b944c18210828f04fc000800d2532069a09fd3c3000104ae041811b139200043e4800d027e04ac202881f20ca07040cf83b50faa154c15a8772825704fc08d89c90002051c3ea812b0c9a0c0a0a3c00d00021c4c09f82a110ae020c08d87c9028e16a4339801e828f003404185530b5904fe000800d0106046c4e487851fbe43842a988ad072e16b2041c11b1392000400685910eae1d943d385a7037204fc38287d9034e101440f83890cb2403c1818147075e4c4c26285c111ae22d42a484f522f2020a0d3c70510ae0a8484a82bc8237000400681a70236015401fc283157e13a49bc803e80ab1f242a980ff0b62015439b87da8237003400081a70eae1e9c3d587050fae06e42ba811b0b5d06e63d3828309d22afa08dc6910e0a1f5c3ec81bd037e0aa40dc840520f610b40eb923901ca4fa408d41d78e82007c26786c5004e0c2a0dcc705037a06fc42b843b05b60f7418241a7837a06fc28189f3057a22ac7e1871109b5064e30c93c4832345a42a987c913924b0c7fc80f9276e16bc2d8807500c2128c3b2876103224fac0e1938302ee00bc297852d045e09e437a81e10e1608220c8c1b9032212549ea4191877210120a2d2c1038a0c242d741438f4e459c2ae414184620eca01fc03f0606188c0c8412f924243040358022822b4304247932d115e0e52035c8010ff20a0459f83eb00d5041e56e93d71ae503ee01188010ff207345bf8bb508263a7206bc3030ff243d2069c3d3080a008c0a08801083e01aa059c42d00d9020e041817306061fdc8588afb17ea30945528bd10e461f1426f82eb199e00f2041c8010ff2073487a8b05156a0bac748406d84ea42fa035c8010ff22ff45828b3f176a30b412f890c8047315c0b9401f8e821cfc2678725095900663d781311fbe1c143a0873f0fb21d6c3ae90d3049e42644e585b28003003400c90650992007c4e48129025a04c4025800109e206a40d781b109f61b6c1ac8023081e0b641dd806b044e1974809831d0936133c5f6805c80d7446c19f40238032007c27881b109f606bc0d4800101d6003483289c90262045423583cd028a0eaa00cc00d003e13c40d892b1035202dc20489c90262006412e8bdd00462f9200cc00d003e13c40d892b1035e06a400080eb016e102426489c90262012c2c8839f00d600640f490f5007e435c3f186011ed901ae075863b0cba01b47328f391e663cc46d480d301061494035406da1ea0bb415a8617016645e40c9829d11a9008e3f190f4803f132400685c9003d00661928019031606746e6401f8046007c210800c8047007c00084f10992003432e85af009e008c24e842504b24ed497f8397025d008e00684c9277a) (q (ReplayFast.packedGroup 6 0x433c57442b185d6079422b8439110a0ba413382b10ffa2b3a158c59121fe1ff485a8ad7125e0ac45778905275a2bf2158cfb90ffe032a0f2c4390562221413382b505d62b4456c90ff113a202c8678aeb057a2bc49e78fb9200e06b40f2840b019607347d342bd910a2b443a992a4856b115c21c82b1110a099c5448a7515660e4418b9167155d0ac617487330e0a1cfa133d2492746099c0f1d11309c21ccc3e593b50fda44fc867825923fe078c47442678fbe1ccc84887570f4e0ac49b993630fda104421883d3176218640658801168e2b145b08b4f16d2287c13385c6856342443d382b10fbe22145be8801000a2882158c7ff0ffa1f7c84887a70136287a096c78d06ce04b2136c71504da04ba156c9bf0af902de2ed82ad016e28aa156c3db07da02dc50942a98002285a153c5af064e154c9df9162854b0bac79242a38ff23c120e5c0cb2532072a14ac39d1e85051e0a385b485271d5c2c2423984720d4c1d0428f82724862120c5950c820902146c32100010a2e002808d27220002143c8ab0286207a13ec25b0f0501160228db11ea2148c7a64045808a36ac2908dac808b1494022427b8bae1932138c15922ad09be000863b0cba16bc002828723ca02320f7c28703f903a67238f5106a63bfa05dc0e903de02ea06bc0d7104509a6025912884cb1c8c3e3903a84bf07040de8131087507f60fe808c84bb06b4911425582a62f1200bc01707e108d65f28111a4be0442118c001000a0c34993422f8c7600120fec00102ca0012088c11103f9089e1388b3a819306f40df84390191088e4ca82fc8423001c07f420d8f1a3c5a09ec709027908263818bc70e7100be40a9071005d07f6564841315a5005e1e991c1002d015e1e991c100ad079650787fd1419047e08f8a4c816b127c0f2828a8007000c05a40d38006034a0fcc00306d507de001831883df000c0f740e9800603a20f6c00306c90426001810883c7000c38641e180062d7a0efc0030e6d07760018b7483b7000c4d341d7800646ea0e7c00305290726001938e8373000c24941b780060a3a0dac00306c1069e001838a833f000c1b44199800612ca0c9c0031fc106460018a30811f000c047416f800612620b5c00306b9057e00182e482ab000c169414980060d7a0a3c0030b550516001902c8287000c92341418006406a09fc00318bd04f60018ffc825f000c37a412d80061dca095c7fd01d9047e3fe8a4a82371b8c3748738817b02742c4407f94da47ac638406f80de01fc7b540b18fee3132039c14900e50096058917900e20092057cf590a4a36ca012c8ab015e02c41028025017902ee1529178813318fc51e4053826229f200bc05712fd003e09e811e800741bc029876703da000c00787610dca1b743ac87e70235000e84e8017001e073c84e8017025a3f5409f812f001e345c0b986e50ec21f9c04c800308ea19bc05d812b02a904fe84e8407099e1d84097876d0b5a01dc00790231282032a097c575002d04ae3248c6681771b943b087e70132000c3378d1d197a19e40aa4017a13a41bc4a182b4801f003c84e894320dd003e30c8667001e04fc15a81a90175003e37286670ec21f9c31d812b027e053400782b5002e2724042909d07c2450c42a812e827f1db43b085b10dca1f9c31d812f811a1b943b087e7025d04ae30b812a825f47ac04c412d84ae3c9a095c6e50dba270c39f4129944e0f6c532411d84aa0d0a03ec3e300f9046e3ec8c3e822b280c6578c8b03163292089c3a308a5041e4fe87f513e1041603d93a904590356186901501aa0de207fc72700d103ee20589bd061e403c13d40ed96fe104c5da40d7a3de28ba06ac7ad257e0d1a069c78d0eca0c3493d40c182f6359a05fcd9102263a0a05ac76b020a4e3a051c38306f9020e9ce937280ff01bc3dd8f3a80df1ee43db8f3480d711e476040698e82498c39f405d936634cc0c48dce80ab06645ee400d83be09f2000c001001a07cc5588740801b00340008851073900fe09887af1cc22e442f3833a80471ebc84d40198b9e16ba000c00d0002064c00c401d8e5629dc39f4019801a007400087c90e0a0064394808300461ebc098855b1f5a13ac81a8a5d02d605bc251884306b621ac37a81dd21a5008e73087af02621f242a9878527aa4c1c52e84050946083443f9275018a13b200cc00d003a192c00087051cc204c4011803f2576490488c805900321cfc24780e322d2101439582b1022a078c02a81730fee0f5201fc00122d200fa02ac00d003a192c730843300d500fe011800d003a192c00087051cc21ebc2a990b10f0a4f542e585cd04ca29741e98405017e29ac2b885f514be01ac211817317be1fdc5d483d517ea2f446128b37179e47840f184df0ef6226c8c182e10d6a1be46194023801a000400e87af02620154095401d803a017408d8001001a1c1401f801d03520c9c3eb85f500ba16bc254848d0356433c88980830e524f5480581ad0f92154c15a88ad0b6211d43c7802308020dc426b848b0e720adc35683a5041601a40b987f717a230e45528add0e02141c05a869680d3035c40087f9046a2f6455a809d1ae9008e202828d00460f4c06b88010ff22ed45828b7f062e312a00ec13f003a0174006872900021c1401f87c90f0a172c2e6806907720ef4865888106e20c64060807b2692) (ReplayFast.packedGroup 6 0xd5473682f31cb501ae21f84431ce20cdc7364029817e061c0928029006f0cdc0004029830e00dc03580290376232c0b38241065500de05f8187161204940ef8195006e05ec2d180f3065500de0c380bf005206ec0b3810d006e16641954037919604942bc8317097e00dc09d80f5008603746ad84f701b208e4060832b01e20b0a06ec4bf006e04ec07a8043024a037448a8239107a0304078805a81e70264079417b9d7205ec6c5419f809607f20cac665030f06cc0144165939205140cf8377026503c611f824303de03c40ca40fd8ebe1da42d840298002059405f8d8502f63acc0d78e43030e3d7419983371e8203f41a683531dea02fc67f815301c60c64811824b059a18ec0148fe50042026a07ec165017e36140bd8eb3035e390c0c38f5d066e3d0419e8edd047e0c8407a80fd0f761ee47bc8f7f04ce0c6622e8f2281830304747416582ca000218bceb702f636220b2c165024a02fc19b8447021907be745817b1ac5059e69f817b1c45059605f80e302a600040ea863b01364ac40b387e310aa038c0a981d50c76026c0009207035e05940cdc15301c607540d78359022206062e480c7054d059e6ca81871eda0cdc2238f5482cb111c220844b02ce0cdc71a8f0d0496268c5b68b7f02c61ff45a581651701059e79b91431e39053679784431ea9026e000809b2336001204dc001000a07f40b39223013603ea05fc547017e06cc57f40bf8a8e038c05f818103aa18ec0f784470896380c0a6850e830306042a340bf8a8e02fc0c0c159088e066a05fc0bf0302151c07181d50c7607bc223844b033635bc0a6c0630b9e197a05fc5471a9a375c0a6863b035e387c18b80bf0b9207ba0a6c14d13a2151a0a6cdd71a9a151c0a6815b1c3e02fc18bc10b012e000449483210b2a035a179d2590ff50b8612d918a856703d402180dd24e500267808dc11c923cb40048f52828b169c0a241bd84b206f20c7c2f302fa063c6e840a785c209ac38a82b3055e029c0fd803a86170a8c1f2411f823e292c94d880114910c261ff9170844f120411343058e521c1c856913e860706cc32642ad937e0ab494a902e86030c045658801159d0c06567929b0ffa2b4217dc9c921350be64ad90a706350bce72981831bc50bc603d81e0843b0e640fd800a83c31ebc0f041438e4a1afc10e919e825b017c0a14015802a04b2113c015044d00be00a802e84130054104401d802a0072082c0150209025600a8094814b005405242ef802a1092176c015178d0bae00a8bba85cb005453b42e3802a29aa170c01505dd0b6e00a895284d300544ef421b802a086a133c0150b6d085600a8214841f00542284207802a121a0f3c015108106f600a90a0820f005441c407b802a157a032c01508e1018e00a881c80c3005440a405f802a204a026c015100d012600a9010807701ec00ac03b04ce005201dc207009218ec94c803a809710c4002404985b6005602f801513a6041c103801500be274c0e681e7009a01240258b330e4e4cec4cc8b6f04d2083c1718e8c80bf017c31d8015040e001494c82e080bf005433f82e0802b005430982070002013e3c69372802b081c000878d26e6017c030806305ca019400a80490096013c0de42e98e4e04ba027c20700c2017c027804b04de0752172c20723920002171c9d3136e16ec4f84239827608e2107c96313d2083c4c342678fa21fcc13342e193e21fdc4fe4107a1c6041a16dc7fd0ffe05ca133c9f50ffa27f2103c20704ce4f0c4a7420785b60b8421b820685c30b844a383d304ce253c030805f00c601944a282e3127e100c1978387040e0b6c599843912960c5c95242e3928a0b844a382db21fe226c43e8207166610e44a5846f25490b8616d8431040d0b6e83e820684cf1ff44a6423b8c46405a094c7a111b102de3f9906880cf492411d888504ce02dc1658067254a299c26a8a2880cf1ccc13381e50476221492480b70596433c04d80670ffe2c0a033c0670ffe3122033c0670ffe2eca033c067094a0ba444d85a508fd02de86780b71002026a05bc7df04ce08ec44292490e661fb43f3876503ca433c0f187cb07224a9420882e1254a02dc1e98357060e0b6c8a581290c4e0f6c53442db8e1222a492c820d231615f40ff8667263e032c39d864d036e13ac30f40b780024a9415a82db016e0b863fe8a69062e28aa16dc2cb05c108ee0f2826726c608ec3c3916724920f4c00092a5056a0b6c170ca67062e28a216dc1e50f0e000416cc80105a74a6c0e542cb93620fcc1ec8bb2856b0e441c382a883cb07940f1d16703c5079615a924903ca0f4c9b141e583ca433c15a82670e664a6c8b387ed08621a0c1a5800510022a1c5c28247159d07960f282670fbe0e9c7e287a505963e641789037113621cc169923b15ae019c5ea42cba19e0ad494d88010136072a15ad0cf056a22140f282672492459c165920f05b21ffc581806718910b668b3826701360b4e952806714cd0b2e3fe826703ca0ad4924916707220b2c400809b14d2019c95242cb87b60f5c53a8c7d155d0af628d82aa856b0ad43fe82b5219e22143ff809b14510ad64428b871512099c442916724921a0c568871d065a28aa158c9bf042e0bf20f2d32b110a099c21c845703ca0ac415a87fd14e613548b38aac856b1ff454342b183ca10e417582b10ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x22c206ad009048a094c2be40d38cce196406540c982b20e748c59143061e0934807842d03560812063d2a5018e106451140c7883a4a92060c2e3200902fe0008080808f035c1468046816f14942908db4809b01341128c2e8163120430b858c814f1c1c28b40a58f960ba2043d00b01f204049c6808722ee0482050c0b70141026e171847e811704c4950800080cf3f143d2806681030aa43fe82d9143101ae0d5800a80bb1e340a48bc480b7188414440519dee3c9415d8db8809b1fcc28f4049831e0b12021d299019500ce00589808053076c0eb401183da0042011c0b118910066133865e802b087c47f400f80ba0202005c029103e003c1508019035e008c0058caf08923362005c0230052006440f800f0002002c8bb878d01c200cc00a809b0c760124021898b04ed012640f81af0702264406981510c99010e31d81af029e496413d40158052003c00080190016008c019808511561e3422a918d0aa612042d380148067207c00091770f1a021407088ab01ee0ccc01981310aa605140d3820705d6044410c8f148067000419980f7103e06bc07088ab013619340b285791e2a0292011c0290032207c0078001035e002c15082f9066e111200cc029001603840df8023006639e47218f7d0086026c31d801880873df472180c701b2006600c8f74806b3c841784033805203840428001001606fc007881f05420e048bb88ab0bde008c06380330c76036404d4033a48207549288153132230043b282dd067601440a64023801606fc014881f001e00048bb838111561c54070881b004600cc0ea925100b2054c4c880d50eca4c0c0884033837e000431d81d12146026c7e08111061a4a8483083990ff6263426885ae8047002c014881f001e0a644558cff02d5006692082411ef1003e0078029103e002c8fc8023003200d401987cb022233fa01ac02900460064394881a806722ac40d84e1103e000438a808501c209b401a863b2146450404d8469005e045c019403583aa49440a9801080331cac01488ab0bde207c0008381001e002c8fc80e1035e00d437787cb192e33fc67c8d1b00320ea49ef81d106ea230a01ac81f11561c54000803504d61e3404280e1050e04b427183130066054c0a081d5014e18ec03c809b0f5608b4106829d05bd00ce000831304d240240fd918a8033000438a81d5014e18ec7ff80190135008e0118001001e00a440f800b23f23acc01984e6804700040078029103e002c8fc81c709ce008c019c033037d00d67d782cd1e2900ce40f80e1115604cc0a585530066029c40d8fc1022100ce03c85cb040d008e73c817d1eb9003e005802901c2003c0118131039a026a007c00b005203840198e57035e003a019c029103e002c8fc80e1004606bc75984e71d5e27241d481310702022c0cb898b01364f7c31d88c2804700a400580e1037e003e000800f03aa494412a400f8c76008c04d400b8052207c455808501c2002c00081b30376488c02680bf0086206c21d80331d8a388c00784e700d6087418684e10e2a498495185831ffe01241bf400f81ea0d3445584e1103e1c54070885d05320a840ed8e8b02aa3a5c8ae8ebd006a08f475c80df0b32003c25c8ec10742134409a813b132e0e6475340338052002c00088ab01c202140d9881f070206ec0269223008610ec186881b09c202fc38a817900b6076c8ae8033019203041b9816e819326441b18df2806700a4021881b103e22ac38a80bf00b6138407081db22ba0a640aa82a110ba002c0bc8085036600040dd804d244610ec1a6820b018200cc213817f0f2e371411b84b902720aca060c001066e08c42bc830280b7002c0be80291156038404281b3103e00040dd804d2446010c21d834d017e0c8413f84e700b60a3c41f886100d63bcc4498ed906720a74060406b903e087440d878d11561c54070837306c601ac0ba81230456050414b8106808700a4455800b0366207c000871505a20b5402182af09ce0ce4227817d01833c7422d8f3680b738fc0be8e22808700a400581b3115606ec05f850905a20b5c000881f04fe2174021805b1c4638b40bc8dc508b60cdc71a405b80020c8402d8e971d6e3af474584bf01be15dc09d81371d4e0cdc6f4405b80020c844ff813900b63b3c7958a391e51016e0bc80010642016c4498df1066e116c76a405b90b220dc48a8591039a067a021cec91dc6389c7478ef91e063bf411e80db008604e402d8647107a067c2c88914817f00a40d9881f000204544b58caf05420cdc66c845b19d5002e014808501c222ac0d981bb001601360f180c88017002c0148c970366395c0dd8e1f0272010c742881f0002488c455843b1f860b5c2848e6313fe396c78a8e7d014a3a0411b80ef0c8e016c0cf883d0ae5002e0148c970366395c000878d103e02140058e6d02920d8c78a804c80170e1422d8e63053a0a84005406b915610cc40d84e10e520772014c0bf005200040358e57024a0cdc22f8e6c80d702fc071815303aa02fc01481af0366038c0008d4d0c76026c0358e6301823f0406c40c181ba038c64b81af036639e42a981e10182387c021819b0222466c1ff9223066e0bf407d8e6d0e5208cc12c80c5005e04ec7408e8701de49ac263926881bb06bc0c040d98b920a9a035c0bf005206cc73c806b0001030670f815306a2) (ReplayFast.packedGroup 6 0xc3c00380d712c9045e14d8346822b134c762865b1f2903de31d800101ee0232089ce610119019608987fd022a192c924867f00ca29cc8b38a8709aa2ab208ac7fd0fe62ad2089c3f300fe19fc1f98067822e056403f9299023e019c089907d086e10e408e9167254a222408a415980fe045c848907d0ffa0f6c3d287a914ce287c26a8439254900663058018822f28a43fe811682af4e1403f415593ca01fc4f2828b0c7600d200cc01922650546247906b0235053e9c98fe522d905361898344829709748bb409f844a027a0a4d2b1006903d694c8034802f005c07a4145802e0fa2050c0170141050600b82ca80ff005c03f40fb802e03ea09ec017052104ee00b8414811b005c0464139802e069209bc01721bd04d600b913a8267005c4de4131802e0fc2096c01725e5049600b912a8247005c2054121802e2eca08ec0171441045e00b8a2a822b005c5344113802e290a084c01714e1041e00b8b8081df005c5be40ed802e313a067c017176d02e600b8c4c8167005c5ff40a9802e2f6a052c017156d027e00b8c2e812f005c2074095802e187a047c0170956187a044c01701520a8404489bc8107123c0449346809b005c0264065802e2a043fe8a7e80b745dc91183fd035a001a02bc01721ae2a2a029c017019e027c2fc8a4c809f005c30640438b9e127467381af0b5d00d661f8017806a4a6c00b88010085005e94d82a3009e4a6c065929b02262a9401a8117166e1c1400b87c903722dcc4508961081a187461c8bd1048e0c2457d404f900200d600b91690bee0294616808323922ed40b1929b02e6016c3e480b9006a02cc08e81b916fd00d605c805b0bee020c8e480a5176a098400b9169185a058c94d8173039a1c140898057009e17d43c687d90f922ff403285ed235e23945ec884d216a068c94880ef0762025c582841101da0bfc39581e100a641840fc8335012a023c01a40b980b617dc04191c9014a2ed400b9169185a058c94d8173039a013c60d8621235e18745ec40a5a536044c94c907d0172029421c82b701a502e683e9299014a10e409140b38e52044c8c2868b0609016e02d80838002005a02dd1c9253605cc0899169153a005c08985fb0ff22ad494c907d020e104484887a9002e044c8b48a95153a2a1c02d8a7e802f005c08a9299023d005e00b84112536072c83e830a802f45a4092929b03962004059854d2536072c00b830b022628141eb83a72536072c39380831f3e17d40f2812081674a6c1a5929b0396005c09680b301060c2a059c0812536072c3108017022604c405c83bf0ff241f453c8a090356402c05992a5056e0a92059d29b02261cac05982e7138e4b3c19440b982621f54040929b0396188400b835901720f4413a8113253629e415b848e8173044c94d87c90eca0c5453c805901720424100832882634a6c0e580171d260c2a096d391002f45a400b812585b2294a00bc0170229048e089929b0561005e21881130e0a005c0f284370246013c2fa854d2536072c08988010241048e089840527a904865148a1f140a29041309037217208ea089c1130f0e4a6c09181cb216204848b48081022e292c5298a370c4223c447290b51afe28a498092a5258a10e421a82b508260a52089d29b0226048e3c3800082431e1c94c929b0002044a08ec1cd03e2104c08e8605053d04763fc8bd8816f443c05b8db70a4e3dc204dc72500761afc04d411790020c8400082d2822b4a6c089c30b0395043620b841d06010066332932d00322fb2083c3d907de2a1a080c25b0af901a63a084cf0d42093c24b8069005a1a6a052d32d091e1c1405240f78332008a077d17f23c203bc55a4023804612aa060c5a702bd008e2e8875502e2008c3ee860f1fde197c02786e70b9e030420240238eaa06b40d5891f02e2058408080f7038e3dec0118a8b27be028403f87fd01ea182437e80ed176a2ff4629829f09b22ad486082651609008e05087f70fe60b2c07a90d70c1a2ecc3ce871f09b24a2c44d90b5127a1f94057840b21822c0c26a93cd0046217c621410183521d5207bc4ff0cba4dc207acb7f0fe62df206ec7af03250036006839a80a3037402840f3861e1f82078c15d132503be3c382a880e301ec2d6406582e612f4244405d872e05ac3484007800e01740328667061e046412287410f1a01c407787250a7e447406540ef80ba001c032807500ee4724034916701dd01c6003865880bb017400380f080bb0c3c032874100ba1fa4089405d80f201c407988d0800f0c3c0328741000e01740ab80f300e215a43e7848f20321e3407a845281e700ec10a811c80bb0194003830f091e40643a0878d0f9e4024468815d0076017499280f480bb019424790190f9e03cc07b805c81e70c3c032874111a215f4804406580ca03cc2ba91c90cca130c332806501e6055c18780d72392085c4c98bed187e1c9c217813d05f903ce33f80f080cb0c3c80480d70f1a03cc393842f0fd204041d192592472225438480650e723fc43624101861e402406b922324720e8a079c30f2012035c3c687cf01e645dc80c8f9724720bf407283a303ce06d40e140f78aca199207ac1490af903ce078830f2012035c214857c81e34724077c667187d037e101820c80cb0c3c3c6813d00ca07d468c8f1481bb0afc6d182b91b4d036e16480d784ae)) (q (ReplayFast.packedGroup 6 0x9bc24681b308220c3c1e7833d006e0f4c030855302be1eac3c7800301861f3c0e981c70f1a00642fa810b00120bf412c8bed024e3b3402e80a70096049401f8017009a013c05084df0e4600f49d98631127224d434088f9108e04a48fa8aac801301dc03f866704de074c00180610ba216440258019024a18ec01f932d0e82122c17693930f061a440208233014e00c400b804d009e028426f8723001200f431880e902422774039403d809601944d4803c8013012c0048b450c62027403240998aea01fa001c07f00ee01842e880190006199c04785cf0e0e0072001c07f00ee198c00092e70032012c2fa810b007e071c098811f002e01341838163163a1044001408b9eb63d7c6d98f591cde1314057847a810b18ec02585c90119001633f800480ff01dc9e2806080ef031402b40758096026a033c5370e52019a037c4ab00c101ae0f480e1031606746e840218b920082011c43b0222008a031c5c90aa60dea030c63b0205016e8cd8130807f00fc31d864b10aa023202bc035000b00fc040909125321d943b1800500ae016c03580612011016e02b90910ec61d9494c80810246016c031806b8cb215d404c4063868e0186156865880b71c9c3e581cf05364cb202bd07d087242443b291670e4e020499b801b00b2015c1a387e1024612ec0ff86c508fd015e02c801b02a6408c06f403f8c9600d2010d24b213500560d68021010200fc18a8271018a008404081ad007e0c541e392c9201606ac0b88015019e151200ac1d1017e000483e8081259203ac00a88d5018e1cac03082f505ce0414487403f81024b2480580eb229e45ec9a78df9056e15140258001035200541bc80c6804306b40758021061e036c80c4021835a016c83e863b035200840788257014a482c07e803f067206e4106403f80b607440758021014a06a431d81ad20fa03c42d7827d00c6132c25080fd2416095c00c85e70f1a09141d1803f0f5e051c04980a3059e06dc02b405b835a03ac0ea925102a640243b287eb006900860d6863b20fa00642f380f10b9206a40d692a103a241f4075920b0b5e03f480480d70f0603e4010822d00dd015e9c0820280a726544688740804b045c3f04017804a1fdc00b404b8cfe4a6431d804b20f9011e35f86bd007500be39390910cfe1e9c3d2907d003210e404080cb005e015c10b92b30422026417e85710e121ef46888738805f42443d38019019619fc040907d08721e943d48765005e01dc03a811901fe19643f0806309760d1a017d0910f4e00643d280d30036016481180fe804706fc0e280e30b22014c07a907d0cba0c9c9058023009a01fc0008617010a02f4050804702c6047c1ac805b079600bc04540479c3a2524023857f1ba1019e104839680a7014c0a493c500a7014c73d8f7d037e07140718067031206146c38e0f015a054c067822f03a9014e029863b20fa01ac046806782aa019a035d3c500a7052483e806b240e014c065406b837e0714035895509f6019a029c95500a618a409c40dfa2ce03fa06ec07f0cfe019a02fc0dd00be07d44d240dd8a2e089c09740cf80b6000433f807e8137047402640518cce06ac02840398e1200e404d404b8096019a064c5c922c60a4c2c3878d05f5030e061867f21521fcc061c67f0275008e06e802280a718ec029408991da0222058c557016102f62ac814c817304f40a2404b80960232045c0fb012d0206000806680af1e9c4df404589ba137c5df4015802a0d040404025802e1ff408340038006004e83e80348007000c83e801300fe00049738024802741f4001811f0026105c02b87fd0502011403f4057a0fa047c20b80130006033c0848045a0fa18ec000808d061a4a1c0458fcf20c20294061822100f6245a001d07d000601fa009c11f082e04ac02b4003a0fa000c0098035004b18ec08980b9026a1ff48644013800605b4000830f0f9e1e3407b844b088e113401a863b011a044c02680b90026050c9d487ab05de057c333807b03ee0f7a009c63b011a086c02781130e56004c84b856f04b20bdc2e88209074634443c1866703560112009c00122ee019431d808d0436013c26f811302c2009405080130bfe3e943a69267108902e63f987f7083603ba009c0a10c76044c04680010642058403280130ffa18047d2809d235e17144248667117a06ac064807d9f961494690401389be02e438d80a90bfe3e9404e91af0e022124422884b117a21cc47c88db04c63f2c05e82850bc614842a8854f0d321a4c33c8012800703dc0868663006a048c086872b0bce00043c6844b0c76023408f804d082e019403e80a10e0e425c2b7800304b20bdc2e8803b041e150c0fc80de821b033c08687fd050103de0b8806720fa03dc01a40e183d238340c18e78810b03840428617015501c67f481d90f56129c03840e582a2039424740c58cfe00d2027c6ab009e02ca017c729018a00ba030c38f00c2407a04cc099022904864ac8f48820318ec17785cf011903c60468066814b02942e4815b01e2192c08080a50c760234214806682030294080907d0c7602340ab410182b603c68a181010e81033e09b8301083a033a052c15b006a1f2c05282e103e606e407840a58e4e1d0439c86df228501be1bc806f0556005a032c0650149047e27280cf0fee048206ed20b01b904762ff80a0800f) (ReplayFast.packedGroup 5 0xc01f806100f6002c32e86630b161304088843b08d206bc29b800f816e013a005c07700c2006400781d3004e02ac00e800b000624a4016802b00660cfc008401d80ea01da008c0770096013a007c0770f1a000c0584007800a000c01f93d9001204440448048800b00440038123012e0c3c0028133001e000c030900f0362074c111802103a2074c001826f00a61e0c3a04011800e0314091400f800e0014001803f012e048c099830f0cfe00442a380350032199c030808f001e014c38391ff0afa30f43a086850a39004600381230cfe00d440f8007012e048c007ca570cce01842d080c0800f001400091a500ae018400c804b000a00048d28003000e139c2988667011e207c2e885cf0e0e007412f4007800a00048d28131009618ec001803f03a61f843b58007103e47cc09f84f508760444035865d0115001e000803f00061f8418881d103a600148d2813100c2012c003800f0e56197490581b1035e42fc173825102090026001803f0876044449b4007800600fc21d81310469001637986e90de2000c01f8005000e002401480cf03220204088804b005e4cdc00880370fc20d0402a81b7007a10f40074037819e020437986e90de2073c9b28346805300240148123018a074c0018029012e048c1dd8275044609e400481d1006e234474a4037807e462c01d8e95068e1b041e14029801200a400280030082003c01b80eb091d010602d80b8806f00240028003007e00043f087710eca1ba437187ef006a1cfc030865d03a2094408d87830b5900a60739172801300140018009005214c440f81c0805300240028007000600fc0918097077609d401483470492020c001803f050606341a7867f002d00a6004812304ea001400386f30dd21bc43718003007e484491982290052063416082b90185002600280070de61bc401f80cf032241f408840058012001401b403d86261ba437886e300be025201bc0350013000c01f804b001200dc1e0800101e60354333403780961ba4371803f08760b1c39f4009807e0edc21d826b0245001e0098003000e01ac17c804b0de61ba437886e30032074c0148aff07ce026a003c6e90de21b8c001873f0176046c49b8259000201840e881d305de1e340de80cc800700fc085807f0bea01dc02580190002000c004848f000e00dc08880990cce00c60e38030806f123c08d8259019e0b2407280eb0381001e025803f08760edc06780068013000c03f80770032012c2fa810b007e026433381c700120444018c03f023e005c026830702c607c40a08b1c801301fc03b80990cce074c000814b190e01dc03f80990cce00040a5812d0362))) (q (q (ReplayFast.packedGroup 4 0x684424884511f2236c00686990e321c6c5fe400d8006058461386d117a9002e003867f007e030c9a7801708320342004c007000601b403480510185001e0408003007e001c00487cb00961c9c927801b00b24cdc3b287a50016054c1a387e102460a6c0ff81cf0d8a45b2005c003001200bc2f380070096016401f924f0f4a08b400d81eb0f4e12bc95981ad266e06ac0d4808120461cd40058131024602d400682bd1581002e00380090096408c001924f0f4a1d9401f933700b2006c393802f0f960204384847f03921b1407c91d28013015c04280570006001c0048153035603e401f81a90c76006404681eb0bce05dc0d681d3012602447668063054e01e42fa81050016044439582e6801700240858031000d002601f8003000e06a404080570c7602340e881d30b5e482c3f0812300a6462c3c180250e81001e0378056800b01bc01a4003800a198c0008077000a000c911804b0e1200fc00480070876441c9bf4003800a000403b8003007e01840e881d300fe197401c800b05c6450c02182130049002e03b803f00c2012c00280012446198c01181af087604440058709220e007c007400b800201dc02580052446002c03080190022023c3318a5504be206c004401180ee01843c68003231d002e00292230f1a00b401380770096) (ReplayFast.packedGroup 3 0x6ac805830f01f200fc0d4800b0dc21bcc373901904e60cf498d80610c2e00249d38ce71816053c16d400b82a615fc00587070c2e043a005c007000605c40d5900b012a074c766800f263600262fa80030216402c003867f02e200240d59177010e002c006804e801f001c8bb917102a24062006c6310099002e0e3800302c200fc032809f008a0fbc0d08849108a213445e88db125e178c3a383fb01da041c05480b30722027403e4009800615d4805800702e2025401f81a900c216bc2468153274e19fc0e9856d02be1e3c2fa81ab22ee0c3c08581c702c200248a1800b0e560b9413a914f099e0b9c1e986810416)) (q (ReplayFast.packedGroup 2 0xefc395816d02d206ac030810100e20b9a007c00d0006025c05c8014801b004c3a0800b0012000c0d48007000207440e98061061e011c176834700a6344441685ae8017002401f800700020c3c029918a8013000c0a98007035619fc0048035000606a403081d301b20324394911100cd0026003800302a6) (q (ReplayFast.packedGroup 1 0x34075800f03560164000814b05920bf418783470e560b9c7f4885f0d1d003e00680eb001600240038003007e012c067800f061e0d24111834700a6) (ReplayFast.packedGroup 0 0x1ba0004002867f000d000600181ad000e000c01f80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30186 : (runProg 6 (evenMask 217) (s30186,get4 s30186 0) p30186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30186 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u32 Z3283 32) 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R Z4754 u78 78),Z911,Z911⟩,⟨Z1535,Z5789,Z1535,Z1535⟩,⟨Z2358,Z7123,Z2358,Z2358⟩⟩,⟨⟨(R u1 Z180 1),Z3563,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1088,Z5100,Z1088,Z1088⟩,⟨(R u106 Z1743 106),Z6190,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2599,(R Z7384 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z427 65),Z3803,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1940,Z6594,Z1940,Z1940⟩,⟨(R u53 Z2763 53),(R Z7624 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z657,Z4346,Z657,Z657⟩,⟨Z1392,Z5508,Z1392,Z1392⟩,⟨(R u106 Z2181 106),Z6844,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2955 57),(R Z7794 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R Z4811 u78 78),Z954,Z954⟩,⟨Z1566,(R Z5820 u124 124),Z1566,Z1566⟩,⟨Z2402,Z7191,Z2402,Z2402⟩⟩,⟨⟨Z250,Z3613,Z250,Z250⟩,⟨Z1116,(R Z5175 u124 124),Z1116,Z1116⟩,⟨Z1799,Z6306,Z1799,Z1799⟩,⟨Z2649,Z7437,Z2649,Z2649⟩⟩,⟨⟨(R Z515 u15 15),Z3868,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z1982,Z6720,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7650,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z675,(R Z4544 u124 124),Z675,Z675⟩,⟨(R Z1444 u124 124),Z5565,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2219,Z6961,Z2219,Z2219⟩,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4856 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5856,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2459,(R Z7254 u111 111),Z2459,Z2459⟩⟩,⟨⟨(R u79 Z316 79),Z3684,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1151,Z5213,Z1151,Z1151⟩,⟨(R u4 Z1833 4),Z6402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2704 120),Z7479,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3986 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1335,Z5417,Z1335,Z1335⟩,⟨Z2052,Z6764,Z2052,Z2052⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z7701,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4642,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1484,Z5678,Z1484,Z1484⟩,⟨(R Z2264 u42 42),(R Z7028 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3495,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R Z4888 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6010,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R (R Z2502 u104 104) u111 111),Z7334,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u68 Z361 68),Z3738,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R Z5265 u124 124),Z1178,Z1178⟩,⟨(R u117 Z1900 117),Z6502,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),Z7568,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z599,Z4246,Z599,Z599⟩,⟨Z1370,(R Z5478 u124 124),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z7743,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z859,Z4690,Z859,Z859⟩,⟨Z1507,(R Z5722 u124 124),Z1507,Z1507⟩,⟨Z2319,Z7072,Z2319,Z2319⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3331,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z916,(R Z4767 u78 78),Z916,Z916⟩,⟨(R (R Z1549 u78 78) u96 96),Z5797,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2368,Z7133,Z2368,Z2368⟩⟩,⟨⟨(R u65 Z207 65),Z3575,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1100,Z5113,Z1100,Z1100⟩,⟨(R u106 Z1755 106),Z6234,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2608,Z7400,Z2608,Z2608⟩⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,⟨(R u57 Z1250 57),Z5316,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1957,Z6614,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7635,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z661,Z4366,Z661,Z661⟩,⟨Z1396,Z5535,Z1396,Z1396⟩,⟨(R u106 Z2185 106),Z6859,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7805 u104 104) u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,(R (R Z4823 u78 78) u124 124),Z964,Z964⟩,⟨(R u79 Z1591 79),Z5830,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2407,Z7227,Z2407,Z2407⟩⟩,⟨⟨(R Z275 u78 78),Z3633,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1120,Z5181,Z1120,Z1120⟩,⟨Z1808,(R Z6326 u104 104),Z1808,Z1808⟩,⟨Z2662,(R Z7441 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u79 Z526 79),Z3876,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1302,Z5389,Z1302,Z1302⟩,⟨Z1998,Z6733,Z1998,Z1998⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7663,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u79 Z732 79),Z4590,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1450,Z5571,Z1450,Z1450⟩,⟨Z2230,Z6982,Z2230,Z2230⟩,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3455,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R Z4869 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u32 Z1614 32),(R Z5866 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 Z2464 64),(R Z7284 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z330,Z3692,Z330,Z330⟩,⟨Z1158,Z5221,Z1158,Z1158⟩,⟨(R u4 Z1838 4),Z6418,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z7497,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4026 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1339,Z5429,Z1339,Z1339⟩,⟨(R Z2056 u56 56),Z6769,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2918 57),(R Z7709 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 Z770 32),Z4651,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1495,Z5686,Z1495,Z1495⟩,⟨(R u106 Z2269 106),Z7055,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3503,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1039 53),(R Z4896 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7347 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1182,(R Z5282 u124 124),Z1182,Z1182⟩,⟨(R u117 Z1909 117),Z6518,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z7579,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4254,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1375,(R Z5485 u124 124),Z1375,Z1375⟩,⟨(R u106 Z2166 106),Z6818,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2940 121),(R Z7760 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z879,Z4704,Z879,Z879⟩,⟨(R u32 Z1511 32),(R Z5729 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2330,Z7078,Z2330,Z2330⟩,(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z938,(R Z4783 u78 78),Z938,Z938⟩,⟨Z1553,Z5805,Z1553,Z1553⟩,⟨(R u106 Z2379 106),Z7154,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u65 Z218 65),Z3585,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1104,Z5146,Z1104,Z1104⟩,⟨Z1782,Z6256,Z1782,Z1782⟩,⟨Z2623,Z7423,Z2623,Z2623⟩⟩,⟨⟨(R Z462 u42 42),Z3837,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1270 121),Z5325,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1970,(R Z6654 u104 104),Z1970,Z1970⟩,⟨(R u117 Z2787 117),Z7641,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z665,Z4414,Z665,Z665⟩,⟨(R u32 Z1401 32),Z5551,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2189,Z6874,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R (R Z7834 u104 104) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3413,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z969,(R Z4840 u78 78),Z969,Z969⟩,⟨(R u79 Z1595 79),(R Z5840 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2415,Z7240,Z2415,Z2415⟩⟩,⟨⟨(R Z280 u78 78),Z3642,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1125,Z5186,Z1125,Z1125⟩,⟨Z1816,(R Z6338 u111 111),Z1816,Z1816⟩,⟨Z2669,(R Z7450 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z538 79),Z3880,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1316,Z5398,Z1316,Z1316⟩,⟨(R (R Z2024 u104 104) u111 111),Z6737,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2845 117),Z7688,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4610 u124 124),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1472,Z5579,Z1472,Z1472⟩,⟨(R Z2238 u111 111),(R Z6989 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R Z4876 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u32 Z1618 32),Z5958,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2469,Z7297,Z2469,Z2469⟩⟩,⟨⟨(R u4 Z340 4),Z3725,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z5233,Z1163,Z1163⟩,⟨(R u68 Z1859 68),Z6450,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z7512,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4046 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1347,Z5452,Z1347,Z1347⟩,⟨(R u57 Z2102 57),Z6780,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),(R (R Z7720 u104 104) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4666,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1499,Z5692,Z1499,Z1499⟩,⟨Z2275,Z7059,Z2275,Z2275⟩,Z3158⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3528,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z4903 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u65 Z1703 65),Z6114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7358,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,Z5290,Z1211,Z1211⟩,⟨(R u117 Z1917 117),Z6526,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),Z7588,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u79 Z641 79),Z4310,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R u106 Z2173 106),Z6829,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2944 121),(R Z7776 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z888,(R Z4724 u124 124),Z888,Z888⟩,⟨(R u32 Z1515 32),(R Z5735 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2346,Z7091,Z2346,Z2346⟩,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z944,(R Z4797 u78 78),Z944,Z944⟩,⟨(R u32 Z1558 32),(R Z5814 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u106 Z2386 106),(R Z7167 u111 111),(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨Z242,Z3593,Z242,Z242⟩,⟨Z1110,Z5164,Z1110,Z1110⟩,⟨Z1790,(R Z6282 u111 111),Z1790,Z1790⟩,⟨Z2639,(R Z7431 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u106 Z482 106),Z3860,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1277 121),Z5338,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z1974 u104 104),(R Z6690 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2817 53),(R Z7646 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z669,Z4518,Z669,Z669⟩,⟨Z1422,Z5558,Z1422,Z1422⟩,⟨Z2207,Z6904,Z2207,Z2207⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R Z4847 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u79 Z1599 79),Z5846,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2426 u15 15),Z7248,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R Z303 u15 15),Z3671,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1134,Z5201,Z1134,Z1134⟩,⟨(R u4 Z1825 4),Z6362,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u56 56),Z7470,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z551 4),Z3884,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨(R Z2029 u111 111),(R Z6745 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z7694 u111 111),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4618,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1476,Z5655,Z1476,Z1476⟩,⟨Z2242,(R Z7006 u111 111),Z2242,Z2242⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z4883 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5990,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u64 Z2473 64),(R Z7304 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,Z5256,Z1174,Z1174⟩,⟨(R u53 Z1874 53),Z6480,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7527,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4186,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1364,Z5462,Z1364,Z1364⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6784,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2932 121),(R Z7735 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4671,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1503 32),(R Z5706 u124 124),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2295,(R Z7065 u111 111),Z2295,Z2295⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3538,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),Z5074,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1734 u42 42),Z6154,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2576,Z7366,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1221 120),Z5296,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1931,Z6556,Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z7608,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z653,Z4336,Z653,Z653⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨(R u106 Z2177 106),Z6835,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2948 57),Z7787,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z899,Z4730,Z899,Z899⟩,⟨Z1519,Z5745,Z1519,Z1519⟩,⟨Z2351,Z7114,Z2351,Z2351⟩,(R u64 (R u32 Z3274 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,(R Z4761 u78 78),Z913,Z913⟩,⟨Z1544,(R Z5793 u124 124),Z1544,Z1544⟩,⟨Z2362,Z7124,Z2362,Z2362⟩⟩,⟨⟨(R u1 Z186 1),Z3566,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,Z5101,Z1093,Z1093⟩,⟨Z1744,Z6194,Z1744,Z1744⟩,⟨Z2601,Z7388,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z428 65),Z3806,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z5310 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1942,Z6602,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7627 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z658,(R Z4358 u124 124),Z658,Z658⟩,⟨Z1393,Z5525,Z1393,Z1393⟩,⟨(R u106 Z2182 106),(R Z6845 u111 111),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),(R Z7797 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R Z4812 u78 78),Z956,Z956⟩,⟨Z1568,Z5821,Z1568,Z1568⟩,⟨Z2403,Z7198,Z2403,Z2403⟩⟩,⟨⟨Z251,Z3617,Z251,Z251⟩,⟨Z1117,Z5176,Z1117,Z1117⟩,⟨Z1802,Z6310,Z1802,Z1802⟩,⟨Z2659,(R Z7438 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z517,Z3873,Z517,Z517⟩,⟨Z1296,Z5372,Z1296,Z1296⟩,⟨Z1984,Z6727,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7656,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z676,Z4546,Z676,Z676⟩,⟨(R (R Z1445 u96 96) u124 124),Z5567,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2223,(R Z6968 u111 111),Z2223,Z2223⟩,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4857 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1611 32),(R Z5860 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 Z2460 64),Z7261,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3689,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1153,Z5215,Z1153,Z1153⟩,⟨(R u4 Z1834 4),Z6406,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2705 120),(R Z7480 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3988 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1336,Z5424,Z1336,Z1336⟩,⟨(R Z2053 u56 56),Z6766,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),(R Z7702 u111 111),(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),Z4646,(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1485,Z5680,Z1485,Z1485⟩,⟨(R Z2266 u42 42),Z7042,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3498,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1033 53),(R (R Z4891 u78 78) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u32 Z1627 32),Z6014,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R (R Z2503 u111 111) u128 128),Z7339,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3739,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,Z5266,Z1179,Z1179⟩,⟨(R u117 Z1903 117),Z6506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7574,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z609,Z4248,Z609,Z609⟩,⟨Z1372,Z5479,Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7749,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z864,Z4691,Z864,Z864⟩,⟨Z1508,Z5723,Z1508,Z1508⟩,⟨Z2320,Z7073,Z2320,Z2320⟩,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R Z4777 u78 78),Z917,Z917⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5799 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u106 Z2375 106),(R Z7134 u111 111),(R u106 Z2375 106),(R u106 Z2375 106)⟩⟩,⟨⟨(R u65 Z208 65),Z3577,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1101,Z5114,Z1101,Z1101⟩,⟨Z1761,Z6236,Z1761,Z1761⟩,⟨Z2609,Z7407,Z2609,Z2609⟩⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,⟨(R u57 Z1251 57),Z5319,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1959,(R Z6618 u111 111),Z1959,Z1959⟩,⟨(R u117 Z2784 117),Z7638,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z662,Z4368,Z662,Z662⟩,⟨Z1398,(R Z5539 u124 124),Z1398,Z1398⟩,⟨(R u106 Z2186 106),Z6865,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),(R Z7806 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R Z4824 u78 78),Z966,Z966⟩,⟨Z1592,(R Z5835 u124 124),Z1592,Z1592⟩,⟨Z2409,Z7228,Z2409,Z2409⟩⟩,⟨⟨(R Z276 u78 78),Z3635,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1121,Z5182,Z1121,Z1121⟩,⟨Z1813,Z6330,Z1813,Z1813⟩,⟨Z2665,Z7442,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z531 79),Z3877,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1305,(R Z5394 u124 124),Z1305,Z1305⟩,⟨Z2003,Z6734,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7674 u104 104),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u79 Z733 79),Z4592,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1469,Z5575,Z1469,Z1469⟩,⟨Z2235,Z6985,Z2235,Z2235⟩,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3456,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5867 u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2465,Z7294,Z2465,Z2465⟩⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨Z1160,Z5228,Z1160,Z1160⟩,⟨(R u68 Z1848 68),Z6434,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z7501,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4032 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1340,Z5430,Z1340,Z1340⟩,⟨Z2083,Z6770,Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z7712 u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u32 Z772 32),Z4654,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1496,Z5688,Z1496,Z1496⟩,⟨(R u106 Z2270 106),Z7056,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3505,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1053 117),(R Z4897 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u65 Z1692 65),Z6070,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7348,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3757,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1184 32),Z5283,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u117 Z1911 117),Z6520,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),Z7580,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u79 Z638 79),Z4258,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1376,Z5486,Z1376,Z1376⟩,⟨(R u106 Z2167 106),Z6819,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2941 121),Z7761,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z882,Z4706,Z882,Z882⟩,⟨(R u32 Z1512 32),Z5730,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2342 u111 111),(R Z7079 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z4785 u78 78),Z940,Z940⟩,⟨(R u32 Z1554 32),Z5806,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u106 Z2380 106),(R Z7159 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u65 Z219 65),Z3586,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,Z5147,Z1105,Z1105⟩,⟨Z1787,Z6262,Z1787,Z1787⟩,⟨Z2634,Z7424,Z2634,Z2634⟩⟩,⟨⟨(R Z464 u42 42),Z3840,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1271 121),Z5326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1971 u104 104),(R Z6666 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2788 117),Z7643,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z666,Z4418,Z666,Z666⟩,⟨(R u32 Z1405 32),Z5552,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2194,Z6876,Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R Z7835 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R Z4841 u78 78),Z970,Z970⟩,⟨(R u79 Z1596 79),Z5842,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2418,(R Z7242 u104 104),Z2418,Z2418⟩⟩,⟨⟨Z281,Z3645,Z281,Z281⟩,⟨Z1126,(R Z5190 u124 124),Z1126,Z1126⟩,⟨Z1817,Z6342,Z1817,Z1817⟩,⟨Z2674,Z7457,Z2674,Z2674⟩⟩,⟨⟨Z543,Z3881,Z543,Z543⟩,⟨Z1320,(R Z5400 u124 124),Z1320,Z1320⟩,⟨(R Z2026 u104 104),Z6738,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2846 117),(R Z7691 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4612 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1473,(R Z5584 u124 124),Z1473,Z1473⟩,⟨Z2239,Z6992,Z2239,Z2239⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R Z4880 u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5966,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2470 64),Z7298,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3726,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨(R u68 Z1860 68),Z6454,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z7513,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4048 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1349,Z5453,Z1349,Z1349⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6781,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2928 57),(R Z7724 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4668,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1500,Z5697,Z1500,Z1500⟩,⟨(R u106 Z2279 106),Z7061,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3183⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3531,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1062 117),(R Z5070 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7359 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z5291,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1919,Z6534,Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z7593,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z644,Z4312,Z644,Z644⟩,⟨Z1385,Z5493,Z1385,Z1385⟩,⟨(R u106 Z2174 106),Z6830,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2945 121),(R Z7779 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z890,(R Z4726 u124 124),Z890,Z890⟩,⟨(R u32 Z1516 32),Z5736,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2347 u111 111),Z7103,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z948,(R Z4798 u78 78),Z948,Z948⟩,⟨(R u32 Z1560 32),(R Z5815 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2388,Z7177,Z2388,Z2388⟩⟩,⟨⟨Z243,Z3594,Z243,Z243⟩,⟨Z1113,Z5165,Z1113,Z1113⟩,⟨Z1793,Z6294,Z1793,Z1793⟩,⟨Z2646,Z7434,Z2646,Z2646⟩⟩,⟨⟨(R Z487 u78 78),Z3861,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),Z5339,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1975,(R Z6692 u111 111),Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z7647,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z670,Z4522,Z670,Z670⟩,⟨(R Z1441 u96 96),Z5559,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2210,Z6906,Z2210,Z2210⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R Z4850 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1601 u96 96),(R Z5850 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2454,Z7250,Z2454,Z2454⟩⟩,⟨⟨(R Z306 u15 15),Z3672,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1135,(R Z5205 u124 124),Z1135,Z1135⟩,⟨(R u4 Z1827 4),Z6370,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2693 120),(R Z7474 u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3885,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1329,Z5411,Z1329,Z1329⟩,⟨Z2032,Z6753,Z2032,Z2032⟩,⟨(R (R u120 Z2907 120) u128 128),Z7695,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4620,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1478,Z5656,Z1478,Z1478⟩,⟨Z2248,Z7009,Z2248,Z2248⟩,(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4884 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u32 Z1623 32),Z5993,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u64 Z2474 64),Z7328,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,Z5257,Z1175,Z1175⟩,⟨(R u53 Z1877 53),Z6486,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2737 117),(R Z7528 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1366,Z5463,Z1366,Z1366⟩,⟨(R u121 Z2121 121),Z6789,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),Z7736,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4672,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1504 32),Z5707,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2299,Z7069,Z2299,Z2299⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3539,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),Z5086,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨Z2581,(R Z7367 u111 111),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3792,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),Z5297,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1935,Z6562,Z1935,Z1935⟩,⟨(R u53 Z2760 53),(R Z7615 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z654,Z4338,Z654,Z654⟩,⟨Z1389,(R Z5500 u124 124),Z1389,Z1389⟩,⟨(R u106 Z2178 106),(R Z6836 u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2950 57),(R Z7788 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z901,Z4731,Z901,Z901⟩,⟨Z1520,(R Z5750 u124 124),Z1520,Z1520⟩,⟨Z2352,Z7118,Z2352,Z2352⟩,(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z914,(R (R Z4765 u78 78) u124 124),Z914,Z914⟩,⟨(R (R Z1547 u78 78) u96 96),Z5794,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2363,(R Z7125 u111 111),Z2363,Z2363⟩⟩,⟨⟨(R u65 Z202 65),Z3570,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1097,Z5108,Z1097,Z1097⟩,⟨(R u106 Z1746 106),Z6202,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,(R Z7392 u111 111),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z430 65),Z3808,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R Z5311 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1948,(R Z6606 u104 104),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7633,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z659,Z4362,Z659,Z659⟩,⟨Z1394,(R Z5529 u124 124),Z1394,Z1394⟩,⟨(R u106 Z2183 106),Z6852,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7800 u111 111),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z4819 u78 78),Z958,Z958⟩,⟨Z1571,Z5822,Z1571,Z1571⟩,⟨Z2404,Z7217,Z2404,Z2404⟩⟩,⟨⟨Z264,Z3620,Z264,Z264⟩,⟨Z1118,Z5177,Z1118,Z1118⟩,⟨Z1803,Z6312,Z1803,Z1803⟩,⟨Z2660,Z7439,Z2660,Z2660⟩⟩,⟨⟨(R Z518 u15 15),Z3874,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1299,(R Z5387 u124 124),Z1299,Z1299⟩,⟨Z1986,(R Z6728 u111 111),Z1986,Z1986⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7657 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z677,Z4550,Z677,Z677⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5569 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2224,Z6972,Z2224,Z2224⟩,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3451,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4858 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1612 32),(R Z5861 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2462 64),(R Z7262 u111 111),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u79 Z322 79),Z3690,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1154,(R Z5219 u124 124),Z1154,Z1154⟩,⟨(R u4 Z1836 4),Z6410,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R Z7483 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3992 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R Z2054 u56 56),Z6767,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2916 57),(R Z7706 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4648,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1487,(R Z5684 u124 124),Z1487,Z1487⟩,⟨Z2267,Z7049,Z2267,Z2267⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3500,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1036 53),(R Z4892 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7343,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3741,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨(R u117 Z1905 117),(R Z6510 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z7575 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z620 u15 15),Z4250,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1373,Z5480,Z1373,Z1373⟩,⟨(R u106 Z2163 106),Z6813,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2938 121),(R Z7751 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z875,(R Z4698 u124 124),Z875,Z875⟩,⟨Z1509,Z5724,Z1509,Z1509⟩,⟨Z2321,(R Z7076 u104 104),Z2321,Z2321⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z930,(R (R Z4781 u78 78) u124 124),Z930,Z930⟩,⟨(R Z1551 u78 78),Z5800,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2376,Z7141,Z2376,Z2376⟩⟩,⟨⟨(R u65 Z212 65),Z3579,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1102,Z5131,Z1102,Z1102⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨Z2611,Z7418,Z2611,Z2611⟩⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,⟨(R u121 Z1265 121),Z5320,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1968,Z6622,Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z7639,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z663,Z4398,Z663,Z663⟩,⟨(R u32 Z1399 32),Z5540,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u106 Z2187 106),(R Z6870 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7810,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z967,(R Z4825 u78 78),Z967,Z967⟩,⟨(R u79 Z1593 79),(R Z5836 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2412,Z7234,Z2412,Z2412⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨Z1122,(R Z5184 u124 124),Z1122,Z1122⟩,⟨Z1814,Z6334,Z1814,Z1814⟩,⟨Z2666,Z7444,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z532 79),Z3878,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1310,Z5395,Z1310,Z1310⟩,⟨Z2016,Z6735,Z2016,Z2016⟩,⟨(R u117 Z2843 117),(R Z7679 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z734 79),Z4594,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1470,Z5576,Z1470,Z1470⟩,⟨(R Z2236 u111 111),(R Z6986 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3458,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4874 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5868,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u64 Z2466 64),Z7295,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,Z5229,Z1161,Z1161⟩,⟨(R u68 Z1853 68),Z6442,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z7502,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4040 u78 78) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1341,Z5447,Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z6775,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),(R Z7715 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4662 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1497,(R Z5690 u124 124),Z1497,Z1497⟩,⟨(R u106 Z2272 106),Z7057,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3514,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),(R (R Z4901 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7349,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z384 u104 104),Z3763,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u32 Z1196 32),Z5285,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u117 Z1913 117),(R Z6521 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z7584,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4302 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1377,Z5487,Z1377,Z1377⟩,⟨(R u106 Z2169 106),Z6820,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2942 121),(R Z7763 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z885,Z4708,Z885,Z885⟩,⟨(R u32 Z1513 32),Z5731,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2344 u111 111),Z7086,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z4792 u78 78),Z941,Z941⟩,⟨(R u32 Z1555 32),(R Z5808 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2382,(R (R Z7160 u104 104) u111 111),Z2382,Z2382⟩⟩,⟨⟨Z225,Z3589,Z225,Z225⟩,⟨Z1107,(R Z5162 u124 124),Z1107,Z1107⟩,⟨Z1788,Z6278,Z1788,Z1788⟩,⟨Z2635,Z7425,Z2635,Z2635⟩⟩,⟨⟨(R Z466 u42 42),Z3841,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u121 Z1274 121),Z5333,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1972 u104 104),Z6674,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2789 117),Z7644,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z667,Z4506,Z667,Z667⟩,⟨(R u32 Z1407 32),(R Z5556 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2196,(R Z6878 u111 111),Z2196,Z2196⟩,⟨(R u57 Z3002 57),(R (R Z7837 u104 104) u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R Z4842 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1597,(R Z5844 u124 124),Z1597,Z1597⟩,⟨(R Z2423 u15 15),Z7244,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z291,Z3647,Z291,Z291⟩,⟨Z1127,(R Z5191 u124 124),Z1127,Z1127⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨Z2675,(R Z7458 u111 111),Z2675,Z2675⟩⟩,⟨⟨Z546,Z3882,Z546,Z546⟩,⟨Z1325,Z5401,Z1325,Z1325⟩,⟨(R (R Z2027 u104 104) u111 111),Z6739,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z7692,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z742 79),Z4614,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1474,(R Z5585 u124 124),Z1474,Z1474⟩,⟨(R Z2240 u111 111),Z7002,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u64 Z3064 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z4881 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u32 Z1620 32),Z5970,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u64 Z2471 64),(R Z7301 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u4 Z345 4),Z3727,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,Z5251,Z1169,Z1169⟩,⟨(R u68 Z1864 68),Z6456,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7518,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4166,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6782,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2929 57),(R Z7727 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4669,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1501 32),(R Z5699 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u106 Z2281 106),(R Z7062 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3203⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3533,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1064 117),Z5071,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7362,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1215 120),Z5292,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7601,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z645,Z4314,Z645,Z645⟩,⟨Z1386,(R Z5496 u124 124),Z1386,Z1386⟩,⟨(R u106 Z2175 106),(R Z6833 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2946,(R Z7783 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z895,(R Z4728 u124 124),Z895,Z895⟩,⟨Z1517,Z5737,Z1517,Z1517⟩,⟨Z2348,Z7107,Z2348,Z2348⟩,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,(R Z4806 u78 78),Z950,Z950⟩,⟨(R u32 Z1562 32),Z5816,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u106 Z2391 106),Z7179,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z248,Z3595,Z248,Z248⟩,⟨Z1114,(R Z5169 u124 124),Z1114,Z1114⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨Z2647,Z7435,Z2647,Z2647⟩⟩,⟨⟨Z493,Z3862,Z493,Z493⟩,⟨(R u121 Z1280 121),Z5356,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1976 u104 104),(R Z6702 u111 111),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2819 53),Z7648,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5563 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2215,Z6928,Z2215,Z2215⟩,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R Z4851 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1607 32),(R Z5851 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2456,Z7252,Z2456,Z2456⟩⟩,⟨⟨Z310,Z3675,Z310,Z310⟩,⟨Z1137,Z5207,Z1137,Z1137⟩,⟨(R u4 Z1828 4),(R Z6390 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2698 120),(R Z7475 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3886,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1331,(R Z5415 u124 124),Z1331,Z1331⟩,⟨Z2034,Z6759,Z2034,Z2034⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7699 u104 104),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4622,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1479,Z5661,Z1479,Z1479⟩,⟨Z2250,(R Z7010 u104 104),Z2250,Z2250⟩,Z3072⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3491,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,(R (R Z4886 u78 78) u124 124),Z1023,Z1023⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5998,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2493,Z7332,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z352 4),Z3735,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,Z5260,Z1176,Z1176⟩,⟨(R u53 Z1879 53),Z6494,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z7535,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4226,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1367,Z5474,Z1367,Z1367⟩,⟨(R u121 Z2123 121),(R Z6790 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7737,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4682 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1505,Z5717,Z1505,Z1505⟩,⟨Z2316,Z7070,Z2316,Z2316⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z175,Z3540,Z175,Z175⟩,⟨Z1070,Z5087,Z1070,Z1070⟩,⟨(R Z1736 u42 42),Z6162,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2582,Z7373,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3799,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R Z5300 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1937,Z6570,Z1937,Z1937⟩,⟨(R u53 Z2761 53),(R Z7619 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z655,Z4340,Z655,Z655⟩,⟨Z1390,(R Z5506 u124 124),Z1390,Z1390⟩,⟨(R u106 Z2179 106),Z6839,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z2951 57),(R Z7791 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z903,Z4732,Z903,Z903⟩,⟨Z1531,(R Z5751 u124 124),Z1531,Z1531⟩,⟨Z2356,Z7119,Z2356,Z2356⟩,(R u64 (R u32 Z3277 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z915,(R Z4766 u78 78),Z915,Z915⟩,⟨(R Z1548 u96 96),Z5795,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2364,Z7128,Z2364,Z2364⟩⟩,⟨⟨(R u65 Z206 65),Z3574,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1098,(R Z5112 u124 124),Z1098,Z1098⟩,⟨(R u106 Z1749 106),Z6226,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2607,Z7393,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z431 65),Z3809,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5312,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1949,Z6610,Z1949,Z1949⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7634,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨(R u32 Z1395 32),Z5530,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2184 106),(R Z6853 u111 111),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),(R Z7803 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R Z4820 u78 78),Z961,Z961⟩,⟨Z1590,(R Z5829 u124 124),Z1590,Z1590⟩,⟨Z2406,Z7223,Z2406,Z2406⟩⟩,⟨⟨Z270,Z3632,Z270,Z270⟩,⟨Z1119,(R Z5180 u124 124),Z1119,Z1119⟩,⟨Z1805,Z6318,Z1805,Z1805⟩,⟨Z2661,Z7440,Z2661,Z2661⟩⟩,⟨⟨(R Z519 u15 15),Z3875,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1300,Z5388,Z1300,Z1300⟩,⟨Z1995,Z6732,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7662,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z678,Z4552,Z678,Z678⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2225,(R Z6979 u111 111),Z2225,Z2225⟩,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3452,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z992,(R Z4868 u78 78),Z992,Z992⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5862,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2463,(R (R Z7280 u104 104) u111 111),Z2463,Z2463⟩⟩,⟨⟨(R u79 Z327 79),Z3691,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1157,Z5220,Z1157,Z1157⟩,⟨(R u4 Z1837 4),Z6414,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7490,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3996 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1338,(R Z5428 u124 124),Z1338,Z1338⟩,⟨(R Z2055 u56 56),Z6768,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2917 57),Z7707,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z758,Z4649,Z758,Z758⟩,⟨Z1490,Z5685,Z1490,Z1490⟩,⟨(R Z2268 u42 42),Z7053,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3501,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),(R (R Z4895 u78 78) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u1 Z1663 1),Z6022,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z7344,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3754,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1181,Z5278,Z1181,Z1181⟩,⟨(R u117 Z1907 117),Z6514,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z7578,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z621 u15 15),Z4252,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1374,Z5481,Z1374,Z1374⟩,⟨(R u106 Z2164 106),Z6814,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2939 121),Z7752,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z877,Z4702,Z877,Z877⟩,⟨Z1510,Z5725,Z1510,Z1510⟩,⟨Z2328,Z7077,Z2328,Z2328⟩,(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z4782 u78 78),Z935,Z935⟩,⟨(R (R Z1552 u78 78) u96 96),Z5801,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2377,(R Z7142 u111 111),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z214 65),Z3581,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1103,Z5137,Z1103,Z1103⟩,⟨Z1773,Z6254,Z1773,Z1773⟩,⟨Z2613,Z7419,Z2613,Z2613⟩⟩,⟨⟨Z461,Z3835,Z461,Z461⟩,⟨(R u121 Z1268 121),(R Z5324 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1969,(R Z6642 u111 111),Z1969,Z1969⟩,⟨(R u117 Z2786 117),(R Z7640 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z664,(R Z4410 u124 124),Z664,Z664⟩,⟨(R u32 Z1400 32),Z5541,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u106 Z2188 106),(R (R Z6871 u104 104) u111 111),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,(R Z7833 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,(R Z4838 u78 78),Z968,Z968⟩,⟨Z1594,Z5837,Z1594,Z1594⟩,⟨Z2413,Z7238,Z2413,Z2413⟩⟩,⟨⟨(R Z279 u78 78),Z3641,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1124,Z5185,Z1124,Z1124⟩,⟨Z1815,Z6336,Z1815,Z1815⟩,⟨Z2668,Z7449,Z2668,Z2668⟩⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,⟨Z1311,Z5397,Z1311,Z1311⟩,⟨Z2022,Z6736,Z2022,Z2022⟩,⟨(R u117 Z2844 117),(R Z7682 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z736 79),Z4596,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1471,(R Z5578 u124 124),Z1471,Z1471⟩,⟨(R Z2237 u111 111),Z6987,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4875 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u32 Z1617 32),(R Z5872 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2468 64),Z7296,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3719,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1162,(R Z5232 u124 124),Z1162,Z1162⟩,⟨(R u68 Z1854 68),Z6449,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z7508,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4044 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1346,(R Z5451 u124 124),Z1346,Z1346⟩,⟨(R u57 Z2100 57),(R Z6776 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),(R Z7718 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4664 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1498,Z5691,Z1498,Z1498⟩,⟨Z2273,Z7058,Z2273,Z2273⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3527,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),(R (R Z4902 u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u65 Z1700 65),Z6110,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7353,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z387,Z3775,Z387,Z387⟩,⟨Z1209,(R Z5289 u124 124),Z1209,Z1209⟩,⟨(R u117 Z1914 117),(R Z6522 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z7586,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u79 Z640 79),Z4306,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1379,(R Z5491 u124 124),Z1379,Z1379⟩,⟨(R u106 Z2171 106),Z6825,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2943 121),(R Z7773 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z887,(R Z4722 u124 124),Z887,Z887⟩,⟨(R u32 Z1514 32),Z5733,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2345 u111 111),Z7087,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,(R (R Z4796 u78 78) u124 124),Z942,Z942⟩,⟨(R u32 Z1557 32),Z5809,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 Z2385 106),Z7163,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨Z228,Z3591,Z228,Z228⟩,⟨Z1108,Z5163,Z1108,Z1108⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨Z2637,Z7430,Z2637,Z2637⟩⟩,⟨⟨(R u106 Z476 106),Z3854,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1276 121),(R Z5337 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z1973 u104 104),Z6682,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2806,Z7645,Z2806,Z2806⟩⟩,⟨⟨Z668,Z4510,Z668,Z668⟩,⟨Z1418,Z5557,Z1418,Z1418⟩,⟨Z2198,Z6897,Z2198,Z2198⟩,⟨(R u57 Z3003 57),(R Z7846 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4846 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u79 Z1598 79),Z5845,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2425 u15 15),(R Z7245 u111 111),(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨(R Z302 u15 15),Z3651,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2680,Z7464,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z548 4),Z3883,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,Z5402,Z1326,Z1326⟩,⟨(R (R Z2028 u104 104) u111 111),Z6744,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),Z7693,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z743 79),Z4616,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1475,Z5586,Z1475,Z1475⟩,⟨(R Z2241 u111 111),(R Z7003 u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3475,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R Z4882 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5986,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2472,Z7303,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z346 4),Z3729,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R Z5255 u124 124),Z1172,Z1172⟩,⟨Z1871,Z6462,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7522,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4182,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1363,(R Z5461 u124 124),Z1363,Z1363⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6783,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7730 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4670,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1502 32),(R Z5705 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2293 u124 124),Z7064,(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3534,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1065 117),Z5072,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1718,Z6138,Z1718,Z1718⟩,⟨Z2560,(R Z7364 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1218 120),(R Z5295 u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1925,(R Z6546 u104 104),Z1925,Z1925⟩,⟨(R u53 Z2758 53),(R Z7602 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4328,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1387,Z5497,Z1387,Z1387⟩,⟨(R u106 Z2176 106),Z6834,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2947 57),(R (R Z7784 u104 104) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z897,Z4729,Z897,Z897⟩,⟨Z1518,(R Z5744 u124 124),Z1518,Z1518⟩,⟨Z2350,Z7108,Z2350,Z2350⟩,(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R (R Z4810 u78 78) u124 124),Z952,Z952⟩,⟨Z1564,Z5818,Z1564,Z1564⟩,⟨(R Z2398 u78 78),Z7184,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z249,Z3596,Z249,Z249⟩,⟨Z1115,Z5172,Z1115,Z1115⟩,⟨Z1797,Z6302,Z1797,Z1797⟩,⟨Z2648,Z7436,Z2648,Z2648⟩⟩,⟨⟨(R Z514 u15 15),Z3866,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1282,(R Z5370 u124 124),Z1282,Z1282⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u53 Z2820 53),(R Z7649 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z672,(R Z4542 u124 124),Z672,Z672⟩,⟨(R (R Z1443 u96 96) u124 124),Z5564,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2217,Z6935,Z2217,Z2217⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3428,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R Z4852 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1608 32),Z5852,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2457 64),Z7253,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u79 Z315 79),Z3677,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1146,Z5208,Z1146,Z1146⟩,⟨(R u4 Z1831 4),Z6394,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2699 120),(R (R Z7476 u104 104) u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3980 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1334,(R Z5416 u124 124),Z1334,Z1334⟩,⟨(R Z2051 u56 56),Z6760,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z7700,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4640 u124 124),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1481,Z5662,Z1481,Z1481⟩,⟨Z2252,(R Z7013 u111 111),Z2252,Z2252⟩,Z3076⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3493,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4887 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6006 u104 104),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7333,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨(R u53 Z1885 53),Z6498,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R Z7536 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z595,(R Z4242 u124 124),Z595,Z595⟩,⟨Z1368,Z5476,Z1368,Z1368⟩,⟨(R u121 Z2125 121),Z6795,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R Z7738 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1506,Z5718,Z1506,Z1506⟩,⟨Z2318,Z7071,Z2318,Z2318⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3543,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,(R Z5099 u124 124),Z1076,Z1076⟩,⟨(R Z1738 u42 42),Z6186,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2597,Z7379,Z2597,Z2597⟩⟩,⟨⟨(R u65 Z424 65),Z3801,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨Z1939,Z6588,Z1939,Z1939⟩,⟨(R u53 Z2762 53),(R (R Z7620 u104 104) u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z656,Z4342,Z656,Z656⟩,⟨Z1391,(R Z5507 u124 124),Z1391,Z1391⟩,⟨(R u106 Z2180 106),Z6843,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2953 57),Z7792,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z908,(R Z4752 u78 78),Z908,Z908⟩,⟨Z1533,Z5752,Z1533,Z1533⟩,⟨Z2357,(R Z7122 u104 104),Z2357,Z2357⟩,(R u64 (R u32 Z3280 32) 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30186 ok30186)
