import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s11399 : Store4 := (node (node (node (node (node (lf 548871) (lf 6376087631) (lf 94565516623916) (lf 548871)) (node (lf 12550627467) (lf 8121147495) (lf 102261292744756) (lf 12550627467)) (node (lf 62125695672337) (lf 3375445) (lf 1035930175722389562) (lf 62125695672337)) (node (lf 7047028805) (lf 95666437783598) (lf 8456536160) (lf 7047028805))) (node (node (lf 1171591) (lf 130857454854310) (lf 981879285223211052) (lf 1171591)) (node (lf 1319065) (lf 115457101795695841518534718) (lf 119854284357684) (lf 1319065)) (node (lf 11363464594523139899412) (lf 3375461) (lf 102263037919290) (lf 11363464594523139899412)) (node (lf 44535523106831) (lf 8926167094) (lf 6789194529629104635916) (lf 44535523106831))) (node (node (lf 1646761) (lf 909387) (lf 95665565106222) (lf 1646761)) (node (lf 1400875) (lf 3277077) (lf 5637783606) (lf 1400875)) (node (lf 94905178124557991190806554) (lf 3359091) (lf 8456536142) (lf 94905178124557991190806554)) (node (lf 48933972254741) (lf 119852807913477) (lf 972858889278554132) (lf 48933972254741))) (node (node (lf 14027202705) (lf 8523735143) (lf 95664223289390) (lf 14027202705)) (node (lf 90673421238059478307651620) (lf 3424567) (lf 7516979254) (lf 90673421238059478307651620)) (node (lf 8523341879) (lf 3408255) (lf 8456536148) (lf 8523341879)) (node (lf 104576584825608357357961242) (lf 8926396516) (lf 882795691481989156) (lf 104576584825608357357961242)))) (node (node (node (lf 1597603) (lf 1827030) (lf 837764096744439852) (lf 1597603)) (node (lf 10738679956) (lf 66528440295481) (lf 5637783604) (lf 10738679956)) (node (lf 797232803100295312) (lf 3359067) (lf 981886980059775034) (lf 797232803100295312)) (node (lf 14564335817) (lf 95666438078510) (lf 8456700000) (lf 14564335817))) (node (node (lf 79791760605869320014184452) (lf 66527500755045) (lf 94566456492076) (lf 79791760605869320014184452)) (node (lf 1351717) (lf 3514795) (lf 7516979252) (lf 1351717)) (node (lf 93696104730988573316399126) (lf 3539301) (lf 102262635364410) (lf 93696104730988573316399126)) (node (lf 62128917192777) (lf 8926511158) (lf 8191075022739054264334) (lf 62128917192777))) (node (node (lf 1155085) (lf 614443) (lf 95665967775790) (lf 1155085)) (node (lf 3959775267) (lf 3440941) (lf 8456355894) (lf 3959775267)) (node (lf 12550750362) (lf 3539315) (lf 119853210615892) (lf 12550750362)) (node (lf 12544200348022960848916) (lf 8926298196) (lf 8191291199919214952470) (lf 12544200348022960848916))) (node (node (lf 46732801155093) (lf 16040911023) (lf 95665968152622) (lf 46732801155093)) (node (lf 96768634470540) (lf 3440955) (lf 8053882934) (lf 96768634470540)) (node (lf 1564849) (lf 3539327) (lf 8456699988) (lf 1564849)) (node (lf 14899962058) (lf 8926511224) (lf 8560172045895129923620) (lf 14899962058)))) (node (node (node (lf 303109) (lf 12986944728738600517664) (lf 94566456344620) (lf 303109)) (node (lf 2214813719) (lf 1693419987324829752) (lf 119852807913524) (lf 2214813719)) (node (lf 3557187603) (lf 3490139) (lf 102261293056058) (lf 3557187603)) (node (lf 5302214667) (lf 8926265396) (lf 126451891175526) (lf 5302214667))) (node (node (lf 1187973) (lf 62129454227497) (lf 1035922480349102124) (lf 1187973)) (node (lf 1368103) (lf 3227913) (lf 126451354222644) (lf 1368103)) (node (lf 66524279119897) (lf 3506539) (lf 7516880974) (lf 66524279119897)) (node (lf 5704933443) (lf 119855827861582) (lf 999877188910809102) (lf 5704933443))) (node (node (lf 5301985295) (lf 1663147) (lf 837765195719196718) (lf 5301985295)) (node (lf 11745452195) (lf 3457327) (lf 7516880950) (lf 11745452195)) (node (lf 34638576148527) (lf 3424633) (lf 119855223881812) (lf 34638576148527)) (node (lf 66526963769429) (lf 9060728916) (lf 8191291205416773091360) (lf 66526963769429))) (node (node (lf 3825475609) (lf 13577312605488510795824) (lf 119852807667764) (lf 3825475609)) (node (lf 91277957943850287122169870) (lf 3244349) (lf 8456634422) (lf 91277957943850287122169870)) (node (lf 5570601027) (lf 837764097616855084) (lf 119855223930970) (lf 5570601027)) (node (lf 1826911) (lf 94564442865708) (lf 7969876246530466807864) (lf 1826911)))) (node (node (node (lf 1351813) (lf 13134568226422340206660) (lf 94566456393772) (lf 1351813)) (node (lf 2214780943) (lf 14093884496544902529118) (lf 8053751860) (lf 2214780943)) (node (lf 33538930286629) (lf 3408225) (lf 102263037886522) (lf 33538930286629)) (node (lf 14698504387) (lf 7516618759) (lf 101161714286648) (lf 14698504387))) (node (node (lf 1253521) (lf 15638003880) (lf 95663149187118) (lf 1253521)) (node (lf 7046832169) (lf 3195149) (lf 102261024309302) (lf 7046832169)) (node (lf 33539064487963) (lf 3408241) (lf 119854821228622) (lf 33539064487963)) (node (lf 51132995625029) (lf 8926462030) (lf 8560027921910960783380) (lf 51132995625029))) (node (node (lf 5435957261) (lf 7315693613) (lf 95665028497454) (lf 5435957261)) (node (lf 33538393350181) (lf 3375413) (lf 119854284357686) (lf 33538393350181)) (node (lf 69823216705583) (lf 3219847) (lf 8456503380) (lf 69823216705583)) (node (lf 51133398278219) (lf 119855828156506) (lf 8560081973902582349860) (lf 51133398278219))) (node (node (lf 6107389979) (lf 811059) (lf 8053506100) (lf 6107389979)) (node (lf 8781505959783715618958) (lf 3260741) (lf 102262635085882) (lf 8781505959783715618958)) (node (lf 109964384813188) (lf 94566926385196) (lf 119855224062042) (lf 109964384813188)) (node (lf 69825498701903) (lf 94566456131628) (lf 8191291221909447508030) (lf 69825498701903))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523604059) (lf 94566053494828) (lf 77978150488493595035746308)) (node (lf 14698111115) (lf 8121147447) (lf 102262098051124) (lf 14698111115)) (node (lf 11215841098488869093392) (lf 3391829) (lf 102262098264122) (lf 11215841098488869093392)) (node (lf 13490512069) (lf 95666572099630) (lf 126451354222688) (lf 13490512069))) (node (node (lf 1237127) (lf 127558852591782) (lf 94564711661612) (lf 1237127)) (node (lf 1319057) (lf 3227907) (lf 119854821228596) (lf 1319057)) (node (lf 34638441930803) (lf 3391845) (lf 1035930176393625658) (lf 34638441930803)) (node (lf 100949364644900102929465358) (lf 8926298166) (lf 8560081960708442816524) (lf 100949364644900102929465358))) (node (node (lf 7379454317793767374980) (lf 909355) (lf 95665967759406) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 3227943) (lf 6443089974) (lf 3154485291)) (node (lf 12752216234) (lf 3391859) (lf 8053981262) (lf 12752216234)) (node (lf 51132995510293) (lf 119852807913479) (lf 1044916484390223892) (lf 51132995510293))) (node (node (lf 1812111379) (lf 8523735119) (lf 95665028595758) (lf 1812111379)) (node (lf 90673421184014633310388236) (lf 3277113) (lf 8053850166) (lf 90673421184014633310388236)) (node (lf 8523341871) (lf 3441023) (lf 126451354222676) (lf 8523341871)) (node (lf 104576584825608357357895706) (lf 8926462052) (lf 972867685371576356) (lf 104576584825608357357895706)))) (node (node (node (lf 7158066364012550996100) (lf 53332555800657) (lf 837764097147093036) (lf 7158066364012550996100)) (node (lf 10738679948) (lf 1693419988264484952) (lf 119852807864372) (lf 10738679948)) (node (lf 3691421747) (lf 3391835) (lf 981886980865081402) (lf 3691421747)) (node (lf 15638077641) (lf 102263507337268) (lf 8053981284) (lf 15638077641))) (node (node (lf 1187975) (lf 66528037642343) (lf 94565517000748) (lf 1187975)) (node (lf 55528894341157) (lf 3547567) (lf 8053850164) (lf 55528894341157)) (node (lf 66524279136309) (lf 3359083) (lf 102263038017594) (lf 66524279136309)) (node (lf 12396716465226540187664) (lf 102263507681338) (lf 6789140487533087719438) (lf 12396716465226540187664))) (node (node (lf 1206973497100812292) (lf 109412288176133264657432618) (lf 837765193437495342) (lf 1206973497100812292)) (node (lf 3959775243) (lf 3457325) (lf 119852807913526) (lf 3959775243)) (node (lf 33539064504365) (lf 3252619) (lf 119853479051348) (lf 33539064504365)) (node (lf 12544200349672429617172) (lf 8926396500) (lf 6789140494130157486106) (lf 12544200349672429617172))) (node (node (lf 10182981044251920580612) (lf 62129454063665) (lf 95665565597742) (lf 10182981044251920580612)) (node (lf 95119165653132) (lf 3473723) (lf 8456536118) (lf 95119165653132)) (node (lf 1564833) (lf 783720902088310828) (lf 119853479100506) (lf 1564833)) (node (lf 14899962010) (lf 8456699911) (lf 828759092486406192) (lf 14899962010)))) (node (node (node (lf 565253) (lf 12986944728738600452128) (lf 94564711563308) (lf 565253)) (node (lf 2214813711) (lf 1040507) (lf 6443139124) (lf 2214813711)) (node (lf 3959873587) (lf 3539291) (lf 1035930175722487866) (lf 3959873587)) (node (lf 6107521091) (lf 6711312389) (lf 126452293828710) (lf 6107521091))) (node (node (lf 1253509) (lf 66527500738633) (lf 94566053969964) (lf 1253509)) (node (lf 88859811084653856798556166) (lf 3260681) (lf 8053981236) (lf 88859811084653856798556166)) (node (lf 11511308765289750265880) (lf 3539307) (lf 8053751886) (lf 11511308765289750265880)) (node (lf 5704933395) (lf 9060483150) (lf 6493992585651732906004) (lf 5704933395))) (node (node (lf 783705509597364358) (lf 15973564586) (lf 837765196256067630) (lf 783705509597364358)) (node (lf 12550791339) (lf 3522863) (lf 8456405046) (lf 12550791339)) (node (lf 4228341815) (lf 3449251) (lf 6711672916) (lf 4228341815)) (node (lf 103971162662587912732344344) (lf 119855827910746) (lf 6789194542823244169252) (lf 103971162662587912732344344))) (node (node (lf 10268893333) (lf 974947) (lf 6442893364) (lf 10268893333)) (node (lf 7010555477762724118670) (lf 3350935) (lf 8456699958) (lf 7010555477762724118670)) (node (lf 13356277955) (lf 94566926155820) (lf 119854821310554) (lf 13356277955)) (node (lf 53332690034767) (lf 94564711301164) (lf 882806688208945208) (lf 53332690034767)))) (node (node (node (lf 1613957) (lf 13134568226422340206628) (lf 981879283209945132) (lf 1613957)) (node (lf 4228128791) (lf 14093884496544902529086) (lf 8456405044) (lf 4228128791)) (node (lf 33538930286613) (lf 3440993) (lf 1035930175722520634) (lf 33538930286613)) (node (lf 13960298692) (lf 8926462004) (lf 101163324899384) (lf 13960298692))) (node (node (lf 1384593) (lf 892971) (lf 95663954493486) (lf 1384593)) (node (lf 7046897705) (lf 3244301) (lf 102261292744758) (lf 7046897705)) (node (lf 94905178124558541550665770) (lf 3441009) (lf 8053850190) (lf 94905178124558541550665770)) (node (lf 46734814781461) (lf 9060679758) (lf 7231952420594004721684) (lf 46734814781461))) (node (node (lf 5436088337) (lf 8523751535) (lf 95665565368366) (lf 5436088337)) (node (lf 26941055082509) (lf 3424565) (lf 119854821228598) (lf 26941055082509)) (node (lf 8523341883) (lf 3416479) (lf 126450683117652) (lf 8523341883)) (node (lf 52232909840411) (lf 7516979205) (lf 828752495416639524) (lf 52232909840411))) (node (node (lf 50031738707979) (lf 679987) (lf 8456159284) (lf 50031738707979)) (node (lf 1450033) (lf 3342661) (lf 102263037739066) (lf 1450033)) (node (lf 127008023044291) (lf 94566926450732) (lf 119855224127578) (lf 127008023044291)) (node (lf 6510338127) (lf 94563637575724) (lf 999907975236386886) (lf 6510338127))))) (node (node (node (node (lf 1597575) (lf 8523604047) (lf 94566456148012) (lf 1597575)) (node (lf 14698373275) (lf 8523800679) (lf 102262634922036) (lf 14698373275)) (node (lf 11216124826914795094032) (lf 3424597) (lf 102262635135034) (lf 11216124826914795094032)) (node (lf 14027399365) (lf 95666437914670) (lf 8053981280) (lf 14027399365))) (node (node (lf 1368199) (lf 1908841) (lf 94565516967980) (lf 1368199)) (node (lf 11208532131) (lf 3293443) (lf 119855223881780) (lf 11208532131)) (node (lf 65425170178103) (lf 3424613) (lf 1035930176930496570) (lf 65425170178103)) (node (lf 1712209) (lf 8926396470) (lf 7231952416195958210572) (lf 1712209))) (node (node (lf 1812045835) (lf 811083) (lf 981880382318624814) (lf 1812045835)) (node (lf 3959791659) (lf 3309863) (lf 7516831798) (lf 3959791659)) (node (lf 12752216218) (lf 3424627) (lf 8456699982) (lf 12752216218)) (node (lf 12544200349672429731908) (lf 8926265428) (lf 8560262109091584475156) (lf 12544200349672429731908))) (node (node (lf 10134659219) (lf 8523735087) (lf 95665565466670) (lf 10134659219)) (node (lf 90673421238057828838834188) (lf 3359035) (lf 8456503350) (lf 90673421238057828838834188)) (node (lf 12819325103) (lf 3473791) (lf 8053981268) (lf 12819325103)) (node (lf 104576584816600607743361050) (lf 126452763656294) (lf 90166127984676) (lf 104576584816600607743361050)))) (node (node (node (lf 106501) (lf 53332555735073) (lf 94563637772332) (lf 106501)) (node (lf 10335977612) (lf 1693419988264484920) (lf 8053702708) (lf 10335977612)) (node (lf 3959857203) (lf 3440987) (lf 981886981401952314) (lf 3959857203)) (node (lf 1663051) (lf 8926167092) (lf 8456634468) (lf 1663051))) (node (node (lf 1384583) (lf 66528037642341) (lf 94566053871660) (lf 1384583)) (node (lf 92370051022980) (lf 3383707) (lf 8456503348) (lf 92370051022980)) (node (lf 66524279136297) (lf 3391851) (lf 102263038083130) (lf 66524279136297)) (node (lf 14027391120) (lf 102263507779642) (lf 8191210130727875624974) (lf 14027391120))) (node (node (lf 1187981) (lf 1958091) (lf 837765194645454894) (lf 1187981)) (node (lf 11745468587) (lf 3522861) (lf 6443139126) (lf 11745468587)) (node (lf 173726931255340) (lf 3375481) (lf 119854284357716) (lf 173726931255340)) (node (lf 118761685827734) (lf 8926462036) (lf 6789140497428692369440) (lf 118761685827734))) (node (node (lf 83572884127876) (lf 13577312605488510992464) (lf 95665968250926) (lf 83572884127876)) (node (lf 96768634421388) (lf 3506491) (lf 126451354222646) (lf 96768634421388)) (node (lf 1515681) (lf 94566925893676) (lf 119854284406874) (lf 1515681)) (node (lf 14698496154) (lf 783720901215895596) (lf 7231952435987167510576) (lf 14698496154)))) (node (node (node (lf 1155205) (lf 827491) (lf 94565516869676) (lf 1155205)) (node (lf 4228128795) (lf 1007707) (lf 6711574580) (lf 4228128795)) (node (lf 31339638579237) (lf 3318163) (lf 102262098362426) (lf 31339638579237)) (node (lf 6107521035) (lf 8926298164) (lf 8456700016) (lf 6107521035))) (node (node (lf 1384581) (lf 66527500738601) (lf 94566456623148) (lf 1384581)) (node (lf 88859811120682653817520134) (lf 3293449) (lf 8456634420) (lf 88859811120682653817520134)) (node (lf 12416516248) (lf 3285391) (lf 8456405070) (lf 12416516248)) (node (lf 6107619411) (lf 9060515918) (lf 738671706776043540) (lf 6107619411))) (node (node (lf 79174434898054) (lf 7584194661) (lf 837765196658720814) (lf 79174434898054)) (node (lf 12550758563) (lf 3244337) (lf 119853210615862) (lf 12550758563)) (node (lf 69823216705591) (lf 3473785) (lf 7516979284) (lf 69823216705591)) (node (lf 14564262040) (lf 119854821228549) (lf 792723698397610020) (lf 14564262040))) (node (node (lf 14563877013) (lf 974931) (lf 6711328820) (lf 14563877013)) (node (lf 8781505959783715651750) (lf 3547567) (lf 102260219166778) (lf 8781505959783715651750)) (node (lf 1613893) (lf 981879285692973100) (lf 119855223963738) (lf 1613893)) (node (lf 69825498701915) (lf 94565516607532) (lf 972878680756518968) (lf 69825498701915)))) (node (node (node (lf 188423) (lf 13134568224772871192612) (lf 981879283478380588) (lf 188423)) (node (lf 4228128783) (lf 14093884496544902398014) (lf 119853210615860) (lf 4228128783)) (node (lf 31339638464533) (lf 3473761) (lf 102262098395194) (lf 31339638464533)) (node (lf 13960298636) (lf 8926511156) (lf 122052435230812) (lf 13960298636))) (node (node (lf 1646737) (lf 909411) (lf 95664222928942) (lf 1646737)) (node (lf 11342766245) (lf 3260685) (lf 102262098051126) (lf 11342766245)) (node (lf 94905178124558541550665754) (lf 3457393) (lf 8456503374) (lf 94905178124558541550665754)) (node (lf 51133264076869) (lf 8456355847) (lf 7969822183543728963604) (lf 51133264076869))) (node (node (lf 5436219409) (lf 7584211023) (lf 95665968021550) (lf 5436219409)) (node (lf 33538393350157) (lf 3473717) (lf 119855223881782) (lf 33538393350157)) (node (lf 4228309039) (lf 3359103) (lf 7517012052) (lf 4228309039)) (node (lf 50033349713947) (lf 7516979207) (lf 7231952429390097743908) (lf 50033349713947))) (node (node (lf 12550627475) (lf 13651140118577370775602) (lf 102260219002932) (lf 12550627475)) (node (lf 62125695688749) (lf 3457359) (lf 102261024522298) (lf 62125695688749)) (node (lf 5436416069) (lf 95666437521454) (lf 7517012064) (lf 5436416069)) (node (lf 8523620447) (lf 981879282806997036) (lf 999913472794525776) (lf 8523620447))))) (node (node (node (node (lf 1597587) (lf 1827034) (lf 837764095402262572) (lf 1597587)) (node (lf 10403094669) (lf 8523800631) (lf 102263037575220) (lf 10403094669)) (node (lf 11879702701) (lf 3277145) (lf 102263037788218) (lf 11879702701)) (node (lf 14564270277) (lf 95666438012974) (lf 8456634464) (lf 14564270277))) (node (node (lf 1630343) (lf 62129454243941) (lf 94566053838892) (lf 1630343)) (node (lf 11476967587) (lf 3416479) (lf 6711672884) (lf 11476967587)) (node (lf 93696104730989123407855654) (lf 3457381) (lf 1035930177333149754) (lf 93696104730989123407855654)) (node (lf 62128917192783) (lf 8053506055) (lf 8191029986742780477454) (lf 62128917192783))) (node (node (lf 9597722763) (lf 811051) (lf 95665565122606) (lf 9597722763)) (node (lf 3959808043) (lf 3375405) (lf 8053702710) (lf 3959808043)) (node (lf 104466155389082) (lf 3473779) (lf 117654455763028) (lf 104466155389082)) (node (lf 12544200349672429731860) (lf 9060483156) (lf 8191246163922941165590) (lf 12544200349672429731860))) (node (node (lf 1220629) (lf 7449731119) (lf 95665968119854) (lf 1220629)) (node (lf 96768634470564) (lf 3391803) (lf 7517012022) (lf 96768634470564)) (node (lf 1564857) (lf 3506559) (lf 8456634452) (lf 1564857)) (node (lf 104576584825607806998102042) (lf 8456699909) (lf 8191210142822503530532) (lf 104576584825607806998102042)))) (node (node (node (lf 172037) (lf 12986944728738600517712) (lf 94566053691436) (lf 172037)) (node (lf 10738630796) (lf 1693419988264353848) (lf 8456355892) (lf 10738630796)) (node (lf 3557187619) (lf 3473755) (lf 981886981804605498) (lf 3557187619)) (node (lf 6107553867) (lf 119855693643828) (lf 8456700004) (lf 6107553867))) (node (node (lf 1646727) (lf 62129454227529) (lf 94566456524844) (lf 1646727)) (node (lf 94569074278532) (lf 3211529) (lf 8456536116) (lf 94569074278532)) (node (lf 66524279136281) (lf 3457387) (lf 6711574606) (lf 66524279136281)) (node (lf 6107603027) (lf 102263507845178) (lf 8191291195521168441358) (lf 6107603027))) (node (node (lf 1417357) (lf 1958059) (lf 837765194913890350) (lf 1417357)) (node (lf 12550774955) (lf 3408175) (lf 6711574582) (lf 12550774955)) (node (lf 1564735) (lf 3408249) (lf 119854821228628) (lf 1564735)) (node (lf 66526963769431) (lf 8926511188) (lf 8191246169420499304480) (lf 66526963769431))) (node (node (lf 3825410069) (lf 13577312605488510992432) (lf 95665968316462) (lf 3825410069)) (node (lf 91277957943850287122169894) (lf 3522875) (lf 8053981238) (lf 91277957943850287122169894)) (node (lf 1450145) (lf 94566925910060) (lf 119854821277786) (lf 1450145)) (node (lf 53332555817045) (lf 94563637559340) (lf 1044931877553012784) (lf 53332555817045)))) (node (node (node (lf 1220741) (lf 57731139018789) (lf 94566053740588) (lf 1220741)) (node (lf 6375612443) (lf 1007675) (lf 7516880948) (lf 6375612443)) (node (lf 31339638579221) (lf 3375457) (lf 102262635233338) (lf 31339638579221)) (node (lf 1794251) (lf 8926396468) (lf 828759095103651888) (lf 1794251))) (node (node (lf 1646725) (lf 66528037642281) (lf 94566456688684) (lf 1646725)) (node (lf 127005338427555) (lf 3326217) (lf 8456699956) (lf 127005338427555)) (node (lf 1531963) (lf 3375473) (lf 119854284357710) (lf 1531963)) (node (lf 48933972369477) (lf 9060614222) (lf 7969732111551181389844) (lf 48933972369477))) (node (node (lf 3288473613) (lf 7584194605) (lf 95664223191086) (lf 3288473613)) (node (lf 1417261) (lf 3309873) (lf 119853479051318) (lf 1417261)) (node (lf 4228341807) (lf 3506553) (lf 8053850196) (lf 4228341807)) (node (lf 1794139) (lf 119854821228551) (lf 7010555471708161441828) (lf 1794139))) (node (node (lf 1269787) (lf 974899) (lf 7516635188) (lf 1269787)) (node (lf 8781442908838841073806) (lf 3227973) (lf 1035930175722340410) (lf 8781442908838841073806)) (node (lf 11953868501719538221060) (lf 94566926286892) (lf 119854821408858) (lf 11953868501719538221060)) (node (lf 6510338139) (lf 94566053478444) (lf 8191246185913173721150) (lf 6510338139)))) (node (node (node (lf 319495) (lf 130857454854342) (lf 981879284820557868) (lf 319495)) (node (lf 1318945) (lf 14093884496544365527102) (lf 119853479051316) (lf 1318945)) (node (lf 11363464596172608782372) (lf 3490145) (lf 102262635266106) (lf 11363464596172608782372)) (node (lf 13557596300) (lf 9060335670) (lf 6789140486433576091660) (lf 13557596300))) (node (node (lf 1384601) (lf 1007727) (lf 95665028235310) (lf 1384601)) (node (lf 11879653541) (lf 3326221) (lf 102262634922038) (lf 11879653541)) (node (lf 94905178115550791936065562) (lf 3482023) (lf 8053882958) (lf 94905178115550791936065562)) (node (lf 51133264076821) (lf 9060728910) (lf 828743701471100948) (lf 51133264076821))) (node (node (lf 9731956877) (lf 7584210991) (lf 981880384332185646) (lf 9731956877)) (node (lf 33538124849165) (lf 3522869) (lf 6711672886) (lf 33538124849165)) (node (lf 69823216672815) (lf 3383707) (lf 8053882964) (lf 69823216672815)) (node (lf 104576584825608357357961290) (lf 9060728928) (lf 7969822192339821985828) (lf 104576584825608357357961290))) (node (node (lf 14698111123) (lf 8523817079) (lf 102261024309300) (lf 14698111123)) (node (lf 62125695672361) (lf 3244369) (lf 102261292957754) (lf 62125695672361)) (node (lf 5973286981) (lf 95666571755566) (lf 8053882976) (lf 5973286981)) (node (lf 69825364451407) (lf 94564711317548) (lf 1044957166320730204) (lf 69825364451407))))))
set_option maxRecDepth 524288 in
private def p11399 : Prog := (q (q (ReplayFast.packedGroup 6 0x4ac141828c80b305fc02c40f3822603ca0bbc1fd02ed074e1408228816709540594183840a16720b9c297043103e60c1817281e703140aa813a8097078c15382a08003004c17a82b10002012a02cc059009501ce07c824f01e501b61b4829e80b301cc0e9404180b2003201fc0450019001e01f804102f2001c036405f835e0c22023c05f008d014e00c801501d5011e02380528b27194c1374583865e0bac09f430784aa160a041c2e505b1018603081ac80ff020c03f800a85ef096c13f861082e705cc0bc407385ee0c1a032c07300c90d6e1ad8362867f0d34147430986120cfa1a3c593068d0c6e1ad831a8cb308b414546578c8e0a2a32ac28d0ca70c5419d4651822e0ada327c10b056d1936062813a8c97089407d826e8b07096c13f822d0b061842322c175033d0ce6322836485f30be419c46418c820d8a324c22d0436191c14640b3845a02ca323c2f9069d18e61a186388c8b0c941374583866e09b2179c2ad0b05035606a8148857f09440ce406b80960bcc15f403b808200ec0d6406380c601aa02ac04700be0152321c61106ba04ea05fc0e901d602fc0564641862a0a3231fc2b7069912c618a836285830a7c2588212857b0af4160463d84ea09040ef463b8186014213bc313062218941b382768c7302a410d46378156086a0bbc16102ed18d608583448c67058c14e427782b60a7c14e824304ee0502318c16304ca0a7a317c157018e0c7a316c079027d0aae0d781e084970aac1254627848a077a306c287050616522cec2630c19158e0b4861c88ef0894110435b862a0a3a028c05104ce03c211dc04f019a041c074413d822604f20fdc23b03f6138211dc4d104760d2c27884e1047613640f781af052613bc13f81d10b3a0d6c23b44bd81aa050a01cc03903a910060cb84ec8477081c0f884e109e20a4c277827f08ee134427381d1042a10043048077010a12f40ad810d053a0d941b1836106860c541a282e7051e06e409e8141023208ec10e4401840e1384273821509de13440e8847709e207c42b1820f098a06940e8827f0526098c14c836306c2065c30482ff05ce13b403b808504f6100425e80c5029604fa310c31505d1158e13f81f1062e18042b1460f819e050a1adc2ff061a0d8c1ad42ff860a0c541a281c7022e0a3a0d5c2ff0355158e14c8263098913b6027819c86bf18041adc1df04820a621a9c31103c10d4604286208053012c1798028845308a414642d7819e0522152c34f051d041615282d70209034e06981428697065c0f44349821a05020fdc1fb09890d1e0e881ef041d0d060d7833f831e077a19ec1d105150cd606381408667054c313432383fe158a18fc29709d90ace12f860e84330544159417785260c7a059c2150431012e0098176801b0034025401f803e02ca05ac01f016901ae007806a853b0a4c14e430386b60c0a17cc35b06450ade1af82b685ef0cd417c42bd866a0af2151c34b05450bd61a582f685870d2c16142df85ea0b7a166c2f505990cbe19f832e864b0cfc19e431586a60d4216dc35305b50c161a9830485f70d4c19242f385e60bea16bc31505ad0b1618a82c484fb0d2413e4331868e09f215bc34104f9092e199824a856b0cc41254029856e00a2152c2b50051000e152800285470a8c00146198526186209dc2970275050614b8140827b0a5c09e413f852e04fa150c2930541078e14a81e283cf0a540f341df852a077a0f0c29503c1079614a81e48437085410d421d842a0872032c01700c917e606780e680a70084029405580420152036c01700d902b600c80ac815f00640574179803605e22fbc259015603822d6c5ad0bf206842fb462b8c020c8205ec06f01790b7616e82cb867e0b2a17ec33f05f90d6600a801906b118a608f8327864e0cfc16e460b8c1609f2157c2af00510d6606780ea86130c241af8317041d0d0e19f832685630d2c158802885ff0bfc01442b986b60d0c13e42af85720aba170c35305c10d161a9834504f90ae61ac82b885ff0ac41a582fe8c4f0a54089807909da0784177c2ef05ea0c4a30ac29702aa0c7a2c9c59306110cae125826d0c2a0caa312c2f505dd0b4614b815505a1185e06986168c4712640f784aa8c43052412881ec8c3f096c14c432f865e092a0a3c0d302ca051a30ec0cf0c0d186e1af8308853f0a4c14f461984c60a7a18fc28705390aa6154831e8537096c306428584ca0a4c143815f05350986149828504c20a6a188c2a906210c2e1ad830a8c2f05940a142a7854e0c2a19bc601066d18561af83368c27096c308c29305350b4e0b0847885570aac169460f818603f4077432d865a092a171c24b061e0cfc19742d1822604ea159c0c70226050214cc293053104ce19f82d080cb019403640bd826600a417183350565029600c80bd014a02b207bc0cd04d203da306c293050e0584150460b868a0d4c17442e586be0b922c9c35f062d0a9e15383608b23085412c860a8ac70a4c131818f053209d40ef44ed80f20502258c601062d0ab6156859086bb0d84173c35b05cd0ab62c982ad02c213b2156c4b10b2607f413f8293053a0d74156834d0ac60a3c09584ec8c1702ac10e4609832e07b2303c04f01d118160e8812b051d158e0e885628c070a4c13280c30536092c1b0832d86b60cb2300c35f06b90fb606380c507d9) (q (ReplayFast.packedGroup 6 0x191c0598659068a04bc0b881b500b103260aa82f706c20b9c1b2825b04ae0362058c01d02aa0a0c089823503ea18541b182e1062a007c2ae8497025601540bf812703a6105411280b1055a013c111822101f209340cf401f8506007a052c29704ca031c1974055822604ac05581e30296034c1744029820a007600e80a500aa055417b8363062a044c064827b07820f0c01440c98506152c302849e80ab029400e828301920744250812b051e0d343008054819300742a640a5803a03d42a4405582aa079a014c15505ee0d941a183630506044c14b82150b3a191c18380b3068a0174097812d035205c4014401f82260a5c0f781f5035e182a00ec15505060d2c304819703e201dc0f486150182031c0628363062a007c02a801d048608ec0f5845680ab03d4128401f869607c430a8363062a0a0c304819703d20314063823500aa0744147812b07ea08ec21f401d8226055417b836105ce050406280c90196091c09e817306c60c541708283052e074413d834505160a3c0d981b1046e08ac095814d05e20b0c00f8129003a0e4c1514055846a07f430a836105ce0d8c18a855d02aa044c03b814102e603040628459082a041c07380e9092e029402a812b01ee074c17940d981b203ca128c2830aaa154c249812b0c8d090e209830907dd012e0a082430492012a11ac0f50aa9087e134822083cf18441318536812f03f431d405181ea139407a8051029e138404b82f682d309a410f41438226050207ac05101ea050c2c3816508ce097c0b484ad0c3a160421480fd08ed050e0a181af052603d402881650506053c0b381690c3a080c14e836303ce15f423084a7084604ac16780fd0b2d079e1b18293042a0c3416784a8828703d4028814f06a215b424e82f7022a15aa098c22d0b25036611680d881a70b6c08f405180a204c426a84e5046a0144272827f09c2096c14c809785be137a028c0510c1e025a028c1e70852025c0698143028a119c0608077010a15c40ae858701fa014429e4245861606bc0f282450c71079e1288097035e0a4c141860f028a01dc0b08203053a0d8c1b0830b03ce091416784a9094e034c1864251812e0d4424e856d0c1e106c150856a8263025c0428144812f03d404b84e481eb025c2c0813101ea044c14182150c720d3c04b8587061212b2098c0970b0e15c407a8153012e03d42c081130c1219142568077028218841844097812e137c04b8130846b07fc261410584fe094204bc0f5022604140aa82f7012e09f413f82510ad5041607a827f04fa15b42be8105084a044c10a863906c2055411a8610820b06bc1ee83db020a12a2239c64905ed09f613e84df04fa04c627080f502620b7e08a847284fb11fc07a827f05be09f223fc0f502aa044c254827b094d07a60aa811303d207b40f880770bee0a7213dc09705ed03d625c851902c2146428a82f706c60a4c07a80970a2103d613d827908fd034606880f48c17185421d8363047a0d120dcc1b90c0f08b432b80b28bef0d740a042518406054c0898297035e01e412881e704920914305831e84a3054c089807904a1118e13f861e88770a5414c83630c0e0d82193c0ab0c6e0c9c0904083821a0314055813f010604821f8c15b03c50cc60ac8265018e190a186c22d04aa096c1b28115064a0fc421d80fd04dd0456116825504fe0d941b1809706860c5410d8115051904160a58104846b099411a42df821a096c13f860900ee0d2c0f8829906c2025c173815b0282078c06384230476118213ec10d032e182403b81e902b607c414e836105ce078c0a08425018e08d611d846284670d1418681de812f08b410a827f05260d941b18343062a025c1a2413182b60bda082c10d018a09fc149821504b202ac198827d06860b2c16f86250c6e17dc072811f027608d4119805702620564082464b827e0b94190464986c20b9c0f140f1831e03c2322c0c7018a119c11d84288c6b0954197427780f2080c13b81e08c4f07fc1a04607868a0c2c31345f984ca18420c3c18703a911fe23f82cf09710bbe17782aa8be7069c12e85f2809301243224347834e07cc1a381b681d703ac0cf45f58506193a0dbc1ef036d0c76192831c84cf03ec05485f8836f07cc1a0419d832e067207ac0b701e903c6133832e812f0a2c0db80b28127025c04981df049203c20e4c00f00260722140c22b05020a322f8c0790401172e0ba818d0092067a15fc04f057e181a2dfc18d0c8916f612a822d04d9164e05982f985f209b223bc255045a164c18440ef82660c94077826f016211da128c297061a0c4c1a28625048e05020dfc6250c5d06f60df81bd0b7d03ae12880ea8b77006400a80ec859f0a0c31a405180a2080418582ce837f16fc0df81c30be106f62dd81bd0b7916ae2e580930b5508060d78201031e079a2f9c32504e1166e12a86488b33097c137400b804e05ec00542b78b36166415b45bf8bea16fc0e085f28c730a540d782b883d708b412a859d05ee03ec1b2863901cd03661a183250436036413740f584d203d432582208333066403f81ea833306640f4464d832e013c0cf424b831e092c0284647845a190632082f68b070a5c2c1459d84b6095417b822d06710c26116817e85eb195413742a184b208b40bf86470c6d08a6116815f02fe086625882f683c704340a5864c82ff) (ReplayFast.packedGroup 6 0x168206dc01b01b6037407e822906d9037601a8033026a005400c839706f202ac09585db01ba167a06dc031019a00d4084801b050a0d8c18a8033026a057c13f859d072e0de409580da831300dc000801b02be16ec02980fb019e06ec2ce83aa806f06241ac81b5006a00dc11c827f00360994066803102120e941d180150032095411685d905ea168c2f78119037106d61d280fb0b76006c07e836e831300d401b823904fe006c00b80190376062407d80fd0b760ddc1b8836d045a05640da86410232046c2dc41bb84fe006c00b8015075a0e5c0ac810d0bf20d84173833500ee02320c4c3a3006a00dc11c827f0036099400b8255045a167413782f502b20cec1c582fb0312086a0dac10d066106c60b185d681b7006406d85d3042e0a3200dc0cd070e03341c080cd06fa03341c2825504b6005c00a8019006a00dc0d8836b01da03ec1c48239003609fc11682f5031304640c441b1819a0e14055801b819a0e1412a82150526005c00c801b006a00dc1c4823904fe08b42cd821b0b7217a419081bb0ca104e612d826e819b06c40ee81b1019a0db40668373036a0dd40d781b306de04ac09c41b5802a006c0cb819e836306c41f183c90c2e06d209cc12d027106c60ea81e703e20d2c0d841e783d207541c681b3027a04bc1cb41d583d207540f383a083ab02ac0f48033006a04d40198017003200dc0ea813d0b6e178c08d85de83d30e6c055839b03d2052c30b83ae83d30f3400b8019003617842da81c30bc9036e00a8019003617742d280db0bd9079e1e480cd06e60a841e541dd819a0dea0edc1f90771076613a861e83a707e406541bd842a0d120dcc0df06d906d61d18029075506ce1d483e9079e0e740958035006604d400b801b006e07540de41b1873a0e440fa838e819b033402941a9840608141d84189823a170a01fc2bd007d04c612a8130830302ac2054039807205ce0c481ac82ab055400441718ace15a4116856082ab01442ac414180a2002209cc051078904b613f81f503de04f40a6833e820f04f414740d98bfa16c40d085fa8197098c06c40bf82b618cc1ae8334817305840b18446810b07dc0fe857a80bb0174294808506a215da02ec59502b60172058c36105ce0d8c16d836505960d0c12c80c5021a052c055806705a2038408f8057024208740c080b901790216004859503ea0a54042858b042a12cc2b281af017e0d84277860d019502160b084ee80bb00242ca80b10966043405f836105ce078c219823b08d6031c02e8085066902fe30c8542816307c40fa834b0aed021611d808506c204b40044085827201dc04282e70c120c7c2bb408582b208ec23540098956021428b8171010a145c08681070ade0554213864d0802013c304818500ee05e400480bf018202c40a04155810a145c05881e2824f085431a41078a76021428b8107062217c42ab40b18c4a0da40588588820f12ac2c482ed010a145c08383f1084d041e2c4858506ce021428b810704e6184c0aa84e2820f041c2c2858904b605cc1b382ed010a145c14b823b08ca15fc0ac82550362050415a81f103b6049a083c0850a2e031c062810708c905ce04285170226138a083c23b084d02162c48085028e119405883650266060c21381a90b0a025c29d40b1820e138a042c0b1010a15ba058c589040615fc05884ab035206c41b18183084e096410a829502ca138c23282870216180c1a281d902e502c60eb84ab097a081c0d48183084e15fc05780b082e706a40d88361061601dc0b941b18c3214ea0d4c58902c2138a0c1c04f019e02fc2b184bc82e70aac2ab417182b616220b6c27f043219620a9c4fd0002133202bc0e500ae03820a6c61b06bd03d615380f4827b0744028413b84b6099422c412f84fe118c2588658825b07f430a8631088d04a60fe8630824f0d2c2b74107830614ea082c44702aa114a081c23b08b503de12d829e81eb098c0ff829881e7056c0b084be81cf039c28940eb822a118a073c5270a4a09fc291850103a2039c2318363062a196428d40e78a4e081427b40d984fe0a62065c10b057102c605585e680cf096431b405584b218dc0558628807b054c0a04039807a00e2014c15300aa03d403381d100020a0c0898297032e0d2c30481f100ee00a405884af02560a3c1a782e702e6078c0654029850600a42a084af034e04ac18d820e8053181c32c817506ae00a40cd405580ce03d40e88153000216341418609096a01dc0958055051e10d41a7823b05ce05cc23640d384ba069c13640b1837202c2065c42f047611a2033c0f503a2000414180670af215d411682550cb2181c1aa81750686086c25280a901561084044c04f01d5019e07a81ef035e0744000828302260a5c065812b051e0d3c1a68303048a0adc0e3807702da019c04440cb896a12bc058c2150c7e196202ec0c70275016612e81a70b79012e12d826c80530aa40d2820e803f07e4245401d85ee0d8c18a830704161962000c01d0052007c0fa815501620bdc1b082e706c60c54141811300b2032c18386590352082c0258155060e167402e82f706ca0d0c0598255042a0d8c1418113052e191c1a2812f025a000416a81dd014a040a065c1130826032611d862f08ad01660aa847301921252014c15501620bdc1b1831506ca0d0c00e828302260a5c0148553042a))) (q (ReplayFast.packedGroup 6 0xf40f781af004a017413f80d503ea07ec035812302e20b5a01ec05d03ee125c2b3827f0306140c03c810d017e08ec22c403380ee00f2005c29b06c60c541b283250266002c24a80590911002e12b825b054204ac0bf8033050208940e784ff0016115c0ae80970a5d002e0b28147010201f42a3800b0ab50086010855080870094010c4cb02c212442a7854d0a9604ac010403f826216fc0b54005800a010a01bc005007d00be0028036805704241074005800a00ac01781ac80c3118c13f816e8077078c0254019880219340c2804f0076018400c404b80960fdc03a81830909012e02e80650946026400484b700960d9416980728097002425b825701ae0c9406f825b00ea1214138804b0c2e037204cc0650c46128a03ac0750011023e0fa830f06ca07640ef4075896e0194251807902b601fc24c4065896e0d2c0f8848d06a212140ad861906c20b9c1a582090c1201dc032804f07ee026423c4065832e06740cf818501f2036c047807500ca0732028c051001105e611582270a3d014602881778ab2124c26681610012154c09580210aa905c603b807e815b06bc0fa80ac81370314086814b013505be258833c82d70854116832a825b058c09640af815e125a05ec0bd0a11059e1348252819707fc06540f583fe03d41a0412d82c21112089c57909b2000428540d189a204b4281400b81a2002c0b4403d822600f2035c43b047e01aa0afc0c50a090566304820682af0c241fd414f829e143a0a2c14509f505562e0811d0bc5054e055825901c9032e06586268217069c1098319062e0c2c08540ad829a02b20a8c2ff06c503c612a80f0829f15ec01484dc81970c441b380ca817b02f42b941458a8a14d401484c8828700042604107845a019a082c107020904d6104834a81230a5c048412d800200a42b3410782b6041a066c1f503de06bc066407580ea061a08dc27f02ee04ac1ad406d8c4a01b202fc1ef00bd042e30083228213053418b410782c61142082c52b02ae11b202fc1f300bd01fe0f7807e80ab095c02a40f185f2086a077c03501de14b40a884f281df00d423740bd8002135a007c00f017903b612a82570125036606c809281c3031407040e9818a160a06fc1a70919037606e80fd012608b41fb40dd887a08b4220404182fa010206dc0a3035903661168227086103560d7812c80ff06bc03f409b83de026a066c06b087502ce0c581ac815f0fbc07e8438815b0c5c10840a782160a1c21d409b83ee01e4177862c813303140a1401b8936106400d8506812b07f407b4093885e0ffc211842b085a096c000840706a210740418363062a10bc14383f3082604ac0834047844e019a012c047004a11ea023c02503060fe424d84b7095e12d430b8257027a0a0c32c822d08860d541928054806704ac141828e804b060c012842f06a2108414a8215086e10d41168419035e00cc2024025804a163412b83510ac2055430b846904be03f4023830f064a09c40d38540808f15d40db8540804b0d440128077008e0a54049805d001215a40d781ef0c2e11bc061825f01fa0254187808503c1025612c80ab06860b2c09385910b96038a049c04701260854278810b02560a0c2b38639027a0a92049c22d00ce0d0c1aa82fb06760c2427280590991011e1a885790af608b4033834306aa0c2426e402581aa02bc0a2814f028e096410a8351008e15ec02e846f0186097c07e80250a89011e0a281470156024c0fd812b02ce05ac2e6808b008e16aa049c14704b208b403382fb06860cec1aa817f00aa1122048c10d0379020e13f81f50531018e12e81a700c501ae120823d04650106035804080ff01bc0fa835280e707d4037829d053e0c4431e406f83ea0d9c14e81f506ce0a7c131828703ea0d9c07b84c480c7083c18e826c80ab03f42cc40138026003c09e81ca80230044009821c80a706bc0e4401582420b74072400b802a002a021c015033100fe00a807e806f00540214035820a057c0ac84be806705fc2fa834c806301440a9402d8296020a013c0950125009614a824a80470a54078402184fe191a00ec4630c5602ca002c01d000a00bc0cb8179033500760108023040e00cc0d4801d07a60ecc0128035005a18641b0830b004e169c0488201078d009e01380230132171c0d085c8805b0084011809d0136169a012c027004a00840b7816b0b5a01cc0b18382803b06a40188037077609fc1db802d005e0ed411c801d045a17fa01bc161073d00c60138025004200c401b803502de05ac03985ad02c2058c1bf40378042008c10685af0132172201ac027004217442d481a10b9d00ce10383df07b20efc0f9803103de0f42018c0270042036200dc5610156096408680c5029605c4033832700aa0c84194806f05ca0b3409f805701ca00fc031401981da03a405380ac802b00540d94017831e0b8c0db40158036099400a80170b76014c02e83e301f6033c12a83af02b200641f282270672098200cc017002a014c06783af0012006c0ac83e300ba095412780c10b7603ec13280ef06ca076c07b4017802a0dec00d8017002a03f402e4017802a0e6c00a837b003600541f18031019a00d40848017003202ac2d985d50236174c0b381b0802b006c06680330062005400c8035006e04d40c4810901b60f841bb839501fa04ac2f585d301be) (q (ReplayFast.packedGroup 6 0xfc0ba81c3010e01340cd817301661712002c255045a01dc0028411034e0974069813101e20cec0ba80a9062a066c0cf82910072021c08c8154800b043408380c50296192a001c05d000a000c2a2825d0012069c2c78215004a14b400c8437018a03b41f383eb0c12012c00a801b00ee043401680ab027e03a403480f105d60644118822f0596003402b82ae800b000c02e8009000a006400b840901da056c04a836506c20c94173840f01a603640cb8609009601dc1a480c102ce0fb2002c00f002e03cc001805d04ae096c149800903fa03dc1b2836105ce004400284f90a7e131c0628215065a063401981ec800b0c94001801700ba095c00480d3044a012c0f1817901ce087c0b480b702f6001401b81588023017400481fd0096095c12d80ef003e03dc00e84f906ca03f42f9400f826a000e01a803b0006056c01e40038012000c299803b035e07d402e825b03de012c05384c6800701740118019002200ec12d803500060024007815b0a09003e0f780f504e6003a011c01901d9004601d80350006017400482490086069c02281ef011e008c17e809d002101160af84168087103c06284f8806b00d401dc57b0016163a01ac00300ba00ec01e83d707aa006420f804b0ae602c401a403b80320024021806f062206dc27c800903ea01bc18881b700ba03dc1b082e70076103a021c05d001207d407b841706c20b9c01d8504806b00d407b4041821a04fc1758343059616440248152807b000c2864035810a0022017c4e7005713ac00b84bb02b611d400c809308e613a2010c14f0041003602b800d01c9009e0e9833700b1008e0ff810a802f0d440014015809614b40a584368027125c01484828023098c0fc81a2801f0a5400b400b83ae000c005800f0a560144296834709f5002e007800b096a014425b8347091d002e00c800b086a003c04d80508017095400c800f035e01440f7800b00220b1c00980ab02960382008c00f00220142005c00f00a2006400580118c3606dc00780510032026c208400b84aa0c8400882d9021a06bc0f780130156052c07f810100ce1644090822f04d60704034805f077a002a009c34d06020c8412a8437045a04f410d8291023a071a007c1d70025002e062814b021a02ac12c81af05620aec00a800b01ca0b2416382db01220b9408f81e305120494007400b8016003200ac0c5029604340558259005a005403d800c8017052c02281950015004e00180190035002e0d780c5021a00b409f82eb05da0d0c188859103860792001c0190026002c0018043004a014412a825b0c2e008c041822d06ca0d0c1928059027202bc083840c8047014412a825b0526105c24c845b015604a406180fd06ca049c1a182cb064a064c0ca859101c60104138400b8006010c009802500a207d400c8093004a157c09b800b099d000e0a08013004a000c09e80230c2e004c012812d006a00bc08d849e804704f413f825b052606bc0f782030106033401580ad00c204bc1b2836306c209e4135813306160bfc30b82ab004e10f2001c0250026096c14980850096008c14c836506c60d841a18133064a0c14185803d035e07bc06680530556077c0538111021e01dc0c981950c2e052405c83a7088e13a4067800308060b1402a82b3008e08c405a403d8c2e0094009825b010a008c14c836508be058c01e8019083d00f609980970a71008e012828709b6185c01281ef050e02e403783110c4e131a009c04f00460094149805d007a09fc0e88065035e033406a81ef019602b40a6802b00e20c041a6805b002607140e3833d02fa045c05d8399035501960fd8023009e01740e8802502361282027c141004705dc012804303ea00642ae805d082a185c10a827f04b204ec22c829901860d940118530806b00940968034807b080c0fe856c806b05b409e8042805f0bdc1b2834308e2135c12a8107045a16741fe82670435007e1f8815b00d9007622a844b08a2114c22681d306ca0c9402c844e8033060c003c007003a007c00c814e803f00f401085070ad2158400f823b08b9007e14b825f018e09540278401034a00fa00ec007007a0a5400e849b0a0e15a4027823b0ac21174269825504be031c23b803f01f6069415f401d803a06bc0eb80070a5a01440f7823b08de13cc06380850665007601e8051068e0514003c019003a001c28680510a0a06bc0fa81ef047600d4037807f062201dc0ef818d005d001e00e804b0032001c01e801f00a100be01e825b009e13b404581a5013e0b0200fc10d02b601e404a807f06c20b9c3178102800f0144086803d02b602541b2836105ce013c11d857308be085412a8335014a01dc0c6808b011a13b40cf80a101460614003802e803b006400f802100ca014401e822d04aa096c04181f506ca00741a18175043602a40444065803e008401e825b00a2020c1b082e709fe125408680c8803f007c032803d00d603ac05e406b83fa014200fc06500a204f400f803d025e127a032c06500d606bc02881ef04ed01ae01e8051027a07d4097848080cb06bc13f803d04b60a4c028813d010603340f7836304f20bfa01ec051007a060c02e8019022500f601e805d00ca08ec082806b03de06bc0fb827700f20aac25a846d062604340df406b827a07bc0d782950a56120c28e81f704fe0a7410a815080cb) (ReplayFast.packedGroup 3 0x2e000c002827f000e00c40fe800d0c3e0d8c0048315000200bc32c802703a2002a004c27f06c60c54004847d090204f432c400986c60c541b283430012041c08a8156801b00c4068813d0019002601884ff001200ba006c1fb0236004a005c14309e9002609e811a800b001400480030ac21634014802a801300140128520800b00140018025090e1464295822d09f609740d38019030203c2002c025000a002c01040058032009400181970c120d2c028801b00ee07c40028435096a03140a58040800b0954116813d052e001424783f9034e097403180c50262))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11399 : (runProg 5 (evenMask 217) (s11399,get4 s11399 0) p11399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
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
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h91 h94 h96 h102 h103 h106 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u102 Z2787 102) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u122 := (R u126 (R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s11399 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u15 Z2416 15),(R (R Z5098 u91 91) u120 120),(R u1 Z11 1)⟩,⟨(R u78 Z633 78),(R u57 Z3001 57),(R (R Z5334 u90 90) u114 114),(R u78 Z633 78)⟩,⟨Z1198,Z3707,(R Z5546 u106 106),Z1198⟩,⟨(R u4 Z1834 4),(R Z4214 u106 106),(R (R (R Z5842 u112 112) u114 114) u127 127),(R u4 Z1834 4)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z2661 u113 113) u123 123),(R Z5171 u127 127),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u78 Z796 78) 96),Z3237,(R (R Z5393 u90 90) u120 120),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1313 u58 58),Z3775,(R (R Z5576 u114 114) u127 127),(R Z1313 u58 58)⟩,⟨Z1984,(R (R Z4330 u91 91) u106 106),Z6818,Z1984⟩⟩,⟨⟨(R u68 Z173 68),(R u53 Z2728 53),(R (R Z5205 u90 90) u124 124),(R u68 Z173 68)⟩,⟨Z1023,Z3417,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1023⟩,⟨Z1473,Z3833,(R (R (R Z5742 u103 103) u114 114) u127 127),Z1473⟩,⟨Z2151,(R Z4557 u106 106),(R Z7132 u94 94),Z2151⟩⟩,⟨⟨(R u68 Z379 68),(R u53 Z2817 53),(R (R Z5292 u112 112) u114 114),(R u68 Z379 68)⟩,⟨Z1098,Z3575,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1098⟩,⟨(R u15 Z1572 15),Z3882,(R (R (R Z5778 u106 106) u114 114) u127 127),(R u15 Z1572 15)⟩,⟨Z2318,(R (R Z4678 u114 114) u120 120),(R Z7523 u94 94),Z2318⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z2452 u79 79) u103 103) u112 112) u127 127),(R Z5112 u124 124),(R u65 Z33 65)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z3061,(R (R (R Z5363 u90 90) u103 103) u106 106),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R Z1231 u120 120),Z3733,(R Z5560 u114 114),(R Z1231 u120 120)⟩,⟨(R u68 Z1862 68),(R Z4242 u124 124),(R (R (R Z5851 u112 112) u124 124) u127 127),(R u68 Z1862 68)⟩⟩,⟨⟨(R u4 Z158 4),Z2668,(R (R Z5177 u112 112) u127 127),(R u4 Z158 4)⟩,⟨Z864,Z3337,(R (R (R Z5399 u90 90) u112 112) u120 120),Z864⟩,⟨Z1367,Z3783,(R (R Z5581 u120 120) u124 124),Z1367⟩,⟨Z2047,(R (R Z4366 u91 91) u127 127),Z6943,Z2047⟩⟩,⟨⟨Z228,(R u53 Z2735 53),(R (R Z5221 u91 91) u127 127),Z228⟩,⟨(R u53 Z1041 53),Z3530,(R (R (R Z5463 u91 91) u103 103) u127 127),(R u53 Z1041 53)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3841,(R (R Z5761 u106 106) u112 112),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2161 u58 58),(R (R Z4566 u106 106) u114 114),Z7280,(R Z2161 u58 58)⟩⟩,⟨⟨Z456,(R u117 Z2845 117),(R (R Z5302 u114 114) u127 127),Z456⟩,⟨(R (R Z1126 u94 94) u118 118),Z3593,(R (R (R Z5496 u91 91) u114 114) u124 124),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z3886,(R (R (R Z5787 u106 106) u124 124) u127 127),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z4726 u124 124) u127 127),Z7544,(R (R (R Z2342 u105 105) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z2477 u64 64),(R (R Z5147 u103 103) u127 127),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u15 Z706 15),(R (R Z3078 u58 58) u64 64),(R (R Z5374 u90 90) u106 106),(R u15 Z706 15)⟩,⟨(R u57 Z1245 57),Z3739,(R (R Z5566 u112 112) u114 114),(R u57 Z1245 57)⟩,⟨(R u53 Z1887 53),(R (R Z4286 u90 90) u112 112),(R (R Z5863 u120 120) u124 124),(R u53 Z1887 53)⟩⟩,⟨⟨(R u68 Z164 68),Z2679,(R Z5184 u124 124),(R u68 Z164 68)⟩,⟨Z917,Z3353,(R (R Z5408 u90 90) u120 120),Z917⟩,⟨Z1410,Z3808,(R (R (R Z5713 u103 103) u106 106) u120 120),Z1410⟩,⟨(R u57 Z2091 57),(R Z4524 u103 103),(R Z7031 u110 110),(R u57 Z2091 57)⟩⟩,⟨⟨(R u15 Z301 15),(R u117 Z2751 117),(R Z5231 u120 120),(R u15 Z301 15)⟩,⟨(R u117 Z1062 117),Z3540,(R (R (R Z5469 u91 91) u106 106) u120 120),(R u117 Z1062 117)⟩,⟨Z1564,Z3860,(R (R Z5767 u106 106) u127 127),Z1564⟩,⟨Z2254,(R (R Z4588 u106 106) u127 127),Z7476,Z2254⟩⟩,⟨⟨(R u4 Z563 4),(R Z2883 u64 64),(R (R Z5319 u90 90) u91 91),(R u4 Z563 4)⟩,⟨Z1153,Z3601,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1153⟩,⟨(R u1 Z1668 1),Z4134,(R (R Z5822 u112 112) u127 127),(R u1 Z1668 1)⟩,⟨Z2401,(R (R Z5081 u90 90) u112 112),Z7707,Z2401⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z2581 u58 58),(R (R Z5156 u106 106) u127 127),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u15 Z710 15),(R Z3232 u64 64),(R (R (R Z5379 u90 90) u106 106) u124 124),(R u15 Z710 15)⟩,⟨Z1299,Z3759,(R (R Z5571 u112 112) u127 127),Z1299⟩,⟨(R u117 Z1914 117),(R (R Z4299 u90 90) u120 120),(R Z6517 u110 110),(R u117 Z1914 117)⟩⟩,⟨⟨(R u68 Z168 68),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z5198 u90 90) u106 106),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),Z3373,(R (R Z5424 u91 91) u112 112),(R u4 Z989 4)⟩,⟨Z1453,Z3827,(R (R Z5729 u103 103) u124 124),Z1453⟩,⟨Z2141,(R (R Z4542 u103 103) u124 124),Z7093,Z2141⟩⟩,⟨⟨(R u4 Z347 4),(R u53 Z2760 53),(R (R Z5273 u106 106) u120 120),(R u4 Z347 4)⟩,⟨Z1087,Z3563,(R (R Z5484 u91 91) u120 120),Z1087⟩,⟨Z1568,Z3868,(R (R (R Z5773 u106 106) u112 112) u127 127),Z1568⟩,⟨Z2300,(R Z4648 u127 127),Z7510,Z2300⟩⟩,⟨⟨(R u15 Z615 15),(R u57 Z2927 57),(R (R (R Z5324 u90 90) u91 91) u124 124),(R u15 Z615 15)⟩,⟨Z1180,Z3637,(R (R Z5539 u103 103) u124 124),Z1180⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z4174 u120 120),(R (R Z5834 u120 120) u127 127),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2409,(R (R Z5087 u90 90) u127 127),Z7784,Z2409⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u15 Z2417 15),(R (R Z5099 u91 91) u124 124),(R u1 Z18 1)⟩,⟨(R u78 Z634 78),(R u57 Z3003 57),(R (R Z5336 u90 90) u120 120),(R u78 Z634 78)⟩,⟨(R Z1203 u32 32),Z3708,(R (R Z5547 u106 106) u120 120),(R Z1203 u32 32)⟩,⟨(R u68 Z1848 68),(R Z4228 u112 112),(R (R Z5843 u112 112) u120 120),(R u68 Z1848 68)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z2663 u113 113) u123 123),(R (R Z5172 u112 112) u114 114),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 (R u78 Z798 78) 96),Z3321,(R (R Z5394 u90 90) u124 124),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1342,Z3776,(R Z5577 u120 120),Z1342⟩,⟨Z2001,(R (R Z4346 u91 91) u114 114),Z6827,Z2001⟩⟩,⟨⟨(R u68 Z174 68),(R u53 Z2729 53),(R (R Z5207 u90 90) u127 127),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),Z3501,(R (R (R Z5457 u91 91) u103 103) u112 112),(R u53 Z1027 53)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3835,(R (R (R Z5747 u103 103) u120 120) u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2154,(R Z4559 u106 106),(R Z7135 u94 94),Z2154⟩⟩,⟨⟨(R u1 Z392 1),(R u53 Z2820 53),(R (R Z5294 u112 112) u120 120),(R u1 Z392 1)⟩,⟨Z1099,Z3585,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1099⟩,⟨(R u15 Z1573 15),Z3883,(R (R Z5779 u106 106) u120 120),(R u15 Z1573 15)⟩,⟨Z2319,(R (R Z4682 u114 114) u124 124),(R Z7526 u94 94),Z2319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2465,(R Z5114 u127 127),(R u65 Z34 65)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z3073 u58 58) u64 64),(R (R Z5365 u90 90) u103 103),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u57 Z1239 57),Z3735,(R Z5562 u120 120),(R u57 Z1239 57)⟩,⟨(R u68 Z1863 68),(R Z4258 u90 90),(R (R (R Z5857 u114 114) u120 120) u124 124),(R u68 Z1863 68)⟩⟩,⟨⟨(R u68 Z160 68),Z2671,(R (R Z5179 u114 114) u120 120),(R u68 Z160 68)⟩,⟨Z882,Z3339,(R (R (R Z5400 u90 90) u112 112) u124 124),Z882⟩,⟨Z1398,Z3801,(R (R Z5583 u120 120) u127 127),Z1398⟩,⟨(R Z2053 u38 38),(R Z4398 u114 114),Z6948,(R Z2053 u38 38)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R u53 Z2736 53),(R Z5224 u103 103),(R (R Z250 u14 14) u38 38)⟩,⟨(R u53 Z1043 53),Z3531,(R (R Z5465 u91 91) u106 106),(R u53 Z1043 53)⟩,⟨Z1505,Z3854,(R (R Z5762 u106 106) u114 114),Z1505⟩,⟨(R Z2162 u58 58),(R (R Z4574 u106 106) u120 120),Z7309,(R Z2162 u58 58)⟩⟩,⟨⟨(R Z462 u14 14),Z2878,(R (R Z5307 u120 120) u124 124),(R Z462 u14 14)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3594,(R (R (R Z5498 u91 91) u114 114) u127 127),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z4122,(R (R Z5817 u112 112) u114 114),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z4727 u124 124) u127 127),(R Z7633 u94 94),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z2478 u64 64),(R (R Z5151 u106 106) u114 114),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u15 Z707 15),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u15 Z707 15)⟩,⟨(R u57 Z1248 57),Z3741,(R Z5567 u112 112),(R u57 Z1248 57)⟩,⟨(R u53 Z1888 53),(R (R Z4289 u90 90) u114 114),(R (R Z5865 u120 120) u127 127),(R u53 Z1888 53)⟩⟩,⟨⟨(R u68 Z165 68),Z2680,(R (R Z5187 u120 120) u124 124),(R u68 Z165 68)⟩,⟨Z940,Z3355,(R (R (R Z5412 u90 90) u120 120) u124 124),Z940⟩,⟨(R Z1419 u32 32),Z3809,(R (R (R Z5714 u103 103) u106 106) u124 124),(R Z1419 u32 32)⟩,⟨(R u57 Z2093 57),(R (R Z4528 u103 103) u112 112),Z7083,(R u57 Z2093 57)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R Z5232 u124 124),(R Z328 u79 79)⟩,⟨(R u117 Z1064 117),Z3543,(R (R (R Z5472 u91 91) u106 106) u127 127),(R u117 Z1064 117)⟩,⟨(R u15 Z1565 15),Z3861,(R (R (R Z5768 u106 106) u112 112) u114 114),(R u15 Z1565 15)⟩,⟨Z2264,(R Z4624 u112 112),Z7501,Z2264⟩⟩,⟨⟨(R u68 Z574 68),(R u57 Z2920 57),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u68 Z574 68)⟩,⟨Z1176,Z3613,(R (R (R Z5507 u91 91) u124 124) u127 127),Z1176⟩,⟨(R u65 Z1689 65),(R Z4150 u106 106),(R (R Z5825 u114 114) u124 124),(R u65 Z1689 65)⟩,⟨Z2403,(R (R Z5082 u90 90) u114 114),(R Z7708 u110 110),Z2403⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z2582 u58 58),(R Z5165 u112 112),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u15 Z711 15),(R Z3233 u64 64),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u15 Z711 15)⟩,⟨Z1300,Z3760,(R Z5572 u114 114),Z1300⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z4302 u90 90) u124 124),(R Z6519 u110 110),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩⟩,⟨⟨(R u68 Z169 68),(R u53 Z2725 53),(R (R Z5201 u90 90) u112 112),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),Z3375,(R (R Z5425 u91 91) u114 114),(R u4 Z990 4)⟩,⟨Z1469,Z3828,(R (R (R Z5735 u103 103) u112 112) u124 124),Z1469⟩,⟨Z2145,(R (R Z4544 u103 103) u124 124),Z7120,Z2145⟩⟩,⟨⟨(R u4 Z352 4),(R u53 Z2808 53),(R (R Z5274 u106 106) u124 124),(R u4 Z352 4)⟩,⟨Z1088,Z3566,(R (R Z5485 u91 91) u124 124),Z1088⟩,⟨(R u15 Z1569 15),Z3875,(R (R Z5774 u106 106) u114 114),(R u15 Z1569 15)⟩,⟨Z2310,(R (R Z4657 u112 112) u120 120),(R Z7512 u94 94),Z2310⟩⟩,⟨⟨Z619,(R u57 Z2928 57),(R (R (R Z5326 u90 90) u91 91) u127 127),Z619⟩,⟨Z1182,Z3641,(R (R Z5541 u103 103) u127 127),Z1182⟩,⟨Z1805,(R Z4178 u124 124),(R (R Z5836 u124 124) u127 127),Z1805⟩,⟨(R u15 Z2410 15),(R (R Z5092 u91 91) u106 106),(R Z7827 u110 110),(R u15 Z2410 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u15 Z2421 15),(R (R Z5101 u91 91) u127 127),(R u65 Z27 65)⟩,⟨(R u78 Z635 78),(R u57 Z3010 57),(R (R Z5337 u90 90) u124 124),(R u78 Z635 78)⟩,⟨(R Z1207 u32 32),Z3710,(R (R Z5548 u106 106) u124 124),(R Z1207 u32 32)⟩,⟨(R u68 Z1857 68),(R Z4230 u114 114),(R (R (R Z5847 u112 112) u120 120) u124 124),(R u68 Z1857 68)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2666,(R (R Z5174 u112 112) u120 120),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z840 65),Z3325,(R (R Z5396 u90 90) u127 127),(R u65 Z840 65)⟩,⟨Z1348,Z3778,(R Z5578 u124 124),Z1348⟩,⟨Z2030,(R (R Z4354 u91 91) u120 120),Z6831,Z2030⟩⟩,⟨⟨(R u1 Z180 1),(R u53 Z2731 53),(R Z5214 u91 91),(R u1 Z180 1)⟩,⟨(R u53 Z1032 53),Z3505,(R (R (R Z5460 u91 91) u103 103) u120 120),(R u53 Z1032 53)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3837,(R (R (R Z5751 u103 103) u124 124) u127 127),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2157 u58 58),(R (R Z4562 u106 106) u112 112),Z7165,(R Z2157 u58 58)⟩⟩,⟨⟨(R u65 Z415 65),(R u53 Z2821 53),(R (R Z5295 u112 112) u124 124),(R u65 Z415 65)⟩,⟨Z1101,Z3589,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1101⟩,⟨(R u96 Z1581 96),Z3884,(R (R (R Z5783 u106 106) u120 120) u124 124),(R u96 Z1581 96)⟩,⟨Z2320,(R Z4698 u124 124),(R (R Z7527 u94 94) u110 110),Z2320⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2469,(R (R Z5138 u103 103) u106 106),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z3074 u58 58) u64 64),(R (R (R Z5370 u90 90) u103 103) u124 124),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u57 Z1242 57),Z3737,(R Z5563 u124 124),(R u57 Z1242 57)⟩,⟨Z1871,(R (R Z4274 u90 90) u106 106),(R (R (R Z5859 u114 114) u120 120) u127 127),Z1871⟩⟩,⟨⟨(R u68 Z162 68),Z2677,(R (R Z5180 u114 114) u124 124),(R u68 Z162 68)⟩,⟨(R (R Z914 u90 90) u114 114),Z3341,(R (R (R Z5402 u90 90) u112 112) u127 127),(R (R Z914 u90 90) u114 114)⟩,⟨Z1403,Z3803,(R (R Z5585 u124 124) u127 127),Z1403⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z4406 u120 120),Z7006,(R (R (R Z2081 u103 103) u112 112) u120 120)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R u117 Z2744 117),(R Z5228 u112 112),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u117 Z1053 117),Z3534,(R (R (R Z5466 u91 91) u106 106) u112 112),(R u117 Z1053 117)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z3858,(R (R Z5764 u106 106) u120 120),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R (R Z2239 u105 105) u123 123),(R (R Z4578 u106 106) u124 124),Z7400,(R (R Z2239 u105 105) u123 123)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z2880 u64 64),(R (R Z5309 u120 120) u127 127),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3595,(R (R Z5499 u91 91) u120 120),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z4126 u90 90),(R (R Z5819 u112 112) u120 120),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5070 u124 124),Z7635,(R (R (R Z2346 u105 105) u110 110) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 (R u53 Z2512 53) 57),(R (R Z5153 u106 106) u120 120),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u15 Z708 15),(R u57 (R u53 Z3122 53) 57),(R (R (R Z5376 u90 90) u106 106) u114 114),(R u15 Z708 15)⟩,⟨Z1290,Z3756,(R (R Z5568 u112 112) u120 120),Z1290⟩,⟨(R u53 Z1891 53),(R (R Z4290 u90 90) u114 114),(R (R (R Z5870 u120 120) u124 124) u127 127),(R u53 Z1891 53)⟩⟩,⟨⟨(R u68 Z166 68),Z2681,(R (R Z5189 u120 120) u127 127),(R u68 Z166 68)⟩,⟨Z941,Z3357,(R (R (R Z5414 u90 90) u120 120) u127 127),Z941⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3823,(R (R (R Z5716 u103 103) u106 106) u127 127),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R u57 Z2095 57),(R (R Z4532 u103 103) u114 114),(R Z7085 u94 94),(R u57 Z2095 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R u53 Z2754 53),(R Z5234 u127 127),(R (R Z329 u79 79) u103 103)⟩,⟨(R u117 Z1067 117),Z3547,(R (R Z5481 u91 91) u112 112),(R u117 Z1067 117)⟩,⟨Z1566,Z3862,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1566⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z4637 u124 124),(R Z7502 u94 94),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z587 68),(R u57 Z2921 57),(R (R (R Z5321 u90 90) u91 91) u114 114),(R u68 Z587 68)⟩,⟨Z1177,Z3620,(R (R Z5532 u103 103) u106 106),Z1177⟩,⟨Z1712,Z4158,(R (R Z5827 u114 114) u127 127),Z1712⟩,⟨Z2404,(R (R Z5084 u90 90) u120 120),(R Z7723 u110 110),Z2404⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z2585 u58 58),(R Z5166 u114 114),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u15 Z713 15),(R Z3234 u64 64),(R (R Z5390 u90 90) u112 112),(R u15 Z713 15)⟩,⟨Z1302,Z3761,(R (R Z5573 u114 114) u120 120),Z1302⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R Z4310 u90 90) u127 127),(R Z6689 u110 110),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩⟩,⟨⟨(R u68 Z170 68),(R u53 Z2726 53),(R (R Z5202 u90 90) u114 114),(R u68 Z170 68)⟩,⟨(R u68 Z999 68),Z3376,(R (R Z5427 u91 91) u120 120),(R u68 Z999 68)⟩,⟨Z1470,Z3829,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1470⟩,⟨Z2147,(R (R Z4551 u103 103) u127 127),Z7123,Z2147⟩⟩,⟨⟨(R u4 Z353 4),(R u53 Z2809 53),(R (R Z5276 u106 106) u127 127),(R u4 Z353 4)⟩,⟨Z1090,Z3568,(R (R Z5487 u91 91) u127 127),Z1090⟩,⟨(R u15 Z1570 15),Z3880,(R (R (R Z5775 u106 106) u114 114) u120 120),(R u15 Z1570 15)⟩,⟨Z2313,(R (R Z4659 u112 112) u120 120),Z7514,Z2313⟩⟩,⟨⟨(R u78 Z631 78),(R (R u57 Z2929 57) u58 58),(R (R Z5330 u90 90) u106 106),(R u78 Z631 78)⟩,⟨Z1186,Z3684,(R (R Z5544 u106 106) u112 112),Z1186⟩,⟨(R u4 Z1831 4),(R Z4190 u90 90),(R (R (R Z5839 u112 112) u114 114) u120 120),(R u4 Z1831 4)⟩,⟨(R u15 Z2411 15),(R Z5094 u91 91),(R Z7837 u110 110),(R u15 Z2411 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z2451 u79 79) u103 103) u112 112) u127 127),(R Z5109 u114 114),(R u65 Z32 65)⟩,⟨(R u78 Z683 78),(R u57 Z3012 57),(R (R Z5339 u90 90) u127 127),(R u78 Z683 78)⟩,⟨(R u96 Z1210 96),Z3729,(R (R Z5550 u106 106) u127 127),(R u96 Z1210 96)⟩,⟨(R u68 Z1859 68),(R Z4238 u120 120),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u68 Z1859 68)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2667,(R (R Z5175 u112 112) u124 124),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z843 65),Z3331,(R (R (R Z5397 u90 90) u112 112) u114 114),(R u65 Z843 65)⟩,⟨Z1363,Z3780,(R Z5580 u127 127),Z1363⟩,⟨Z2038,(R (R Z4359 u91 91) u124 124),Z6914,Z2038⟩⟩,⟨⟨(R u65 Z202 65),(R u53 Z2732 53),(R (R Z5219 u91 91) u124 124),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),Z3527,(R (R (R Z5461 u91 91) u103 103) u124 124),(R u53 Z1038 53)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3839,(R (R Z5755 u106 106) u114 114),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2159 u58 58),(R (R Z4564 u106 106) u112 112),Z7275,(R Z2159 u58 58)⟩⟩,⟨⟨Z440,(R u53 Z2822 53),(R (R Z5297 u112 112) u127 127),Z440⟩,⟨(R (R Z1124 u94 94) u118 118),Z3591,(R (R (R Z5495 u91 91) u114 114) u120 120),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z3885,(R (R (R Z5785 u106 106) u120 120) u127 127),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2321,(R (R Z4725 u124 124) u127 127),Z7536,Z2321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z2475 u64 64),(R (R Z5145 u103 103) u124 124),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R Z3075 u58 58) u64 64),(R (R (R Z5372 u90 90) u103 103) u127 127),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u57 Z1244 57),Z3738,(R Z5565 u127 127),(R u57 Z1244 57)⟩,⟨(R u53 Z1885 53),(R Z4282 u90 90),(R (R (R Z5861 u114 114) u124 124) u127 127),(R u53 Z1885 53)⟩⟩,⟨⟨(R u68 Z163 68),Z2678,(R (R Z5182 u114 114) u127 127),(R u68 Z163 68)⟩,⟨(R (R Z915 u90 90) u114 114),Z3352,(R (R (R Z5407 u90 90) u114 114) u127 127),(R (R Z915 u90 90) u114 114)⟩,⟨Z1404,Z3806,(R (R (R Z5711 u103 103) u106 106) u114 114),Z1404⟩,⟨(R u57 Z2089 57),(R Z4410 u124 124),Z7024,(R u57 Z2089 57)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),(R u117 Z2745 117),(R Z5229 u114 114),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u117 Z1058 117),Z3538,(R (R (R Z5467 u91 91) u106 106) u114 114),(R u117 Z1058 117)⟩,⟨Z1553,Z3859,(R (R Z5765 u106 106) u124 124),Z1553⟩,⟨Z2248,(R (R Z4586 u106 106) u127 127),Z7471,Z2248⟩⟩,⟨⟨(R u4 Z560 4),(R Z2881 u64 64),(R (R Z5311 u124 124) u127 127),(R u4 Z560 4)⟩,⟨Z1151,Z3596,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1151⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z4130 u91 91),(R (R Z5820 u112 112) u124 124),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2349,(R (R Z5078 u90 90) u106 106),(R Z7650 u94 94),Z2349⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z2576,(R (R Z5154 u106 106) u124 124),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u15 Z709 15),(R u57 (R u53 Z3123 53) 57),(R (R (R Z5378 u90 90) u106 106) u120 120),(R u15 Z709 15)⟩,⟨Z1291,Z3758,(R (R Z5569 u112 112) u124 124),Z1291⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z4298 u90 90) u120 120),Z6449,(R u117 (R u102 Z1905 102) 117)⟩⟩,⟨⟨(R u68 Z167 68),Z2684,(R (R Z5191 u124 124) u127 127),(R u68 Z167 68)⟩,⟨Z956,Z3359,(R (R (R Z5416 u90 90) u124 124) u127 127),Z956⟩,⟨Z1447,Z3826,(R (R Z5728 u103 103) u120 120),Z1447⟩,⟨Z2138,(R (R Z4540 u103 103) u120 120),Z7090,Z2138⟩⟩,⟨⟨(R u4 Z346 4),(R u53 Z2757 53),(R (R Z5271 u106 106) u114 114),(R u4 Z346 4)⟩,⟨Z1076,Z3550,(R (R Z5482 u91 91) u114 114),Z1076⟩,⟨(R u15 Z1567 15),Z3863,(R (R (R Z5771 u106 106) u112 112) u124 124),(R u15 Z1567 15)⟩,⟨Z2295,(R Z4639 u124 124),Z7503,Z2295⟩⟩,⟨⟨Z599,(R u57 Z2922 57),(R (R (R Z5323 u90 90) u91 91) u120 120),Z599⟩,⟨Z1178,Z3635,(R Z5537 u103 103),Z1178⟩,⟨(R Z1734 u38 38),(R Z4166 u114 114),(R (R Z5832 u120 120) u124 124),(R Z1734 u38 38)⟩,⟨(R u15 Z2405 15),(R (R Z5085 u90 90) u124 124),Z7779,(R u15 Z2405 15)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z2660 u113 113) u123 123),(R Z5169 u124 124),(R u4 (R u1 Z91 1) 4)⟩,⟨Z758,(R Z3235 u64 64),(R (R Z5391 u90 90) u114 114),Z758⟩,⟨(R Z1310 u58 58),Z3762,(R (R Z5574 u114 114) u124 124),(R Z1310 u58 58)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z4328 u91 91) u103 103),Z6795,(R (R (R u102 Z1975 102) u110 110) u118 118)⟩⟩,⟨⟨(R u68 Z171 68),(R u53 Z2727 53),(R (R Z5204 u90 90) u120 120),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),Z3380,(R (R Z5428 u91 91) u124 124),(R u68 Z1008 68)⟩,⟨Z1472,Z3830,(R (R (R Z5740 u103 103) u114 114) u124 124),Z1472⟩,⟨Z2149,(R (R Z4552 u103 103) u127 127),(R Z7124 u110 110),Z2149⟩⟩,⟨⟨(R u68 Z361 68),(R u53 Z2810 53),(R Z5289 u124 124),(R u68 Z361 68)⟩,⟨Z1093,Z3570,(R (R (R Z5488 u91 91) u112 112) u114 114),Z1093⟩,⟨Z1571,Z3881,(R (R (R Z5776 u106 106) u114 114) u124 124),Z1571⟩,⟨Z2316,(R (R Z4672 u112 112) u127 127),Z7517,Z2316⟩⟩,⟨⟨(R u78 Z632 78),(R u57 Z3000 57),(R (R Z5333 u90 90) u112 112),(R u78 Z632 78)⟩,⟨Z1195,Z3691,(R (R Z5545 u106 106) u114 114),Z1195⟩,⟨(R u4 Z1833 4),(R Z4196 u91 91),(R (R (R Z5840 u112 112) u114 114) u124 124),(R u4 Z1833 4)⟩,⟨Z2415,(R (R Z5096 u91 91) u114 114),(R Z7849 u110 110),Z2415⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11399 ok11399)
