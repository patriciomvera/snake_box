import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s40074 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8389369917) (lf 693631314737446924) (lf 155659)) (node (lf 88521357615247) (lf 981880385204600878) (lf 855775194974240806) (lf 88521357615247)) (node (lf 9224218816401005428890) (lf 8265105202209998159902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241098) (lf 1135026961187029076) (lf 1126020867820241098) (lf 1126020867820241098))) (node (node (lf 9597722763) (lf 3178785) (lf 7305586271203111387150) (lf 9597722763)) (node (lf 100617059360931) (lf 126452763508820) (lf 100617059360931) (lf 100617059360931)) (node (lf 499761) (lf 9371927868729675431980) (lf 499761) (lf 499761)) (node (lf 6510338081) (lf 1022401787338113038) (lf 6510338081) (lf 6510338081))) (node (node (lf 1812127763) (lf 3178841) (lf 8117360107336654782484) (lf 1812127763)) (node (lf 130304812884109) (lf 963864884028997660) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 1908905) (lf 1022408385615937568) (lf 1908905) (lf 1908905))) (node (node (lf 50029859676187) (lf 95666437472284) (lf 855768597904474138) (lf 50029859676187)) (node (lf 12416606357) (lf 1144031961552699420) (lf 12416606357) (lf 12416606357)) (node (lf 6107586579) (lf 8486529196882861523002) (lf 6107586579) (lf 6107586579)) (node (lf 15906709681) (lf 1022424880169648188) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 6494001588452941152268) (lf 1335443)) (node (lf 2214846493) (lf 1135007170716205110) (lf 8117423173124600873008) (lf 2214846493)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 53332555767885) (lf 9298167937122211463254) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 7969714093854136991758) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 1026940570734198874) (lf 3825606697) (lf 3825606697)) (node (lf 55531042021443) (lf 837765193840148526) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 1022408384810631188) (lf 1859747) (lf 1859747))) (node (node (lf 10182981044251920580612) (lf 3408225) (lf 7010456384819777716246) (lf 10182981044251920580612)) (node (lf 105015240155307) (lf 1135002771930857500) (lf 105015240155307) (lf 105015240155307)) (node (lf 13758980293) (lf 9298122883533751631926) (lf 13758980293) (lf 13758980293)) (node (lf 1958115) (lf 137999447474208) (lf 1958115) (lf 1958115))) (node (node (lf 8043618172539877081226) (lf 123154228576284) (lf 8117315077937450762272) (lf 8043618172539877081226)) (node (lf 31339772698647) (lf 6862963501421172195358) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 1135019264605585484) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1044959920871243838) (lf 2023635) (lf 2023635)))) (node (node (node (lf 581639) (lf 3293449) (lf 7010609501709550452748) (lf 581639)) (node (lf 11208532131) (lf 1035930175722176519) (lf 7231979464182001549372) (lf 11208532131)) (node (lf 34638576082975) (lf 8412553061706957799468) (lf 34638576082975) (lf 34638576082975)) (node (lf 138553499295962) (lf 8486529217773582450784) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 87420906365067) (lf 3359035) (lf 891790797853736974) (lf 87420906365067)) (node (lf 3020251147) (lf 1135032459349426276) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821735768226848774) (lf 9298086850338686091310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1130494776001740822) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532435) (lf 3506539) (lf 7010591492808599076886) (lf 118208171532435)) (node (lf 8781442908838841073806) (lf 1008908577555300380) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920480632667160590) (lf 8043699252721969889338) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 1130512369261789222) (lf 7315497005) (lf 7315497005))) (node (node (lf 51131384602653) (lf 918821194462494750) (lf 7010609512704666730528) (lf 51131384602653)) (node (lf 7010591510958326464662) (lf 8043600158137004769310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 9371981929517390020684) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 5903597691702104670220) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646727) (lf 3162391) (lf 990868890144440332) (lf 1646727)) (node (lf 125905692598437) (lf 1144026464598868044) (lf 8117459212916736180292) (lf 125905692598437)) (node (lf 140200551768223) (lf 9371873825534146887724) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909938719) (lf 792710506875322380) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 2214731789) (lf 3375437) (lf 6051252713483388846100) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 918821190502694940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 9298185929530488422446) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841))) (node (node (lf 3825475609) (lf 3473789) (lf 7010483408616565243930) (lf 3825475609)) (node (lf 11879686313) (lf 981897974504865820) (lf 11879686313) (lf 11879686313)) (node (lf 15101190345) (lf 1144016568389894202) (lf 15101190345) (lf 15101190345)) (node (lf 8523735087) (lf 1022438073504071728) (lf 8523735087) (lf 8523735087))) (node (node (lf 52229017165839) (lf 94566926155820) (lf 972865486751203360) (lf 52229017165839)) (node (lf 34638710399003) (lf 8043699237328807100446) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384969) (lf 9371927887421373104206) (lf 14564384969) (lf 14564384969)) (node (lf 15638143161) (lf 8117234002149041668108) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 548899) (lf 139105000063164) (lf 6789122472035066576908) (lf 548899)) (node (lf 105014166282383) (lf 1135002772535476270) (lf 7010591507102250238000) (lf 105014166282383)) (node (lf 4094124061) (lf 8412697169198452523038) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 1135030259721961556) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 10403045515) (lf 3195173) (lf 6493947546356924235790) (lf 10403045515)) (node (lf 8486285992611741450374) (lf 139647037456468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 466977) (lf 9371954890327439704108) (lf 466977) (lf 466977)) (node (lf 6510288929) (lf 1130494775464869902) (lf 6510288929) (lf 6510288929))) (node (node (lf 12013707411) (lf 3293529) (lf 7010609506107596963860) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 1135001672419213340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 8043708257722201391158) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 1130504672277626912) (lf 892971) (lf 892971))) (node (node (lf 102815008776339) (lf 102263507337244) (lf 990876586725834778) (lf 102815008776339)) (node (lf 12685090965) (lf 1135026961187029020) (lf 12685090965) (lf 12685090965)) (node (lf 14698569923) (lf 9371981919621785370682) (lf 14698569923) (lf 14698569923)) (node (lf 958563) (lf 1022438074309378108) (lf 958563) (lf 958563)))) (node (node (node (lf 1089541) (lf 1024097) (lf 6789194529629104635916) (lf 1089541)) (node (lf 6509830173) (lf 918836587625283642) (lf 990888681353740336) (lf 6509830173)) (node (lf 4228341807) (lf 8412499018511429255212) (lf 4228341807) (lf 4228341807)) (node (lf 53332555702301) (lf 9298194958719975735382) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 774698310208405636) (lf 3408175) (lf 747675609777618958) (lf 774698310208405636)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 55531042086981) (lf 9297996778346138517550) (lf 55531042086981) (lf 55531042086981)) (node (lf 64328208785445) (lf 1130506870495608852) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1237015) (lf 3457381) (lf 693636812295585814) (lf 1237015)) (node (lf 131403519221927) (lf 927841584031383580) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 9371927874227233570870) (lf 14832738501) (lf 14832738501)) (node (lf 1859787) (lf 1022420480512458788) (lf 1859787) (lf 1859787))) (node (node (lf 51129505521691) (lf 126452763508764) (lf 6936768493214165762080) (lf 51129505521691)) (node (lf 93696104730989123407855638) (lf 8264916051025648255006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 9298122895628379537484) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 124807723860036) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1630343) (lf 3260685) (lf 7231979437793722482700) (lf 1630343)) (node (lf 12013854883) (lf 1144016568860000314) (lf 8117450201319434911804) (lf 12013854883)) (node (lf 69823216672815) (lf 918828887621337132) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 9371981940512506298464) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 96217938911371) (lf 3506491) (lf 5903633724897170210836) (lf 96217938911371)) (node (lf 12550774955) (lf 1135033558861054054) (lf 12550774955) (lf 12550774955)) (node (lf 118211393151171) (lf 1008901980485746734) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022420479572934678) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 7231979443291280621590) (lf 7895918115861830975622)) (node (lf 1450033) (lf 1144016568389681180) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 9371864826031473524794) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 137999850127398) (lf 1941677) (lf 1941677))) (node (node (lf 51131384569869) (lf 1008893187010068510) (lf 7231979448788838760480) (lf 51131384569869)) (node (lf 9076653869361651826838) (lf 7527109338470707314718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 1008919572671791182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 8117206980551277395980) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1646725) (lf 3293463) (lf 5903624714399380570126) (lf 1646725)) (node (lf 1368103) (lf 981897977390645326) (lf 990900775981645894) (lf 1368103)) (node (lf 1144019321196232862) (lf 1026915279752036396) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 1022420478901846028) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 10805715087) (lf 3408207) (lf 6936696429023057936404) (lf 10805715087)) (node (lf 103915460059301) (lf 981871586225405980) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270279) (lf 9372080992216517935150) (lf 14564270279) (lf 14564270279)) (node (lf 13282128667113555558440) (lf 1022418280818081818) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805780631) (lf 3383707) (lf 8117288053041151606810) (lf 10805780631)) (node (lf 3959873587) (lf 1144027563506122780) (lf 3959873587) (lf 3959873587)) (node (lf 1695889) (lf 8486466146488078221370) (lf 1695889) (lf 1695889)) (node (lf 1958095) (lf 1022420481854636088) (lf 1958095) (lf 1958095))) (node (node (lf 52228882915351) (lf 1026915282100977708) (lf 7231916400593078714404) (lf 52228882915351)) (node (lf 94905178124558541550600218) (lf 927828390294700062) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 9371954909019137376334) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135255501242552) (lf 6789077436038792790028) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1335429) (lf 8523735135) (lf 7305631306099873546252) (lf 1335429)) (node (lf 105014031999119) (lf 918834388467810358) (lf 7010609521500759752752) (lf 105014031999119)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057755) (lf 1144040757645852756) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 13624369291) (lf 3162407) (lf 8117261024846317568014) (lf 13624369291)) (node (lf 1384489) (lf 1008923973201428566) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 9371981911925203976236) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 1130511268139532302) (lf 15101304993) (lf 15101304993))) (node (node (lf 14161207443) (lf 3440987) (lf 8117423157731438084116) (lf 14161207443)) (node (lf 34637904994343) (lf 918829986595848220) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504331) (lf 9371873831031705026614) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1130507970812559392) (lf 811051) (lf 811051))) (node (node (lf 120409073901723) (lf 113258757996572) (lf 6789140497428692369440) (lf 120409073901723)) (node (lf 103366442500244) (lf 1135030259721961500) (lf 103366442500244) (lf 103366442500244)) (node (lf 46734814781461) (lf 8043708269816829296716) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 1022424880303865918) (lf 974931) (lf 974931)))) (node (node (node (lf 565253) (lf 3482023) (lf 7969786150348663422988) (lf 565253)) (node (lf 88521290481808) (lf 963872583899070522) (lf 8117423177522647384120) (lf 88521290481808)) (node (lf 4228309023) (lf 8043600165833586163756) (lf 4228309023) (lf 4228309023)) (node (lf 68725718556701) (lf 8486511200076538052698) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1171471) (lf 3211569) (lf 8117360104038119899150) (lf 1171471)) (node (lf 15637749925) (lf 1035951068658057312) (lf 15637749925) (lf 15637749925)) (node (lf 1026930679425286276) (lf 8043699246124900122670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 1022438071625023508) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 84023517546404981246148614) (lf 3424615) (lf 7231844335302459260950) (lf 84023517546404981246148614)) (node (lf 105015105904807) (lf 1035927976698888220) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738445) (lf 9298185933928534933558) (lf 14832738445) (lf 14832738445)) (node (lf 1663147) (lf 1022413883576811558) (lf 1663147) (lf 1663147))) (node (node (lf 33537051025421) (lf 139646903238684) (lf 8117360113933724549152) (lf 33537051025421)) (node (lf 105015777091735) (lf 6715398556030482104350) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 9298140910026889052236) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1126035161941164210) (lf 1022438076188426328) (lf 1126035161941164210) (lf 1126035161941164210)))) (node (node (node (lf 335897) (lf 3260687) (lf 7305793435686459179020) (lf 335897)) (node (lf 55528357437477) (lf 981896877879017548) (lf 7305793463174249873470) (lf 55528357437477)) (node (lf 105015911309471) (lf 8412634126500250615852) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690001999) (lf 9372081021903331885156) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 7600770206283894702214) (lf 3408193) (lf 5903651739295679725588) (lf 7600770206283894702214)) (node (lf 11745452171) (lf 1144052852273938437) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 8265105211006091182126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 1022425977131155478) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1253401) (lf 3252619) (lf 8117450180428713984022) (lf 1253401)) (node (lf 3288703017) (lf 981896874993221660) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 8486430117691059191866) (lf 16040714383) (lf 16040714383)) (node (lf 16980484301) (lf 1022420481317765168) (lf 16980484301) (lf 16980484301))) (node (node (lf 18144022454295) (lf 1144001175697211422) (lf 855771896439357472) (lf 18144022454295)) (node (lf 12416639145) (lf 8264979101420431556638) (lf 12416639145) (lf 12416639145)) (node (lf 103971162662587912732344344) (lf 8043744299713359953998) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 5903624713299868942348) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384601) (lf 3375389) (lf 8117234003248553295886) (lf 1384601)) (node (lf 88859811084653856798556166) (lf 1135020364855738446) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516153) (lf 8265105209906579554348) (lf 516153) (lf 516153)) (node (lf 105784551419033653416149022) (lf 1130522263121756172) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11879456909) (lf 3375445) (lf 8117288049742616723476) (lf 11879456909)) (node (lf 97318390243469) (lf 1134993975837704220) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 8043618185729653817398) (lf 15638012101) (lf 15638012101)) (node (lf 15638257893) (lf 1022421579353014298) (lf 15638257893) (lf 15638257893))) (node (node (lf 12416393365) (lf 3506559) (lf 6789194537325686030362) (lf 12416393365)) (node (lf 1466515) (lf 126450682986524) (lf 1466515) (lf 1466515)) (node (lf 1679505) (lf 8412697184591615311930) (lf 1679505) (lf 1679505)) (node (lf 16040911023) (lf 1022424879901212728) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636696838159) (lf 1144008872278605868) (lf 6936768496512700645414) (lf 34636696838159)) (node (lf 105016045559963) (lf 9298086841542593069086) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 9371981930616901648462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1040507) (lf 675616916227932172) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597575) (lf 140204511772910) (lf 8560009903114404757516) (lf 1597575)) (node (lf 855771900802187406) (lf 1008906381015384118) (lf 8117414165925346115632) (lf 855771900802187406)) (node (lf 68723570745373) (lf 9298185920734395400222) (lf 68723570745373) (lf 68723570745373)) (node (lf 51133398294557) (lf 9298140915524447191126) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 42333143965709) (lf 3309863) (lf 6936696425724523053070) (lf 42333143965709)) (node (lf 7046766631) (lf 1144031962022789206) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 9297978763947629002798) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875))) (node (node (lf 1220629) (lf 3277151) (lf 8117540251321749930004) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 981880382318559260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153092) (lf 1144014369366638646) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941731) (lf 1022435873407041568) (lf 1941731) (lf 1941731))) (node (node (lf 981871590588432522) (lf 117653515763717) (lf 8560027928508030550048) (lf 981871590588432522)) (node (lf 1499191) (lf 1135033558256893980) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 963882476215369804) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 1130524465500487742) (lf 679987) (lf 679987)))) (node (node (node (lf 1613957) (lf 3178761) (lf 7231952416195958210572) (lf 1613957)) (node (lf 1008894837821472912) (lf 1026922978548154426) (lf 891813887597920312) (lf 1008894837821472912)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 139103053766861) (lf 9371972930014716657754) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 81604190059559036492267526) (lf 3178809) (lf 7969849201842958352398) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 1144037459580928096) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 927837186387722286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062977070778040484) (lf 1022401787874983958) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 118207768879251) (lf 3309929) (lf 720658410059857942) (lf 118207768879251)) (node (lf 131403384938639) (lf 927843783054671900) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1022421580158320678) (lf 7315693645) (lf 7315693645))) (node (node (lf 33537319477269) (lf 783713205506916382) (lf 7305739403486046912544) (lf 33537319477269)) (node (lf 100617327796375) (lf 9297942726354516951070) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9371954907919625748556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 124809334472796) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1106053) (lf 3195157) (lf 891789698342109196) (lf 1106053)) (node (lf 10773348923201055662084) (lf 1035940073407561804) (lf 8117540274411494113342) (lf 10773348923201055662084)) (node (lf 140200551866527) (lf 8043708252224643252268) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689936415) (lf 1022401787203895308) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 1187857) (lf 3342661) (lf 7010456383720266088468) (lf 1187857)) (node (lf 1417261) (lf 774706000279355420) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 9298140893534214635566) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 124804636852246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972893719) (lf 3375485) (lf 6125039693076896153626) (lf 5972893719)) (node (lf 97318524526737) (lf 1135019264605519900) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893214409) (lf 981886979388637242) (lf 13893214409) (lf 13893214409)) (node (lf 8523735143) (lf 1022424879364341808) (lf 8523735143) (lf 8523735143))) (node (node (lf 18144022421519) (lf 837764097616855084) (lf 8117459193125526880288) (lf 18144022421519)) (node (lf 12416639129) (lf 9371783745845017919518) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210304249880) (lf 8265123242996786741326) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577650871) (lf 7010429357724455305228) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1138699) (lf 3408159) (lf 6493929531958414721038) (lf 1138699)) (node (lf 127004935774371) (lf 119855693643860) (lf 127004935774371) (lf 127004935774371)) (node (lf 4094107697) (lf 8265123224305089069100) (lf 4094107697) (lf 4094107697)) (node (lf 6510338141) (lf 137998105296908) (lf 6510338141) (lf 6510338141))) (node (node (lf 1450129) (lf 3359063) (lf 7010510426915794632724) (lf 1450129)) (node (lf 130304007577741) (lf 837764092583575580) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 7600977392753112088630) (lf 1663051) (lf 1663051)) (node (lf 1908965) (lf 1130524463084568602) (lf 1908965) (lf 1908965))) (node (node (lf 14564139161) (lf 86870344319004) (lf 7010609509406131847194) (lf 14564139161)) (node (lf 12550824099) (lf 1008923970718318620) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 8412724206189379584058) (lf 1728595) (lf 1728595)) (node (lf 1958121) (lf 124806918553656) (lf 1958121) (lf 1958121))) (node (node (lf 86441664369572614550798358) (lf 918829990421299246) (lf 8117414160427787976742) (lf 86441664369572614550798358)) (node (lf 105015911211163) (lf 1008893184392724510) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 1135024762163740756) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089211) (lf 6936669403027247153164) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286731) (lf 114852565098911132447113276) (lf 6051252709085342334988) (lf 286731)) (node (lf 105014166282395) (lf 1008901982968873006) (lf 972868785286086694) (lf 105014166282395)) (node (lf 9224227823600260169882) (lf 9298122870339612098590) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820241050) (lf 1144034160575987796) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 10403029131) (lf 3211553) (lf 8117243010447808053262) (lf 10403029131)) (node (lf 127005338427555) (lf 138547391594580) (lf 127005338427555) (lf 127005338427555)) (node (lf 499745) (lf 8412724198492798189612) (lf 499745) (lf 499745)) (node (lf 6510321753) (lf 1130488178395004942) (lf 6510321753) (lf 6510321753))) (node (node (lf 3422740499) (lf 3211609) (lf 7231952420594004721684) (lf 3422740499)) (node (lf 6936768500368374268044) (lf 981879282806915100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 9371864823832450269238) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 1022413883174158368) (lf 909421) (lf 909421))) (node (node (lf 50031738724379) (lf 95666571690012) (lf 8117450182627737239578) (lf 50031738724379)) (node (lf 12685041829) (lf 1008926169741606940) (lf 12685041829) (lf 12685041829)) (node (lf 14698602707) (lf 9298185936127558189114) (lf 14698602707) (lf 14698602707)) (node (lf 1941681) (lf 1130512370738184252) (lf 1941681) (lf 1941681)))) (node (node (node (lf 1597587) (lf 8523849825) (lf 7010510422517748121612) (lf 1597587)) (node (lf 53328528793629) (lf 1144014369836744758) (lf 855780692532379696) (lf 53328528793629)) (node (lf 138551150198956) (lf 7895990184446622285868) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057749) (lf 9371954913417183887446) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 81000834017453136398098436) (lf 3506477) (lf 8117288046444081840142) (lf 81000834017453136398098436)) (node (lf 7046897705) (lf 1135026961791287386) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 7896044228741662457902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1022413882368851988) (lf 1876069) (lf 1876069))) (node (node (lf 10182981046451145187332) (lf 3514795) (lf 7231817313704694988822) (lf 10182981046451145187332)) (node (lf 97318524510351) (lf 1144009971319816220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738507) (lf 9371909859828724056118) (lf 14832738507) (lf 14832738507)) (node (lf 2056431) (lf 1044959918857977888) (lf 2056431) (lf 2056431))) (node (node (lf 18143888236565) (lf 123154362794012) (lf 747685505382268960) (lf 18143888236565)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775720983) (lf 1144026463994544204) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 1022425980218163268) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1171591) (lf 3326217) (lf 7231970430594467725324) (lf 1171591)) (node (lf 11476967587) (lf 1035930177937129530) (lf 8117423179721670639676) (lf 11476967587)) (node (lf 69823216705583) (lf 8486340038001930223660) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 9298185957018279116896) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 96216999387275) (lf 3391803) (lf 972855591146553358) (lf 96216999387275)) (node (lf 3959808043) (lf 1135032459483644004) (lf 3959808043) (lf 3959808043)) (node (lf 113812943986883) (lf 9371873826633658515502) (lf 113812943986883) (lf 113812943986883)) (node (lf 57731273252903) (lf 1022413882503069718) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118209782145171) (lf 3539307) (lf 8117396137233185439766) (lf 118209782145171)) (node (lf 8781505959783715651726) (lf 1026922976333217820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339945998) (lf 8265060181606887161914) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1941733) (lf 1022435873809694758) (lf 1941733) (lf 1941733))) (node (node (lf 33537050976269) (lf 927828393717252126) (lf 7969840204539308245024) (lf 33537050976269)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 9372081008709192351820) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 6124958620587021942796) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1187973) (lf 3211543) (lf 8560280119092047478796) (lf 1187973)) (node (lf 15369314469) (lf 113258623828046) (lf 891820484667686980) (lf 15369314469)) (node (lf 860289795624386718) (lf 963864884029325356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451407) (lf 1022413881831981068) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 3288473613) (lf 3440973) (lf 6125039689778361270292) (lf 3288473613)) (node (lf 97318390292645) (lf 927828389891653660) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 9371972905825460846638) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 1022408385213284378) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5972959257) (lf 3506557) (lf 7231844337501482516506) (lf 5972959257)) (node (lf 11879686289) (lf 1008919572671741980) (lf 11879686289) (lf 11879686289)) (node (lf 1695945) (lf 8043744288718243676218) (lf 1695945) (lf 1695945)) (node (lf 7449731119) (lf 1130524464560963632) (lf 7449731119) (lf 7449731119))) (node (node (lf 52231030448159) (lf 981879285692973100) (lf 990879885260718112) (lf 52231030448159)) (node (lf 32439015923739) (lf 8265060166213724373022) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 8412724217184495861838) (lf 14564384921) (lf 14564384921)) (node (lf 16510681304) (lf 666609716973174796) (lf 16510681304) (lf 16510681304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104999932092) (lf 6936696424625011425292) (lf 77978150488493595035746308)) (node (lf 87421577519247) (lf 1135002772669693998) (lf 7231952435987167510576) (lf 87421577519247)) (node (lf 8389107771) (lf 8486484145493424947230) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1144037459110920276) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3227941) (lf 7010456380421731205134) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 981902375437156438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 401441) (lf 9298185928430976794668) (lf 401441) (lf 401441)) (node (lf 12986944728738600517664) (lf 1022421578547707918) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14161191059) (lf 3342681) (lf 7969840197942238478356) (lf 14161191059)) (node (lf 8707709974640019669132) (lf 1144008871808172060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 8265069186607118663734) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1022420480244023328) (lf 909387) (lf 909387))) (node (node (lf 120407194820755) (lf 102263641554972) (lf 8560280126788628873242) (lf 120407194820755)) (node (lf 12416491669) (lf 1144034160575987740) (lf 12416491669) (lf 12416491669)) (node (lf 14698569875) (lf 9372080998813587701818) (lf 14698569875) (lf 14698569875)) (node (lf 958547) (lf 1130524465366270012) (lf 958547) (lf 958547)))) (node (node (node (lf 106501) (lf 3162371) (lf 6936768482219049484300) (lf 106501)) (node (lf 87046200935750735069642768) (lf 927843786880041018) (lf 8117414170323392626744) (lf 87046200935750735069642768)) (node (lf 4228341791) (lf 9297942734051098345516) (lf 4228341791) (lf 4228341791)) (node (lf 68725987057693) (lf 9371981935014948159574) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 918813498284261508) (lf 3440943) (lf 6936768483318561112078) (lf 918813498284261508)) (node (lf 15637749927) (lf 1026943869269082208) (lf 15637749927) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 9371783754641110941742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1022421578950361108) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 47832447049751) (lf 3506533) (lf 6493974572352735019030) (lf 47832447049751)) (node (lf 105015240155279) (lf 981884780365135900) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480325) (lf 8486511180285328752694) (lf 15906480325) (lf 15906480325)) (node (lf 1859755) (lf 1022424878559035428) (lf 1859755) (lf 1859755))) (node (node (lf 15944730714125) (lf 126452897726492) (lf 7010555469509138186272) (lf 15944730714125)) (node (lf 105015777091763) (lf 8412490003615593103390) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151174) (lf 9371909871923351961676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859795) (lf 1044959921273897028) (lf 1859795) (lf 1859795)))) (node (node (node (lf 204817) (lf 3162383) (lf 7969849200743446724620) (lf 204817)) (node (lf 12013887651) (lf 1144016568994218042) (lf 8117459208518689669180) (lf 12013887651)) (node (lf 69823216672799) (lf 7896125292435443646508) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 9372081019704308629600) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 113811198697611) (lf 3522875) (lf 7010438369321756573716) (lf 113811198697611)) (node (lf 11611234443) (lf 1135033558995271782) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 1135002771931168814) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 1022421579084578838) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 7969849206241004863510) (lf 7896026202252887867526)) (node (lf 3288719405) (lf 927853678659469340) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 7896134307331279798330) (lf 13893197967) (lf 13893197967)) (node (lf 16980484325) (lf 1044959919260631078) (lf 16980484325) (lf 16980484325))) (node (node (lf 85837127663781805736280084) (lf 1035914784640122910) (lf 7305766425083811184672) (lf 85837127663781805736280084)) (node (lf 9076653868811560468630) (lf 7600896314765679738910) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1026933971449708622) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 639588119208902668) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1253521) (lf 3326231) (lf 6124985643284297842702) (lf 1253521)) (node (lf 56628540153895) (lf 1008919575154917454) (lf 990910671586295896) (lf 56628540153895)) (node (lf 1144019320927797406) (lf 1135001672419541036) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232641437727) (lf 1130506869958737932) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11879456911) (lf 3440975) (lf 7010483405318030360596) (lf 11879456911)) (node (lf 95119232770189) (lf 1008893184392282140) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 7600896327959819272246) (lf 15638012103) (lf 15638012103)) (node (lf 1621353597059530792) (lf 1130504671874973722) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12416393367) (lf 3408255) (lf 720660609083113498) (lf 12416393367)) (node (lf 1499315) (lf 117653516222492) (lf 1499315) (lf 1499315)) (node (lf 1679561) (lf 9298122885732774887482) (lf 1679561) (lf 1679561)) (node (lf 1958063) (lf 1130506872911527992) (lf 1958063) (lf 1958063))) (node (node (lf 34636696870927) (lf 1035922481221517356) (lf 7010609514903689986084) (lf 34636696870927)) (node (lf 94905178115550791936065562) (lf 7896134291938117009438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794139) (lf 9298185947122674466894) (lf 1794139) (lf 1794139)) (node (lf 15571026104) (lf 7010438364923710062604) (lf 15571026104) (lf 15571026104))))) (node (node (node (node (lf 1597573) (lf 8523735103) (lf 7969714092754625363980) (lf 1597573)) (node (lf 7010483411371519295630) (lf 100064618512438) (lf 7231970450385677025328) (lf 7010483411371519295630)) (node (lf 4094009373) (lf 8486511167091189219358) (lf 4094009373) (lf 4094009373)) (node (lf 53332555816989) (lf 1144052852273938516) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 693632414249074702) (lf 7453250302387237781643)) (node (lf 2751782949) (lf 1008923973335646294) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 9372080991117006307372) (lf 13624713411) (lf 13624713411)) (node (lf 15101272225) (lf 1130512367651176462) (lf 15101272225) (lf 15101272225))) (node (node (lf 12013756563) (lf 3473755) (lf 855765299369590804) (lf 12013756563)) (node (lf 26941189316623) (lf 927837185984806940) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043708269824413548682) (lf 981884780365381686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 1022424878290599968) (lf 614443) (lf 614443))) (node (node (lf 120409073868947) (lf 8926167068) (lf 7010501426313609642016) (lf 120409073868947)) (node (lf 101167016476820) (lf 1144037459110920220) (lf 101167016476820) (lf 101167016476820)) (node (lf 51133264076869) (lf 8265069198701746569292) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 1022435875420307518) (lf 974899) (lf 974899)))) (node (node (node (lf 1155205) (lf 3514795) (lf 8117360102938608271372) (lf 1155205)) (node (lf 1008894837821472912) (lf 981886982274367546) (lf 855785090578890808) (lf 1008894837821472912)) (node (lf 8523341879) (lf 8264961094718503436332) (lf 8523341879) (lf 8523341879)) (node (lf 68725718491165) (lf 9298167939321234718810) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 25840603766799) (lf 3309873) (lf 792711606051405838) (lf 25840603766799)) (node (lf 12416589993) (lf 1135030260326170720) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 8265060175009817395246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 1130524462681915412) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 84023517546408279848181766) (lf 3457383) (lf 7305631311597431685142) (lf 84023517546408279848181766)) (node (lf 96218744414351) (lf 1135007169977434140) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 9371972910223507357750) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023323630321834) (lf 1022418281623388198) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 51129237069837) (lf 139647037456412) (lf 792721501656055840) (lf 51129237069837)) (node (lf 135802505339063) (lf 6862972508620426952734) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038389123694614) (lf 9371927886321861476428) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566565) (lf 1130524467245318232) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 598041) (lf 3293455) (lf 7969876222341210996748) (lf 598041)) (node (lf 10773096719422698307588) (lf 1008918475643289676) (lf 8117450202418946539582) (lf 10773096719422698307588)) (node (lf 140200551866551) (lf 9298077842039919706156) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 9372081023002843512934) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7600842263877932630150) (lf 3547567) (lf 6493947549655459119124) (lf 7600842263877932630150)) (node (lf 12550758563) (lf 1144052852743716988) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 9298122879135705120814) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 1130512368188047382) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1677910037) (lf 3449251) (lf 972859989193064470) (lf 1677910037)) (node (lf 3288702993) (lf 1008918473160097820) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 9298086856935755857978) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 1130506872374657072) (lf 16980484269) (lf 16980484269))) (node (node (lf 18144022454287) (lf 1144001175831429150) (lf 8560145022098342395936) (lf 18144022454287)) (node (lf 12416639129) (lf 8412553054010376405022) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 8265105228598277226574) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17114783927) (lf 6493920523659648335884) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1646745) (lf 3473693) (lf 666610816484802574) (lf 1646745)) (node (lf 88859811120682653817520134) (lf 1144027563976278094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228259873) (lf 8412679162496524402732) (lf 4228259873) (lf 4228259873)) (node (lf 105785658228184424664186910) (lf 1022438071088152588) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 1187981) (lf 3424597) (lf 720657310548230164) (lf 1187981)) (node (lf 130304007577765) (lf 1144001175226662940) (lf 130304007577765) (lf 130304007577765)) (node (lf 1777865) (lf 8264979114614571089974) (lf 1777865) (lf 1777865)) (node (lf 1908967) (lf 1130507970409906202) (lf 1908967) (lf 1908967))) (node (node (lf 14563877013) (lf 3539327) (lf 6936768489915630878746) (lf 14563877013)) (node (lf 12550856883) (lf 138546787287068) (lf 12550856883) (lf 12550856883)) (node (lf 1843401) (lf 8486484160886587736122) (lf 1843401) (lf 1843401)) (node (lf 17114718415) (lf 1130512370469748792) (lf 17114718415) (lf 17114718415))) (node (node (lf 52228882882575) (lf 1144008872412823596) (lf 8117360117232259432486) (lf 52228882882575)) (node (lf 103916399648923) (lf 9371873817837565493278) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 9372081009808703979598) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007707) (lf 5903651734897633214476) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1204363) (lf 1148555360443678910) (lf 6493992581253686394892) (lf 1204363)) (node (lf 855771900802154638) (lf 1008906381149601846) (lf 846773493277622320) (lf 855771900802154638)) (node (lf 12685107373) (lf 9371972897029367824414) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605901) (lf 9371927891819419615318) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 42334217805837) (lf 3375405) (lf 7010483402019495477262) (lf 42334217805837)) (node (lf 3288670245) (lf 1144031962157006934) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 9371765740242601426990) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 1022401787740766228) (lf 1876195) (lf 1876195))) (node (node (lf 46731190542357) (lf 3318163) (lf 972858889681436692) (lf 46731190542357)) (node (lf 91277957943850287122169870) (lf 1008901980485435420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153036) (lf 8043744286519220420662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056429) (lf 1022438072430329888) (lf 2056429) (lf 2056429))) (node (node (lf 981886983952621714) (lf 117656804573212) (lf 6494001599448057430048) (lf 981886983952621714)) (node (lf 31339772796967) (lf 1144040757645852700) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 981896874993287244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395718072385586) (lf 104460249186366) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 122887) (lf 3211529) (lf 7969822179145682452492) (lf 122887)) (node (lf 123156108083344) (lf 1026922978682372154) (lf 8117540271112959230008) (lf 123156108083344)) (node (lf 34638576148527) (lf 837764094328520748) (lf 34638576148527) (lf 34638576148527)) (node (lf 139103322218701) (lf 9298194960918998990938) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 81605370651179753903570950) (lf 3211577) (lf 8117423154432903200782) (lf 81605370651179753903570950)) (node (lf 3154485291) (lf 1144037459110920199) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 7896134300734210031662) (lf 56630687948871) (lf 56630687948871)) (node (lf 8707908163813707907236) (lf 1130488178931875862) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 100615985504407) (lf 3359083) (lf 8117315072439892623382) (lf 100615985504407)) (node (lf 131404458745999) (lf 102260219002908) (lf 131404458745999) (lf 131404458745999)) (node (lf 43435743043599) (lf 7600977394952135344186) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521685) (lf 783713205641134110) (lf 7969822190140798730272) (lf 51129505521685)) (node (lf 105015642742935) (lf 9371729702649489375262) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 9298185946023162839116) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 138003474006108) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1187975) (lf 3227925) (lf 8117540246923703418892) (lf 1187975)) (node (lf 11611185315) (lf 1135019265209892940) (lf 972881979425620030) (lf 11611185315)) (node (lf 105015642808479) (lf 8265069181109560524844) (lf 105015642808479) (lf 105015642808479)) (node (lf 69825498701855) (lf 1022405085738827788) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1140973581) (lf 3162439) (lf 7969687075554907602964) (lf 1140973581)) (node (lf 26941055082509) (lf 783713199668314140) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 9371927869829187059758) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 137998776385558) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214797333) (lf 3391869) (lf 6493974574551758274586) (lf 2214797333)) (node (lf 11879702701) (lf 1144026463994478620) (lf 11879702701) (lf 11879702701)) (node (lf 15101190349) (lf 1008908577555513402) (lf 15101190349) (lf 15101190349)) (node (lf 7449927759) (lf 1130511270421233712) (lf 7449927759) (lf 7449927759))) (node (node (lf 34636831121431) (lf 837764097751072812) (lf 891800693458386976) (lf 34636831121431)) (node (lf 1515689) (lf 7600977379558972555294) (lf 1515689) (lf 1515689)) (node (lf 123709622509769) (lf 8412697195586731589710) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577798361) (lf 7231790286609372577804) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1006739467) (lf 3473695) (lf 6936651389728249266190) (lf 1006739467)) (node (lf 100617059377319) (lf 123154228576340) (lf 100617059377319) (lf 100617059377319)) (node (lf 4094107681) (lf 8412697176895033917484) (lf 4094107681) (lf 4094107681)) (node (lf 53332690051105) (lf 1044959917515800588) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1204243) (lf 3424599) (lf 8117315071340380995604) (lf 1204243)) (node (lf 103915460010125) (lf 918828887084204060) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 918834385179476022) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 124804905287706) (lf 15638241481) (lf 15638241481))) (node (node (lf 7969822190145161576596) (lf 86870478536732) (lf 8117414153830718210074) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 1026938369496236060) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 8486511182484352008250) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 138001058086968) (lf 16040927409) (lf 16040927409))) (node (node (lf 86441664369572614550798350) (lf 927837189676056622) (lf 7231979452087373643814) (lf 86441664369572614550798350)) (node (lf 9224227824150620029098) (lf 1134993975838146590) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1144031961552699476) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056411) (lf 7010456379322219577356) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 548875) (lf 139104127525053) (lf 6125039685380314759180) (lf 548875)) (node (lf 88521357582479) (lf 1008901983103090734) (lf 990883183795601446) (lf 88521357582479)) (node (lf 1548349) (lf 9371909846634584522782) (lf 1548349) (lf 1548349)) (node (lf 1126020867820175514) (lf 1026943867054456916) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 11476770955) (lf 3244321) (lf 675618015739559950) (lf 11476770955)) (node (lf 127005875364007) (lf 138547525812308) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825606689) (lf 8486511174787770613804) (lf 3825606689) (lf 3825606689)) (node (lf 53332555800609) (lf 1022405085873045518) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 10134659219) (lf 3227993) (lf 7969822183543728963604) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 1008900880973791260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 927841584434233398) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 1130500274231050272) (lf 893027) (lf 893027))) (node (node (lf 50031738740763) (lf 100064484048924) (lf 8117459189826991996954) (lf 50031738740763)) (node (lf 12685041813) (lf 1026940568519524380) (lf 12685041813) (lf 12685041813)) (node (lf 14430134467) (lf 9371972912422530613306) (lf 14430134467) (lf 14430134467)) (node (lf 1908913) (lf 1022435875286089788) (lf 1908913) (lf 1908913)))) (node (node (node (lf 1597603) (lf 1040509) (lf 7969741114352389636108) (lf 1597603)) (node (lf 6509830175) (lf 1144014369970962486) (lf 891809489551409200) (lf 6509830175)) (node (lf 1564735) (lf 8043564137036567134252) (lf 1564735) (lf 1564735)) (node (lf 53332555767837) (lf 9298185951520720978006) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 95117487743115) (lf 3522861) (lf 720654012013346830) (lf 95117487743115)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 55530505183301) (lf 8043618181331607306286) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1022418280415428628) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10268876947) (lf 3375461) (lf 7305604289999667413014) (lf 10268876947)) (node (lf 105015240155303) (lf 837769590141796380) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980237) (lf 8265123229802647207990) (lf 13758980237) (lf 13758980237)) (node (lf 1958091) (lf 1022408385884373028) (lf 1958091) (lf 1958091))) (node (node (lf 18143888236557) (lf 125353251864604) (lf 8560036935707285307424) (lf 18143888236557)) (node (lf 34638307581975) (lf 774706002963824670) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 1022435875822960708) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1237127) (lf 3195149) (lf 8117414146134136815628) (lf 1237127)) (node (lf 12013838499) (lf 1135009369605242938) (lf 855787289602146364) (lf 12013838499)) (node (lf 69823216705567) (lf 9297996777246626889772) (lf 69823216705567) (lf 69823216705567)) (node (lf 138553297944780) (lf 9371972933313251541088) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 96217938927759) (lf 3440955) (lf 990869989656068110) (lf 96217938927759)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 963865983540953134) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 1130500273559961622) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118209782210711) (lf 3285391) (lf 8117414151631694954518) (lf 118209782210711)) (node (lf 8781505959783715618958) (lf 1035930175722176540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920488879339913230) (lf 8486421110491804434490) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2072813) (lf 1130524463889874982) (lf 2072813) (lf 2072813))) (node (node (lf 51129237020685) (lf 86870478979102) (lf 8117414157129253093408) (lf 51129237020685)) (node (lf 9076653869361651925142) (lf 9297978755151535980574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 963883575726997582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 6493893502061884063756) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1253509) (lf 3227927) (lf 5534689832924518449166) (lf 1253509)) (node (lf 15369347237) (lf 963883578881130574) (lf 990899676470018116) (lf 15369347237)) (node (lf 1144019321196298414) (lf 981879282807242796) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 52232909873183) (lf 792710508485935116) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 3288604689) (lf 3457357) (lf 6493974571253223391252) (lf 3288604689)) (node (lf 103915728511147) (lf 86867055984668) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 9298194936729743179822) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 1022413882771505178) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5973155865) (lf 3539325) (lf 7305631313796454940698) (lf 5973155865)) (node (lf 797232803100295312) (lf 1035941170838618140) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1843407) (lf 8265105217603160948794) (lf 1843407) (lf 1843407)) (node (lf 1958119) (lf 138000521216048) (lf 1958119) (lf 1958119))) (node (node (lf 17044242358287) (lf 1008900883457245228) (lf 7010510435711887654948) (lf 17044242358287)) (node (lf 94905178124558541550665770) (lf 9298077834343338311710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 8486511193479468286030) (lf 15101272265) (lf 15101272265)) (node (lf 16510681272) (lf 5903633720499123699724) (lf 16510681272) (lf 16510681272))))) (node (node (node (node (lf 1138821) (lf 1139548160517701820) (lf 7010483400919983849484) (lf 1138821)) (node (lf 105014032031895) (lf 1144009971790233646) (lf 8117396151526836600880) (lf 105014032031895)) (node (lf 33539064438813) (lf 9298140884738121613342) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555817045) (lf 1144039658134208596) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 13624270987) (lf 3260709) (lf 7231817309306648477710) (lf 13624270987)) (node (lf 8486322024707362447494) (lf 981902375571374166) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11806195463340117327904) (lf 9371972904725949218860) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 15101305049) (lf 1130507969604599822) (lf 15101305049) (lf 15101305049))) (node (node (lf 10403111059) (lf 3359067) (lf 8117414150532183326740) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 819750793317302300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 8412643139197063512118) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 1130506871300915232) (lf 909355) (lf 909355))) (node (node (lf 102815008776331) (lf 112159246352412) (lf 6125057710773940551712) (lf 102815008776331)) (node (lf 12684927125) (lf 1026943867054456860) (lf 12684927125) (lf 12684927125)) (node (lf 981902380672499858) (lf 927853679062138956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958515) (lf 124807186989116) (lf 958515) (lf 958515)))) (node (node (node (lf 172037) (lf 3416479) (lf 7010555458514021908492) (lf 172037)) (node (lf 123705863954585) (lf 102263507550266) (lf 846777891324133432) (lf 123705863954585)) (node (lf 8523341883) (lf 9371729710346070769708) (lf 8523341883) (lf 8523341883)) (node (lf 68725718556749) (lf 9372081014206750490710) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 918828891447050372) (lf 3457327) (lf 7010555459613533536270) (lf 918828891447050372)) (node (lf 11879653541) (lf 1026943869403299936) (lf 11879653541) (lf 11879653541)) (node (lf 918844288368394372) (lf 7600977388355065577518) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280612) (lf 1022424877485293588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 6936696430122569564182) (lf 84022336846697872777953286)) (node (lf 131404458762415) (lf 1008906378532012060) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 9298167919530025418806) (lf 13758931085) (lf 13758931085)) (node (lf 2056395) (lf 1022425978070679588) (lf 2056395) (lf 2056395))) (node (node (lf 33537051025429) (lf 138547391594524) (lf 7231916398394055458848) (lf 33537051025429)) (node (lf 101717107957911) (lf 9297933719155262193694) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 8265123241897275113548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 1022435875957178438) (lf 1859763) (lf 1859763)))) (node (node (node (lf 335889) (lf 3211535) (lf 8117423153333391573004) (lf 335889)) (node (lf 8338730055520019054755) (lf 927853682350473292) (lf 8117540273311982485564) (lf 8338730055520019054755)) (node (lf 69823216607263) (lf 8043699245025388494892) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701915) (lf 9298194966416557129828) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 113811198828687) (lf 3350935) (lf 8117243013746342936596) (lf 113811198828687)) (node (lf 11745452195) (lf 1144040758115811430) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 1144009971320127534) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1130507970141470742) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7896026205551489900678) (lf 3424627) (lf 8117423158830949711894) (lf 7896026205551489900678)) (node (lf 3288719401) (lf 112155823800348) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 8043708259921224646714) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 1022418282294476848) (lf 15906676941) (lf 15906676941))) (node (node (lf 85837127663781805736280076) (lf 1134993976442454046) (lf 7969849211738563002400) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 837756397747126302) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 1135020364117213262) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023607) (lf 5534689831825006821388) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1384593) (lf 3195163) (lf 6493920524759159963662) (lf 1384593)) (node (lf 56628540203047) (lf 1008919575289135182) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228325425) (lf 1144008871808499756) (lf 4228325425) (lf 4228325425)) (node (lf 69825364418591) (lf 1022421578413490188) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1187983) (lf 3457359) (lf 7305631310497920057364) (lf 1187983)) (node (lf 103915460059277) (lf 1026907583170199580) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646789) (lf 837769591886659638) (lf 1646789) (lf 1646789)) (node (lf 1621353596925313064) (lf 1022420479841370138) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14563877015) (lf 3441023) (lf 8117306067439661121562) (lf 14563877015)) (node (lf 1532083) (lf 119852807913500) (lf 1532083) (lf 1532083)) (node (lf 1843405) (lf 9371909862027747311674) (lf 1843405) (lf 1843405)) (node (lf 17114718439) (lf 1022421581366280248) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882915343) (lf 1135001673023848492) (lf 8117423166527531106340) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 8043708244528061857822) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52233044189211) (lf 9371972923417646891086) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056315) (lf 7969669056758351577100) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138823) (lf 8523604031) (lf 8117288045344570212364) (lf 1138823)) (node (lf 720663361889681550) (lf 963870384741597238) (lf 7305757426680649449520) (lf 720663361889681550)) (node (lf 8389107757) (lf 9298167906335885885470) (lf 8389107757) (lf 8389107757)) (node (lf 51133398294605) (lf 8265123247394833252438) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1155085) (lf 3227943) (lf 6493974567954688507918) (lf 1155085)) (node (lf 3288670247) (lf 1135024762768031830) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 6863008546213539004462) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844512) (lf 1130524462279262222) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 14161240211) (lf 3490139) (lf 8117450179329202356244) (lf 14161240211)) (node (lf 34637904994319) (lf 95663149137948) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 1008906378532257846) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 1022425977802244128) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 120409073868939) (lf 5637373959) (lf 8117306070738196004896) (lf 120409073868939)) (node (lf 103366039732372) (lf 1135032458745249820) (lf 103366039732372) (lf 103366039732372)) (node (lf 51133264076821) (lf 9298086866831360507980) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 990896378270679102) (lf 811091) (lf 811091)))) (node (node (node (lf 1220741) (lf 3547567) (lf 792710506539778060) (lf 1220741)) (node (lf 123156108132504) (lf 1008908580038639674) (lf 7969876246530466807864) (lf 123156108132504)) (node (lf 4228243487) (lf 8412535047308448284716) (lf 4228243487) (lf 4228243487)) (node (lf 123709890977997) (lf 9371954915616207143002) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 43432789811215) (lf 3424567) (lf 8117414147233648443406) (lf 43432789811215)) (node (lf 15637815465) (lf 1135030260460388448) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878649892996) (lf 9298077843139431333934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 128108474179749) (lf 124804502634516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 87421443301523) (lf 3539303) (lf 7969714098252183502870) (lf 87421443301523)) (node (lf 105015105904783) (lf 1144014369366392860) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 9298194941127789690934) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 1022420480646676518) (lf 1941613) (lf 1941613))) (node (node (lf 51131384569883) (lf 774706006252159006) (lf 6936804522011184791584) (lf 51131384569883)) (node (lf 101717107859607) (lf 8043564129339985739806) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 8486511192379956658252) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 124809066037336) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 598057) (lf 3326223) (lf 8117450174931155845132) (lf 598057)) (node (lf 88255274378863047984037892) (lf 1008918475777507404) (lf 882809986878046270) (lf 88255274378863047984037892)) (node (lf 105015911243935) (lf 9371864818334892130348) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332690001951) (lf 1130481581190922252) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7600842271574581174406) (lf 3178821) (lf 6789095454835348815892) (lf 7600842271574581174406)) (node (lf 12550758539) (lf 1144052852273938439) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 9371909855430677545006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 1022435872735952918) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214797335) (lf 3187075) (lf 990874387702579222) (lf 2214797335)) (node (lf 11215841098488869093392) (lf 1026932871938015260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 9371873833230728282170) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 1022421580829409328) (lf 15906480301) (lf 15906480301))) (node (node (lf 34636831121435) (lf 783720902088310828) (lf 7305793446681575456800) (lf 34636831121435)) (node (lf 1515703) (lf 8486340030305348829214) (lf 1515703) (lf 1515703)) (node (lf 12691760790363645214744) (lf 9298122896727891165262) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646761) (lf 3490077) (lf 5682272792713718054926) (lf 1646761)) (node (lf 88859811120685952419553286) (lf 1144027564110495822) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 516145) (lf 9298122878036193493036) (lf 516145) (lf 516145)) (node (lf 1843297) (lf 1130524462145044492) (lf 1843297) (lf 1843297))) (node (node (lf 11879587985) (lf 3473749) (lf 7010501419716539875348) (lf 11879587985)) (node (lf 103915728511117) (lf 783720896249823260) (lf 103915728511117) (lf 103915728511117)) (node (lf 1908937) (lf 9297996782744185028662) (lf 1908937) (lf 1908937)) (node (lf 15638257833) (lf 1022424877887946778) (lf 15638257833) (lf 15638257833))) (node (node (lf 12416458905) (lf 125353251864583) (lf 8117360110635189665818) (lf 12416458905)) (node (lf 12282388643) (lf 139646433132572) (lf 12282388643) (lf 12282388643)) (node (lf 1843345) (lf 9298140900131284402234) (lf 1843345) (lf 1843345)) (node (lf 17114718383) (lf 1022438074040942648) (lf 17114718383) (lf 17114718383))) (node (node (lf 52231030431767) (lf 819750798753185838) (lf 792724800190939174) (lf 52231030431767)) (node (lf 103916399583387) (lf 963857187447930910) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 981902372551442516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007675) (lf 6493947545257412608012) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1335435) (lf 140204511772862) (lf 7010501415318493364236) (lf 1335435)) (node (lf 855771350710796430) (lf 1026920779524898870) (lf 8560136023695180660784) (lf 855771350710796430)) (node (lf 16980091067) (lf 9298194927933650157598) (lf 16980091067) (lf 16980091067)) (node (lf 51133398229021) (lf 8412724221582542372950) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 80999653353768227677749252) (lf 3391789) (lf 7231844330904412749838) (lf 80999653353768227677749252)) (node (lf 3825541157) (lf 1008926172224684122) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 7527109347266800336942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579))) (node (node (lf 10182728842672787832836) (lf 3342687) (lf 990873288190951444) (lf 10182728842672787832836)) (node (lf 91277957943849737030778894) (lf 1026916379263352860) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 8265105215404137693238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 1130524463487221792) (lf 1941707) (lf 1941707))) (node (node (lf 981886983952621706) (lf 119855693643804) (lf 7010510433512864399392) (lf 981886983952621706)) (node (lf 34638441930791) (lf 1144052852273938460) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 1008918473160163404) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 124807321206846) (lf 2056439) (lf 2056439)))) (node (node (node (lf 188423) (lf 3227913) (lf 8117396131735627300876) (lf 188423)) (node (lf 1335331) (lf 1035930175722176517) (lf 972878680890736696) (lf 1335331)) (node (lf 34638576148511) (lf 8043618180232095678508) (lf 34638576148511) (lf 34638576148511)) (node (lf 1135030266232520908) (lf 9371981937213971415130) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 81605370723237347941498886) (lf 3227961) (lf 855762000834707470) (lf 81605370723237347941498886)) (node (lf 3020251171) (lf 1144037459715145824) (lf 3020251171) (lf 3020251171)) (node (lf 98530627489893313900199942) (lf 8043708253324154880046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 1022405086409916438) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 118208171548823) (lf 3391851) (lf 747680007824130070) (lf 118208171548823)) (node (lf 7010555477762724118670) (lf 963872580610506780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 918836584202731578) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 1022424878693253158) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537319477261) (lf 819742002525945886) (lf 8117396142730743578656) (lf 33537319477261)) (node (lf 135802505322663) (lf 6863008537417445982238) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 9371972922318135263308) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 5460875833932270125068) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1253511) (lf 3277077) (lf 972854491634925580) (lf 1253511)) (node (lf 15369281699) (lf 1135019265344110668) (lf 990896377935134782) (lf 15369281699)) (node (lf 140200551833775) (lf 8412643133699505373228) (lf 140200551833775) (lf 140200551833775)) (node (lf 52232909938767) (lf 1022407284762116108) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2214731791) (lf 3211591) (lf 8117261028144852451348) (lf 2214731791)) (node (lf 90673421238059478307651620) (lf 819741997224149020) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 9298167915131978907694) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 1022405086678351898) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3825410069) (lf 3416479) (lf 6789122479731647971354) (lf 3825410069)) (node (lf 11879702697) (lf 113255335444508) (lf 11879702697) (lf 11879702697)) (node (lf 1695949) (lf 1035930175722389562) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 1130512369932877872) (lf 7449927727) (lf 7449927727))) (node (node (lf 52229017165847) (lf 918828890909671468) (lf 8560181050895361425440) (lf 52229017165847)) (node (lf 1515673) (lf 918821191039942686) (lf 1515673) (lf 1515673)) (node (lf 15101272279) (lf 8486484171881704013902) (lf 15101272279) (lf 15101272279)) (node (lf 16577798329) (lf 7305577262904345001996) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1812045835) (lf 3490079) (lf 7010438366023221690382) (lf 1812045835)) (node (lf 127005338443943) (lf 123154362794068) (lf 127005338443943) (lf 127005338443943)) (node (lf 499769) (lf 8486484153190006341676) (lf 499769) (lf 499769)) (node (lf 6510338137) (lf 1022399588314824718) (lf 6510338137) (lf 6510338137))) (node (node (lf 1543675923) (lf 3473751) (lf 6936768486617095995412) (lf 1543675923)) (node (lf 130304812884133) (lf 927836086473162780) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 8043699250522946633782) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 137999044821018) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269787) (lf 94566925828124) (lf 846761398649716762) (lf 1269787)) (node (lf 12685090995) (lf 1035945568885194780) (lf 12685090995) (lf 12685090995)) (node (lf 6107603027) (lf 9298167921729048674362) (lf 6107603027) (lf 6107603027)) (node (lf 1958065) (lf 1044959920468590648) (lf 1958065) (lf 1958065))) (node (node (lf 86441664369572614550765582) (lf 927837189810274350) (lf 7969849215037097885734) (lf 86441664369572614550765582)) (node (lf 9224227824150620029082) (lf 1144001175227105310) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1008926169741606996) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056379) (lf 7969687071156861091852) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 286739) (lf 139105000063196) (lf 6493974566855176880140) (lf 286739)) (node (lf 105014166282391) (lf 1026916381478387758) (lf 6936804530807277813808) (lf 105014166282391)) (node (lf 4094124077) (lf 8265123216608507674654) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1035951066443415636) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 13624254603) (lf 3277089) (lf 5903651735997144842254) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 139646903238740) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 466993) (lf 9298167914032467279916) (lf 466993) (lf 466993)) (node (lf 6510321697) (lf 1130491476929937422) (lf 6510321697) (lf 6510321697))) (node (node (lf 10403094675) (lf 3277145) (lf 8117396136133673811988) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 1026915279751708700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 7896134305132256542774) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1022418281220735008) (lf 893003) (lf 893003))) (node (node (lf 85232590831888008332066826) (lf 100064618266652) (lf 8117540254620284813338) (lf 85232590831888008332066826)) (node (lf 12685090981) (lf 1035947767908483100) (lf 12685090981) (lf 12685090981)) (node (lf 14430134419) (lf 9298194943326812946490) (lf 14430134419) (lf 14430134419)) (node (lf 130857723297968) (lf 990895278759051324) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 7158066364012550996100) (lf 1040481) (lf 8117315066942334484492) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 918836587491065914) (lf 972874282844225584) (lf 2214830097)) (node (lf 4228341815) (lf 8264925065921484406828) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057741) (lf 9371972927815693402198) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 112711552868493) (lf 3359023) (lf 8117315068041846112270) (lf 112711552868493)) (node (lf 11879653543) (lf 1144034161046044762) (lf 11879653543) (lf 11879653543)) (node (lf 55531042054213) (lf 8264979110216524578862) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 1022420479438716948) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 83572884127876) (lf 3424613) (lf 8117261029244364079126) (lf 83572884127876)) (node (lf 97318524477583) (lf 918834384642424860) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 9298140897932261146678) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958059) (lf 1022418281489170468) (lf 1958059) (lf 1958059))) (node (node (lf 33537319477275) (lf 125353386082332) (lf 6789194540624220913696) (lf 33537319477275)) (node (lf 93696104730989123407855654) (lf 8043555122140730982430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641470535) (lf 8265105227498765598796) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 1022438074846249028) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1368199) (lf 3244301) (lf 846753702068322316) (lf 1368199)) (node (lf 11476983971) (lf 1135009369739460666) (lf 8560145037491505184828) (lf 11476983971)) (node (lf 34638307647519) (lf 9371783753541599313964) (lf 34638307647519) (lf 34638307647519)) (node (lf 138553499295948) (lf 9298194964217533874272) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 113811198713999) (lf 3473723) (lf 5682272796012252938260) (lf 113811198713999)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 981880382318870574) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 1022418280549646358) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 846759199626461206) (lf 6715326495144419672198)) (node (lf 8781505959233624260750) (lf 1135009369000722460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 9298077849736501100602) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941709) (lf 124805710594086) (lf 1941709) (lf 1941709))) (node (node (lf 51131384569877) (lf 981871589245796382) (lf 846764697184600096) (lf 51131384569877)) (node (lf 9076626847213796245654) (lf 9371765731446508404766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004270018969750) (lf 981897974504915022) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089207) (lf 7010402336126691033100) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1384581) (lf 3277079) (lf 5682263785514463297550) (lf 1384581)) (node (lf 8412490009117514285188) (lf 963883579015348302) (lf 8560280149878373056580) (lf 8412490009117514285188)) (node (lf 1144019321196298398) (lf 1008900880974118956) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 69825364451359) (lf 1022418279878557708) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9731956877) (lf 3490125) (lf 6789122476433113088020) (lf 9731956877)) (node (lf 97318390292621) (lf 963857187447488540) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646791) (lf 9371981913024715604014) (lf 1646791) (lf 1646791)) (node (lf 1621353597059760168) (lf 1130500273828397082) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10268893333) (lf 3359103) (lf 7969714100451206758426) (lf 10268893333)) (node (lf 1466419) (lf 1135020364117164060) (lf 1466419) (lf 1466419)) (node (lf 15101190289) (lf 8412679170193105797178) (lf 15101190289) (lf 15101190289)) (node (lf 2089199) (lf 1044959919931719728) (lf 2089199) (lf 2089199))) (node (node (lf 34636696870935) (lf 1026915281966759980) (lf 6936768495413189017636) (lf 34636696870935)) (node (lf 94905178124558541550665754) (lf 9371864810638310735902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272217) (lf 9298167932724164952142) (lf 15101272217) (lf 15101272217)) (node (lf 16510550200) (lf 6493929530858903093260) (lf 16510550200) (lf 16510550200))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 7231844329804901122060) (lf 1204357)) (node (lf 105014032031887) (lf 1144009971924451374) (lf 828759094768107568) (lf 105014032031887)) (node (lf 68723570860077) (lf 9371927861033094037534) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555817037) (lf 1135033558256894036) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 11476885643) (lf 3309861) (lf 7305604285601620901902) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 1008923970718318597) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294659) (lf 9298194935630231552044) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961569) (lf 1022424877082640398) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013723795) (lf 3391835) (lf 846758100114833428) (lf 12013723795)) (node (lf 1433647) (lf 837765192095219740) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 9298086854736732602422) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1022421579755667488) (lf 811083) (lf 811083))) (node (node (lf 120407194820747) (lf 113258623778844) (lf 6493992592248802672672) (lf 120407194820747)) (node (lf 103366442500260) (lf 1035951066443415580) (lf 103366442500260) (lf 103366442500260)) (node (lf 48933972369477) (lf 7896134317226884448332) (lf 48933972369477) (lf 48933972369477)) (node (lf 974947) (lf 1130531062436134972) (lf 974947) (lf 974947)))) (node (node (node (lf 303109) (lf 3449251) (lf 7231916387398939181068) (lf 303109)) (node (lf 123705863954577) (lf 102263641767994) (lf 7969849224932702535736) (lf 123705863954577)) (node (lf 4228309039) (lf 7600878308063751618604) (lf 4228309039) (lf 4228309039)) (node (lf 51132995575837) (lf 8412724223781565628506) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 918828891648401540) (lf 3522863) (lf 7969786151448175050766) (lf 918828891648401540)) (node (lf 12416524453) (lf 1035951068523839584) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 918829987132964910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1022435872601735188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 7010483406417541988374) (lf 84023517438318590189256710)) (node (lf 131403519221903) (lf 1026920777309929500) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906611405) (lf 9371954895824997842998) (lf 15906611405) (lf 15906611405)) (node (lf 2056363) (lf 1044959919126413348) (lf 2056363) (lf 2056363))) (node (node (lf 51129237069845) (lf 138547525812252) (lf 7969786161343779700768) (lf 51129237069845)) (node (lf 105015777091751) (lf 9371720695450234617886) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511405016791359471638) (lf 8486484170782192386124) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1728691) (lf 124807858077766) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598033) (lf 3244303) (lf 855760901323079692) (lf 598033)) (node (lf 1351717) (lf 112159112200268) (lf 990895278423507004) (lf 1351717)) (node (lf 105015911309487) (lf 8265060173910305767468) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034719) (lf 9371981942711529554020) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 6420178585566483398790) (lf 3375425) (lf 675621314274443284) (lf 6420178585566483398790)) (node (lf 12550791339) (lf 1144040758250029158) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 8043744282121173909550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 1022424877619511318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7896026205551422750854) (lf 3506547) (lf 855766398881218582) (lf 7896026205551422750854)) (node (lf 3288719377) (lf 963882476215304220) (lf 3288719377) (lf 3288719377)) (node (lf 13893165199) (lf 8265069188806141919290) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 1130504673351368752) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302559) (lf 1134993976576671774) (lf 8117423164328507850784) (lf 1302559)) (node (lf 1405154423445192728) (lf 8043618172535514284062) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 48934106603593) (lf 1144027563506171982) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646737) (lf 3244315) (lf 7010429358823966933006) (lf 1646737)) (node (lf 88858040197222780681601030) (lf 1135020364721520718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228325409) (lf 8043744281021662281772) (lf 4228325409) (lf 4228325409)) (node (lf 69825364353055) (lf 1022424876948422668) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10805715085) (lf 3490127) (lf 7969714097152671875092) (lf 10805715085)) (node (lf 103915728511141) (lf 1035914782559158300) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 7896044233139708969014) (lf 14564270277) (lf 14564270277)) (node (lf 15638257893) (lf 1130506870898262042) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805780629) (lf 3473791) (lf 8117315074638915878938) (lf 10805780629)) (node (lf 1466531) (lf 123151745450012) (lf 1466531) (lf 1466531)) (node (lf 15101173905) (lf 8265123232001670463546) (lf 15101173905) (lf 15101173905)) (node (lf 16040911055) (lf 1130507972423172152) (lf 16040911055) (lf 16040911055))) (node (node (lf 52231030431771) (lf 1135001673158066220) (lf 855774095462613028) (lf 52231030431771)) (node (lf 105016045559979) (lf 8265069173412979130398) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 9298194954321929224270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1024123) (lf 8117243009348296425484) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 720652912501719052) (lf 1204359)) (node (lf 855771900802187414) (lf 981884783251111990) (lf 7969840213335401267248) (lf 855771900802187414)) (node (lf 8389107741) (lf 9371954882630858309662) (lf 8389107741) (lf 8389107741)) (node (lf 68725718605909) (lf 8486484176279750525014) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 24740957921293) (lf 3260711) (lf 6789122473134578204686) (lf 24740957921293)) (node (lf 3825541159) (lf 1135024762902249558) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 8264961095818015064110) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 137998239514638) (lf 827491) (lf 827491))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 8117459186528457113620) (lf 7748434236364146507923)) (node (lf 34637770711055) (lf 963865983540641820) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 1135007169977679926) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 1130512368859136032) (lf 1958125) (lf 1958125))) (node (node (lf 837756402512576650) (lf 9060384796) (lf 738678306127511584) (lf 837756402512576650)) (node (lf 103366442385556) (lf 1144039658134208540) (lf 103366442385556) (lf 103366442385556)) (node (lf 48933972254741) (lf 9371873843126332932172) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 1022438074443595838) (lf 811059) (lf 811059)))) (node (node (node (lf 1351813) (lf 3383707) (lf 8560081960708442816524) (lf 1351813)) (node (lf 123156108132496) (lf 1008908580172857402) (lf 8117450199120411656248) (lf 123156108132496)) (node (lf 8523341871) (lf 9297978762848117375020) (lf 8523341871) (lf 8523341871)) (node (lf 139103322218715) (lf 9298185953719744233562) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 43433863667727) (lf 3522871) (lf 846754801579950094) (lf 43433863667727)) (node (lf 15637881001) (lf 1144037459110920197) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 9371864819434403758126) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040516) (lf 1044959918052671508) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 100615582834835) (lf 3211625) (lf 8117288050842128351254) (lf 100615582834835)) (node (lf 105015105872015) (lf 918836583665713180) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9371981917422762115126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 1130506871703568422) (lf 8389501029) (lf 8389501029))) (node (node (lf 18143888187405) (lf 774706006386376734) (lf 7010591498306157215776) (lf 18143888187405)) (node (lf 105015642841239) (lf 8264925058224903012382) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748119) (lf 9298167931624653324364) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 1044959922616074328) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 79791760605869320014184452) (lf 3178773) (lf 8117459182130410602508) (lf 79791760605869320014184452)) (node (lf 10773348921001831055364) (lf 1026932874152804428) (lf 891817186132803646) (lf 10773348921001831055364)) (node (lf 140200551866543) (lf 927836086876094508) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 1022398488668962828) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7600842271574514024582) (lf 3195205) (lf 6936669407425293664276) (lf 7600842271574514024582)) (node (lf 6862972516324592599178) (lf 1144052852877934716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 8265123225404600696878) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1022438071759241238) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3825410071) (lf 3219847) (lf 6051252716781923729434) (lf 3825410071)) (node (lf 97318524526761) (lf 1035940071326973980) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071970524325265550) (lf 963872580610719802) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 52229017165851) (lf 819749699107340332) (lf 8560172043696106668064) (lf 52229017165851)) (node (lf 12416639145) (lf 9297996769550045495326) (lf 12416639145) (lf 12416639145)) (node (lf 12691792317210438467608) (lf 9371909873022863589454) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781943) (lf 6936642381429482881036) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7379454317793767374980) (lf 3522845) (lf 5903633721598635327502) (lf 7379454317793767374980)) (node (lf 96218610196643) (lf 117656804573268) (lf 96218610196643) (lf 96218610196643)) (node (lf 516129) (lf 9371909854331165917228) (lf 516129) (lf 516129)) (node (lf 53332690051161) (lf 124803965763596) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1319057) (lf 3490133) (lf 6494001592850987663380) (lf 1319057)) (node (lf 130304812916909) (lf 819749693805658140) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143177) (lf 9371783759039157452854) (lf 15638143177) (lf 15638143177)) (node (lf 15638257865) (lf 1022438072027676698) (lf 15638257865) (lf 15638257865))) (node (node (lf 14563942553) (lf 138547391594503) (lf 8117396139432208695322) (lf 14563942553)) (node (lf 12282388627) (lf 981902372551442460) (lf 12282388627) (lf 12282388627)) (node (lf 1008919579920498832) (lf 9371927876426256826426) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16040714415) (lf 1130524465097834552) (lf 16040714415) (lf 16040714415))) (node (node (lf 52231030431759) (lf 837765197128482862) (lf 8117396146029278461990) (lf 52231030431759)) (node (lf 105015911276699) (lf 981871586225848350) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 1008923970718318676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 6789095450437302304780) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597579) (lf 140204511707326) (lf 8117306059743079727116) (lf 1597579)) (node (lf 1318945) (lf 1135007170581987382) (lf 7969849220534656024624) (lf 1318945)) (node (lf 139100906021037) (lf 9371981904228622581790) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 8486511197877514797142) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 81000833945388945089052676) (lf 3440941) (lf 7305631307199385174030) (lf 81000833945388945089052676)) (node (lf 7046766629) (lf 1008926172358901850) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 7600896323561772761134) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779))) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 5903651740395191353366) (lf 83418980732527781374738436)) (node (lf 97318524510375) (lf 1035923578652311580) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285601103884) (lf 8486466144289054965814) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941675) (lf 124805307940896) (lf 1941675) (lf 1941675))) (node (node (lf 981886983751221386) (lf 119855827861532) (lf 7969741125347505913888) (lf 981886983751221386)) (node (lf 34638441930775) (lf 6715389548831227346974) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1035940071327039564) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 138001460740158) (lf 2023651) (lf 2023651)))) (node (node (node (lf 319495) (lf 3260681) (lf 828739303558807564) (lf 319495)) (node (lf 2617548835) (lf 1035930177802911802) (lf 990893079400251448) (lf 2617548835)) (node (lf 69823216705591) (lf 8264979109117012951084) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135155916) (lf 9372081016405773746266) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 81605370723245044590043142) (lf 3309881) (lf 8117450176030667472910) (lf 81605370723245044590043142)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821732469624815622) (lf 8265069182209072152622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062975421309026468) (lf 1022408384944848918) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 100615985488019) (lf 3457387) (lf 6936768487716607623190) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 981886979388424220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879339946054) (lf 7896125300132025040954) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389500973) (lf 1022425978204897318) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129505521677) (lf 837756401169678366) (lf 828750298675085344) (lf 51129505521677)) (node (lf 135802505322647) (lf 7896026205547059920926) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068102) (lf 9298194953222417596492) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 5534662810227242549260) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1384583) (lf 3326229) (lf 8560262104693537964044) (lf 1384583)) (node (lf 11611218085) (lf 1144026464464650316) (lf 1044939574134685758) (lf 11611218085)) (node (lf 140200551833759) (lf 9298086849239174463532) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451415) (lf 1022408384273760268) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3288473615) (lf 3260743) (lf 693635712783958036) (lf 3288473615)) (node (lf 90673421238059478307651596) (lf 837756396002066460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 9371954891426951331886) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 1130491477735243802) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5972893717) (lf 3441021) (lf 6936696432321592819738) (lf 5972893717)) (node (lf 11879702673) (lf 963883575726948380) (lf 11879702673) (lf 11879702673)) (node (lf 13893214353) (lf 1135009369000935482) (lf 13893214353) (lf 13893214353)) (node (lf 8523735119) (lf 1022435874480783408) (lf 8523735119) (lf 8523735119))) (node (node (lf 34636831121423) (lf 927836090164428844) (lf 8117540257918819696672) (lf 34636831121423)) (node (lf 1531963) (lf 7896125284738862252062) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 9298140911126400680014) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577667257) (lf 7969660049559096819724) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1812062219) (lf 3522847) (lf 7231799294908138962958) (lf 1812062219)) (node (lf 127005875314855) (lf 125353251864660) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094042145) (lf 9298140892434703007788) (lf 4094042145) (lf 4094042145)) (node (lf 53332690018337) (lf 1130485979371716622) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812111379) (lf 3490135) (lf 7010555462912068419604) (lf 1812111379)) (node (lf 130303739076749) (lf 94563637493788) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 8265060179407863906358) (lf 6107553867) (lf 6107553867)) (node (lf 1908937) (lf 1022407286104293408) (lf 1908937) (lf 1908937))) (node (node (lf 32437673631771) (lf 94567060045852) (lf 8117423161029972967450) (lf 32437673631771)) (node (lf 12416606373) (lf 1135024762163740700) (lf 12416606373) (lf 12416606373)) (node (lf 6107619411) (lf 9371954898024021098554) (lf 6107619411) (lf 6107619411)) (node (lf 1941737) (lf 1022421581634715708) (lf 1941737) (lf 1941737))) (node (node (lf 88521357615255) (lf 95666437783598) (lf 8117423167627042734118) (lf 88521357615255)) (node (lf 9224227824150619963546) (lf 8043744273325080887326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 1035947767908483156) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 8117261023746805940236) (lf 2072701) (lf 2072701)))))))
set_option maxRecDepth 524288 in
private def p40074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c3c387e3056603e42798179104a4e8a9d2c043068d222e4a8888aa7472b145638076a73f03b403b52cf80ee15d49ce4e3782f201da0cec19d0ff638dc3fe8d83172a060c3fd8e370ff239449d28efc833b4b3c30587fb1c6e1ff46c18b9503061fe472884050fda4e7c0cd93a7041a2454712819d0c8124563de865f0afe17c448a8923119225c41f4870d102d06763d3879d2745066e0ce801b03354e9e9cf87fb1c6e1fe47288f9f274b19343318e430aca37aa9d1c5dd0b854e7e3fe8d830ff210b472852cf8ff23944967939d904e390a967c7fb1c6e1ff46c18b9503062b043fc8e510ada36ec30e8ef9273a39d4967801b03364e7c34a8fbb0aca177432f93a18cc63752967c7fb0f521e943ce87fd259e067c0838eb3036e3c749cfc2031f7620547cc539d810615d4055539b8f4a1e7437c87e5070e1ae29ccc35b272f1dac1a1539587d24e242fb53938b061264266539187960f0c086816b02914e3e14d8252a71b08a420b91c4a7170dec1bc932aa6831fe43ba9340a713232c4698916a70f03d411c538592a623ea9c1c17905664e0607c8076a5731fd40c1861d25714dfe46988caa6fb251c499530b8e2a4c2c46353078fea10fc983537b89961b5a9bcd2a512b14dd63fa8427260d4ade3fa842b030a4dd41f38713256d4dde2bf86490bdd4dd6215927aa6e74c8c39953118d324c429b8c0eb01a14dbe39487ab0c0d4db625d86c4a6d71d1440453218c521d049905369835206ec86c5367813612a428e533b92d2233a93cc4f100ed24f6487893d267549ce3fe9273080249e41bc837b26614d9641f8056a4e71ff439882d305aa49ca45ec951117922fe48d88be906f20dc44d5363927e1c529b0c7490a164d22860c4bb21814d7e3b3881883fb088409580b703f94cb63fe87af06f20dec9968608905b20b44ad535d859e1cca9add32b0e654d664b4890ca6af1ff416a819508014d5605b90a4a6a71da48cc5351821a053a9a7c767103d4c263fe837326114d363fe845910414d2e3e887fd08b2207229dc7fd0a75171e3ec8145079509de13b83468b83171c3d085c0a6931da439945098a1a142401353478d321b229a2c69d0ede132c3ea86dea6871f4440c534188ae206a22ec45d10354cfe15582a50d714cf634e86a1051124ee486893b267717bc3ca8714a67320dc49d8714a66f1c5418c893d12ba22a299ac8030e2a25644b4893a906720cc48a533392ba243a998c51126594cbe0488193265b143c013532b8a0e140c01352a3a546243a994c02303314c9e048849b022a009a992d31512d94c8e34f86a1004d23964a388e4a64313ec04d851aa63f06240c68026a63b1d548cc531b8afa18542f75319819a0b3c22a834290631f640a283c48a77064493f431d8d32230c463882d106222a4497893f063a14ec36448af8f5e172229dc53b0e2920d641a88aea5ff1fc497f531788f20e9a98ac95312614c4e1618318a62312ec364530f9266251c47e52ff857610dc1a5881725fe0c62986c71512264c2e4a3893ea61311441fd529ba536205a983c36907c94c162bd85aaa60717bc28d890d12d22382980c90d12d22562456c94711594bfe456894712dd4bf606b80d5003601ac0a452fb850e1dc4145483f928a20fa97cc491099d4bde07a823a815300cc17a80a8a5eb2164979c95711054bc62c18602a5df042c08487b0a5db0db41fd52eb828e1f640a452e98ed602bc0548747010e0b4439952e786d60f1211bc7d7046d4b9601b82c504861be413352e3806a05c403b52e18da613ac96a46d58d3a1b5439951dd8482099a8ebc049092e140426651d5a39613748e951a5a34a477426c91d6a34b137427091d4a3331ff41648732a31b46348d282932331463614c829f23194b5602392d4a5bf011c1548076a5bb118c3ba8466a5b71fec96380ab25b30b143aa92d78a0a1cca96ac28b004a1342969c17504614b4602484eb00ed4b3e0cb819d022a1fec3d852cd85f64b1a965d2c701561d5418252c987e2065a963c033015122264ab8888a583011c96052c3854a4b0a962c17504714b0e023824105154b06145801100ed236e4aa88da90f3230c4ae8878a57f20dc4ac8802a57b1fbc46088c9106e20cc4ac89150be217cc3c5870710054aee22080b703f54ae61f592b78f3217d295ac7f70e962022959c7f10f7e112c40b494989ea01da382c7051006256441b88c112920f94388879a8e0b1c14384879b07ca4ac64a6895311894a263fd9288913f1fc4222928f250e205a417c62f09521edc04d86970d5e249c417889f11c64abe94187130a394ab603585e8a55715ec2e685aaa5531ddc2ab52a78316063c01352a592d22302951c82d12d54a860a2821ca53f1f2c3f35271a4e2182294ec4c9004d4a0e3a09282a5374a1c1f4529986da0e52478c90d0afa12a441b88f10b354a5e10b832b04294a5634d86b6a52721944a8884ea5231fec2828606a51f1fc4222817f081a0afc1f4528d89de1f8a0fcc12b03f14a2e3fd85832513142c30052818ff64a02943c96b250b2574461528381360b82940c50b24ff160c304527d8fe615f430b85eea4f71fcc0c283e892cf25a44b352798c0e1ebc2005277882649d604d81cca4e7181c938c5890b16009a11bc69d0ee20a1436f4235846a01ac11b526f8ca213ec936c4bb0a7d) (q (ReplayFast.packedGroup 6 0xd042e288251e822aa454d8a89141e159430b8e9514ea1a4425d8f169e931e749d987e69e8b1e744fa87e70f0a1c043518f450ada12d47a493b292073b0408f89031eb7255c42c4f498ff220942458a61151212a47ad4f458ff24ecc7a0c82510522af2769cec5104a185c71a4ec5904a382a73fcac313b61e143fd80f70aea15c431e8e7f1ec6122c78e4ec189be1762749c057013a3a269ce883a93eb1fec3f089f501ee15d42b8863d273539fe9eb89fd8c224f424fac7e10f0a1c04397872325aa179c2b285dd276e4b440228043008e0d0474489f51d8a3b6c73f8ed3062614f44fe49f5808627d47498ec11d2d27d674480450f3a1ea402383c70e461cbc02183411e823b047bd89f51ec93b062d48ec09e8301143ce87a9008e0f1c391872f00860d047ae89f51ee53b063fd87f914ce2a6c3318a8c9d13011c02180451d123b047a08f490b5214f45334e959ec63a541898f44a5ab1fec96a85770c7a4f2c03b817727374f4c9cd93d78ff64f5c9eccdfd0c5a36b29ebc7fb0ff2189c4118db2a7a720a49cd93d18c36185c6ce53cb8e5a1c8c9e0c0430092155a96ac7a70f3a157496a8045009201742e485e893eb0e8418989f4a77f03f409752d580ee178c0bb92d5277d4ef625d8e48a5ab1fe496a93b1a7621924325864d1bad4ec69d88de90cba388a9d8c65f0cc6374a96ac7fb0ff24b5471a93a79bb219a470a52d58ff61fe45658e559c3619446f04acb8ca6195c6e849db95861bcc38086e1033a4b3c3fd87f90fda1ea43ce872f0e464ec44ed87e7277a2b2c72a92d500ee05dc9df52d581ee4efa775d3d11dcf3b9c6db86151c113b9e306860f1b4139563ce87e7276e4f2c3fc87fd1dd601dc07685691caa119477384689dd7178c7754ee78f521e9c3ce93c1028a17241e393a7099d39563ce87e7276e4f2c3d3872f0e5a1c8c1a08e5508b60a2c01292d52782133c2f185c900ee081c10685710ff618f49cd8ee70bda4f467198db10c42380296ac5690aae01dc2f192d49cab1e743f393b727961fe439687230ffa119c1dd8e550ad2155c9e8807709923bae0bb93d29cab1e743f393b70ff61e9c3fe93c10bc6172403b84cf25f203cc07b8571003e008c31e81a11caa4e6c77381ed0bda3032773cee7090e3baa9eac16d028d4f4e3fd93c10aba18f49e986810cf23c729e9c7fb0ff24bce7258e330cbe3882422d2f310893a460cf82149cab3a1c72a8e951d221a0428b8db6a7a315a403b85e3279b13442ab53b78bce3c262ba807695971a5c0228043008e2a9456b8acb06820f1c78487590f76282c5108ab504da19349db86c6a7971e743f393bd1ede121c7ab53bd8ff21ea43ce87fd084a4ef49e6807702da0f149e553cd884a1cbc39193d093b71c8c9d88ac30e024b3c39789db084a4ef49e683d900ee4f4607683430ff21ff49e78d8b086e32a29e7c42d085233a29e6c7f90ffa4f2e9dc8d8b2787109c69c53bd884a1fe43d4879d0ffa01140238ad7148e0f2c21f8a20a777254c45a49db95864ec43798701259e4eec1ee89daa7774ec42b480ed01ee016c56187e10de61c0496793bb277a0ec49df87a70f3a170c9e053bd8f4e1e743978723277a0d041458025099e16fc9e149db8ff21cbc391807725be010c56b834107aa276a9e4c953129a1e6a482c95112094f1e4aa884aa78b254444253c3a7824efe9df8f20a7831fec3fc93a11c7e37cc32e8e2ca7434f049d08e18a783197c3348ddea77f122c7b253bd8ff21ff423293bb9eae122c78853b9885a10cc67a53b7a64a205a4edc7f90ffa11945658a0b144210dc4ed53b5a6fa231a9d9c3dd00ed4ec63c28ac2a75b10ec69c53a7804a0a229cec95710894e6e7bb84891e393e3e0a283c69e6f03d403b4ac3833a4b3c3fd87f90f3a1c8c3c387e30fca4e7415980f915863cdc03b8aa515ae3c244138ab49e130064351856d0aca1a3452e84af14e23c245424f378f3a1f8c3fd87f900722a8c5698827156615b42b2868d14b629bc5418f098952198c30a926495871e743f187fb0ff23c2401c882510522a9c55c856d0aca1a342ee8a5f14e62a645618a869e1303e43ce87e505664e7403b879d0fc61fec3fc80190d4620944148aa9157a15b42b2868d0bba12bc5308a7515362a24561c4a90c36197493249db84da3cea0ced2cf0f4a1e74391819d27362b0c37c87870d6e1f9435c82b301f200e403b92df1e6e1c8c3d2879d0db201243fc87fd13b63c247c1c825159d276e20a840b04ca276a79bc7230f4a1e7436c80490ffa2b2c5238f09080e09944f74f099f1e3cdc3618f8295874b3c3918f0915860acc3808786a59f1e747b5c6ff09e61f8a561d39b0ff24eb47288ac115864b3a7a7c0f700ed3c269cd819d0ff21e743f287010dfe3c247b5848709123d4c9d38f0c9e134e6c3ce87e50e021bfc3fc8481090611f47a78f09274f03d49d1882515822b0c03b539ba73a1be49cd539d8f3a1f8c0bc87e4a7370f743fc939b1ca21e743f385e727394e6e3fc88252736179c9d9539b8f3a0f743f3419da73606749d393b10f3a1f9c2f387f9104a4ece4148e44a7634e9c9cd819d0f3a1f9437f870127594ebe422895710c54e9e1ee93a70dfe0adc9cd819d275b1fe441293a3105215d472253ab8bb220fe02b883f120d4ea61b18076a74f4e6c0ce87f90f3a) (ReplayFast.packedGroup 6 0x1a4411d4ab380ca018c22a8230916b1a3c97b45a780721cb456086e30fda27b439d876b014600dc0ce85a71096287c45a8ab3148a0afc20384271186464c46089690916226c16e4ab3806a00cc01b836d07261f744d68ac321ea464c0db901c916b00e43968ac101461b8437187ed13da169c4258a1f00c6019c03286f300d24b0439d876b0d2e067445a92b1148a230c4608969124a3974356493188460e5a45ac0390e5a2b0405186e30fda27b42d3884b143e1cec3b586f315921a5c0ce8931139a22d474f8a818f8e119a45ac035006600dc1b6839507e226b440dc221200643840d591568b4f1b8c3f689ed0ed6028c3798ac90dc200e43968ac100ca018c01a803700ce01a40ce884b143e4b043e1901910360e4c1b387a306da1f9c5618a450fea230c46388c51196251c4a988d3126625344b98ab31096287c3e180330072169c35491ad05b6403a2d3c6970f362a043ac8f73102e169c41388b495671a5c01c935f15a62acc244848b0f361aa49054ab38eb23dcc40b85a70d0222d654a85dd1565206e4f6884b143e1f0c3708697079a1f843ee8ac327360cfc40d82cf15a629143f8875906d2230c46388c51196251c4a988d3126622d44b98f730752205c25b81290b52170454a539b8f8627b439d8035256229143fa840706d2230c46088c512d2254c492894d22172a0c34b87b70d561e6c2bc85910b1e1ec41be910aa563018c0068059059e11541a087330a96034280cc78501453a7e3f689ed143e1dac498935f08cd39763db8a8295871094219881b15a524c6190845508c21ccc5228ad309f21fd415f88c30eb24c2a461c2bf080e4dd23f6c033006e0d6c16283068dc7028c3798ac914121d7437080390e5a2b0434b819d0fda212c50f87c304da1b1c497893112ba254c46188ab15861b8c4f6893b869624ea561ca0900c600cc01b806706920d9418c82b905860c2c20d8a4492ef22b44634859a5621e6a425c035006e1b261b586c88fdb10dc56187c715a51b964b488a68dc700d40198037060e0c3415c82c9080a29143fa937507ca287c1b386c987aa0e4a051c06500c61b243cf87e30146048e349823a81471b2434e8ac900721cb45608977006a00cc014803701463cbc77f8e5d1d3e3cac37286e301c2056c0db80571076255c42c87ed0245028e364879f0fca1c843c3869d159200e43968ac112ee019403180350066019c03480a3061e0d6c4f6825107aa4b0474c901910961a9473d8f231d6e06dc4d647ed8d921e7c01c872d158206742548a5b0ada1fb2425c69d006a00cc0148059002600e40348e6f1e263ab47d58f3d00f6056c37186c300ae3e8c41c84cf12aa14e442580bc9d333a4c3528f231d3211dc1958fa09d273c4c747847706563e42051d3b315061a74564806700b200441448e9312ee028c9cd53b380c6019c16c83649d271b941498f4a8147406401a803300523a4c25384a90d4a39ec7918eb702b606dc0514e93806a00cc01480391cde3c4c7568fab00f6056c0db86e31d253a267448056a7371a745648063001a01649cd84a90d4a296c74c855d01a54e6e03380590d3a00441448063001a00e47478fab1e7a034c361854f1f454b56191832b0805028e02b8e8901454b3e3b582cf089e0d1a95fc06300ce0d9280cc0330072037406d900f0d4a4062561c425086e2b4c551c76710351fb69af87ed15a52a069af8ad293b71d9436c46c9833a1b24569893f8f8e4d7a49dc2bb06311b263648a6f0aca1fb2364c6c90cae19a45598a9511f71f2c477c5dd0fc51b264138ab30ebe1fc401c872d15821a5c47787650ed62b2450487bb086e205c4b7896d128e254c49988fb0d921f8c2ee893b15011b263e689db143e09b436448ef904e2acc3af87f10ada296c27d893f0a7e23ac4778953124623ec4b88a810fc61ee43e688170866287a540c5cb0bba2a5454187bd260924fe25b89db0fc61b5c2ee893e93b71f243e5893f959224ee25d8a948e5b1a6c39649279262254c47547ed904e2aca396c6f90d6d06763fe87230e5a1cbc3f687f90ff6067456186e10de6276c01c8037006624fc3c28307124e15b42ae85370c1624ea49fc19d13b600cc01b8ac30e5e1e1418389270ada20943fc893d90522ae249dc69715462b4c5228ac913da2acc53782bf0f761d6439d864d09fe24f44ae88e9125e25ac2a186c7102e02c418b826906822822493c6f30d2e1fec3fc87ed0ffa24ec39c892715462b4c5228ac913da13f415f87590e2a24fc4a38913150215945378a830cc64c6a540c4fd1566193498d8a82924f1ce437086970ff61fe43f687fd0f66249c5404929928e24a249dc69714be29645138a5b13ba29443ac82bf0e6e1ecc207882314a615945268a810cc613fc30b92bf12752a0651689e1149e2a1c5408a79081e0afc3ac84fd0c364cd2493c7b30e6e00d401b86970fda1ea4254862d0d56249c4a9895f100610141ca4f8388b60d927bdc7f90ffa0cac2344f738eb21b1241ec951107a015a7b2c92712a6257a7aec16b00ed3d2619282889e8b16ec10d4901920221864aa88609e6f179c03b4f17a6fa244a73fc1751e6d27d64128da2929725744a5879a93b706744ed8ac3259e39fc4fa4e9584564f1443249f593ea1e1437987011e8a1e743fd87f90f4e1cbc3918f49008a010c02380491f06))) (q (ReplayFast.packedGroup 6 0x43240d5911ea7c31cac16a82d30f624f7e2c28587004d4f7639593dc8dc7057c01886e2a7bb1ca40499322a7b747c490383a1227d4f5e9eb91b5090e46a29ebc4890916481a9e9c0ed0a964f322a4c549092e133a9e8c79f0fc54f3604680d0a797010c0238340a1eb1a7414290f4a78b4f14334866f18054f165f893b38cda37529cdc6f90fc54dee9bd865b0c9a30329bdce330cce3052960c7f30fe238fa958c7cb0ed21a74379937aa26344c493ec0490b8147ee24491b0a2e3121c24591be9c531eec3de8e2887af0f641eb509da13a195c3298dd4a13b379c3348e208d6f4a3435b5097a13a425a814c489091640a40d29170a30704f42f19182a3cb007c28693cca2631f2c2e091310b85460e3e585c10b86139c898c499099d427632b864d1bbd425e6f386631c65400e8269111036e473a79bc17704753a6627484ef09393a4e2f28f36914f229c5ac8da10c3236c272fc1a3036e3ffa55fc16d02d61f9a559c5e30b810f5e1eb807695332a640dd81bf1fc52a6688e81b720c1256e3e6870107ae1f9249fd00d21d607148e74933808a011c1e54931a10e3f040d59068921b427489881e522c523468b4913703ca428a460c015002e0662453c8a70c5e187470048a796e618545c44837a22a460c0d590549037206c11082251721206e60a822915e11b1e3e683d902760f122ffd095090e425a2a0c6990eba1f0c13686c6891b20dc46040a38b6e1f9a02cc69d21e9004e05188250146229c3f68013033a212c49f87ef00721cb45248ac513e2288c20587370f66230c460896912b2200c4148ab90ada297c3168a868027229c051819d154620941678abf0ed61fbc01c872d00ca018c0338069158a212c39b87b313621234009879f0f921f2c39992c1159a2a6427c8347150e02c42a5863114e6200c3ad84bb12c223b42a04013859e0db420189b11096288c0328063001e003400989d10462066421889310e6617fc3d84013859e0db4201817d1362212c51187b30e6e00dc01a83930fde019403180590026019c0348191154e187c401896112b2251c4b48933121a206c34e92c1159a0cfc80183470f8624c405880cd14e6133c46884771dfd234634e8acd0eb600e474987ab0d2e3a6435287e126da16fc54c481b8e661ec427c85790be9123692089b1006e0db401a8393079a00e43968ac50f661cdc42587ed13e21dac3f7806500c600cc0338069084a115455983f113a2206c11088291572397c305880312b62574468848d06920b6c80c8e5b25824ac272fc0330ada297c319809b20292a8e3e393409143251c45048a7814600e4396819d23f6229c3cf869d1096397c551882523c9397e3cf935f08c9272e27f927c914f47ec3cf869d014600e43968035006606744258825114e2a8c22c8e5f139626e492083f113020884905ce9d1cb6455e0d58edc957f101492049cb8d3a2094453845924160164033933d006a272c9208abf07e209b47508f011dc6068c4d24e5f80ca018c11849cb801e019402c814700ce4cf434e8063006a00cc01480370072482c92083f11cbe09b44e5841b06ca27ac4d4834b04423c0a72fcea11cbe3cf47928f011d7e3b8c41486a502aa06dc24481010dc63d2c79987e11e85229e8ab821f114d4cee25d8faea3f7028c0ce91faa48f1da43c35241806a00dc94c51fb904a490402c80670022212c14390f500721cb449f91e580b2019c0088287006e00e45118a0d158a2b342328a49085e1a5c3ae87c304da47ec8f2840b05861a949ba93b50d8d490602c80670022212c14390f52482087c49f88a7806a00dc5118a0d159a10bc1b6875d04da0e541c9840508360f344f882bb06960c64246933b114d490602c80670022212c14390f5127e455a905c063006a00cc01b8067137a0db41ca841b07e20d944eb8985069608848d6d15b21ca06ac803515780b2019c008828700c600d4019803714462834566836d04da0e5420d836513e226c41a5902121ee06dc8cd510b85864dd287ac6f30f92276a870c2e50e65407680c826906920c6280cc6f30eca1e1a74fc4531545206e01a8033006e26c440d89d09cdb15fc32f85f095872b0c92348ed928e23b24fbc437085a27da561c6a524812a564a6900b0356457a4a6c1a3036e3fe2481d0d120d207b487946e38b2e240a2d3c5b50f61028e2d3879f0e421eb405186f315921b8401c872d158201940318035006e019c034819d0dc61fb44f6884b143e4b043e18ac307261f84541858f148a2a544d690031261163e3db873b0d2e1fd44618369118223144b48953124a2534355879b0b22163c7574a95943e1e7c3d58065001e01645598455135a27340a382211d7a170c0958a94926300d401988cf9d5639b40db8f0e8b4f1b8c3f689ed0ed6169c05186f300ca018c01b806700d206744678e9f1096287c9609003148a109c203842323d5233e37187ed0ed6169c05186f300ca018c01a803700ce01a40ce884b25823a7c801893113da212c50f8a45118623044b488cf080e109c10f8033079a123416d84232081400e0318035006e0b3c1b683470726100c10092d29d3f1b8c3f685a7006a00dc55989310dc61fb44f6884b143e169c5598a45118623144a9894d118225a4492840706d21fd405186f315921f0c01c872d15821cec3708035033a1f843ee910a9cbb) (q (ReplayFast.packedGroup 6 0x51c61f8819aa8df0bf4399546d82d2051aa35c2650e9e1afaa34c41d1019519e2039465857e0fa2a31c7770e6551862bd859aa8bf0fc4233545d85920feaa2dc36d0f61516620082cf08d5515e16492eca8ab0214963545384b60c12a28c17500ed4fb628293ec8dbb1f2436e544f90ea0732a26c7b12897125425654498f9e1db440c5275844249d2a21c6e10fc51b7637886d70dba1c5c3b8933f28860a1aa23c7710dad51160768342a887090435c544189221332a1fc7390b9a1edc2bd86210952166c28c88e511e923fe47f879aa87b18eca08543b8bca1bdc3f140c385a2030c1a1543985560a1aa1bc4051011015e25588d900ad1bee3a588068d6f1bec35b543590661e6aa19c4a9283150c604480cea85f1f9427b87e6a85b1074231533589f64cd2a15c10d02d6051aa14c023099d509e420889904dd50961a18345059a0a2aa11c5ab270a2442a10c2cf07f5507e22288cb27a9507604480d6a83718dc94553778e724ddaa0cc615276e248aa0bc265071d50564b5933312454c069808802a8271cfc40154118ea2201aa07c08926e1503604480d0a8171c744035409821a065aa03c77527d550163e0896f12da4df49c2894f0b561b84a01c5cb0fd5500630784fd12814ffe3ba9342a7fb1dd440f53fb8d56166c47b892aa7f318fc40353f78ea218e440353f581da03529f9c8ed12254fc63a88808a7df1dcc9a153ed8c6a180299ac7ef0586104499a53e98afa4efe27f85eea76f166c4798910a72b04340a353918b8216fc2c38146a71f1b84355538d8b0618029bbc4a90d554db639b8802a6c70b0c1f6531b8f8e4ba2981c8eb270a16aa97fc0eb01a94bf615d891ca5d31dcc40c400b801620e2491c4fd12450c763b1831c83fb10c40fe52e58fea4e5296dc7f326051c163f78704a5ab010c9f4518380ba460a8f2c01523c94b2e2b993b6a57313f495c527192664e4248ac7f5122949be01992e89ee71fec9384f49855a4b9274fc03325b539fe01992ca8d6f1a6c35b4e6d8f824db272fc62b271925a63b092fe905f1d04417495d8eb649ba051c7a10145255e3fc8e9e88bb1fe422e49558376397a4a9c7fd25a925360dc894c92a300f49df494f8d323dca4a3c0471e9125161598e7e92871fc473649418fe64dda49cc02f271d24b602292fc84ef0b3413b49238fe64c6a1f4c7f507d11aae34b86aa823b00b408e46c58d321b1212ac02f04a9095e017825684a700bc12944ab806212aa050c02b01410276015809c813f00ac04f4131807a04c2097c03d025d04ce01e8132825b00f40964121805a048205cc03b017102f601d80bc817700ec05d40bf807602fa138c03f04e109ce01f827284df00fc1374259805e096213ac03f04e9047e016811e897f010425f44bd808212f2260c041098122764ae889c91f325a449648df92d223e244bc945112d22364a2888c909325144244851928a2142469c94511bd22564a8889490cb2544432485b92a2216a45bc8d3116d229646988a490ff234c43f487791a621da47fc92311fd23de49188f691cf248c473487d924621f243ac92310e924764a3936291e7254c47948cd919a247246cc8cd11b1242e466890a9237246c49c48b3923622ca44cc91b1131223e48d888e91af255c46b486d92ae21b2005c955001522464aa88908f37253c3cd471592861c52421c9410e29015e42180569083210402b483b9076015a41cc83900ad4a6e22187610fe2060c161929a9197232c4698973102d4f563338445030a0f9c3cc87f107d21c4c3c9870d102e243e4b5895d121e17da1f2c7f507c90fb63fa83ec87cf1fd41f343eb8fea0faa401c7ef1005205e3f888168be71fcc2f945f78fe617da2f7c7f30bdd17c63f985f08beb1fcc2fa46ad8d2e1ab2357c6970d5d15260248548a79b010c9e64e998d3e3a629e9c04527a94dc6021937093b71a744ed419d8fee06729c9c04927254e661629398a69f1fe49a7536b8fee4daa9afc7f926bd4d0e3fc9342a5d7011497552fb808e4bea054c0f101514cfe34d933ea5f3012497c53198eee4c629a8c04526a149fe3fd927ea5e31fec97852ed8ffa4bb28eec2a523b94b8615592e0a59b020c9664287808e0a1a144c04705110a2e023828a851f011c14744d18092134226ac04909a9133e02484ce899b012426644d38092134a40ec7f91039207e3fc881e90431fe4410428d808e0a32133c03704cd18163fd86048c071fec30144038ffa100a304c7fb0c1118063fd86008c0f1fec303480b8fee202a056c033015902ae01980aa849b1a84126449d8d3e1272093c035024d034e02180d281af010c06b46df8d3a1b7a0a4c0450291052e022814a829f01140a7414d808a053206ac04301a9033e02180ce81a3010c06840af806602ba0a3c045028d1ae634d86b88d7b1a6c35e46dd8d3a1b7236dc69d0db51b6634e86d88daf1a7436b44af807212ba256c039095912ce01c84b2896300e425844b5807212d21fdc7fd07f50ff63fe83fc87ff1ff41ff44018ffa100235dc69b0d751afe34d86be901b1fdc40648098fee2022403c7f7100d4dbe02193d2a5831fbc960472d8e861cb23f6c7490fd94cf63fd936ea183011c99e48198ff22062415c66b2181002e415800aa7d71fe43e38818a7d3033c04593e7811a1cca9f2c4d10d3e12643d853e39fca) (ReplayFast.packedGroup 6 0x14a425a85e90aee1be4a97405389ae014c8068079048a472c26c91c90a5a03cca9084ad003204cc93c44b98226020c1f9819e848b014c80680792a4200cc07992d102670adc25c407989ae474c8ea84e1239214b4a9b405381424734a9084d71e1e3c4404a888b232600dca9590eb0266474c8ea84e10092472424884ad0a2a14a429091cf127e55042dc85bb0b6a4744300912f0f6254cc1228053213654b4013808900f245842f68b6080a7013c03d93af00a555062f4855b0999014e05091cd00a6167c2dd91d1225e03f40f9812eaa7f044c3d8552d8036005c076854f01a601dca2092f90ee209f42dc86d8aa57222c8c9952b071a4702a95c88b232611e41c591b6aa470474000809c9117093c26b813323a6475427091c909221ad625884ad0e9a1ae212ac107024d04ce050952323990286029804f00aa135c27184db09be474c8e591c909220284897813301da03cc07c909b201a46ac03d953f095e54ac35186b50a72464c8e882db0b4607cc05d884f10ca222c097800704a909ce35a84b08267028489784df2392136c8e584910092138c8e9952100a6015426b8f0f1e2249e415582b1056e0ad48ce9193236e46ac11f83a12a6e145429685210a56403416d952d2136153c26684cf0b3e1b0436582730e662264045886901a2073c099552d809e0154189807b2a8209baa95c4e323a6137c8e484db2396124426b9527095d028605091cf09be472426b84db239612442afc529095902f607f81ab023d028626d91cb0092137c8e484e323a6548402784d72a564be429c854f2136551428a852d0abe403493c807b05560ac415a919d232646ac18982db017a54b4050554589b6472c26f91c92a87135ca9b491990a22462a95c60b0b961a54a95554181424e74449552b89b6472c27191d309be47248e8867700925484aa095432a5649e2aa1c4db2396138c8e984df2392124426b855f0de212baaa0c4db2396138c8e986cf0d96135c26f91c909222084369919d0d82474401c80492a42013c02a84cd2a8203b407980f921360d1480691ab00f60c4c65f8cdf0cde198c5db80b919ae08640a0884f031e009c44a823d04e1550637a9278aa4354848e684df2392136c8e5849109ae12b4a9091cd2a7f137c8e484db2396124427191d309ae12c42ae9526aa7b020c055553b8bda21baa93c6ef099d54860b9816d225e5484a939532aa730e8411f8272aa6714e402784d723a64754270854f2392474484d849103e612b428a852d0a52403449f953180f602ec04f952da73a2132a90d5212a664722a93c1792a595486a908179236e135ca20952723a954860bc806b09ae177ca9095310aed54de24884acaa431574a9053afa75e027aa9ac88f10d15486a9991c90bbe05e403584d70a4254b48ea85b50b72124497c95210eca1b64a9a824700e254dc1b58286aa6f017403282d106e2009aa9acf0f1e221ec2a99c179236e1384a9391d2aa6346dca93952f89ae474c8ea84e1099212b48e4552da36e549e3c29526817b01ec05e55258a6202aaa91c7e10973121c8db407981da010c02984d70a72003403c808d011602040449521201a458434691cf23a206cc2f695252396475425c952302da01dca95c2b7056a54a68db9527890e46aa437c10110dd549602984d7099a167c2dd9523a25e04040f4886f830e04bc432886eaa43135c7878f110aee1d1c39987790eca133c8ea551f86de009aa8ec08101ce0342a8dc7ad0f3e0f1aa8cc0852a2f03cc05555158a16182294ed3df29f616fc0a0929caa270abc13355118f9a0f0aa87c1d902aa540c080884f10ca04ba93cc03924f1543623280cd08cd542e2c185c2aa13197c94d55078c9a333aa82cc3f082a35f2a81c07f017554062ca811ea9ff0ec40a646ed92361bb2a7ec57f0af6380aa7dd3df0b8553e63d785c2a9ef045c01354f585e2099aa79c32b01d60d92a78c3af064a51e295dc44105864aec43c83e8a9df1b843f554ed85920ffaa68c37329a153ae07780aea9d305a40a654e781d20352a72c11d29c73d6c43154e181060662a6fc0e7015d53763b08816a9b7079484d54d9883a0db4404871f0801237e46f868aa9af0a7c9b254d58f6a524aa61c41928271ed4a0954c186e6114ca6094c28d5f1ce435754d388124f52a68c44f299f0b3c20154cd89fa1472438d35910e1532e3a9841f101152d63e694b4a99304340a448df91be247aa63c43505760c6aa62c3d5296d530e3e98453104153063938402a97f0dcc3d854438b96510aa5ec09b0a3952ee38983eca9731e4c40b54b786d60e4222ec7d30eea1172a5ac3d50fcd52ce3848802a9630dac1ea838ea95f0b1418454ad858a0d0aa55c2c50e6552a60c094a78afa17c2357c4a90d5d52961328394a7c30db49f092eca94713fc3b18546a9430fcc3d8549f8a121ccaa4ec8350e29526e9f08400a8ef207440f87a328ed52663a692948e1f1c3c2f754978dc21502a4ac18312294ace3af92b2a9271cf440154918e7e106416e548f825612ec2d9548d82ce051aa45c36d0801522613286b8a90f09b418c54858d321f0c9e4548386da0ff297ec76325f90c6e05b876306355206171839691ff23fc2d6547fa71217caa3ec36907cd51ee0b6814ca8f30aa414654778e4e0fea9b9c19503260fe49b9547582fe0f9aa39c36d0721)))) (q (q (ReplayFast.packedGroup 6 0x39c9635639806603bc03b53d98a9615443994eeb8ee620821e4c4210791229e4538eeb27b2188c3138d9a914f27f47754555914e1554b1c86310c5a2d42b1cc55516da18cc6cd45558c3e185c30d8b4c8aa7154c2aa8732ac6f0c8c1978732a75f135c03788d5275e145405556358b4a04ba447c0ff0239094e11f8899111e094c1a5826ea9af00bc0ac803d09c6535ab19c10d27a558c60b98126a55b01bc956562f851258b600e80cea86b538c08f41038202040ca1a85f4ac571d1c29b562981160c8c06952f584564bd408f562781f22522b12c03109be4d92b11c4ed0abd588603f80b8929b25347e781a71fad1d4e3a9961f88422022b06d60d037a069c72c447f860a0c2c07880aa88f711ec7a884851ed111ee23d847f1e9958760449322ac370374a875619808a011ca8d56179a5e109c6bf561582a603f40965613876a0a2ab08d36510ba047ab07c0e70102033ab06ceed034a39a2b05cf69037a399ab04c07d0139581e0b38105024d5816018802f1e553a9e75381b9034e3a6a753cea703463bb2a91cf5b2a45580e01680311d5957eeafd8e69036e3a9aafdc1b92bf558061d794acabff005402d80aaabfb020406955fb837a395aafcc867025d57de78981a31de957d60d180ff0dc557ce48e88c707d557c6472851a907f20fc7604efb9f7206a477d55ef8b2e3ad2af6c691100d57ae0b4820704613aae75585971f21174609789010ba157a606d9364908b211411555e789da5752af2c01b0155578e2a784ceabc31a9478955df82aa04baaeec79f0f56170a9fdc73909524feaaedcf130b2e3c62aecce9d0d123abaaebc6490afe17c2aeac69b0d3e12c2ae9c91b108126064c0898300ed57461b082b70f0d573e1d08ebcab8300d4ae055cd8f3e1eb434e86a1078a0f1c22d8288ab9725ac94283e69eeb3dd473981b71d613dd60dd81bf1cad3d9e7be84851ecd3d8678d8f75090a3d82ae4c26d1e71571e3cf8f6aab8b19a45f7533b831e062c9914ab18cde374a549c79f0e421ca43d5869d008a010c0248ab10b92155c549933b14d94e9e40793b1274d3ebe7d78f07090e3c0a7d7c48909163d3276ccfaf1f6a169476c55c386b61e1aae0c10701064c8aadfc79f0e422062adec91726fe0f9a99dc669267556ee32f864d1ac956e66b186531add56de4418f5b023956d6154828aab670de416983faa8731b7ca1c86d6ab6303a4a1855af8f061df439955ad808a010c10e55ab83224cb4ad255a9ab461002ad3c5050c6a1812ad2c1912b46100a996c7af2659568e39882d305aa3dcaabfc0f51e6d2c86590957eab43016480c82a7271d567e3a2959b883a2022590cb212b3556763e683c496432bd44128b20ab37209c58d4e6d8d3239b2accc1690291565e3b9934cab2b1f4440e559382d60532996c6090a224cb2ac8c5830b7d563e12d956ca97f1f343fe94beab1b141493f558b828a17029c7c0f906c92c7e1b983fa963b239428c4b158e7212a4ac34b118ece4d0a587d33911352bd6a1e8b11162a2bd424f84a90e5a2c7257ac745101250f45888b0f0e82108457a4b0fab0618dc58c860b162a50f45888b0f2b162c5c3e5935f1646198c2b28b12961f13f42be8b0f0bde506448988330b9624a44b8938f0f721f1c3e487cd16462c7c58687590866205a9c7cb0f27361f8c9c78b1cab17197c32e8b2326362c4aac4c9291225561e35585191257239c49555838e8a201aac0c4f109692c3e5878b1d0f6e2c52587d5811636560c590874b256a201c31b8b190df21cb420e85650d722c3c58983870fca1fac3e387cb0f921f342778b23162e510458f8465085a198c25d9256ab0b1bc43f455838f6a2c52ac0c8272aff2c8cabec7c726bd55ee3fc95798fa655de1b587b0aaeb0afc57a55738fae1ec2ab8c241050d55be3d1838eaadb0db494c838f02e2049aab5c1772ad303dc11c55678f421fa2ab2c7cd07aa4b9aab1c1730bd152263a79488a7c31ff49f055618e02004c03b555f8de6134aaaec10f02225562aadc69304655506aa084acaab31f6c3d855578042006c09c94faaaab4bbca99555382965546088810f0f61553e04080e7258e02aca8e80cf2a9b14043bb91c8aa970b3414195498ee20cfaaa3c0e9040208c2aa2c5972a8703f4090553786f20b4c20048d989b2123c08f88d9095554ce0b78126aa5f1b0c138489190c22244096826f039e0c3c067552d89e2152c39986b18d6214ac257552b8d9e16e426855218efe1de439954ab836e047a9d7c597091e12aa8eac84111660d528e9c437085210bc67b4007825a001c13751cb82ea08ea40fc77508c2207a8e4c7552955236646c885e9e2303bc79b4a2189ba20f2509c36b2a21270e3e9881c915f1f640a288af0b8d222e3eb8771050a1b621e4c75310190f0629285330e6509161e487a3078102860af80fd0b4a04c203cc04b009a0f3a029c053235603e402991ab00f24724270878523a501e601c80532356548426b8079048a0ad496880772396011c8ce84d70142473400c8045225e473ca9084ad0a56222c2f487cb100e1f841e491b70742284c0238045079a0e841e48a1b0c462882445c04321360114897855b23a2086c29e81f31385091601c80532356548426b91d50092124403b82ad2a8614ac35c84b08267153c069407981424734a9084d70d1a) (q (ReplayFast.packedGroup 6 0x165cb418529242539fe00d801701de02ac4a492170a6b165c2ca92130a6a48624a4c4f72cb10ef600d91a9036e06ec815921901e614c4a8c8e7e861b165cb41853524250c0e87e801b09ea04dc89f83032352068c0db81bb22e640ac90c811502260ef490b8949061a137c90985292a2d0c360a9803d005a013407d830c92930364441c5312a790ef67a88f532ab10c0e27a83032d110c369b2885d02410c0e0638175072d02d626d80b484eb0c0c38f830c826f005c0869173034606ac8d4902b02d258e2063d0fd003609d489f810d22e604dc8d483bd018e06ac0d7902b243203bca9243bd80463d447a98273077a484a063d0fd04ea44fc2b38143026e46a40b480c7009a03ec00b800f2c2203644a4456782be057490b87e1240d050e0108023008200fc441921523e2050c27586d309a104de011969b21fa09d489f810d22e6068c0ad80c7009a03ec00b800f00423d447a9856709ea01dc0b68135026e485c2cb88832c22038406e96672055220e020803f242a5a848f84567a1fa09d489f80c701b204348b981a302b6013407d8f511ea603b4855803b2c220ef62cb955d242d031e13a913f0046135c1de9215018e484c26f921702da16ecb2a84a3899a159c2f44275a1fa013407d801b001e008c09481532ae6485427580c72426551426f9217243659bc8d4888325a205e4b2288691132128c855854f099e034c36086d3061e47c49ed82748947054c26f9217001e03ec011921b09d659bc8d4888325a25914433885110c654ac0278f511ea6128c81594ab0a7259048b99527822a54faa55c00f25a213ac0108023099a133c2ef86cb2a4e15dc13382eb0781128e03d84a291070774027815301da03cc855902b036e01ec2518883109a218c11580bb0ca2591a251c1b7009e4e747ad809f094652aab37c1772d115516ab9921521fa054c01e802d009a5514b3780d9107221843f0962101ee46a2b37c153007a00b402680fb001e4b440bb91a92c8a218c4338f5b26ca089c08e564582ee46a40bc962181f6486c09481dd2c8e04b42cf839925c24f6aaa2d2172ae64854063921321fa054c01e802d009a0dc4aa2885d26ca0e4400780d907ba4b42ab9d0fd00460ef4ab992172d36584e0a9802d091e551405ac5a5007a013407d801b10ae217446d886126ca12f4b1a80d90a7202d40e7968eaae70dc43f083908da30e640948017001e008406c807702f205dc90393db23520e7c14380dd2cdd0ef626c80c7242504962d4921a818f008c139405182a65512026c0c7240e0a8c90e84f5018e481c151921d052e47c4b09913f00a2013414880fb00423d447a99645020e042c97791730da255cc145830f07320ef490881e7025a219c4289621215604940769654acb305dcb1c5645818e0dc41c8557380420a1c14483772ae51b36366876b0511031eb09913f0046031c90a83712c8a596487e839504e6484cb5287e1242d5966b22837107aa0a440108f511ea6042cb2c87b123e21b4414556a58b4a015402895450b2e5a8e42f890b0ba959161ea8021018e5914148921d053247c4b4fc7c905155916148921d053247c414592fb0dad031e14883d500425a7c90e829923e20a2c3e48f511ea64bbc87e829107aa0084b4f921d053247c414587c9050e0a7c8f383dd002e003c0118f511ea60dfc2c3811522e6031c90b84e910b717a4b2284cc818f139cb09913f00a2013414880fb004659542668539018e42acb20884f10b65514090811d24261654b4181ab243214d4815569f87aa584c89f805500a20a4401080231ea23d4c3ee87e12d424bbc90b91f121fa0a4c8f382732426165caa2885f12165a7c2ea56a18da60a2aadbd5b704555a7eb09968d227d59f60d5967cad3b13c4258569b84e6484ab4cc4eb09a15a46115867f24355a362d1921aac275a34b489612ad2f005c00784ed1e9d5a5607780aaad27168490d5691854648747a88f530522008414b91f105161b44aa85613ac26481ab46d6132d224874903829723e204dc1dd92112d1a11bc8d4568d852213d4b44c017001e3d3ab09d61302223d447a9968923e20a4cb4691e6ad135a4490e9613020a043c7a88f530da25a241ca566facde42aab48d61302223d447a9829f0546479c903968d8f920dfab09c29100425a3490e8299054647c4b099206ad1b3d447a9968d2aa15a3e06890aaad1b041408787dd07215a2e055902aad1304441bf5687851647c2b42c1d903a644fc0869172ad07165cb40c4ad242559fe24884e5095959f603e809eacf705540e88e95025d59e615b8076acef22fc434567589de01dab39c07b2ce3036c05d566f866e4842b36c6f90e861e1ab35d55102910ede1db83bf0f6159a627484ccaccf553c85556658102039c05556638a5a02aab30c5390a9e485424785a909790ece082821102910eae1d983ab0f61597ea8e84552bf9597615892d0acb7274c4e88076acb30a5c14992070716479ab2bc1072c6128860208a20acab003c00b8076aca7003400a8076aca34bbc093437f86fe1ec2a91d39d2a45593e27980f70aed593624984aeac9714d425656498f961f2426840578082123c02b564783ba577ab22c5671d25590e3b786d8810f0214043873284e713c4139564183ca540ab08c02d2c2158fe1079430a99305b4a64563d95c62ba43318af2ac77) (ReplayFast.packedGroup 6 0x4d40b480f72d2e01dc90984e70b2e485402080572c2214540d5968a826b43f40a1810d22e646a40d180bd016a487412b921709c60c0c016804d01f6008c09a902b00fa04dc2768139107658449ce856f2d0504e600b800f0046010401d92152156153c07684cd027201da09bc0bd016a487412b921709c60c0c87e804d01f6484c2cb89952c2104d687e8143021a45cc8d481a3017a02d490e8257242e138c181804d01f6006c00b800f01e604dc90985972c22010401d92152156139c2a78077026a034209bc0f30d9902f60a18257242e43f401180bd0b2e16549099219026e46a4070902b09da0c3209bc1692d2d02f629a9215028602d490e8257242e138c18190fd01f602f409b96930da102f60398535242a03640a1810d22e602d490e8257242e138c18190fd003600842769213091e02f481593af11b6175425f84bd0d9e14e409f80d12156037411891a88bab095c90b85352d26485205ec0d901c2036c05e91a92156215c10280d111b614e4b4984bc8a6b03640a185d5027214d22eac0230baa46a406e90ab0dcf139c2a784cc8bab050c06c81690a6b139cb2a4143816a487412b9217060643f407d913f0a6a050c90985972d1a138c36841438a6a44fc12b9217060643f407d968d028646a42ea811f10ae21841de89508bab13b42ca9219004617520a1c1430a6a02d490e8257242e0c0c87e921509ca138c07d80230da25a0c2ca86d98a524862368d6a3023d050e29a913f04ae485c18190fd01f6008c0a180a110c63d6c08f8595243213b42eac5292d05050e87e80b5243a0c0c12b9217227e00f429a85d5028640ac366c01b2cc5050e01080b5243a0e643678535227e095c90b830321fa050c14386cd01b642acb4b833702ea48441cf92068d9b00f42ea84e3005a013400d883911b6218426089510a72073c366968e8287050cb4b46cf8d821b0cb4346cd83e6486a2eac4e3005a013407d802300de036407780e91442584481590ab108e5a0c03d856f8a2a027a29ad13f04ae485c87e8535242a16942b791a90d9a484c07b85d48d9b095c90b80b5243a138cb0990fc8bab02d490e8257242e138c18190fd009a006c01184ed2cc640ac0e292190a525a0c25785d50d461bb4484453589ce44fc01e80b5243a095c90b84e3060643f4016804d0036005c00780210a6a167c2b791a9243653ec3ea87d905161b344348867117e4d9406c807702ea050c03c92068d9b0c0c87e86cd12a115be00d85668a6b44fc29a856f24361b360e78257242e0c0c07d8017001e168c0ee81e903e607d409891a922e642ac90880e928620cdc0a180768a6b008c266803d016a487412b921709c60c0c87e802d009a006c433886b26ca242c06c921b0b46153c85580db205602ac29a85d48adf44fc12b92170606128e07d968d025d0cce9b288870455095e199921509d2031c8d480b50036005c007802304ae03b42a78077099a133c06981790b721dc490386d9066e11bc9084257a1fa031c8d48333242a13a418180b5243a005c00790ab0946095c03b44a5895a145429695312055128e06e96850036159c27480fb0046128c33a868d0ade4bd490c84ad0b32484a251c4a3227e03cc815807b01ba5a1401d80232436006c2b384e9005a013407d86cd0a721334267859f0d82591c434886310ce246c9ce9365013e129437346cd8176213c43292ad0b3e2542251c06b09d2008c2dd84a28667031c8d48303016a487487e802d009a13cc199913f021a05b48b9965501b203b451090ab109e5a14a81853d24350cce00d90fd018e46a42b384f3060603ec1de83330da253940964333818e46a400d90fd0666159e0db81bb205648640799524877b077490d43338082013405a921d09ba0c0c87e802d26ca217407d811c860743f40ad815f2352485c063c4f32cdd02d687e8017016a031c0ad815f2352252490b425782f24f5a0a1c16902ea4f6a063c0b521fa008c0638143242e165c2ca9213243213c4b254143802e050a063c0b5002e031c90b814392921f849eb40c7818e484c27880b5004614b437c84ae818f43f4063830301f6047c42f890b016a005c76083970d1213d48d481752c7102d687e856720560ef418190fd01f6005c0078023023e050c06c80e101b646a485584f52cde01dc90b816902ea02d490a854f0d9e095a05ad13f10ae218401680fb003600840118f511ea658d405080b5039e4f6c24780d1019e1b34199952d2425095e00b800f0046153caab84cc828740ac1de830301f643f40a180c723ce0134011961109ae095c28a884909be5a02424d0fd018e479c181902b077a095c28a814301f60134b0884d7023e215c4308023242e5a0426b80231ea23d4c26c92152a5659bcaa891a9227e1f84b1044a58a2a135c35184a5095e484a12bc14301f60134b0884d7023e217444688490036005c00780231ea23d4c04f8003000a01f403d91732156043408a8113227e1ec473f92172a56485446c92132cde03b48d4807702f2481c237825724221a8c10784af0aba034273fc0fb009a584426b811f005a008c05a92150a9e1b3e36784ce877b43f401183bd242e165c2ca9213243213c42af4143807a050c89f43bd89ee1f84b3793d68607031c87e8f511ea60c0c1de8e7f205606ac0e291732432045408994ab2ab2485aa55c4f50046))) (q (ReplayFast.packedGroup 6 0x13f430d85188da305a47a746cf8ffa516a366c77508c22082351d6370ce703ac96a460f8c5a51822eac4fb0a31174e3d087e6814717043e580a30b7d15be34f869d0f561e7c2df856789ce133a2afc55f180a2fcc32e8c0e8abf157c6eb86651c35157e33586611bc10d160b78230867b0d14393833c8a6b4bb4255c71f1019128e1b9942083f7128c0fd44a581d25032251c87d12e1123e3d183908217049c12a810b0c0d0ef6077830d81064b1a063c0c70c1a184c3088b7286072e0c6fe86311c6509663d795a4830f061c5b7862d16a5061e31986311b3904e684e8e4a824b1d9436b41218f421f8a084c2030c09031e0638b910c2e2dba063c61f0c32382205ec16b0762051a02bd365120e175a026c057009a44fc082810f017a0abc1c840bd809a44fc082810f072901fe2f68b76809b3d447a9804d02a6055c0ac90fd240e042490b404d80fe015c03a8023009a5924063409f879e59dc096404d8242481c02b812900da013407d801b1ea23d4c04f82ab056247c49ed91e72a4e08fc8b983cf11722184448812d03ca42aa04fc07f0b3e015c03a8023243a049405e82a523ce04e403f859f024248740928057004601d405e82a5013e013c0c3917323ce1344360806d009a006c7a88f530dd224dc7ad888925de43f4447825903560b64963902a830f041c1cb409f8046015c03a807f0b3e049490e809f242e01c40c384e12a82484a0c3c057004601d403f859f024a02f415291e7005e1344360921d007a0134420891b0dd204e635186a50962484a092c0c700fd048603f859f00ae01d404f921700460aa415b87df017a031e0929214817b1334b2184d0813f5a3403fc303242e056404f91a900ae01c403680fb00fe031c097407f8606485c0ac812121fa041c8b980bd00fd04864318f5b01f60c34090407fa43621ac466890b10c621b4181921702b2027c8d4805700e201b403f90ab0476015c036801b0cea1a4490c85ed0ce219cc29c881501a20824908407fa436015c03680fb003601fc09c86750d2248642f681870ba606cc2c9902b2cc6484a186c05700ea008c2cb85952d061b649094303813e46a4349813980ae04d6038806d0475047e1758732818f073c11840b580e201b4118409f813e45cc08390fd022604540aa803d01f6006c1de85672bbe218c43388611eb6220408f80c7026a484c05a921a826b00b402b806d00ea01342cb8599242e486434685770a621c04815921d01c213849b240c782aa006c2b388611102219c46983bd005a00f402b8075009a008c7a88f530a72031c85580dd094a4d9490984df09c2485caac921c818f0ef40aa854f2436485405a921309b204e205ac05700ea008c256852d0a5240ac90c80e10cf608aa04fc15501f605f40e895df10ce234c04f90ab016a04d402783030a72153c09c921b242a484c25e80c7000a54ec90c430381c240ac10f812900ae01b47a88f530036034c068821706760cd409fc3c1015504e6b30921a826b00f40aa80fb03a2577c43380b5013e42ac02b8075009a008cb3d8135242600c49b284d909c2485490e854f0dea133a09ac0c7243219ec90d40c780ae01d4011855e816b015c036801b0169027e02b806d0036027c05ac1a5035240aca929218813f03ec09c921a80af013407d802300ae041c0829173227e00f405a91a903a2055406390ab01ba01fc09a921704ae03cc815802b034a04fc90a81252bbe21bcb3d886310ce4e749b2809f09b2183c9099623243104fe05a91a900ae041c8b98135242e095c079902b034a05cc09f80c72156041489f80fb002e003c011921b0272167c42d413980fe03740aa81d12a1e21bc325967a826b04fc05a91a9018e42ac06e8057020a44fc0aa810722e6074401e804d01f6008c09c921506064864b1192130062137cb12883910ce4f1c09a430381ba05540e880fb004606a4342822b2cf622042cf93c7099a14e4a814139816a46a406390ab01ba015c082913f02aa041c8b981d1007a013407d963509b6219c9b296250056484c81580f3027104fe05a91a9018e42ac06e8057020a44fc0aa810722e6074401e804d01f6139c27984ed242a485c90996352c4a219a063c0571ea23d4c07681392426095c90b813f20560c0c43188d7061a4854247966509be145429880c709550c36076801b0046139c2a79665099e57f4292877123924b1a181c05701da095c90b8105227e02d48d48155020e45cc0e884a2827f015c12b9217020a44fc05a91a902aa041c8b981d101c2069409f969084af005c0078173028713cc03b413f8272484c0188057020a44fc05a91a902aa00f40268885110e20f4b1284d7242e05ccb2a413980ae041489f80b523520554083917303a2006c011962309da04e490c921703521a1425696630a2a40ac070807d108a027a09cc017001e05ccb3a413789d201da09ad503025e14e42cf84cc82131f7c97740c78b26486205ec1e9243502d602b816f020a44fc01e804d002e003c06380f72d2e485c03b921302b2135c27a84e70062487490a85a5091e02f446a8839016a164c72e9218817b015c082913f01f6008446d8861097e04c41cc86ce816b015c085810900363d447a984ab0a2a1ec4055902b01321f2c5b54057809a03ec00d8017001e43f401680b5243a0c0c12b921709c6050c0869173017a) (q (ReplayFast.packedGroup 6 0x102421482c32d9123de2cd879b91ee1e6ab65c6990eb62472b64c1832d6e5b1e9c483e8ad8b160c3d856c38eb64ce2b60c61529990dde1bb8026ad7f4ccc94285f52d7b1c4c1f456bb8eee142c39956b98106067ab5bc183228d5ad600d8126ad67080c11856b1aa4e067ab57cec5228d0b7e16f81cd10ea228ab37c57d030659bab56c183181d59beb379146ad571f049e4549d86de5272b37c7f51222245c9e4937f0e220fb291bc4ef0959451e30a966ea207451c8819236acb313fc2fa549d858e5272293c2c529121d54162869b28d6099429354898d361d3ca35965929115aa60bf81851711479e2be81850c2a13f48f3927a89e31afc27886b8ad4f10242038b08ad4b007c0118196a91351aca4484f189e212b2b51c02303415a865eb840717594b5e3a392d6ad37026c3a082dead2f01c40358364ad27443482281b723895a463a0891cad1f0acc1b2512da13244b40f991c6ad1b043405e5235838607148e244938926144a8a3d2370b2a166491a50b7a14644dc0f991e2a0f742dc8a381e120f542de0ee81d9216d440e881859322095a2e86490f303e641a2b44d0171f8207cc7f2568782e20952b42c2c906da106c20054578836515ab41c57d0cca5a0627f85f687ff0b3c1ff567bab464cb420056778e621002b3ad10122ea06ac81954cf88ae533ab37c57d2cc1599e3e585c2acc745dc8de81a52079598627e85f4acbf021c055447f88fe020c185565989261ccab27c0f1015d592e27784b0895712ac2005649a16a47140ec9144ac8f097401344a3889e128a994c01f26515166a2c83fc8d7b1154aaf44e58de21b7435c86bd09ca12443a684acac8b01bc0398230a007488487f8595243d24fe801893f037606fc7ec5643a20e45dc0d5903cac7734e42178ce8ac6b0aa4144562981e60c32aa4c16d029148ee07a8230850b0a14aa45237a476441c2cb9236ac4f18bc30c8db2ac4315f42fa561f808a010c10d5613893616329b8c33f26e20d1ab08c3792a56100aafec42f178d4cfe99f8288abe757cc2178431177157ce5e284351931577e03882a9024e0e4aae8d5a3265a100a9a3d37d268d49c61b994d10b0606542c492710502009aaddc37308a2100aadcc35b263156a616784550805569627e8715123a4dfc48992b8aaf3231c46488a110ea0b7c24581ccaae7020c056557186da55c408392992a260e42ab8c36d2ada099c03882af024e0e42a29c2c728a508de142823707960f0c011956182d60522676cced085a109c68c4ced9ac210cc676555f859e4bb2aaec1912b51555ea0e80d701161002aa2c10502911ab639b87b30d5955062828604a6631ebc1b893310c1154fe2859372aa77180c302858b0a22009aa98c5890a1e1802a4ec25b04990c6e27f949d063554bea959536aa5b1fd4af9501da03a0162445c2c50e921cca11bc237111613ac26653538e92142c9a941fb8ec219bc05b81fb102d54ae00e80210331549645289649e131a4c3f545818ae63c22081c5810205547e37f9560a9371ff4a4d53738ffa4dca129c29d04a54bd60ad92f4813f055c04f551989ce557a9f2c04927c907f633581fca5b713f496d551780d60952444c4e31111183e3da860eaa1f0404b3d5501ab7656e2a0fc667283d50662be9418a8671edca19521186d2484246dc15911b51b4602286d0a9ff0564b1a54f58e925742a72c2992a5d50ee3e4943a926f05b449b489189d62242358c4f50d611536275854c8a6b107429a54c381ce597a1d9c167076552be15596a0a9571a4cb274a1387aa284a736c75b1cd9518631894c2a8b70ab4a7a544182d653fa959c66f256525460a98950929f1eec4a74947854e251a9f3c7d312ad236607388d8a7b70204b1d53af854a55c297cc16f04a948760759628a437039cafe521789ca51022a4c4e70a91067638d819ca42b139497c51dd806e4772909c777019a0d1a908c2bf087e0f9258fc453163d47c61b8951ea3cf232441985f48a4f47242938306a2e70d6ca574a219442382289fc1830be543f63e9935e9ea73d4c39a90fd2c3e382287ecf530e6e3814855c6f9291140ae33185f29ea7319c39d8e050e7e38243a08d9d0e061cd437d92b527ee182c6fe90ab1c0e3d4c705855d0a52372494a86e1083a356c8158cc908ba345446188c726fa39b45888df6a0572dbc2028c670e76381434d873f1c121fdc3838709030610a41f488c711924df441985410bea34542bc95789ea7319c3a08d9d0e76381439f8e090df62dbc9fb8dfd256a10143058f532056356a855c6ef0a524a52815c73f1c121cec702841d25693d4e3838709085a060c1f488c9106617cc3318f4f8aba3722762d38907d539fe95188169c6f1f5c36f4a21aafa3b124cac2b31c6d25263e494f0926f16f40a5491b82e25942484c0f3015d236e2d2810102612366040951d0eee033a46bc20b2819235694a8266917303ac069962927cd224636984ce911b03fc0af81af2a01222615181651079221e078830c910703aca18487d81ee08ea437c0f3110521b6349884884af05cc12b812690bf1c5c393830490bb124c256485b818e2e0c5b686231711215e3e585c8909303dc79b484781da034a365c2b52c4d0246048808f0e651536365854d099d2116076857690831da428087718e8e1cca376cf730dd3064c01346d98e7a) (ReplayFast.packedGroup 6 0x201c38b871d10321e84300581d8ed60d6c293581b8e8a606631b8806989b1d4c62654198cba5062c0bc2d92ff1605631696f2b02713cc2bb5575858655d2388c911122e4f249bf871107d56046c0886310c5a2d3ac08cb7f0c5e36a2c07ce190c322dfac06cb9d0c3238fac05c81925ba2072c04c57d0af6386ab23c74b2c8d601e0358576b00b53ac10c52a9819a4aa2c01c6211b8551d61b4843d28e9600616183e4afff1d4c58157fd8812102c5ce57fb8ea62c2abfcc75319015fde1ad8464afbb1024bee57f5858e0a1aa5dd285266652eabf9c6e12b871d243b595c2afe31dac3c357ef8c8e5b82b48c75f2d21527e3b4949e8ba305642e854bba97617dabf6c6970e721fd43b082c312395faebf581c903824032bf5d1cf037a4132bf4c17d2a295f9e2328218a82b505440b5761afae198cbb057e5808a04f42c046ef8eca1bbabedc7772fb55f8e3368e18afc30b143b5835b067d5f7e9bf8973119220cc2bf865f102e1c2c2fb57dd830651f2bedc0cd068152f63a094bcacc31874b3057d9af5a231ab78c6192de15f5e3af8663102d502ea058604afab1d7c3348816afa31d84be857d3858a0d02a27c71d0e4a1e1a179d44f11910b8e17182f30e655f463af8cc08db71d9436d48f78d2e12a447b57cf8f5e0932be6c16702955e1ebc39342af970b241b257c98f422062be3c183180d5f163a48786a6f30f949bc8802a52b0db41ca81072ad9084e022804304251bbe3a186ef25295f0e2069210a9eb0abc42f94f4874f09b446293bb074d5f062be857b1c294a5694a86daaf7f00840cb57bd89ea03342bb57bb80da5ee606294248e1f257c4ac93c926b21c3a9a3d551029d23f69a388fcaf6b160c30497b525e15ede942882d29660f92bdac5050c8d5ece31884112de55ec619e82ab28495ebe161979aaf5b1fd415f9690aecb1414bb2569189f65a42bd5c41d25da1c7cacd57a98e76210abd3c091033d5e968ee83c6ad2b020cb4a57a3a5022de2ae5c75f02fe111433795cb102d147e04d84a90e76239428f57a18122065abcfc0b1068d5e769528924af371d8c27d9338a4f7061430b927b11924dfc41989650e0d5bd627f96f48e0f200c3839620af33033410d57978aba191abcac749060d5e4e1409370af231d2418456c38d325b0a600c65f1801097612e8392af1f03a4068437786ea0ddabc6cb930442305abc5c0dd04555e26bb68b4108162e42bc3c72524fd5e163e887b0af0710cc2168cf289e3591c278578187061ec2a43c2bb0696521ab3bc1912cee14eabbfcdb72efb18bc5c8577b92ce226abbcc037006a0e52aa2c1672a8950e626587d50ede50e2bbbc433086e325abb8d771082a104c5c8577588ee4132a63c34b298d5dce3ea949aa66f1a643ae826d266d5dc6643841716090976131825d05114a8622d92a0aedf19b470a576d882e10246be574d97c612a46085505ae9a5412bb5c1912b515da633193e892971fd4942894aadbf4cf4b6f8606aecf1f5c4ed55c58306186448a4ab1956219b4ae24ab195623002badc7612eb55d9631c938caec71fec3b592d8aec34a8c9df575f8aba37a2baec437194d5d66bac975d0cde199c6ec575d9c6a19946f455bb8436085c04480d2a6b7011c3fe87470ed653441678281031256ec9ad575b8ebe32fabaccc17180e198c5f757578ed64d72445c76b11155d5627585c0aea7170c2e08585099d5d46216842919bd5d3e1538364ae9b102c2038c86ae9706540c99322ae931d44acd57478aba353aba2c18325c95d0e3e9845f10395d061fa873292975c2c4a5573f88560f92b9ec42b07d15b7e2c4858b2dbe1ccab9dd389294d126624c84ccae7342ec8a681d9239d5cde27f81850856199497244b589da12d2b9ac4a91af15cce0bf915ead630244b58573183863fca2d6c1290b595cbe4528916ae5b10242038b04963f0b2458f57298c1a5ca2b95c4ef0969479e15f84070856479ab23c039006e1afa278d64709e15ca632593e8a86715f4a1955b7834656dab93c42917755c96316863116b55c8e34c875b09fe24727c7c7d91f1d5c863b5846aae3f096c183571d8f4e1eac42055bb8f3e0dcc22895bb031a24cc0c49322ae370aec1a5969aae33021c0565295acfe4a52b8bc62d0c2e36cab8ac7290f615bce1b487b52de55c4e2718056ae230644ad3533186de4cc2b87d1f10f615c363da87ef0af65aaab85c7110f2e0f92b79c57b2de55c260c2817f1715542e2ee87cb2a155c1eb039564ae0b1f341ea87e8ae070db4201570188de4832b10c6172c415bfe30b863117155bf60d590148bab12a42ea4f93832256ea755ceab1f255bee1b695a88daf1f2436b56f98f461fa2b7bc1e521894cd639e876326695bd63b1891cade71f1438256f18306596295bd2a526b2102c30b92b68dbf011c02486deaddf1cc4183489784de225c43356ed80ea0a22b75c66527d159662be965888df11bc91056e9844206040e556e784820f1ab72c24105115b8e2368485239d56de07f815b2b6d5a0e0c29682ad571a64b5555e580d65792b70c50b0c095b7e16882cd004d5b763fa836911861f1442c56db83065b62418c45b106111be23791b0adb310a416183e8adaf53cc10a46ab8e761aaab6ac409057e5a6c204809b28ce11cc0e656d3884e51f2b68c92b2d815b3e04d9044ad9b))))) (q (q (q (ReplayFast.packedGroup 6 0x50fe287849ca05713fc815541b88b24d3aa0bc41b2d0a0db4a529687282d502604180268b8f106c2e353838ec210dc40b53638ff65b12465c7990f22110c4659362a6e7085c044821aa66b5ff45a484171b154b6e01b8035072539569d88e54a5430e3c48d8394a523144428284f08b8f0db4bbc85c6a4af0afcb6452538c56216a2e3c5c72d09132605b96eb0cca13228f5c4eb099d357634b8d5c8bab1ce49bb86210ba945ce3a49172a2c71fd4bd74f6584860b5a2e3c5c728ad39fe3c380f90aed36263288b689b0303ac193974e894b08042524d7b8cb237826b9c09b2da135a61109276869f0d3c9b24d5d8e764bf26a8c75f0ec2327a495c4fb2fd9175649585d49a8b18b4a30851f12c1272e4e586172601310e20b880297ab4e24b414b458c9e45aa58ec57d095218542ce4ac3958647aa521c7f10ebe13ec48e88c712de52e41f24a4189fa185439c84a912462c7448948fd825209a447e85b290b31fc41b48859260d28fe0be929091ff15ec2e687f506d204ac3e288fe947b18cc99a483f8c5a4ddc7b288028dc71dac96b46af8a0a18222e3c3f926e611fc12d932e8993244c47694a283971d1cbab411b8cbe39fc4a141098dc6560c2648751101235740848bd5023635ec30584c9168a18e46b9925326b2247c48b88770302088c0cd85c7080a072c11a860b0d16165c29491628993046c6bd8d450d5e36042648d5d0f8e1d9c97493431aa235a4375c4fb287d1abe08d8d7b147e290c26481cd8ece1f1c4ba411b8c16171c6ae8a41147a18ec31b8b451a8a35cc2be89231226244449488e511e607346c087b709521ce4a1986af26ee5b042ce829f09c6026408d95d30dd507366ae85c71246245c43b810917aa060495a84050442073404d842118851abe49195890d5d171e0848bd5107e35ec2e38d890cda19bc3338d691aa2506c6b945c7907e35ec0848bd5303e171c6b9483f82122f5432c86550cb6354441f8d68a4a7193ca545213811250227cec4e909a13b0604481969b0f1f2c3f449758e861be4b36939b0d6e4e0c3f248af89ea59e22e3c6610cca35a49f78d50896718744ba427b8a164aa2084c5c7115e35ec37184b31aba09ec6b481091ae6197ca1e88071a8a182c27e8923168a244c4728d870ea652f46214e95870e1faa6c3c49f09521cb46c044b38e8a1b8a084c8af1af61b8c13d8d6927ee18dcc0f8d452a621beca058b451b1236046ae84b30c5e12a49328669102a3544929850b0212083c40386950e2e13cc268855692eb1d0404d92da915f55f42644895a55a604a371c6e31b0d221630f98308dc720942e3d57d1b1109ee2e38d7b0bba1f2c13d939b1b0109ee3718d5d0b8e35ec5888d8904f650f43a987451a8a2d14621880709f61ce4254862f013618dc28e8d7311c2198c9ac89228b8f2c44264c8271b11131616696ba84f709ec6bd85651aa109ee6a88827107d050e0a287d90eee033422d92a1043603dc264828104f6050ca7d958b0b86023c26287af068625141e2414382ee050a264c45b115e171c90984c905a20dda41fd3ef1b111b8e6c38b11104a362218fc2a7048e0c7c14346bb88722d22003c865112a001a197c07b017100a62458477090612249119233248a3e74a6f80f9043e587c0e78e9505661e0c3c2983724b600a40b8816b065e444a014c21f2c3e073c014856309da495492b81630dc6165cafa80fd1d8246048a7890511ae2214bc590bc8053497c271816300ee4b8c01c8037005200cc88992550d7647bc82785970d4a25d414f80e1107d60de3c2925f0f060acc279899525c600e401b80290066444c92a86bb23de413c0ad86a509c225d414f80e10665537e10f8f9d2c3e11dc2459223091248cc24192451d2a0acc413868924b605e427980f900ee4d3c4d84f9d88ee122c911848924660acc7ce8827044a1a24c1b925b09e603e49a7965a9f3b60dc7ce467381d619cc3b480d49f3b11dc244923309064914245922305663a547cf8f9d070e537c17b80f906b61e143be925f0ce660e4c1d90bca9bf11dc2419245091248cc245922301f20e1c1598e9506ca537c85e983b0f0a497c3c19839a3de1b8435c9838b07701144bd81d9229d60e6c1d858100ee2e342769838b07700e44d298398d4a4952a6fcf9f1f3a1e0c9b79636a5eb05340a387cb2aa13a5674a92578712444a74ac1a3036e460482785cf85ea221a197d14f02a2087c0e7821b1d2a03341978327064648042e792f524ae06dc9ed904ea5eb3e7c7ce80e1209e0f04a6f525781fa08ac97a88810b2e218492a812f29fe167c90b92568b9f03f401e802d05ea0bbc82791ef01c206dc149822b25ea22044428861107a173c0974e95843e086c0e7914f01fa05440358f9f1f3a56ec1b2874905ea0b942a9904f24ae03840db8e9529fd60de23b848907ba48cac1ad009038a439ab68d37709525b4228cc5970a3160ce20e880aa8c70b3ca3158318afe19749df582f80e608eaa66c61d299960b62048407161560ae27e891ca9eb0d84a7a57578ffa5d5ac14c7f72aed5c6e209971aa5b31fec96c5235836e48d2b08c2d32c215a9e20596a6ad771fecb5d52d78ff64b5abeac7bd2fa91abe3db86aea6ef1edc9bb58278e8e1e1ac12d5bb01d6086ac11c7390ba9608654c91e321e6071480b43a786d20e9c885581f8c6e) (q (ReplayFast.packedGroup 6 0x3d0c75f85a51e7d163e34d86ff0b261c8415b87190aea1cac9e592e30fc21b844a3869d07ba1604a8f93a314462b343f689f1150e567c3e1858f1491164e34e89470d420adc1458593258a2ae455e948d07ba28a2a46c7210e560d7c0768340a58b164c34e89470d420adc14587210e564b143c2833ea58b164c3f0869d128e1a8415b828b0f3e1c843d5872b0f5a1bfc3c2834101da4b14a4697db0422083c8989698a91b1bfc3f082b70e561c8434e89470d420a2c2c98785068203b405e95dd08ce4f2c962931f0e3257641f8940d10121574009948d0c7a229c2408f88817b05acb2a80bcabb31bfc15b872b0e42164c3c293cb0d3a251c350828b068203b497187e1258a576498f86e10f561eb4a2081172d3a032c991803700661fb42459848ad3b1e7c3d587ad2d335c5472a8f1f0d123ed2962c2092589586607a91caabeb3d0456b55c9993610c45dd531f9e061a247af4f47928e1cac3d686a10d3e283464d8a0f084e32ac98f84029887106c64445939886164c5078ccd19be283434e8ce70d36338c34f969d0fc23d1cb4c8cd50b9a3e947d684a9097632dc2ae8cc298871a7c34d969d0fc2251c34e8d331a5e28945118d371a323d1cb4c8d230b9a3e947d684a90976340c2ae8d108b27572434f869b2d3a1f8434e89470d420adc14586e108ca164c621826d1052567c7294f478fc257740b58a290ad215ba621cf430cfa3d1a2c9c69b0e321a747248e451c16150413687b72b3624bc79e8f431c962e4c41685930e6e310aae4c69d128e1a8415b828b2bea392466f8d2f085e5722afac3dd128e0adc370869b2bea25dc27a87852c3234cc5128a231a3201dc2b485711a2217546815619885e3d542458f0eabeb0f746668a0f141a1a6c67182b70dc213d403b85690ae2330c2ea8cb6ab9b3d0c3448f00928f1a8434d96190ea6256c13387ad2b9a0f54c2f89469dc303c4b2992c69d473bfc770848b1eb23d7c75186892be95736b0c8719100e573434694b4ab9b573407b9874ab9b5734c3ac3d51f5d6126c248eff18d9455e8ab8e9b836e069474d58518d361a84c2855cda39608ec0b4823500e25732c39c72b0f5a57042009334b0e3102c20a8c46b0c31cdc41f561987aa5862c2ac7ed13e13bfe72d8f0305b63bfab0cd61930aa3eba772cee51dd2121476e54a5890a529477f4e819d723a040ec8edcb0bb0aac1444ee19dc23b9416d8e58a2af455c74e4f799ef2122478f5855928e6154c3056198d3a1a84b0c894701ea05a4c3882a705120d6cc2e842329a207fc118585db0aa6172c38d619128e05a43cf87ad0786081c91d586f868211a2b0cd6190f3e61bc0bb87e6b0df1c8438c878730db03dca8f4f279e9a3c9c16d8e66add713fcb755869ab161e1ac2ad86b30d21a4cc2a586b8f3e1f9ac34c79f0fca1e147d75855806e13ccb0c879f0f5a03dc0bb8077054a61541e158679c9208a45cd53a98d361a8401b82ad2752099a2ddc69d0d3e16ec2684f259e4a1a9479e58658c46189c6d1586382d208c2c30c7ad30bf581c1c9585d8f5a0e3ac2dc6e130b31c8438c8786928f1e7c3d6869d0d420f144a3951aabc3578477f5855b0aa0f1ac2bcea30b2e3d62c2ac207047147ae34e869f23d53d9e7b38f2288f737ec6e7865d1c0511e623d8f0b1e0e11e478158538d361a841779851855a099ac27c53901a95876086961cb09b3db47aa84851e1d612e112822915e5612634d869f1e461f84b4e95daafe30d7cbf857798e3e1c9c3c353e1aef24f829cfc0f52d1d494e279939e90b7494c063885b0c4a3802c23c825104e382244ec89d1151498e3dd976093cb209c4f24aab958a209c5554a3b88a228ae0a2956494531bfc38080768f9f28a43e7856d146d28a651487cf146e0124023801900c21594515957d1496177402c8a2f095a28c4084872d0cd212ec51d84a924c51f3eabe98468ee7142c3b9476d8eda1f3c36f5847904e292ac22d837255154eea9892a72a755e7e37986d68a874e640588542acbb00dcb2e558f9cc22c3aa9fc04500921722a46c50b0e321eaca9f8608a62f4c8c3fd87b10b12563c01341fb889a07ea989c0ab015e1d2404348b7820a523209bc049026d20d63b18369084e1f141369311125e24d49428835116e442c98b931285e7103404d82f328c918863109822a8cb1034a324f1784d25e7a4a0c4ff12823c5c98843198eba0c62c21c70d2d35610639f8419100560fe21f96f2b07b0f0c10683c6a7e713fcc1893f30a8d5f7e0db9040a977074c85e43a78eba0b0c1d347738ee6155a1f6c65f0afe5f7ca5d83ed12d660ee3868816ad0315fcb40583991ce59e2c1bc4e709a10e9e18c8487074d4c463e09310ae1f1fec39485112e1d5c563fd97150c115ebe3dd8816a52316242c5871d25215ea63e183a6af17157431f56bd885a197c3de857f0812060c2fb97df2d795d3e46388c2add719942f947058f2a1e243c787970e095b16207873f057e23244b1861f0306200c3c683eaad071ce43d9861b100559e634b87f5057e5ea2ae9c6970e7213ec421497781ee472a18cc43b221609b44bb8318ab170ac413354df86f20b4c201538f855a4e3aa5ec09b1fe521c627e8870a9731eac3948608a953140c0e5533785760d2c99b48718c3a17cc4389276a94b0b6c72d53118eb64c42a51c7891005) (ReplayFast.packedGroup 6 0xcfc1a1984d051603a403882309d7b106c6498b9d069a251c390872b0f5a1a6c34e86a12b5230841108ebd07264b0c133834100da01c49ed823124153af61c688b71d7a4f6c77f8ef181d20d1275ec7210e561a743508341051601b403882311dca3a1675e81e51d091a9e75c8b9d15a61cac390839b27960fec1a689470f5a1c646c5842301920e4c18395c10d4e119c610817f1de11a9e395872107364f2c75c834d0f5a251c1fd8ad301920e4c38c8423060e57046c58b9d1e720d04353833e9e73251c793cea530b11a9e395872107364f2c75c834d0f3e1eac3d682110d4e5c540c18e3e81931cac39093cb0f561eb434e86a10d3e4b0c1c68341067e119c0648211041e53da353cf251de20cdc3534f25806a1a8434f8089020e009a78ad7092d5a2bca787c7210e560cfc7528fa09e030da4774c2bf26f13b2e2ee814c87371a6c39087190d423b2cc34839b1d961a743508947051e0d343d683931dd23c042438f551e6211ac1038ec387423b0a780c34d1f5d3ba66168a0d141e0d347938faf02de03bc51498589d973b2c20d83fa9d97251c1a684651eda121c7aa4eb99d960fec20e8753069a251c3cf87ad0d361a843f2942f0fce1c04ac58ea5072605ccb189655291a119475c4ecb87f60d343cf8f6d0fca10744a38ea508ca0d34390872b1d961e141a04ecb86563b2a771cf2506813b2e38c8faf041257b411a4ec99e4e4f6c1a04eb98f3e1c6440387e7090e12247aa8f0f116b05dc45a4ea58d3a1a84257c2ab05150fee1fd8f7f1d4a251c1a684ae9d171a3c3f344af8f5a1cac2008f691d161a7496d838f0722176496184ae9d4b3a94764834d1ed2251c233820709123c2a752c34d1ed2251c3d6869d07423cd4961838e9d1701140238f148d4f3b8c75c83a11dd111e674987e687f7251c34e834d0f5a0e3c961839b0e421cac34d86a107f6017c0218a0f04ce0d6c1a043fb869a1eb41c8839b0e560fec20084790ffe102cc38987322e632aa23cc7ad0e560e6c1fd8401128e1a741a6838f25861c847458cab1b161d4cc28847906820cfc104846687f71a9c1fd8e8bb05a1d4cbfe43fb869a1eb496d89470e563a2c65583fb0bb211aa745c34d0f5a4b6c1c88107264602244a3869d071e4b0c390872b06820d1cc2883590ea6362c5ce8455184222dc1a282211d4a573c78046a7869a1eb41c895c1082e10545919173161512be45b8f148737251c34e86a1061e0a3c74584651e7209b4353839b1efe102c2038e530ea632421cdc69d0d42251c187828f1d16119479c826d069a3db435382c30d36393c1d08ecb07361eb42029801118e22842578e530ea632441a5873b05ba093cc2f44af8d3a251c350830f051e3a2c2328f3904da12bc3534e8b9d163cbe1a68f2d8f3e3c8e3c287e49d170c3c1a689470d3a3c8c7a1826d159a3cb42ec846b309a3d54ad883131d153cb64a3830f069a1cac3d6840308d63cb47a683a11d86081c7d74f2d8d3a09b41a5968519213c961048fae9e471a743508947061e0a3c798869d0d42251c187828f069a121c7994ea59ed23c1c0dc960b2b823a9278acec907423cd2257c69d0d36393c16183690e521eac3d9873726f2182c30089470d3a38f430b84ae8d4f04241368caa869b1a9caea86a7069a1e7c9464eb79e2a3c043618f2289c313842718fa49cf71a7435095b4907f20fc5ba8b9d0c462e4a41fc83f1c1618c4725483f8c56189470946a7907e1a9c1a689470f3e1c8434d87190d3a1a843c38f6b056603e4c29828b1d6e201c79f8fb702f21a349d18f252bc2619c3618e7b026e2ae411489b09d6f0d343cf8eb70fc53b862678fa29d6f1a744a386a1069a1c64390878705660a2c41f985301f21e7c7b586a70d3605e4b2a96532746004c9918f25026e2b3c3618e7b9f461a94796483f9f6e0d343cf87210e521eac34d87190d421a7c2e58179107e1e1c404856d0aca3dac2ba868d05661804b2a96532746004c2ee802715ae2a2454d8a6114ea2aa43da84a9283120fe0bc834d0f3e1c8438c86a10d3e1e1c4048f6b056603e4b2a9653002657d401346a98bb256a2353c34d0f3e1c8438c878701f23dac353875310120e2479f8eb71e461f8c159834d02f23b8473d81b7136626c44ca46a7869a1c64390878705661e7c7b580f91f561a6c3508f4b2b86099c7978fb702f23d7c9d18ad713e61aa43538f41082a15b4530883f15113ede1a693d09e970d3434e89470d421c64390878705660a2c7a5879f1ed603e47d58f4325c63adc7af8fb70b2e12bc6664f5f869a1c6439087870f3e3dac07c801313293d0e5128acf04da283a79fd1cb0d264f4275fd5db1d393a86af08f228bb306240c693228b271edcc30458fb0ae3d7a1a6c785069912be708826d1a310d3637f85930cea1f8434e89470d420adc145869b0d3e15b42b28575095e47ac2c78ebf25c60d347508f3f04da34cc5118d190bb2340a79fc69b0d3e1bfc2c9856d095e0adc2ba869d128e1a8414587e10aca47ac2c78ebf1c9e2b3470885d91b813a8634d869f0dfe164c2b684af056e15d434e89470d420a2c3f0856523d6163c75f8ce3141a32dc66685d9945212a40ba8f59069f122c789434dac063d0c7988f3d1e7e3a8426f804102be165c66685d9069a0d3c4834ebf928e1a740228a25159e283caee826d1536))) (q (ReplayFast.packedGroup 6 0x3349c344c181c602f4b0443b59dea0a6473781ab01fe00247ad8e8485333bd41da8298897f00fc7648e7b1e790ed607980091eb6472c34986911f4a22347d342999dea03fc0048f5b1e2657dc742423982ea5aca098c0e925a502f634d86a105b20b6ca898f2a8167073c78381d31d9e5a3477a40a180860acc004939d0d361a8401b826728b60e1c16c8e6f1f02070ca91960902a63bd4b0e8ece8013218c0048e7b076a0ebc1cc8ecf04723e42004c0091e7a02f47678153053200b401f88630d4e20ec06c80fd01420c3c06c886311ba13cc27384f51f4a3e8c7d594ff0b4a1b0c0e780b30982613c74740099e7a02f47678153053200b401f88630d4e20ec06c8863017a1a9c7678f3d1126237405084f309ce13d47d28fa31f561694a7286c3001212fa050cf3d017a3b3c0a98299005a00fc43186a7107603f43cf87ad0f4a1a740988fa52bba4f947d180a129fe0e940e78f911e0e3d640728f0e82633cf405e8ecf02a60a64016803f10c61a9c41d8f2d02f203f40a989510262073c1d28f911e0e3d64072955b1e251a9e767869d0d3e135c13887e11f5613747d184cf09a2153c2cf8fa91d1e07cc4a8427189ae1e7c3d687a50d3a3e9426d95dd1ccd08e6b0a81f51f5102f6797816b192a3e4411c8f5901f202f473788b11d1e084419580cf0036051a05ec84d192a3e4435382391eb202f403480f902d6011479e88930d361a84a2d8f2b047e0a4c1388a291f561b0c2738fa29163213464a8f910d4e08e47ac80bd09ae05ac7978f3d007e00b406d832f039e05342f08fa502be3cca05ec0f9056605ac02280bd00ee073c103821100663c4c7478e6f1d4a0cba11cc7210e560d24765834101da3cbc0b58c951f221cac39083491d960d04108814d028e006c79c8f3d052a1a9c01f88b1023200b411c8f1302b63a8c41d423982d63cbc64a8f910e561c841a48ecb068208440a3801b01a205343cf82389e731e7c06c80e501a23c4c11cc54f04721a4c9c84ecb992a3e4476580d901c6039406f8e6f1e263a3c0408207019d3b2e79e82950d4e32547c8816b1e5e00fc4588119005a3ce4751883b02b6057c7898fa5040e3b2c11c4ea3869205ac02284d709c23eac15b87e1017a01dc103820d006e00cc75183549e73018c036806f0da20d3a353cc951f2205ac7978f3d061e1a9c7ac83131d1e08440a3801b01da033a353cc951f223cbc42695bf061e0d3423581cf0d4e08441068f131d1e3ea477a8ea52a06195cadb4c95884a3252799c29910753cbe3cf87211e5e0ec44a3c9471f210a6614a82991e633d643c28faa9e5f0e644318ecf02a603f40988f2d9f523c9e2cf869d0d3e168c2d48fa51f3a3e8a783c1cf1e0e3a3c075832b2c7e3bd40e88f0fa5a63c4a783c1cf03b23c4c772c17524753b8e159869d0d420a2ca7890c1076a0c9c1cc8f911d9e3a3c0f896149d9300fc01e8f3d076a3b3a353c207040a3e443538e8e9d8f209c1a64ec3807e3cacb02823f284d3af61e68f2c9d4b03740708e8f1cde0844195808101b2033a270c4d709c213742dd8fa29d170bec9ed4e8582b6047273ec07b0d3a1a7cb3885390a7a159c7d14e67a7ca3e8a137c297074209ba64ac79f0e42251e7d48821102a0d32424c43319291a9e34e86a1061e0c5c1478f3c88f33a140e881d31cf90e6e0218047068d0d3623c839b085e0d341cd8425128e3d1cae4434d873610944a387210e561a741a692c3067e0d6cc28434d873610944a387210e560d341ad8f27067d0d364a3834d1d4a1a9cc2c434d869a1eb41c9838f10920e6c21287210e560cfc1a380431e4a254a6b9c431084e2f62424c479073635cc21388489ae70e6c21297aa90930e6c2388479073610941a689470e421cac218842f08ee11d45ec8cab1e0e3d3435383471e6608141d28ec688f335cc4a3884919360d7423c495392a6108a23cc9471cce34e46b9839b084a1c8439586a71092326c1a380eb144628941a6879f105211e46974e6787361094390872b128e35cc353884919360d1c1a687ad0ea630e4c288ebd08ee3c1c1c98b3527b605bc7458e669d7b11c41cd4e8b81364bdca1e8d029ae70e6c21289470e421cac38c884919360cfc75287869093251c5118a250736109439587ad23a610d420185d9178d0e6e1a6879f1e5e3ebc1cd8d7310921f9a1cdc947073634e44a3839b069a3cbc7d7879f10523b0c6974d738e32201c74586e1128e1a6c1cd8d330ea630e439d8637287a34a46818d191ae62cd2745c34d0f3e1f92354c71930d90e6e797839a8d4f1a7435082a705150fee35480470e421cac22a93a50d510e6e1a689470e421cac1cd985b1e1e0fec2338f391dc50fee1fd89470736616c78783f10d4e3a2c75e4ec38d261f9a745c34d0f5a4b6c395872127961aa41a689470d361a8420d8e8b1d863df4752958b1d913b0e1a689470f5a1a6c3508ee51ece3a94ac58f31072622dc7614ee5869a251c3cf98590fce3a9479881770bba05347614e8b869a52e43cf8b0b175e320430f81811dee3a2c7724f318e561c844a38ea506824f6c1a687ad0d361a84ac5839327965294074816f14513b0e7618f309d7b0e6c395872127961eb41a692db0d5208d47d746a98f5a1aa275cd84b2f191a9e75c8ad30e561c841cd93cb07f60d344a3869d0d421a9c75e83f10bb2) (q (ReplayFast.packedGroup 6 0x24661898b2091bb0adc93c42898e421cac34e86a105520a2414592df075e03e4a2248cd9dee068c75848939f6206ec757485590aa06a40d38f8890ab3bdc0e08eec909b1e7c3d6869d0d420a24145833707891e96c0786310c2e2dda353c05d047519c629c86572eb117464128b7e8013579c004459d81ee08c225fc57b0b390ece077817704610a7e309829884e309c46ca861f1b2109c630e86331bbd048e56593a6823b3b6407dc0fb0b42168c76840fb9f5a16a476a40a1808a043408e407f9d3a3c6c0e28e5a801301fc0508ef50012595c75640a182461eac394817d0c0e03ec747807f1f4e028433a879f0e421c6434e869f1f5217b41388f1309e62064403834d053e14e429e8ee0853f03740f687210e52540c42a88cd0ce2167c41284e10aae4e82138c07f0d26028207dc0091d5a01fc050879f0e4220647d4834d102a3e4407d8ecf0bba0eca07dc0a100fe1a4c789804300123ab47928ef51f52048c7d381a901da13cc33a80351e4e543c0728f59132a03ea05ec61b17ed027630a862d181901fe0918fa700123ab405e801b020e3bd403f81b3036a39bc7c083890152027203fcfa502461eac0048ead2c0e3b3c1388729017a041c3038ef51f4e1e7c7d485c300fd09c62cf85a50d4d02f609187ab00123ab4b0382711d9e3e947d380a10cea1ca4a998f13109a57742708fa30b4a02f477a8607020206a45bb85d10c2a185c5a7943d301d02f67d2812300123ab4b038ecf024e57742708fa30b4a05c47b880bd2a663c4c1388159007a3e9c05086750f4a224c747899901ba015a091c0a102461a44789412380123ab425f8ef52cae1e94747829f10de3ea473781231cfa213c4829607123112fe0048ead2c0e3ea446e81d7053e3b3c25f886b121624667d48ecf1e4e3e94050867504e2175a46ec68d01410a7e004829f1d5922c63cf87ab008a01242e2489380123ab40e081bf1f0239bc2e783891eb212147b848818a62191a426c0091d5a07440ec8ef50f4a3a3a41ec389101120ee4fe8ee68d8705bc43e45bbad6a4b1a26ac16f25ed0d3e298890884a318a43158db084571c6440340a18e521eac7d482511f4e18040508ef50bda08ac73781b30cf22e0a115cfa904a23e9c0508ef50bda1ca43d5860100123ab401a879f0d3a1a8434f822b008602049ed80270ea604147678f270532172427395e2853338545bb862b1c3108ae0508ef500123ab43cf87210e521eac74782990a72155c07984e10b3e581c767822b0b86586c0b982331e250a660048ead2c0e028477a8fa91d1e07b41288fa70bda1ca43d586010f3e1a7434f8ecf1e4e08ac5ff85c30b9213cc267422b81420024756834f0429028639487ab04a218047d480091d5a1e7c39081070f4a028473795c10106011402488c12a7e067c7678557269a3c9c9d88a8c8143002475687a51d1e036c1288fa71f520a6407b80f91e263d640f0867b037e39f442693c7273a2204050822b02c23dc214cc0091d5a0a640b984f30e521c6412880950a6e1e9474780db00f63e9c7d487210aee14e42ab85bb1d9e07cc05d93c71102135411d8f1289ab19ec0df815504550a661288fa71f520024756879f0f563e94361867725f2581c78985c3037e2de2128c2511f520024756829909aa1a0478944d582e621f214cc2511f5219f47d242519f520a647d286c300123ab43cf87ab0f5a09442f5971510de39bc3d28e8f09aa01c412a47a580863c92361c59f0b421a9e2708fa289ab3ea434e869f0d4e15bc6e984d50a7a3e8a353c0b11f52002475680350e421ca429c855709ce1384aee86d11e26078473e89190ce1138634e869f306d1306638809b1b4d094614c8fa51f520024756879f0f561a6c35096070c82138476782710b861d4c737803d1e4e05642eb8a8f16f238746388907012e4d94148825104ce3caa14cc0091d5a1e7c3d587ad02e6595cb8a829910fa3c4a14cc0091d5a1384737817309e617a42cf96571dea1304070950f05311386298863e8983069431f85311cdd12fe0808f27025d0d3e0b780ef04750a7e0aa8299ac0e3b3a091c0091d5a00d40ee81e11d9e3a3c022961c823b1a8434f80332811027604e8f58801300247b88ebd1eb2002404ec4871ee101f603e80e3013903ee2448f70817b0a8c1508f30809709b44c1400980123d64025834e81671ce4ac340a181e603b47378e8f017a01ec04e404b853203dc0ba879f0e420282004c2990f3e1c8407c800900963c4c0ba80a1ad66251a025c299036e06ec737886f1f4d002614c81190f5a1a6c35080091cde516c2e7839480131e1407c879f00123c4c0ba81230fc500260258009273a0284747807b013a0b6407c82b330a23cac1b2830f0f0a3eac14f84bf1eb600b4390872b02b6047407e8ecf09c220f49b2884f10ce0cbc77180b3068d028602587851f560a640048f5b008602840448f2b053e1304789815b2a46047416c80fb01fa4c8c7678065257e082c27081471b020c3c1cc8ec31e7913060ba82012475012e07c829900123d6c3cf87ab0096038406d811d1e263a3c07d80fd02ea08040448ecf270e03440a486930a9e16fa1dac32b2c7d0a661da8f1300124e7477a82991cde06ac2608f5902ea03fc7ad87210e520474025815f02a659f4b048fa51d9e145416c84f30d2652ac2dd8557273e) (ReplayFast.packedGroup 6 0x434a4bcc065001e051c0318035006e4a64118800d044e033c20d92bf00ce01a44c0898512f2263c21780b7215a425483c83f103a242224ced00721ca3c0c4ce81c50d9e06642fd91b0935341b487b831721fd264e4c983a7044e00d4019803715a628244f08a5b13c626a494c841b13da26b43a082bb0696026cb8d8e611cca226cbcd8a6f139a1f1cacb49cd9326278452d89a9006a00dc94c841b13da26b404d822714120d2c4f1806500c600cc4e682310442401a4d4c993148a278c019803713521014203827513d926a64c983a715a629144f38a1f13ca089c5048319135127964c9822714120d2c4f289ec93d71e8c9af49e793260e9c87e8ad293c7278c4f2c7490025278e11392be891b0aec206969b091a442a4f0c7470027264c00949df8afe17d24d4d4491591264eabe8992934b109cbd449a1836e068c7fa431985860c624cec035006646b24c9c3a7150e0e9c55c49898aba29ca417c26d26211d363f995a4874f26744f383a70ea61d321d3c3a713ce26741138745100e20bc4ea89e52b421d842b2863713d6277c4f089e30f76198ca0a482f8ea626721d3c9e7133a591c407822700660b6495f874d074e281c4d2834b13111d36113899d104e1d1440395a10c1620bc5298aaf1dea15743dd8a7b153a1d34535482f8c162674a1e89a10aca293c52c857d24c629321d3c99d044e0194031806700d24dac20283a713260d2c4c0882f13fd264e11382d9257e00cc01b803923d2264c80d43a7933a1d1440389e713520e9a4f3c99d044e3af44fb49a9844e2674413834b1406159431b89ff13f628043318a40874f089c16c92bf133a203c03280630066019c03483a71302262604d959f1096119481643a7933a4dac202822705b21d14ad089e71352567c42587bb13120e9c4c249e785761d844ce87450e761a5c11382d9257e1fdc3f88033001a004401c971b0136226c817902d1cc64ce435284f9206e1de439983ef05ad2676412822714121d8421b80130e8e1d2452d89ed135a5c6c44d86e5133a24ea4eec44305865d124ecc6192ed1268631d863714a1264e254809b13252676134805910962b241368a1e91df148c73f48598eca5e7a3f6c6170f6a1cf498089228e9b15f4bb047038f461d143798ec30fc91afe01b80390e9a1afa142c2cf089e0a12207c43f081e3c02113cac5104a089c56087ed00261d1c5168a5b095227b40318033007226b431784130136410c82a84230c8a0db4bb592db139a4b4c110900e844f2b144138a2d101e591c1138ef5287a1d4454e8aab100e15f43f6855d0c1627945348a6b0ebe13fc9df88332cf2566c51a4227ac8e2b144138a2d0fda1d144038809080a089c52b8a5313ba1a5c3db863714a215f44258a110f7e567c42c8a26844f212c3a28809080a201c30587ed2c8e2b144138a2d101e01940318035006600e438186370476268450c8aab13ca026c21984a90e723f6c807959f044e3b44adb8a3528fa0afcabc47038e8a201c5628827104a1c0c50a88ef0c7d216615f885891df1f2c3a28809080a1fb4b238a2d158a23bc370959f133a25f44f389e313ae27643db87bf08660da4b37499d945a2b1450e8a171542267451993772f3a5f0a50eca2d158a287475189a5147210cc92b4a1d8e824ddcb68892501364a944c288c3131128563a288070c1628b45628a1515222a2c3df84330afa5d842b28a648e071d143f69647145a15ec3818a1713c62a8434b87b72dba566c5194703958a1ef43a288070c161fb4b238a2d0cbe13f4491891311ca1c0c4c289d7143a1c363a093668e0728b4491891726fe244c47284fd0e8a20242028ac508665054386870326ea298c52089e694c71d14403860b2c8e28b4acd898926ce28e2516cac5150639f453f87ed13c21cec34b8ac50fe21d144038809080a209c53d943d14c618dc527899314f23ba45164f2584d20162560c0390e5a2b024f3c0390e5a279a789c7c90de61f8a531cac50ebe15945314f0780b227aa516ca2d1e0e49024f3c7ed13cd3c3e3df88589deb1d4401980391de93c1e20e8a2c9deb141431c85368a3f18bc28f4ee9857e5692773c06500c600e403380692d061cb49d14ee3a1de404c0d591669dc307b40f291389db342940f490769dab4584a6d912e9da3089411089a0958b501c5624ecfab7a17c2765d0f12dfa45a2764c6312de53b0e1be88089d5f1d541834ac5950e3b0c55cc9b10ea627c4b238ac51096288cacf87451492201c461860b118e147c52f863b27ee157455c8aa714e6192c7574ec3950e2b4c3da8e7d158a61540098737082a1d1c52f862d1006258428f89b09d7b10749204eaf8afa230c46488330be2060c4d84ead9fae43a40d290d69d5705848824ea589764c12751ca1d2c8e287a747c73f1dd139f601c872c94d339f454e865714d13a163db93fa9cfb19343318a6a9cf710742514e6f8fb20dac9b14a83904a2a0a733d2b724f62564a594c95808e010c3988725068d1b56069801f003a022c04686d52dda133a565c18906f656a2547c02b007657a2546c439085632aa4fec7d325d1216e4128b488d5f191c357864086071804063c85b018e0c0a4ccc7ab0e5218024c1c56d2bfd251e3cf872110320d34004849f1d562054af78fb4846705bc11945678d3a1a7c2b34897912e04b21dac0eb0769)))) (q (q (ReplayFast.packedGroup 6 0x406436f87e50fc63cae2798179006d3c9e0c194649e0725c446483e70f323c0a2d5c7c910b21bcc25b87e30b9616aa783c7592f5d3c0e76783e90f2660ea780d6c72cb13b1630b84ff001e59643848ec49deb20a47294ee9854a5b92773c8291be51bd6949967284ff09fc37a976693b70ad415389da9da31d0445088e501364aba761c7f330553af63e387e69d47020c0cb4e9588665d82749c0330df23a52744c741299939f621997d49ccb08b411780769cc71b843624a4188922902730c7cb2b2120ee3cc83ea819705ac10380ca80fb038c14a8e8900f9133e146828f00ea0094267428990760944719400d801a0a22064c00d01913956006925287f700341fd45d9801a1762514c00d145135ce006931697870034b874137801a04da58ec00d2ba12b4e006953a839b00340e64143801a050a4bac00d12e92b36006949e95930034bf24ac5801a59ea1bbc00d06ed2b0600692a695730034bb94aaf801a5b7a555c00d26b52a9e006927095430034ad54a9d801a4cc2548c00d2ab9160600685808da300343684a8b801a47c2376c00d0dd92656006899484b3003412c4a87801a568a365c00d0d952a0e006933a950300349964a7f801a4a7253dc00d293529e600694fa94e700349ef4a6f801a4f72535c00d264d0f5e00683d694d300347494945801a2512532c00d2595298e00692728a1300342844a5f801a4cba52dc00d265529660068f7294af003496f4a53801a4b42013c00d004d01de006807694a31ff43fd819a949f1d8408d4a4da5f203dcabe8203149a5314233823928e5293610192d307e208d411885e70fce52d45404a498f461f9a522c05d046129061368a2694731d9cb904a358f664db2519c7f92f0928b600687a906f60de4164949e944f4c4499297d494471eac3d087a7268d287e00684f3270123fe32a88fe937b26f49d7440f8e7e103a50ec36d27c1286632e93f287db1ef41f64a178cea395208dc7bd0235272e3da89ca8dd35bfcc06408f811e1ba250ac7a7130128463fe946284a3184c1284671901e19c2506c4331ae5232e3b088ca935b1edc58e450d81da26b2032c50d00c9282607791ca940f1a7ca54432f81b60cba501c17102e61faa500c4132af10c6e3f9831a91ef1edc47b470f8fe61c3a4ffc7b524f527ee15295de846f1f5c11b41038fe6040a4fcc7f12d2111beb71846e93ef109cbee400583e6054c07e85a9000a57e24f8d6a1081610545d049ed88ee11c48da43c387960f0c088956093cf0034ba5933c93cb074c84149e38faa1b7a2e2c049008a160c3e585c490af0124022858310ad27860ef81db2109275e91291db090a48e24ead3ed09ce4e4a4e8c9232b124dda374c00d05a61ba24e6d6370ce526f6006876b25861f2437995c312ea47724dcc173130226d63e585e891a7108c1f98392915f1d1c42c80590d3a067480c856b063e475cad74771a6de0354068857701161dac3b844bd8a7219c4bac864b181d02ee00688ae800b214446980bb000a12f24d8c0fd29fd20e601580db107126b62a780d0933b1f343f449278d8a249c29f4993801a1e843f185d3056e51424c7c6690cde2ffa4c4d5a72cc92616016802b1fa126060b9965092fb0f541b994c50726106c8ee497981ee0d124abc315062647fa49ed0b1214e0c4485d49319262392c3148b9c9263189c3198b92909700343d4938b26b9101e15f84072e7d1afe00f8023033d04ce0768132874f037c0718fc8844f305c5e1843f17a1033e0b592f481970ec497a4069841a5a32033c159025d019616880cb0125018e20e92988073113c3b582cf067d00d60068034806f003407c80358d9626543f240338e861be435c4013afba4e24b304011801a01147ae400f8f6a185c9809620801b55f41d38227141a00344f8834b001d00364c980110e7a0e9c1138a0d001a2924214840b05860194031803900ce01a4a3593a30f6626c4319937906d2212c5114011874e264c52f856d1279003e4258993001a0e9c524840b044e28340088067050e288c18c8059159900364c987ef074e089c0328063006a00dc03380692532101420d800f141a27c44d8873f05760034553861f0026297c35f93a30d2e1ecc40189612dea2622009c035006e4a641d3800f1362264c0068aa7083627c41138a0d080a5c6c45089611dcd00364c98035006e4a6420d83a7001e27c44d88227141a003452f971b11422584a308a86801b15741d3800f132629cc006801314be5c4449e4013874e089c0078a0d0ec600d401b9299083627c415d834b13261cfc4d892bf0fde00ccb8d809b09f6563a006c3a7001e29cc0068063044e034c5068035006e4a6420d89f1069626c495f806513a208c411080b72129003e3e38957283625e401a80372532106c113806500c6019c034800f13020d2c4be400f806a00dc94c841b12f22614032800f028e018c118800d044e033c0198221131e27549a7801307e21d1c9f1893113f20794a5e498f92f200d401b929908362614110806300ca08c4033822700220a1c019834b1e0e275c136934f200a438c1f881ab22b1261611389b9069626d24bcc7c728364c6c0318065006a00dc94c8231044e106c95f8033001e00344bc899d044e00d401b929908364afc0198221137226f421789851fa640b41f889a0930b06dc0d290ff07e2) (q (ReplayFast.packedGroup 6 0x230c1be8b8f171a231c46287e512521b845b7836726ee1edc5a9948527ee15f45c14143880e4fdc3d1936b06fa1f94370957d06d61aac9b58405104200cc3a28441087a0dbc1b887ad06ce1ea425783e511860ae44bf814315fa2bea257c8c71252209c5cb8b5b26ee2dd2203c4070e062084220836b095e15042c886ab904e2cd22c8c591104e2e6a2c8c0330b22209c58545918e8a1fd415f88c3118e209c5cb873b2e462da42ae93f88a83209c5c544af8e0611041b587a3095e2ba45958b8716224c6c3668b7716c220d458c44afa6d6101441080330e0611043fa843d06d60d9c2578af716622cbc15f873b26360f945949723118d12be9b58405088210f43d18367095e4dfc1f288c32aea1b3456c44af8f464dac1be87e50dc2560c3058405104200cc38184410fea245c2578aed15b22bbc39d82bf1186231cb918ae327de2b9ca00855d15c112be49a89170fea2c4498d86cd2aea4dd44638541306212bc580454196ca150458944af89fe60c45bd8d5d162d101e0e782350e060dac1b787a326d60df43f284af0dc2073c1b887e727a6560c3058385080a20840198745044a110421e87ad06ce1ea4355859127ee23fc56d83e5080e0ae44bf814315fb2bfc56685d515f92b6e46388ed15b62dc44138b7516224ba45b5895d16b92b6e463892926ee209cabe8b9691ff2c9c5a68b5716aa1edc34c88ff169e209c5888b5a8d57061435588c907cd1aae3278833294e209cabe8b748b231fd45958b6d16062e145c388c30f6e231c462948512521aac2c890e321920e8487349eb8c9a2dda410c38326d511061b684411682209cabe8b4888830db422089eb169111061b68441168e50f459b836b164a1e8c1b387f10f7e1d14404880716760df41c1860b0c6e1f9c0198b3f0b962d0c2be88f688830db44f5885a887b11041b6843d06d62c943d1842f08662c843668b48888310f41b587a30882109c21486cd16191106213836b085a2cd221ec36b248211044108445087a2cd2410caf3087e2b72220c36b2482110421287a31041110656d8441087a2c3256dcadb08762b72920c42506d60db43d18adf164a111c2258b21169220863ba8820a473067ca1f8026a44b15fca1198308a8b12ec2a24f2d8f923cb2905c69523e305d407b80ba90971eb44254e5580863952002c0db000947be0af816302ca439a2a9c2e505ee154a8f5c327117147a60bb85e89dc3074c77051db8dc23a128ebc57b1d09227e3de866d113d45663178e84a27f18dca05510f8af61f14a47479b8eee1e6a882c63716f143fe5c7943d16ad3fee86c9161036e3fea87bd1cf2222068c8bf424984920a2a860cc33025631c2094c12911a207440ec9090a1633c545ec50ad8352068c88e4fa5901e41e47d250a7a50e48427d2cfa518f142265bc865f170541e683c864d0ca631ba83ccc810c9231da68fc7bf0f761ef468f506d8876110c68150478d3234da821c1ab034a43aa81bc0eb00ed40ae9b9819ea037401457597c717a140168028b41030235ba802c17f030a2e0a600cf731802305c71186611c693ede7db90611fc606bc8004fb79f6e46240e290de9f6f06ac0d9911c9f6b1eeca0f4fad82fe196495d4fab808e0aac03b479b819a509225fc57b0f3612fa478c7b711e2451a639c67518e53ea640593f10c7d3e9e0e181bd21e53e9632f8c709f471c7438b93c098033004bb78c069803199c6004fa1a5465f5a7c8d63d0cce19bc5b04f698cbe198c5af4c29985240348e081c321d530a661481b91ed13dc6823910f036e471a113c227088a3dc24d6c4a91226244447288f32d82070c4d64f8197162cfc21f8b2a9eff20cca534f7d8b463d1a3a6c40d0e993dc67b88d2e9ee73dcc32d86550c9e386a7b9cf73181e19246024f738ca619345ff4f71887a35fa7b6c7cb2eaa1f8a1cdc71f0e2e0e6a7b5d62d050d3c0e0c1902a991b195c5214c8b8d0219f48e64c838cb219546eb4c7b95622fcc60b865118092ac6558865b0cae194c5f54123a762048a639c6710c9a196c5f64c69aca659540cf4c5da25207648494c5180ea01c42f446a5a4aa497c35291ee942f1d7c40b97d51e0e1efc68f41238246285c71a474d857e1d043a64897866a4dbc399483ba50a4ccc0c188970be21c4c41d44ab86da10742554c4194521faa61ac5fd033130a6bef91089787284c8ee86c897570dbc13349e9aafa323441289e9191528ce2c18a32960f0f543f247078f6a1c1a4f4d36b028610746204143975631ecabe8c8d13d2320ca1e8c5118d2050c5834babab0618dc64189e9aafa209c64649158a1e2f0a0a1c61903061024216891518e615f44f491472d9a004c48b8833185230d49bf8f0327aa198c5d5814318b90dee1bd818907f93da687581bd1fb10ac615882b707253d9e71a8f5f905238fa7aed4b51a5d3d66329864d1c313d5616297f4827f03cc1758087810e04fa7a6c02b01c64d927a5c15909b616942eb4f4782b2175c480806693a31004a9b87ad06f62b3244bc613227d1d3e33385f08d732744a219432800f1d3c35c400386d60e3a000c295000e213c05c80010006225a4a0c45928ed16ce2bf894109760e942d94f438812442a79fc2172a1a085279ec44329b93ce627e861d0bdd3cce156838e9e631f2437887e4908b139c2a788449e5f23b42a14f2d8de6) (ReplayFast.packedGroup 6 0x18545a9533187e20f54232532fa7b60bb49ec5185ac0e085288bc0e9047543c688b91850356415a7d5cfab067d1bd685190f1226e405437a89509653116c1b58b290d91133e36984cea1931ff4a504fe59fca0714864460d8c1a38fa996cfc1038a41a2995d00d05b6464a994d32926562da43268b60a657192c32b8b8aa6532e4c5b18663170544ee1cf839d2275408e1899022a04340b418b9020a5a35b849e68604a53b3d6471f518f8e6209342845157a2ae2f943178bfa8903120496886310c3e371a7d2cfa520f23222872d1c723c6071c8794eab9d56463c14e91a692ab43944aa517da2fa3da45b0866916ed45f65c08b8b0cba2da2874c75327b5435e6dc8dad0cbe369a844cefb077e4cacaa74af78376068c77c43bfa6520efc0d481bf20010efe8b581b3202d0d6610c83bf04290d5e1ac835700ed27ae4f58b9315ee2e024f5d08915ee27aa868d0d121ae45ac0e09188a1af069c0da91e2a1a3471c8be81a9249d3a068748e8121a243c40d390dca1a3435c0da90d09d0343a474081b9253943a699690e921ae4432996ce81238a068c8bd415582c205548a150ada65a42b48b581af21e542b685681bb21bd4cb68c4911d0346478a77dcefb1e3d4cae7908fbb03523bf2994d061231206948f14eef9dde069c0e08ef89ddf3e2c0d48eee851f4ebc147836f071d4c9e7c481a71ded4c961fb84669fa3221c7eb49559fba06fc88b47038e0625547e88ff3038a43427e8c1b3035e3f42130c1b7037639d2003c261000d4c8e8388fc903564242962d323258a075c0ee9126a64745a489b81e923c54c5e0769430a60b05fc0c08d74a603041ca7052ff8a6e1cc41268a5aa5bf13dc2f452db88460bec1c952d18902373430c8dde89032d745b3861716c111f6240847ca4bf225c96a44958fc20e1c92f895684e75e0424a8272965f15f4767427384e61f9258bcb17165d49c627e800ea35b60848d690b703ba49028d6d1ad03c207740dd9064a35b5a240e2968aa2af18cc3188bdc88fb11f49eb4fcfa2ae06940d18fd49d03071c86b81af22bd2be6b538af9082a2d1a4d0c9a1235911e623c8e8092ab255438181a9037e3f3a58bc0e5162d494e0d581af035a411283fc755061111f6241847d234d3b6619592fe9d973fe492991c481e303c401a49e584a21c0a486c90d1db2074c0e8907e817b0bd4b27409d813a2fec05e8bdc813b02745f0809d0c2e2f924abc7b1127b0df43f248d181d600d2381c7031d9504a6938812913ca2342144c957127a0a2491052cbae06108a904c47709124822962d18903a2455286bc1bb038206a486b52bfa26e07c485152bb80422d0a92bd531265100060ab80009ff3495c7fc9045034a45ea95bc1b503923fca92bc1a70382495a880d3cd0c11434e96182490725311620b84131889431e8639101037e06ec7e949a1a1a626840d28fd2a19f433c8385101a06606dc8804bab87222eac1cb51f387e2108a144c31723e5094612882890c66187c6d652af858e2b4a953c2c714b14a760d69168a5332a2c1c85293820a5f32946c06100ba17a293dc391072e1eb408f400187420002939c36f072549c60949126a4c717ec320525f89de125435a50e182da2c32410c47324610bde17b90e08e07255486e81a51fc11aae41086ab0e065cc486850d39342434a8abcff7036e435274dc409082e2f5a72bd1571cb63a6c72b81a31cb13fe60df81a91ff1495e0de8ffea4a740540d89168a4833fbc0db90cca46b0ab457651f79e363c2c0da8edc92af255c49e50e5836e06ec82b50c7a362431c8725197871a0c1a891c22104522722185c7190e560c2a17cc2e705f21cca7ebcfd72246465c7e881c921e13f5e7eb81bd037207047f04fd7ad2606ec0df8fd6a32f071c91a9014a247402c91a90e8a1c70ba4a3750cf836e06ec7e450c7838a401a84ac2bf2a59423634b86991c9d0bfe5068bbd085a2f1a08fc2ff023d137638e96ee800b1374002506b805a00c40158fdaa06f46ac8d981f522553b8600f96a28b330e7c1d291f68b2316642c84ed9a11a07648914ed583c241d22c8ced50b22421c0f8911e9d5b07440ed81dd23013aae14d82a1232135ee02382a700ed2e1601d908296af47bc7554aed808640da137c04700ed08fe11f826e8b3316442cc81df03b641d24fec10115d9270e22e89c313fa10f25aac3a1079d2cbe597909501b6401a593c517164d2c1e3e68b069687099c1c94b31855a0acc1c94b2f81c203747e24b29878e4774378825c890312049eb4b27a0ce43440ec90c6963309249618394962f037c0718fc0962707840ec90ce961b04340a54afd86220c548354afb841a4d4257bc6530c922e2a576c39f013d2b8e3d3879d02d205dc2e14adb8c9e35ea56cc18316692a566bb84271a510efe1df8936929b0b6c8cb40cb840e032c3fe87f908cd24d609b84f7288d23fe19382a7050d208635581bd12991c0e0d681b11fa11aae54a8eac8b3344848b081d9211516462c881eb03aa079c83b45919daa074c0e8907c80030c4c0004517895e3b840e881d7210912be2578ee11db112be843911f03e645aa220d2ad1e6d10f610494e6880f0f54a1643e58b32145c0e28b4c800b14f400241438ea6050c3a2880710120df43d1868d0fcd050e41084410fea0dac3d18143165a2c149b587030066))) (q (ReplayFast.packedGroup 6 0xd9c202909518cd2486bb2972b10ae160c3a290190f96209c490842d14560d9c202836f122a0df454e8ac10fca05f424e86e107ce12dc463892926fa4ddc4a78e4094571f2cbb288572e561d1480c88271242160c6da842106ce10141b78c4f122a0df454e8ac1057e1f940be849d07d61b8425b8ed492430f8c2108d43168230fc1be8a9d013655cc81c8487205d18863e588f1092a4d8c3fb85832eca4f7c2f1885727ca1d1480c908d0c4238446d18dcf1c1a1d6c27d8739084235841b38405212a31b2310c8f10fee12542c197650f964d8c9ef8745203242342f1885727ca24843108e491b7239143ad84fb0e7210846bf8367080a42546444921ab06365c6f68739084235546cb8b6906ce182c2028c61153a0afc04d817d14020faa310c5e111e21fdc24a85832eca1f2c9b193df0e8a4064846972b0bc6215c9f288a90c421084490493d8ed60314a5649218eb61f2c9b1836710ae5d942c1840506de39bc48a837d153a2b043f2817d093a1b8425b9133057e0fac463937d2f5a1b143e18d028c4342346e08e4f0c421ce42ea88e10dc2458c73f876b19cd22a66a48d850baa1b8449e449591e21d1480c95830c16125445488271ab637f4703842d12425e2c6e449218f765f5c4b593331e062dba454c49511e21d1480c95830c161f2c3fb89810bc610144908a2b0c7e15745368b631bca37646a793b503061d642be842d0ed65afc65f88a908422ca462d94871a1528ae3a290192b06182c202863f0a2a28ac2168ad9153e38c49da876b19ae10842028c7916520d2c18c8d2495b315f4bb49761122e1e4c3dd937f07ce060c87f4a2b8e8a4064ac1860b1ade04242be87bb2ec210942198a2b19e52486413849591e2560c30584050b9612546b08e0b1c0618fc5ba883b0aba373a41dc2290c9620ec490868a892b23c43a287cb0fee26042f18495157a35fc71a8ad916474f846f44ad997265bc448b842116524dfc64488c31a5d125647887452032560c3e587f71302178c2e58ad90c7e15746f88b691bc235543f9857d08422ca4688836913ee2314a4287b7092a37b256cd5830c161d1431f9373084240642028b2915b22aa471e8c811a521d6c21388c3118e22b4a4393ed19b52b663259729122e4d649bf891f15b22c8c3b598270ae21a2c514822913652c8e59193a393ee326a56cd6d922162b629b9d5830c1635dc5a4864b2e5208a4761d359123e1a2a478c623308e23c247ac8251c1123c670988291c15188e2f187cb0c46160ca9f8915271a4d8c1be93a28c47178c2f085cb2582031c3118ec311ea209c47848f58c463b0c2f185e126e623d2761c55d11ea23de413942691eb37cc4148de88c47108c3a480c711ea209c311940a91eb108c855840511ea392c5c98d7f1c6a39140c184ff0e6e003a47ac0c70b963d7c325972926b2247c47a8829173923d6114868a91e3502c131c82504c50f8eb9a8d4284c736dc6be8ab51bce4ac472386990eb21eec1f18e430066098c2b4807687c715f43db84a90e7223c447b859b07c63b0c47a54278aba508e4128de6a83315a4514540b904a38ca311c6632ed220cc4b88825203235f4723842d1e0d1836311860ca81310a4c0053b79c7e39443db93b6a6e71f2c2028fa38ed215a49b987871f4601dc1ed87e4a6e74dcc56b8a28a7f736e439e880312be23cc2cd849f09521cb472253f3905234e29f8c3db00ed4ede2be93b72e514fb63b593b4a12b2a740be9094a7cb1d149f0449580661cb424a8272a747191c9d187e4a7c31da42b48a290f0d4f7e3e5978100654f760228214a7af5564a2753cd81364f1e3a08a00892b1f8424a949896531f2c0a283d5160e2ca4ab253b5b04e4e8e2b88a28a24b06748925387803a5efa9b9c6f90e021b8451493a30b2629828b2c59313d144ce6308c550baa27a2892c0330e5a0e0ca2650b792ea3612468c04311a10cb60bb938686430c841968732a13f1fdc3e585e32a4e00d400a819ea11f1f2c2f1938aa10342dc9b9915503b24312537c1ed213505060228141042229ba76ad3b5129d0926973824898bb122c90445178a2e427c89981e522c9145e28b908f03b2449228bc1d303a24202257c517095e31740ee8ed49d0f4f1c7908edf03da3a1a9e3d3c71dfa078474153c783a6075c74b4b2f830a2cba9e0d7b50c814ec652895270332065c1f99362a74f4f6c186821ca74b073c11a539f81d23cda326d12d0c994e7608694e0a7234e445b1866517054e46327865916c144b66398b930cce2e0a639c64f0cb62e2a25ec4bd2eb231cc5f94a2d8f5a28b21e1c7af07851c36317870ca0f741ec896428fa8f20a3a5abc15b16ad145e0be851687631fccb9140cb8762032a641c65b190523c630a88f09e5b1d1479649bd808e26f241cc03b1071263e331898e85270a4ca9c4e6182a6550a50ac5dd1cc11bf63d08a14800f1bf400345198b2a14629c5c4f3006d2a9e2278aa686371d8c18d49278eb6249a99bc42f266d2abe3fd8aaea70345348bf81e924b94de67dd8f1d03ae3be257bceb315ee3c72326cae915e619345755191a3220b6c804537383ba0784841536d83520694739536783ae4d760f0909095b75d646398adaa6b752fc97a4bbd885e10a45de534da712519a546c43515194d1e3fb87cb0bc64bd42db98288d7710ac35d533ba822) (q (ReplayFast.packedGroup 6 0x1f2c2f088d1268e423c25789d28427209c20f84210016107cac188b50bc61f2c2f088d10426160cbb2936310ae4494b95836f153a00d448a8e6f15820d7c2328f450939084e20f87cb0fee260400585e30bc2084c544803506be1a2a109c00b083e193cac188b50c16178c2f0840510760d741af807713e62aa415f909f0c7e26cc109855d030610947808a749077107c3e587f713021a2e59486718016560c45a85e30f96178446887450fee119410c877d2d61193e3e7908e8c47065c2c8462186ba0d7c03b441f904e107a264c2850845107e005882915ae423a142c36106c601da005d57d001509ce9da863e84930d2c18c41fba2e2483c24491b280171f2c202800b03f6160c13982850e8a4d8c29d901906ce09247058bf916de372470387bb2b961b3c6ad424983f61f2c2c186cf0f96002c0fd82850e8a14ec9b182730bc610142648249104e35845fe8dcf16ea333475c8fac850b09cc14288f51c150a1613988271052384a139c1fb0b061f2c36782850f96002c0fd82730e8a14ec9b183672032178c20284c9049218843118439083e08845a08b63171e2c6c3379801250e3c1a311c00b03f61f2c9b182850c4213245e8842d083e122c1be92088c431f2c2f182730e8a07ec9b1800b099209241428c171d722a3420f4285904e0a121dcc42d086e2eca124d0190ed61e1c3f087011caa0cf4bd883b904910a163e5800b03f609cc3a2853b0b061b3c142460d886a57222dad32b235514ee3fd8769250202449d84285801607ec13984c9080a17842f187450f964fdc1428eb926c6107c2158a8d1aaa1dacb3688a8899339bc233441f801607ec11a87cb26c646ac243837d236d0a1675c82352032274c60f82850ed61e1ca0c841e850b2f645dd84290509107e5f98be71cfe59b437085d518350a165ec8469177646ac24389a5236e0f545e3427383f6160c3e586cf0c45098e1608e5083f7002c2f1826304e60a14c2395830c7e15740fd88271bf907ee3a29019104e29f45fc8b6f1c0e37249da818104421eec3b581fb19910a16131841d0bc6002c1318273050a209ca0542858bc6002c1318273104e0d443338439050a20946f392b10aba391c6db87590f765052142c00b0bc6098c139882706a2031c21c88250afa0af4bb08d2d0f76391c142885919ba12dc264427384e62ff45448e0b1c06089432788291c26560c20f863f046a31b49da876b23660d2c6664273880a10741398f66894320a471a42738b9615f41398e4b182e1ed430b84951bd215749fd44958c2e1ed42be8665277e272c488873711e639142cd82c1893e1cb2139c5cb04e6193c1128495105237cc3b4855d058112563068ec32e5109ce4148c2084c7002c202827304c6611c3a29019104e356c6fe8bf9092a381a1a9c8251c01098e139800b0bc6101413187452b06182c1a984a1153e14ec9f08dd88a77301c0cd8671046a406c5c184a7844245aa250d0190afa128421c84a72ec214ec0c293d527121d3a29dc7cf27c2353a253c6670f261eec5978108894340645e889c9182610b43dd976127c22fba24ac7591f690d4e413827284c7209ca0587f10bc6178420285cb06a6509c453826286a70d444128d7d17aa4f521a8c825182909ce00584050b9609cc6b08e0b1c0620a470995830c16066c31f8b7510760d4a139c00b0bc609cc3a283510942125455e8b2289432aa49f08de0892b0d44ac1819b0c7e0d4e2ae8bf31aaa08d4c258f1516890d46202853906a235fc60b8e352eb210ac0c2857d09fe4b9415f875319110d460cd8745046a612c1a88d77181e3c5432c916a86a3192c8d9917108ea1f848e887870ed611a2139c00b080a172c13983511c9635fc60b8e350f6a185c2158e6686a33d7c41485cb1be630843b4855d0c9e0b066e194332cda3942139c4050a7209cc7258d7f182e38d4bac89cb08561c244ff42738c1a3d7c325972926b2247c4148c21044a1a2a005c4950ffa002c2c181910a76215c54093d68017125451d85e3001609ccc2395830c7e157466b87452032560c31f841f0fe2209c53e8f531bfa34546338e07276a13fc3b59337199109ce24a841d04e50af63df8e9484e7002c24a827311ee0af441287f1147634b46f38e331b6e4ac498c84fd1c8e337420d8c870e824cda139c00b092a28ec29c875f04e60af44128d2d212e38cc6db87bf0866505215ec827001509ce24a8621001628ec413940b0cc6031cbb4883312e220946968e4708663c1a005c4950016382c414841d1c25002e24a841d0016125451d92c104e6392c71a8de91a5e4ac498c855d1c92337c6dc84fd0e7a4cdc62142738016178c3e585e1080a09cc7d18ee684e71574773400b892a107424a92c1001638d427f841b147634bc72587cb080a3224367836d0e7e16d4007885902fa3924ad488f08017125420d84950ffa1f2c4c08a3b0d9e16dc2da88591dea002c019872d070e09ca081c21b07e20852005c75b10b2190406385cb211a4fcc3e18829258238fc56a8ad1192639449db97290c9613fc39d87b70942129c4899155223a48a448e810302a60d4c1a882bd0582002a478d33719bd18863a39018892b178c3e588f10fee12542c1936310ae4f949ef8621124228ac66bc8271b9128ae3e593632eca215c3a290190ebe209c7038d9d0d3213ec2108f531ab6) (ReplayFast.packedGroup 6 0x2adc4f18bd519a1335e16686e299a338847258c451bce38242ae977e988b321c21697d512d64a1446194b51a592ade4f18213156e2f56412883e956f09ac5ea8ad3058e27fc55b89e31c42392c6f3842d213a2e4492297d5238e25ac0d492852db251f466e845b1a592f564f18bd506a2305a5eacab713c62f544128c450aba061a5eacab713c638845ea8e4a93b72adc4f1826b0e92310c4ed8825188b388c75c8de9182e19ac8e34c439c42392c60a8bd58cda206c8e34ab7af12278e4f18ab6968b0f749f84af995f25a9c6224b2f87ba0f6c56a4b29adf20e3a591d2c304860cf416b4afd94521f8a576c70107b61faa56ac5710ad601da568c073300d2aee12182ad11a92ade55b867d0d02477a556c2c7004d28b608397a093c719e44f149ff8ff64d824edc7fb0a165b843b48601022a5e824e8c25b254109ae063826b155a276c4ff924d13a2493c86b924f1f4a2424b6789ea93a3493c3a482c90ffa300409195b9261228b44e8945d15f611fc8a293af0b4647e402c8d1d1c3e09b466849ff93b65dc455680c704d62aec09189fe95770b243fe87490ac615a43b4931306120a143c28a031fae27ac4ffc48323c5276e06389db155a031c13589ff156f49ac34491e293ff27fc0918f730ffa27ac20c90792d0a0b243a4818908fe096c5664aad818e157409191e30906493a54fc24f00652a662ae812294ab1ef44888833270a25c42d58f071c8d279e27f890f921e5f5a4f1c6830d0e4782135c26b13c6279c4ed49ff9eb227fc7164a2b904e38fa4f3c8272669278e4f1826b13ce209c6c549e784d6279c13589e30812209c5ce49ff8c924a724f3c6830d0e470a4f1c82904d5276e926868923890fb6379970484d723c41f6826b1c4238cc725865f249d09ae13589cb904a35fa135c8f107da49348e2816308ee20942458489296a490c7118abb156e48649158d2f08ca0acc1ad94f306be0c941ee96f3216a01648fc807701ba392413584d727550fb67698e211afa38cc725842d296a34b41b483ec8427084c6bf43ed87da060c5c848f791ee187c5c948f19396120c47891e2939720046be892188122e42478c8f108164bca47bc8251c6923c6a808d7e91a342940f8913891532fcc9908bae90431d249a4477199d24eb46c546f5a302444c0d5904e8d53608418690ac8ce303b429181cb01a5193e78e81a51ce9185e92091368bab433c851453ba04e43ec0db91a0899344448bf81ab209912566dc809b19110d861b090f3202e06ac8b5447988f20c4418a8fc288f3408c7e3446f95fa43e4189906e86c30d8486f81a51fc50d860db81a32001073623781cd23790c6e076877083b74554b7b9188839b11bc410970083430b14ae1876b1f5505060a081db03b242ea0a0d14d03be420a078c7690aad00d601a91b101c6405201ac0e501c240ca005c7cb00161eaca9f8034817b005c00a8043008a066472b847912f500de53e8aad0952295201ac035001608ac0058035006e03c411a875300121c843d6869b0e321a842f1863902821f84380958b017a39541c982552c0e11e4ba68bf88283423c3c340f18e522a0c93f4037806a002c11585e100161c842f187cb0c7e00dc9da403580161eac3e5953f0bc2002c2f187cb063600d494589e709921c8438c81cd1cfe1f843548fae806b00d4063831b001608d478d881b104a55f41a64035818e0c6c0d085e100161cac3d685e30f96167c1b0957f099200d40788f1b0bb2100c06c81411dee3b5c9b6950e86c3031c39087190f0e21b43f08f60865b1f847d7431b8c8e002c2f085e30f96073601b87210e321e1c2b8951e8343002c05ec72126863b1a005c0bd00161f2c9b1837d1e4502f60d0841d017900a601491d0817b068405e800b0692178c3e585e106c20cb46fe8a7d1ea62fe41428c6711ea382c40e81cd15464fbc2128e051992372434b82bb06350cb605e832d156a55f47a0432d801617842f182852afa172c05e8361092a209400580bd06c2172c24a832d26f61904063881b23c512562028c171c6a392c24a8c890afa185c3da8de92826257c479859b093e1cb472284a90aba36e21b0c5d50341084e4128d7c834302f400585e30f961784202935f0426066c19681a1050a108c3a29583268e4fe4468853b0c1612bc28a855d17a22fe45f78c07182e10b456c42138f964d7c00585e30bc255fc10984230fee26043a288d1165219c43b5835d06be5ac49ee807684270d841b1828515da5954b2980451d2106860228043002a005c4e481a1095d02f6109841d04261f2c05e85830d9d02f6abe800b0426193c47880c70c821f2c2f185e1065a23dc2ae80bd0a721ff43e589810bc617842cf88d111521bd48478681153225ea48fc8272cb523c6063864104261f2c327800b0bc6178419688f111ef2344454908091e3031c32084bd23c620a440d48b5844a10e48e848a98ffa178c2db935a907720945fd468ba18a074c8c4464f842617563fe800b0f962604abf85e30f961784367836d166216dc57681028a77178c3e589db0eca278c50f4213aafa084a20fc1831e01084e109800b083e560c45a85e30f96178446887450fee2604327936327ee14ec1c191250d924d1c1be837108ce1f94370877b2f4216444138bfd17ce306c2ea8bf28c9f209c20f95830426066c00588b50bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf41b342f98c8e1abc3d586fd0efa14143fd92d7150e0be421194550d550be617282f90d5527b63fd824b08822a0c4f6936b2b061d149fb85fd112a1da42b182f70bd25a5c5c6c16d06425e625a9d63704352a4e23295ba93db595c54192ad251a1fec125844113da2a4c7eb8fd105ce3344ad74a9395a6064421189d7070e1b241ad8c1526624384add49ed8c8e15740c887fb1506182c2fd976d16a605e432392ad08822a4c4f68b8d238e12249164b8d827237944128e231c165bcc77a8d2e96a731449468a1f0495275e211836f04b60e4a125c4410496275c27985e902da05e410a8b5313d607ea5a9c4f30bd205cc5a9863f0aba048c8114b53a15a1c0c812812293af092c22085cb09e617a40b68179042e085481489d72b064fdc3f2860b0dc21be47d38b7916de2d4c8eb8b8c9f4f110412584f30bd205b410a821713ae4fdc814817302f23e9a4ebc4f30bd205e47da89d703f65b847024fb589e617a40b992ad1f6a0d9a814c7a10fb6513c3044367a67a0d9a7dac4f30bd205cc0bc816d0d5e191c3d787ab0b121574b348fb506c24f6cbb1921a9f6b04e423e8fb5134240a49f18825090e388c2d491b89f6b530c96d49d796f21abc32385890aba3814b348b63211e275a18bc7ab0f3e0c5a7d3d42f0bd205b410a96651dab2684814848707d7439c80481ab22b90d9e3818cd10c09092e220824b06ce560c279863f0bd215740bc907886cf2524b2b92ad09e617a40bc83670aba41e21b3c0c70c8254f4863848b090e46f2125c5cb04962e4c5bc8b6f0af620945c895830e8a4fdc3058b53112a1da4b36878723b62e32125ca83031e062c0c887fb02fa4a342e58fa726d6560c3a293f72032101430585fb0bfa22543b4966d0f0e1ccc25a86e12ab20ae41258367247212dc76a87531f6a15ec6d384c11aca31c49e383ea9f6b425c3fa83eb118e23149be8e41129e3ed43db8e449c833214720851f1b69425e6bc91591a853b567058d5b1c0e3b541f54fa788824a3495696571f4e1574541819109e617a40bc847d08462a4c85587af0bf61624b2592db20012a4e0c781910ff6108cbb18ef501a62a4a7d3c1910c8e54f45698fd708461d24163971e9ee33e9c7b85095890e47ea847c859210b12ec5c7494992922e4283cc12303f52a4e870846504352a0e1a68a93150540962ae9664a04714c41b050018a0a58aa7d3cfa7202e06e47f14fc389e617a27d1c123077d37966b28fa31afd0de61698379049903ae04480eb041637940694fb58d324f24b5587bb1c453e863de8fa12d790c5e3d68a832e29037e85e92332446453c900800181be000218ac315062e47d27d8c72109c2155a061d2fb01853ebe091924e9f5b0e447d5c7a30fc93e8e3348d4e9f0f1e843f24f73a2f244240d590409ecf337c2148d7e9ecb38d40c18d7e99a31fec38e87250a0a597a0e8ccd103a247427afcec722c207d488f4bbd85ee1e0c190836497632ef45d9842717613d7615782449dc351cc77092989eb33d647a281e721092176276885c939b4dbc3c189cc9eb307ac7a24cd183a233427a2d0bd230207948a74f23a31245540f393809e071bccc2e4ef58f9a55da773c7cd0fcd1b9e19084688a1b143400f86e683ab3b9c0ea94ba9dcf46040ef909283a30744756912903c64482769c7dd0f613b1e0f481ef225d07460ea81d1229d3b0e3fd850b254e208274acb1320e5076685e914f03b24742748cde71a5a33745208e469c0b38145c94e7f9bee382c32f8dfc9ccf168426d85d69c0b2de43348b629bcb0c9c1224dd99562388c60b866b1bd105060a092bf2e7123de47b8e4a8897402c0d9915e844f089c6bf8bd1089633ca498c9311b71061e0c38db72efa382208fc11f1ae703cc6b9890881bb03748d790a1237644d4000919e9ae751541e04cd1a2d6079c89c4c438f3a1ea41e24ab7a1ca06e488e480b956e202a56ecb21188611342248adc98872cd42238af297ab03cca9e40e5a0763fb41d0902481bb2f5407280dd215d2f568d780df21412ade55b867f0cee473a55bd2590cf64732557d8653006384a4cccf6505ae092c1c748d58ed62aba296d2c70a5a007446a48f19b9a332c6fc8d171482383a0c9c999156e064c3d68719101a1cac0638f8911e210042ec8c011f7126664cc819297a71a247d84ab79d8e064a531c7bd0f7e347251fd243037e47024edc19114c524862158cf69017474492d868524b909ae1b583d529621f34bd24213979a2f4c2548bc88327202c13589e30426298c0c989212ee206444ed8cd12389276e13589e30426298c0c98bd5124125264128b9292435dc40c88c42832709ac1098a63032606543a49531004e0de4ad98d7328a6096ca4e89492add084e4f18213156e278c49095051f0e276c1358a3f1c46392c6448dd91bd2379490b872d1c8a382c3d9857b2dba3d726eccb932dc215a42ae830d188b12548224a3f904a10b4921924d1c4228fcb70924f041a168c8a24a3f9c4231146f3492193c6084c13589db182a2adc4f189211bb220947118de91bca485c924872d1c8a28d44ac92a51c1612a46dc976309ce337c9c98a3f2db13796925885927793766725909d249d30563fd850b255e20824edcab713c6276ca8291c5182a33464128eb8982b54147108e4b182a19b492749218816248255bc9e30426) (q (ReplayFast.packedGroup 6 0x24c46dc817d2ae61634b3083f1122e413443b847724ed20467258c89083236e439e87ef12620644bf78de909f60db4bb58cdf05765c6c3b1889b11424ce44b094a28d8b0d9c55e813904961b14321968528ae106c10181928d8b0644b4244e1891621c21f6c63f2b050d9e09c959f09c204e412586c506ce20441b683ed296a3c4cad48825190e391c6968cdd04da25a2408c4e10d8a092c0be94b5102220947108e331a5a15fc2198a550aba2272408d4b502fa229c4128e211c6634b42bf8943086629521b3c4e102725a14362817d05921ff41b388251c422ad471987bd0bb221046f3889d0ebe13fc489883311da25c49c197d519ba10942a14367914e20947108e3306ce33741ad95b92b861bfc2bb845512791b1641292f28b7713fc986983089c304e4acf84e08a8b115412444e1827226943a384e10a8a56842dd86c5104a321c4088cdc8a8b138416485451f2622bc50349a58272064412597ef06da5daca5a8f13140d22767108e332d02379a408c82512d209a402c8e4704da34b4371c45114251b1637186690d891b8e0c885050c121eac3fe86e3150e157453646e39082508a362c8251c410fb653183ed0b7515160c893530f565452270c3fb059e1b8a1e5d63507950f8e288850f192a009a124c1912b5a2a8209cc24b027209246bf8d651ab615ecac1860b07c618e46b794b519e60af4ba343e39afe356c78981090eb24dac3a28d430ea652d461f8cf32f06026c1f48ca71212138437086f92b0235e41f1905326ee24944b388f9134a16844a744e1946e5fc43f58387168a00cc2b184ed09ce0f8c6a784bb20a10fa6b8d889d290d092609c824b04920fa47118e0b29fa3d9471a84090c32560c31f94b51a5e0da42138a991d9d0fa612481390496560c9b5860b0c7e3c4c2028515085a0fa46fb8e1515b215746e943e9885a3c4c9b584052b06182ca4a8dfd1c625f0434c8753296a31e469296dd0f6e3a4c71742498272092c1248e231c1615ec20495830c723c4c6dc8e490d321d4ca5a8c891a5e0afcb6e88c30f6e231c72282e191421512124c13927ee04e412582491bee369c204875318e2130415f8741296a3474be188c71142147c1708a9f1c390926125813916a609243b587bd0e8a1fdc9b58f13080a52d4bc189f9019a09ec28585630ad2479425b80492cfe13845a2872d0e6613143f387eb0572562c52c87a30dc228a43c2817d072605bc1f481fb118e20449be86c51c82381a4fcc40513f20afc5028a1b2f86231c9bf88a112e65f546c9851f25062a7c6f14a1b857e33fc6958d0b0e821a643348a42940b367468a8e071b925f0c34c87592fb127e63fa8c671866321462d857b06d219a4bea84bb12da5014a4283870f6e00cc4f44545953e4a0a124c9ed2b064dac789860b080a52d423285450ac615a44848249140a32cc6138c97168a0afc04d87412f86174cbf48a00849309244fc834b013612348168a1b2d2e5a3c62049f99866289c642424999fe36d41248c4e8a8b27e4bea896f12d64a14b85854493f3316c6858cbf1b260d2c2464545aeb615144fc8cb32f5a309a4fcc2c3221633fc4fc8c3296a71d4c09c49cb8976249a4d2cd7f2f063c1c78981088e231fd438848e983065a020d0c45b06b624f40d0413984965db44e58e211c962ad46be8e090af610b4ae28e33296a34b44d28f131c8e04e43db8e430e861be439687eb2fe213b45a241398d320da4725842d1c421ef455a894b2dba3c3c4748c8705721d2409c83172d75272e4e5976d1e3e20947118e0b107e2d4a78fc24b296926967898e4719ba52d469689a522160f3446387eb26fa525a513c9a5090e0c622a2ccbf2216342a09cc35b1c961d643b58e210272379c2a28a27016209a4be94eb584d24c42748c6af0c0539fe3e4958487d73f3c1f54e7792aa476270fc7051479379616797ca93db27b47b34b8d88524b925a9cd2f084e5bca541c83312c628d2503c8251d223882466c8cd1e3527b6ba8975c93cb3a9c78545bb8f7a1eec70f458d92621254ab9904485f34e0cbbd971a84af122c23b891302362284c21424baafa095c5c98b790f7a0be45c189eb0496172c9568c51104a2e44ac187530c1618fc1b2855d0ed62d8c79690852449095e125844104ae4a349568c510b1a1d4c1b2929702da287a2c6c25705f2560c31f855d09e64ab4946824b132a095c22082f90ea6048c7bc85e902da314495683650ed6560c31f874526d61fdc2c687db11de2ef45a9458d8ed61d143fb85bb2a4e5ac4503858c8ef73c7c75a81b71ced16ee3a2936b0fee4324b58877b12ad0d9e21b8a4e84af0be4125844106ce4ab462886410b76048c4f6855d04ae27924f6cc511f8605b40b98217042a3a0417a94f28b770efc86890ad05ea05cc2dd436785f2092c220817d0c82031cb2b83671cfe048c97984170aba435c412873d24e238d21b3d82123c644742e781b9249d0be612587fb251a4ab4628836705f24dac9fb83171f4e604a17cc2f912910d9e17c8b9318a24ab43fd824b08822a0c4128b9126d6560c3a293f70bfa22543b4856305ee17a45c6836485f33144956928d0ff6092c22089ed06ce0be49b583171bca3e9e3b495150a163cb417b8589308a0d926f2c44104964a3495689ed06ce0be49fb9812982b3fec821900d03463f621b3c603267a) (ReplayFast.packedGroup 6 0x43d43e6876b14e237346ca8975085a15ec3178deb09522c1c37086ff2b023a1426992550b4249421d1c31d0746119436f8d8b1ad6354c6548cf5277219a452081090eca291c42c80590de61f2490b93af12ea1a946c146df8746119418e86df19d238b46f987711a720b0c3b1856d106a3d0c6e18e53118e2284456971b203a1d2464946df8ada1b7c6ea8cd31b52348427d8f43118e2284bf6971b1c4a42ac63a46dfa7721ef436f8cc11932332cbea866906d215ec204896b129649143db84232156338236fd7d10dbe1c14bea866909f625bc4b58f9b2fda4a14bd68f431a6242ac61b47059a1e3d0c20488c710222284019971b04ca317a36fcd951a025f549438f4287470c741d18d8b1ad6354c65487bd0cd24e0c5238d5f0af609fc08484bb07aa50121d1c31d074638b42b68e131b8615ec3178b07296a1b8437c85cb1d0a394221dce6d1c1d0e8e3fd856d0f9a0e8c21d86df152e37e4583836b296a0c5c37086f90b961ec4712857922b11b7ebe8870508121b7a382c6690f7a332c2bd842d2faa25bc4b6937d270a2c1c2d586e11cda339236fc6690f7a13ec16184431e7a25bc4b588ad26fa5fb4942970b14861cd480e8b070dc239b437c8e4c887736a465a8da10f7a19a42bd8f3d12de25b49be9385160e16ac3708e6d1b7d0e8e3e6856d0ff629c46ea8dcd1b2a15ec1d18423296a531418b898087472c1ca5a90ab0dc2172c8ac8dea84ff09fc379858114ca0f6409d822d140605ea18ec31d0dbe15b44128d6d1aaa35846a4873d0c624cd43da8803149610ec67b827d02120e8c1ee83db0b0109f602c827d14ca3c4a21dca4b0ed61f3421d90b68dbf15b418e8825195635546b093351a921ed4318873d10062584450971b188e103c8558d84881f1ed439e880312c22394c11431d8ff6104418e856d081e20946d58dfb0e7a18cc3da880312b24a9436f8d23118631dcae1981d0dc2164c71346df881e0c742b688251b561cf431984111bf61ed440189611bae2a6c3b590f50f9a38ac4ba86990eb6389cbd685932fe631da207c31d0ada1fec4128411081e1e3439e86330e0a1ed440189610f661b7c47e937d1a6e1a643ad8e6d2f5a1b84ae18c388dbf1dac37987c90dbe570c4ba88fd1872351469947b391fa3442382c73d069a1dac3f78dcf1a3213ec67687c506d21c144168a051c221d6c25d892f0f66383442ec7430e5a59b442e8320925f3a3cbdb8c6d125e398cae14a0595121dac37987c92b8625d46368e0d0f663a3a416cd191b9e0d3441682591c2231b43ad89d5857e4c2c461482d99da2a243b5885900b21bcc3e49217137a570c4ba8423158638323c6cda311fa340a207c76b082243d43e6845b081e1cf4319878d0f6a200c4b0882d08762754396939b12ea006491b49d5a6fa4234727875b26225eb413497e113d120b63e68a7512ea37b421dc43b0b251e363b58dcf151238444ba86990eb6383451a896126fa5eb473697f318d9103e3e684111b2e368c5308dc10c6225d46de8a3512c24df43c6431fb03a312218ec31d063e209466a431f8ada0c744128dfb1bae103c6d5431d863a20946618ccd11fa326c18f856d196d0c7e31887b508221cf4401896126fa0c7c673878d9cda10ee3708b06863f1bcc583431d863e27542b684110876209418e443b904a20b439e84fb0876103e3da840e88770b0c20887ef087638443c696cb118e5022416c4111b4637043188b070dc21be47368dbd125e20b451a49f9897650124eac9f90ada27524fcc8251a2223f46e749d5882220946cb8dcf160e1b8437c85931bd90c7e3b288590de61f2436f89d512ea0c7c583882513f21ed42078a048877368c207c42913490c7e3b287c90dbe25d442c89d50de6016434e87fb160e103cbe2831f0ae656bc28784cc863b0c743da8a05134a28f421d9046940b41b4bd98d02863b0b0c3f78d191c22368c3e2843b221609b439e831c93f334646d18e0d08761ecc4d2440f8822103c6888d971b9e10ecc0a440f8822103c318983f19f234346a28c2e881f36346828c571b9618cc3d9840e934b10443198e1e8b5f1024b6d43a38af612ec3e0896112be4df49c2970d1cda4c441d186e1280616ba4a7c281067e03ac1a349498f9a52d44c094c492634a94214970b22c523f621397b291ef4a8c44ec65d11d120466e68cc11bd615ec16186970f6e3c3a125ce030496336a3abcd291a2234cc30f8a8311091b163e08a1311fa55922c6c42f07d11376bec88c284b30d6c9cc97e11116599496184dc827355f409c424b88763b2209cc2592b3e096409c8b9316f21ef44d1824b168210b43a98b052e5a52d47898b2d171e48443ac88c726fe22b49be8973290e205c58d8e0513d609ec2b18569096e2d14a77894e86cf0d6cb364259929204e609c858d2e9216341b38e2302721b1464482591c96227447b8e3512b24d64c18975e84b30db47258c89069a2af40c8976b1c16337ca308961115a096469788110eae2a1c96b4811885e521c49d8f251c9109663fe845104b23bd2362c3671c9616341a68e2302725a14a0b817d0322391471a88f70e6e1ecc20b880312b24d644ef983109f237a43b4931c8b1b04e4acf83671b72388c09c8e4b0d8a32244088e350c8615fc1b6858d2b52337cb8d88a112c22276a308e0a8b1b392c6448419092a))) (q (ReplayFast.packedGroup 6 0x31f2246c96b250a3134be1848c85c31d4ca1e842d05c237d46318d990306519c15f861d27990b8633497d511ee1e546cd8409085a0afc3a0876b1e5a290c34c8dfe80271d4ca1e876b2b064dac79681a10c1610142fa842d05c237446c78d070306004a170c42d292a31646c88ddd1a120afc90884bf118e0b846ed45f59b8a1dbc6e3444383061864216811a863b606c18e84431986336c66696f1030618644898917114221dc9bf8753287a30b4b6a8cb68887110c2fa8745286e186436289d9122e4dfc3a98183085a519cae28c228edf10b4a4a46c5881210b43c645f5999e32f4204842d0ebe5f544b7896b250a5c2ca1e875319625eb461244439972331c2fa8cc4863b606c18e943d08861b14204876f2d9a10243d997f88d8b1e3c6cb44439b9e37ec701889d122e20cc9bf8443287a368a221ce030306373c3b182c30fea574c70692b5080a5b6218ed43d063a107e3059582863b606c204844305861b1418e841f0f3236943a98c6f0f675c6c3a0893111351e6622182c30af65f54a4a896b250a4c1cb8584432faa25bc3b0848d12565eb43a98c3113d21be4583448d92da4e1433487bd19fa16ac1ea89f91b5d0c76362844305861e6418e857b292a1d4c62c834b091a3424a5a8b070b961b8437c91591bb51b1622182c30d8a1ecc6cc8df509f6060c33188cb25c91ece22187bd0cd252546cd82f90f291e666e896c91b1d1b162218dc70d8a37123cac75318c91e3e6f096cd1b9d1e3665d949519791dc6630971b1b2d1dbe1618d971b6636ac0c1857f09fe19745c6424b8f12092a39ac7bd0cbe505236cc1830db1004e2be80128e23581c7404707a7724f0a37bc36b07251b5e10181ff2b39131e3b784c70dee1b5a382c21b161a086236fc1112c251b6621380128d8b060c52740078272159400345a1968a1f9a1d1c16b2aa50d9e21b884884c710cc6784007aafa04e4131800706ce0e8c7168df31b1638fc32e88e9122e4dfc0d089f71a71149e2b68dc287470e8c2938d6b1aa615fc0d08cf50b420af2352c4bb0d3215fc9df8a190b76244c05882b926fa3ad41a34527874606849dc85271baa34843df89f7250e5f5a293d3b91f4210242169495087715b413843a39c32377c6ba842d2faa25ac942896f26fa068469397c318fe1d241ad95c3203210ea1b3c26306ce20946bb8d6d1aaa187c4428913106623944b19335146a3614396856d093e1b646a4436784c610444128527030606841b38dd71a460da47628dfa86cf060c30f84110ed60e8c442865d10664af4b6289f70eae0d9c61c43a39a220e8c4fb4527904a098c70d81a11a5223f470141a186d6116cab28b070d8e581c37c86ff03422f0a003c13904c6001c2938d8b1aa632a46ba8d6b0afe1ef421b97610b4318646af4527800e04e4131852719d238b46f98e3f113a245c9bf93352db5149e2938183274216846ea8cd309fe232c20489dc8b431ef42d085f5913a20cc4b8842d2fa9168666084092535149e9d08e1919b2377c20487bd1e7a25ac942896d270a25bc9be844305864c1cc008d270f322c1c2d5843b8dc239b471d424b8f2a1e3c3cb87110be9001e09c8263000e20946558d771ada35543b1861f0cba13fc4428913106623b44b19335146a3614396921710b2149a003c263082220940038cd51bae386c161861f030610a47808dfa800f104421d80070496187c0c1865d257a5b6c9d1400788221f342d0861f0306197444e92bd1066258cb628a352db6283c6168ce3000e29949cd45a199b610a470187b5134a15b46d9424b8822092c694443b8822378466196db0747060c30f841111924dfc41989650e0e373a18ec7bd1b2254246564263863a0e8c1318d8b1aa615b46a384fb1ad619a43af87bd1abe15ec21d8cf51cfa25bc4b6854391da4e142d58527a4da042221dc57b08b643d4352810884c70e8c2b6831d087637cc6e184fb0b4234e42b68dc30ff6384c31785271926230c3a0809b118e239428f82630a39149e709876b06b6149c72887b70952150a2d0c3a30ada0c7421d8dc31be6384c31784fb15ae1dac87a87cd1ca625d43ad8e510f6e12a42a18c9330721c3221dc3a3063a15b43b585a10876375454b8d211b5237e43af84fb30221b1471287430df259b4bf8835d14d215cc5a287ea8d8b1fd434b87390f6e12a42a189d518e9150eae186e1016510ee9dc856d0ed61fec3de86c50dbe1d7c33497d509f625bc4b5892911da4df494284092e165eb421d857b0a861c1439a842313d23e3442e47358ed61d241ad95c3203259b43708e6d1c991c163db937712961b841b495c3186d150e9228543084510ee635874906b6570c80c86e108751b7e3fd876b0ada4ee43628a711a1e373418b86df04fa37bc25f885d1bd512fe34c862f0af610241b487bd0fea1ce43db84a91e1e521425f8713118a238cb6981ab0a391b7e53883171b9a18bc2048d0f277215b43fd827d04b2317c21182bf11861d0404d8a01208205f44c498048d8b1ef46ca8d011b425f5420483690af625ac942894b26ea5f0c3db82b918a652246dd45a18ada1dac3fd845b0f9a168454b8da91bf225d4c088e250952002458394b51dea1b842e585791d09168687a85a10ebe19a436284fb081210b492297d508463cbc4b746c58cd21d7c6d08dbf0af61a9625d86c48b43) (q (ReplayFast.packedGroup 6 0xfa63de8cc118be25a49c1826912de01644568def081e1b8c68743b189fe515cb42842502fa243a08dd4572d0a10940be811a85f31ba4709427f84fe15f46fc427f952e5d8415e8e2904fe348212ec2c1000e04e412e882507620db4ad486bd080a375c22a945718ee05f417c43b186da56a40c6817d0d7a101422a945707f6187c1d888851066258c51a876b08aa0fec2f583e913d22b1c39f827d092e393a1f4c7430e5a5d5c2b684928763187c63083b11066258c24643b18afe277cb3084f90396365a17cc4ff0e7e146a12ec2c1000e04e441283e908fe0be463b825d12c251846fd425d8e7e335415d834b09fe0d343f988a11aba0ec4a488e271c56093c12e84e485f30fa4442883312c60be4616946119990be61f488851066258c489937d0cba0d3430f82f9082e28d44f4825d187220bc648943b0f921b7424c86ce84bb0db43fe8451160e0f54a5a87cd14261bc44c0825c88ff04e400383e909fe515ca0b968508a205f423f8e27082e1cdc28dc00f1bf511fe30f88851066258c23f8ce3082e28d223fc8851066258c488938512264df432e857f0c3e17ac20b8757146a1f1441785ab1c9d0fa66eb83e918c211fc246d4611b9d11fe6eb83e912c2330c63082bb06962284a48824f0ee222b42a18d11081e22bc6f8440f885e1d74a4343e98afe105c30f94172d0a37b40be8a3512b24d64b30856d1b2d0be627f861f0fe61cfcc2082f90f16244c9df42f9b0821e2497e42c1800e04e420782c11c7e377c70c8aa527421d7c17c83fb059e115423f876b08f6072c69384f907d111fe71f8ddf0ebe4e845528e191b6213ec3b581a11a4e0fa673e896f0a2609f471d42f9858238fc70c87bd2742377c66c82f907d2349c52088af1c750fa6228945718fe25a41348a1285f338fc3de8cd91bbe36c417c8c7f0592515c20d96850e9211fc22893af1a4e290402c8e3a85830644b888249084a11542289685058237cc7098dc319d234e464984fb2e361d8c1f4889b1146394c37288e712761c3413486ef1ca10b060c896850492114422a84252e2212341608cd31b5237e463a84fb0c5e5c6c04d87411146239c28d42c18f7a19a4bea896f12da23949c285470b5a32d46658c2b09f618bc04d87410e1a14741608ce08b5b19a43de8a410b5a15ec2d58c8f05f236fa2d6cc6b05f236822a3cc3719320be4680448d84921154be881912d0a114421297110ffa29c46ca8cc11a1e317c562831707d237bc42c86f328761f249c98956881f001c09c8825081e386c2b6848c8a871144b8386c8891b105c1b68db30c66123422a95a928ae05f40c695731902026c2a1896310ea1914bba92768a870d3451a8e390e861cb42499756891b37846d984fb0e7a18cc3f78cdb0ec61234640971b0576226c450933912c21e24c20448d99b636cc31984171bc20d34164841b282e5a149848e390eae063451a896112524df43a4882f08fe38f412787650d5a4664370848c881f0db43f781912e220924bb59685084a11442d68417081e150c39f94611b46333431984fb0ec60aecb8d880311361e2499c454398da31543da86312925103e4b088e5114222b49be8543081e151a2d6cdcf198631843b8952528c1151e66a8dab2e3631da207c417081e1cfc2a38ccd196e18c427d809b0e1a14741608ce28a8f1d8c417971b12763c946e0440f93e631b46168c550c6220bc648840f0f921d944ba89e88a8730e464d971b1a05144e25d88ed26fa151c78b9310892f19743f9875b0d490c7618e8f38891b1d2423f8513275e125c36d447b8ed60db4ad486bd08aa2b2c16783fb03962aac52d824d070e253a221c19115022a421f3c2bf2d36226c9ac92a525710c76b97971a800f04e42b28006849713f43a6840d0495004e31782f2800f55f4009800702720c746aa8d6d1ac2606c6bb84ff0cba18649f4891311ca50f49b58d49080a0f9c6c2872d0066127c1278ed10ea6311a1f3c70d0842311a18ec013000e04e4a1e83e7063a352c5188d571a7e198c2be89d90c320af44198cef12e21f3413f86b90212359c3dd897527061dac651431da87a0c743de865f0afe110c3af847b13b2244c2a1891088f715fc32f87bd1a7a187479c9761122210946769385097d110e2bf865f0f7a34ec79c891110664e144b885ab2706042464f8f07034210cc67543e788860f9cc0d8d6287cf0f9c334857b30364dac23d8d710df21cb4019921710b2042425d8b07070e33c4a028e7c88f750f46a084fb26d619a43de8421187a1c3417c88e1194a259c0d08e7d19e1110ec0d8d5887cf606c6a6431d89fe13f469d4013aafa004a170cb0f2e35004e00381390026606c18e943d0ea6102417083e72c4e110c0c196f11226245c450887726fe27dc23d96d50342340a23dc1a11871110ea1e87f52ff236cc3b58f2d03420afc3a084fb1c7a34a4b65974e87cf102423d8e031bf631b40c184ff0afe068415f8ced25c90b866f08dcf1b2e31840c181a1057e34441b496ae8027606c18e801305c2110c24681830c3215f4b78891726fe102421683e70f265d82246c753287a1fd46378da508120afc3a084fb0ed63cb40d08e171a365b2c463921088871d7c221848c897f52d4ab285cb0b5912362bd86690ebe1d4ca1e8409085a5f544b7896b11da4a14b85848d09f65eb43b58f2d24da) (ReplayFast.packedGroup 6 0x1e7c39487ad29922ac42ab8043262e03b42df8b450fca0e4c3c282b101922134a8d4273acae149a050c79f0fce09cc3cf87e701425a1c3cf87e70ade02843d580bd107a1aba2b7c0a1017a1c6499e838923ee2034063932681431e7c3f380a104e703dc05e91ca814302f4004879f0e521eac44082730c0201fc44980a12c52170c3a980c71d623ee478d8ed70b2e19fc2d18df684e723343bd879f0e424fac3f187e72b8e0adc13995dd0ade15a400842738f0a0d3405e8729126204e41ee865704e6194c0788a6684e702f4390831704e524c61a680bd0e522ac42b480f11689233605e8530910302f472b8531017a560c3cc453191021d4c1a740bd919a1a4c05e88cd2cae14c43468930919b02f43cf87e30fce0adc0b8894b0b0120f638c883c817b14c405e807f0d2614c405e807f0012127c39487190a6e1eac300879f0e4203dcaf693eb0fce15544aa834d1f7208e440a8f96817b1a3405e45bf8e521a8434f81950dd902f634885311cae175433a879f0fc61f9cae38785056e15942ba856f0ace004408e85bf0c6e02f439bd59f000d02f63cf87e7017a2d122dfc79f0fce1cac38c8387168a0c1c53b91f3128d14c629886930b7e14c42f387370f3e595c4a585e51df603cc9c58b4512ca3d8239bc5bf0a62262439b88cc93131a4c29848cd919a42b44b2c7290f5618042ee86750e421c649f58807069a046c2aa898f0ab612022dfc68d0a6314c42df89598ada5a522dfc5bf0d29224e4498f188b7f21bc298c6750f3e1eac3f187e7056e14c4077817512ca294c2df811b25a514c63cf87ad0f565c544ac80f30a622594322496793ca3a9c76e81ad1d392596a1e8753015d256638c8807267a1e7c3f187e709ea0adc079856d2bfe155497188cc8a4f58342938e5b03623b72498c9311cb63c6c0d98edc92ab1ca43d586090aaa3bdc73981ab1d610f9e20683e6929f0434751494b802e017409341b59dde3c7476f81b51e19250e83481c31f8124c69b68ef7037e3962497c76b28491f5e1b592e70fae0912495d3af24e60a1a494c021024d243e60b842d17a123dea718e608faf1f5cb72839291e31d1c291873291d31e8c1b5955291471cc439788a30c0d238e393872f0e3e28b246ac1a5204d232e294864688ff416c23f918691471e84b28489d8f52044cbd34799a67a1e62442d12f1fd6069489045d5abf6396c78581c31d390f2e1e583c480ff3dd403f41df837624fc0ef81f11fca05020ddc5d503764cb242ec01d002a006c1658acc9093137c8ea46db8db6477a416c50b15a1204673b895521da071480847ef820e3a8a3d9c7d9078d1e6606388cc8f273d5c7468f6f1e760004766478f8f9617042e180491eda264a3c6c56d0c891e2e88981b723a11b163e586c48ee3176c2e0476f8f96202400587e68eaf11543a6c2cf272d1cde2b68bd48de31c0456441a383463b8a377d14b217248bc8fe8001243d1ba60db905c8dc7177494f46db834a416a362d2630b851ae6369985c8b33166489d914285930b24bc841bb837e06ec7de408781e6021a353c69d0eca1a9a356c7fd2e811a9e3ec8a3b2d611a963948cd086030bb418087328c3b17040248a7889cb4114272917a8c33590c30c81b3035e3f5230ccff7038a4352225cecb1ff24adc22545b9a2c206bc87545a78b72169a2fad139236646fc8d180012149068e0d18fdf034a436a0d1c1b703463ff20b0cb5723de05822f0ce6b1e1a06dc7544161a37605740b090ee8b5b178c2f080768b57119410e4547a38245e40d191088a87486cbf34527ac1a3c2a1b3c42d06cd0b1e1638a728a3b2adc927451b80de60ba275c5c12262170c275956689cb06ac88643eb87d611c460a44bf82f217a2259c48707d5125e568887c89271d1c2828a8511a9123602d86a688ff06ac88c447bad2e4bda21dc7c11d490fee30986251c050fa615f87f52d850ec63b28f2c853f19d414f431d88a2092217cc6250c52368a0d0c1a119010b860d1907081e3010c02480f085831cb44f441a985820b840df81a91fe90b868ba81a520650b068ad91b10366401a13ed66304fa06fc0d48ff684fb09f48ae427f84fe441c8de81b7207909fec1a81bb037e3f5213ec1b3201109c623b91b284bb1c0c1f8893e84af1d0434c82bb0eba0b820d0c09b1b65046e09c8565000e506c00381390582097408d84550342515c64985271c5a15fc6f9865d0965068608d825d058204e412b8dd5034225ac99989d91bf106866ea8a970bd64e840d0827d1a4210cc50b42578236001c160825d0ed60db4ad4817d08aa17ac9d082cf0afe095c27f875f0bee244c48888330a264e144b887bd034216ac73e8d3484af1ef42bf836d2b5205f435e840508aa515c2f593a107f629c462f8257039611ec27c8d0f0bee10cc4888833270a25c478385ab1bdd095e2f593a104e236544a1825710e1046e12e82c10bd6001c09c811b1c5a37cc13f82f9306109fe6f98ce90cba15fc13f8c93063a149a13fc911270a244c9be8ce91be6515c2288d390f8a20bc2d58e528237046c30c8df90c32332c2f593a104fe1ef42bf8619270625b49c285550e8e1ef4ad088f108a212fa13fc7bd0afe17ac1d8843a8237046c6ea8cd3086e09fa08dd7d10bd64e842bf87bd02360fa4c189761122220cc2128437270a25c473e84bf1931)))) (q (q (ReplayFast.packedGroup 6 0x2437349cd80122732518c0091de9131600484c4945b002466b49d18012274250dc0091ae527fe00489fe904300244104a19801255da08fc009023d19c60048670942f0024bd0432180120c82509c009265d284600490c8940f0024b354a058012597a500c00924bd0bde00482f693f30024b8c49f78012554a4f4c00921c5279600496b093bf0024bc040cb8012032a44bc009112d27760048a3293b300248f545538012154a4eac0092f4d04fe004813e819f002406749b9801228420e5c00903950b8e00482e28637002418d46fd80121bf24d6c009137126960048e6e930300244c046a380121a8a4cdc00926c519ce0048672932b0024566498980125d5a4b3c0092ec50246004809092cb002496c4955801255324a3c0092d75250e00492d691170024445493d80124d4a45cc0091171246e004891a9083002442046cf80121b3a49ac00927b124c60049636924f0024a93437f80120dfa1d5c009075523f6004965091df0024ad748cf80125542466c0092a9d22d60049554916300248e44893801255ea442c009297d22060049520878300241e0485580124b52426c00925dd20f6004926e907700248cc480380123a7a399c0090e651ec600487b08e9f1f2c2d0407d80fa2e62387c1810e9d1a7638788028b1f1a7c34e8af281a30f0c0ea858f029e053400d806b01a1092e0c1824a901b026c74447ad803e00942878a588acf159c61446878d0e1eb2056d57301591a7634e8ae70cbe2ba2056d665015a02bc257801b00d60522400c749058a0d6c8cb91728f5b38b43308e3e8f57300c32f8c0c8f3f37443368bec8f330dac1e343cb879630823c5c221030221c23bdc3b508322eba3b7cb270b2e2432395c0092c0e4bd4ac9814f00e24aea394c39902564d4489c4721830242c238cc67502351a8674a968a8d3f1a745c0866117151a76333866d16ed1a6e9a08b2083f310c40fc46878cce5f8a32bcbc717b230145fe88fd1841159e2b38f70818702bcb27806d018517662168b248bab0eecbe984688a6f002429b45bf87860d822d9c66f276509ce0e882731ebe3ab4890458f83a23d7c75681e3110915be8948ff1034a44e2155c2ab21a5159e0f181f70acd030eb3280ad015e0cf400e80c28acf250c84c453783b2553c241453183c63d7a0eac53103aa07bc0f181f7210d075629881d522d607ac85245318a6214dc53791608a6f075c0f0908a8a6307548e843c3acca0f0c2574527885a2b7a27bc009076e119a25fc66f0cda2d7a241c78b209d0f2e5f88c0317722f145208c1c876b2f9c1da8bfc87870534af2814e876b306c2c98c20869b20ec5fe432d80120c04b8c40eb876a03aa18bc17d1eb10c2e32d88b4860710bca4340fb8f4203ea158c6e30edd09ce0eb8ec684570d6c49e407580e601d2050c157014105c63d083c282c71a4cab541378f8a16ca08ec71d11dd03ee2c58aa6817b3f44740407580ea24d205dc65d2449028614b8b5480ff1ce44d6407d8cd6443a025c0f909e6265201fc2050461003674d8af108162b7a004c00910da00344588049008a01fc08e899a801b002443693d100121e7c8f887e68013028400487ad0722252c025879f00121f9401f84f701421eb41c8838f02e64ea2004c04b014200fc03f879f0e3205e4404938b017600fc3f08009071605e4279800d00960acc07c8137014202f438c88090606395439087290f56177430093eb1f620d34412848327423e32004c0a10e3200fc0bc804b00fe002424f879f0e521eb434d86a1072a516c05e853700f902f602580a1007e05e403f879f0d1a4e2c38c88090177268c41489ae8143012c01f800b0f3e02843c287e509e615b425f40a1809600fc005879f01424a3405d8f2b0fc902ee3c2804a814300fc02585e700fe1e7c03ed38b00121a6c115404b807e0cb4c2c400b8bba002a01fd86b009605c412a804b02e2571c006838b0f3e1f8c3c2807f01760e2401f871910120c2c39587ad02c500fe00480311f0a3bb405e8e691e523d4479a84df05b600fc03e404b84e6012c0508f190d063c6a050c68717a5012e1398719009620243a980fb0a6201fc3cf83870fc61e1498f848b01423bfc57f404b81f6191c139807f0f3e1c84395869d0d421f8c3c283d52b6a2cbcae689ab2796012c4c3427381f601fc5b780a10012127c3cf87e30f0a122c2c740fb8f3e1f9c03f80090d3603ec0b585650ada57742b3811d169e2dec2548b6a81f701fc3cf869d0fc6571c37082b70aca15d42b685810ace00444d588b1133626444c687c101f612ec27d892681774f440798171129602ea115c9a7132e12a44c6416388022be205ecf0b02c63e12050c009093e3afa03fc0a110da028403f822b04e608ac03f80a1017a14c4b2b82b08607002424f869b0d3a3c6c7858eb71d42200472642b190aa47da115c0a100fe05cc27980bd0193002c2f4407f817a1ca43d5871900fe17544b3886f101a0c0c7c48f1b03723ac203fc0c90456028405e84f30016032425f807f01e61eb43cc92cd07250326466877b1cae1a7434f80a1017a002c7ce879f0e421ca43d686a127d60d3406481231802155c95480430416083c1e585d906ce233a064c72127d60d3405080bd00161ca40648139062e194c32b80431f62299a064c72127d60d3434e869f014202f40058f9d09e6) (q (ReplayFast.packedGroup 6 0x55f46d5470f86d652d458386c725bd1c2e0b794b6867b091419e83668e133dcc1b3d1d306cd14ae003836b1f1d12ae62e84ab08e211d48d344ab98ba54a20e4c4ab000d03460e780d1215907060e481c12d110f9e4128ca886cf0d9c1f341d785962ab20e9c90303ae41cc0e990de83af07840eb90668a4314ac29087328de3056407e89510b2a50d236cc215042e118406946bb904a2fca2f9cf1516921c846bb458d8b522faa29bc537225e432c0f081b720fa59947f5456fa61e10ea1e1c427078514c65a48427166909ce346807c83a3074429882728abf57f4ae4451f97162da45cd8b81017712ec05d449d8abe12742af898f0cbe199c5f54519916e564c1c844e18e9220ea109c21317d219745fa44458cc2199468343e79936109c65542f394920e42131c42d04c50ade445936f2731084e33086651b8901fe3e58a730d9d01f603e863700fe0adc0c2881f2e8651241098af516562e1c588934f0aca2ddc22c8b61106a2cfa109c6750425061615b807f00fa18ec31b8185296a2e2c2b28b610ebe2d44acf8b3f1f020ec41798b8716ee1a64bea896f2f5a5ffa15bd57d0c1601f431d807f030a204c1f3856507620bcc15b84450afa1384a5a857d1a3e10b4bb08b4b16ca1d64a0a44e196720af4a5a8b24888b2cec5ae8b7116d610b43dd857f2ec10f9e5a48b5b0aca2da41d882f317362e0434c875b3062244cbd697fa85e70ec447d85730aca1bc489842b78aca3da2109c2131622001a109c41d1281061603f86751026001c47d86e3056e0f742c0407faafa01fa061c7c7301501fe03e8637102601fc0618ae917161e7c3a98b3f088a1d145819437076252d45c38b2b214e3c1a061c07d102601fc31d86370c161d4c3a2943701862bcc5728ae10a4e1e7c491883312e23c1c1d88aee8187030c0c2821327aa199c22288c91efe2d3457f84fd28fe519a109cb5b16ea479c58540c396922cdc59d86bb0cce248c41989710add01fe31b807f0186303c3a98637179e2e9c31b863b17c22fdc15f840d076252d46058bc12422289c4638bb51142147c3b5969b18120d24b3640c38ea618dc31d807f0426030c222817f033608848b0824ba96a119a061c4390442350461e809b076252d4084846719e21d64806858d01863292109c60b1aee3c54c0b8db319020884179407f8c7618dc305807f0a321d4c1f3821317922e8c3c68183294e10b49a6421387ce15f410984e12d6e245c9bf824a89c31b64a5a8b9e84270f9c10989132ed217ca109cba111ca203424f872d04250f9e5e68bdd174a1e2c0c184e107cd17ce2b28bca8a33182c3a98bfd0e422f9c8a3891726fe21dc48988a117b25b545d7407f8c16060403f86670a32529c4198971122e4dfc3a2943727aa10e42b7cf070762042228cc63b0c161d4c33381810a3234f4624928f081a2324419870f0be61e44385941e8a33199c0c084fd0be6245c43b937f29a635a461d407f8ea615bc2be863b00fe352462a840d057e5cdc395407f8ade060431b819b228e1464202840900fe4ad46c245198302451c48b88770c1649d40c09147122e4dfc43b891311ca13f43058c472e7a0884b7487090a32459a2b7c63b0ea615ba409d59f00f91e7e2b28f908f1b198c2b28bda8f17198c2b28be88e5715946cb456f9b4615bc33285651b9d1b7611084092e650bce21582f28b671074a9792b50b6518d6805964f235116ceab894d88adf2ff43c58c6c8497092c4098f268787102cb79408f8112211a03ed57d0c16294c047807d171218d42b28b6716b22dcca5a8b9d078615bc5bf43c3966613ec3af8e7d0cd225bc47288ed304614fc5ca84b709761b745cc407d8ada01f433a811b0c8a0536a8586f111f501f60478a530c1605345c48b9d0c6a15945788b5916ce19bc5b983c309f619bc3af8b33256625bc4b688e511da4e14c11853f172a12dc50a86dd00fa2dfa0a6c14d0f1a15be50a84e70e550536a5a814c878715d42b983d70f3d0536047856f0f1a18d43058565029a2f945fd8bc517e2300c3af84fb1cfa19a44b788e511da608c29f8c19096e12ec36e8c1c829b10e42d9814d07ba238a0a6c7fb029a272c1e1836114c2299e3d088fc939721bc12a848328be3dc2471c5b30f3f1fac3c281fa8adf023c5298e3f0c6a308411085750ae615946f9874f184238b433594b51c5a30842b78d388ef71f044e5472b8aea1d3a394d6a50f59023e2ba808f0ae61d3a32bcde511dd15be09587290add12764c7879e81a3551425740b3a7ea0cec44b408f8ada15942b985750c162d143f586e10df2023c4128b7516d22e5c5ad87b5095213ec059408f8aea15cc5a287eb145215b40ce878d0df212d4789856509a616843d087a3296a19d408d808f0bfa209433a811b0df21de43bf86e10ada159406886570b8e1dea068c0d114c2119c2e3872a811f1824440849d26a2023c471817a94c71f2c3f3837d133529863048a55a6de12ba2dfc0ed281915be1e185bf2a8a15ba529c5eb0f19293e3338a478cc62fc242ec18103062f5a004c00910b9021e0048086913b002444e48f1801223c2471c00911c5228e00488a291d3002447446ad80121ab22d3c0090b4d0c060048300874700241d149578012255a12cc00904b125260048948947b00247614a3780122ef2519c0091da50ede00483b68dcf) (ReplayFast.packedGroup 6 0x25ea204c2d7135e010c02281cf0812164429a81cf11820b5c4d7805b00c217f431b863901e303c42bb440980b62912203c049008e1d9471b42d7aafa17da165c0490086011428b40258cde199471f40238032007c011802505ae1ada13cd02b042d09be54587b0827b50e49a284cb098e09e4137813d15650b1e3aa873305960b1a1f5c6050c061c94be440098e921fec0048a3c875b0eac3f343a98696488a1b4d14d1fd60714865417f86da1074a2c4013839e0f7c0cd8235057a05fc11086dd22c2004c3e5800b0fce52d420393ff08cd004e15e84090442073c1ef819b0ea608d4009817f18e23854a3282bf119220cc2de941100c6182c78094a71ba64c6c60040c3875a170a009c2bd02fe0f7c009859f2afa073c0cd82bd046a129a009c59f039e0f7c15e82350812004c1cc947502560da43e288c527760ea41e680c308ce1e449a883ea80270af4110859f00c6073c9fb8235057a05fc3fb8753002602b41b587cd296a28c41ea843d251a26042c5858925ce0f1c36491dd04821d2c37d8f3125224cfc27885fb06620cdc049401399fe004c61943f7881208840bf947510f207e215ec2bd0fee1d4c1fb83d506d604e43e694b5160e10f44c083c70d921be48ee43f7ab3e1d4c58282bd102e2d04215813916f22cb4461937f12e6030c5c9866d1e0e0ec45c742bd857a0c0e41d936a857b0af40318303170619347d4871509fe406cb9d83f689ff10747d44303857a0d449f787d116c6018c1818b8327223ea42be84ff0e2a17bc4898917115a4dfc1fb94cb0d36531c58243f786a2406c5a0842b0e190c0eaca89dd2f0e0fdc18142bdaafa018c5c9936b2b060ec43058b8f0f7620ec5c1863f0afa0af42ae8b629077002c53142bd857a5d84596842d14762d0238ac60b26751c36a33842116091b9e3568a168d6f1fdc3a2899487d70d441f5934f172610e437386b700511b9e1f58351269e2e4c21c912d00511ade337866d2f462d8a1f5c35103aa43a40e8960707d5034684480d0894f0d4460084a683a712bcb0381d28b7b45ac1a880ad1fe613043308dad013631e2224c22106a1103622485bd28f50d4612b957d182d095e12b875306a1095e12b835087b31f349b587450df24e6c35b87e500160f642f4425784ae567c5e8425786a2560c30583df101e243c5758ba9081a0afc031825727ee406c6038f010aba2fba12bc0630762304c3ac83df26d6203c48782350e8a1fdc5d487f115d627245f1809b04ae13e427d8bef0ed2158c4fc870d182212d42549049201e1b9c245902e8e1b25d439680330f9a119c2568387071a5a941f542578e821a64575840d057e095c38a8843176e2294473876b2d361c341a4966d1821206639e9270902f04e45754813821a51b2406c77d146d20267c8963d171619945b444d980164ab2199c1732a8a22dc08292eb0b6e2862099c0ed108a153c3a386d480830204292888b026500c6020803109b20cca19dc9272d710cd610b821524360cd419d83c08f7f1d2400444bd95b612f23cfc74513111e46897848922811d8631694d48e5704a41f896488e2f20946d046ff88d628e41a040a3814623ea1bdce131e0e383a051c37b0dfe1bcc2ee819d019e1594a5a80a2819f033c2ee807c86f7033c38086f30aca460c2c041478c16560c2b68554819f17741bd40a3a262033c0b481472852028a372cb33173a2dfc5b38a4117311a3e1b094711ee118d641289d28bef20944d945798016361a226c6750d1e170400394d90235112646793d280fb01f434a443d957e281a209c8f712a10dee022927c865b233c0a743038f5e1e8c3fc93432b2a602c38b83ab0561018e3958d5b2b3e2882026c72b1ab60db4026832d17f21e44664876114fa04e44128a3b1c12345420e87bf089259dc40b8dfd12d64ccc0318ab90faa05f494a86cf275e15e49a285f709fe3722031c32d17f204e44128e09009a1e44664872b1ab628ec68a84490ec21efc40b896f115a107453e8e07051e0c0c6339685293a063403f404d8e56356c1968bf902722dbc4128e0906da1074b3b8dfd0cc637243a98c6714761e4466487610696104c21e956d071e4a54031837b020a0134b0c82b32dad10f63c88cc906960aec68a8f53049e4ebc16e93451136381c3728302865b2dbc196872b1ab660cc47a432d865a18fc320860b1bfa199c0c0879f12d64cccb758f4e865b0cb441293f71c110cb63958d5b087a142c3b4893d1b3a319c04d8791199211340e7872b1ab61ff411a822108260d2c41286351c121d14196873307de403221ec7911992372405b866f089a073c4048647030e4974862941d087a4222404c72b1ab60db43c88cc91b9202dc0e7841d2aae08d411090a48f3f1e44664844d1e0e0ec470347918e56356cacf8e090e56356c4128aa31c151e3658394c5296a1bfcab1472b8e56209453e8e090e8a0ec440487531c0e319c39587590f1a002c1588a6307ba0f6c56a93f88f1b2dbc6fb8139113e2fe2395d57d1c151c863e5899a8433086410a814508c907260e4811a8b671cac6d487210cea2d3c39b878d1b1e1c843958da90f223664abe8dab0c1618dc6d29769122e4dfc3a98c4b169e2f7c2d9928f1a7d1e4639595831b511e362b287208a334b7440c410f829e043c28c47218e42209c6d3478b84065a12395c8250e43))) (q (ReplayFast.packedGroup 6 0xd4e20e83528e1b20949b58e008df7018c4138e028dd31c9c38f80ed10a9149e29386e915e11bb6b8394c48a4f55f457984cb2afa2bcca1e8ae10762560c051959f15de18dc573852715ca1d6439a8ae88dd355f44128af284df011c4584005800a09ba163c005058d0026002800880fb001403e41d7800a075a03fc00500fd1b2e0028728830b00140c24273800a09ca35bc0050f59012e002804a8d3700143a745a1800a1682332c00523e116b600285ac88870014221464d800a399231dc0051dc118d600289da8c4700145974621800a2bf22fbc0051689064e00281928bdf001456a45c7800a1882142c00505090d5e00283568b8b00148c745bd800a4bfa2c8c0052471160600289748afb00149054577800a23722abc005132514de002884a8a2f001450f4509800a28a227fc005122913c60029290898f001458e44b1800a2b4a253c0050b8d12360028994889b00145624377800a0dda223c005158103ee00280fa8833001454e4411800a1602203c00515150f5e00286ec87530014b1c439b800a2a1a165c0050d95077e0028a1c8347001493c419f800a29fa0c1c00514f503c60028a72816f001453540ab800a0f5a03bc00514d10186002894480bf0014532405d800a142202dc00514bd011e0028a5a808b001452c4043800a4b8a013c005004d00660028076802b1c0c7eb83f103bd001602d8015000a0174165867500321ffc051811b046100de0f89128802f1da42858556802b068cabe8037157a001402e805f00b6018400b965b0306230400a80190c56010c02280f12101005eb0f84252afa060c00b8191149600dc55e800500321044315957d0752215c5128a9b2de62a2200bc0190ffe00dc00a80050c86016c02e805f03060184634957d157a010c02281031cbd0056abe8037157a060c00c800500ba016c021804500be01842ae8a75002a005c6348aa90c96040c20b8229238d005eabe855d14ea001400c8037157a18ac0c18505002e4e3454d86510452478a00bcabd000a252c544885715364a3432885cd10de4784374911a802b55f42ae8a75000a00dc55e818300ba016c00b80150086017c03081971182596c28282230cb2072c9aa8a0e806f15b433a80190ffe001401b8005003255f40c1805d00b6011c00b80150086017c03081972cb6159453a80ab080e4b3c1b98acf141e02dc0cf83f1082e088484c419f92661f642638a9a815755f402180050306159453a805d00be016c030965b002e00540cb8a5101560114512839b1296159c1fa819f141e111c05b84830a6e10260ee909a8737017402f805b00c255f4b2d80050306005c00a81970032010c022839b07e227cc20c907a873755f4278846a859755f47a080188307010c0228215008a010c25781828347209400c4183aafa18d400c404982720d4200cc04900322ad4abe839a80930064024805b000a017411886750236167c28b4049803201244e7856514e2060c00c866f0cd62b5c5888a9683070064002822100b6005402190a50ada02dc0558a5d1416405c278809b13dd012633a8019000a00de051811a8033001402e805b002e005400c8043008a0184acf844d0462065c01b8049059618ec4a580ab095a060c4df87cf145e1dbc0d14183800a016c305805d0462129c4e389c51382060c2be96612d9a244c48b89bb114221dc9bf84f12daa26da165c0172b3e0054226819700b601741188043008a55f42c84049806e001400b959f002a11340cb805b00ba08c40218045009212bc4df8351138e448c0c1861322d10126002894b13061c0a01bc0172b3e005422681970e8a00dcc0c84fe806f001400b959f002a11340cb805b00ba08c431c80ab12961aac204801500b618e400b959f089a065c02e823100320184256863700860114396804906a200dc4864049800a252c00a805b01560174118928d0346006403084ad0092010c022868927c615dc3b984b105961dbc2d28a76889b1134ac18637091a18dc030863900b6010c022821501e317f4078444dab06016c02e805f2b3e01846348043008a0854002805d00b60124022844d0475164625784b180ba016c02f8061096114d67c386008a2f028c54b404d904e013227fc05b00c24fdcb70857689e30b141ad876b2795132e413835087531f341d444c78092010c41544b1923e0d42230c96f2fa90ea6023804507510e6e7a0882715ad0b5e3168062833f011c021876b068d001616b89af00ba016c0cf823b073608c4101913f133e118437d89a70092005400c8043008a01844cb894b09621edc26380ab131a13f42548615162a49948a8911520aa42fc0029260898f067c02d805d0ada08ea230c19f00b6017472e419f833e0b5c9b589ae833f0e6c263846108be067a230c2d7135e1184210897e88c3261c26384cb13160e6c46188c7115a067c3b684611356103c590419f898e132c16b89af002e005402180451366560c41389a3042a18dc0cf44cb85ae10744d744c78736005c00a92c912f6129e0218045095d102600585c487530f543cc439b85ae26bc02e805b075208ec00b839b002a08c4ad6981b033d0ea61cd8017002a010c022961f0c4625ea1cdc3a9073632544c443a9881225ec124899f094e017402d823b269e26cc16b89af00be2c8421b8565299626444bf83650cc60ea2253c4092c3e) (q (ReplayFast.packedGroup 6 0xc3c4958295054e45d2197c1ab012a046430c870302ba0e74af59127074245bc991807b01b611241cc80b5046205dc23f803b109e02e4187828d289211aa01dc1ab074245bc06d803b08920e6404a8119005a2194444895113620cba1cec095023203dc381432f899e462a0aec119012a1c0c0d584c9073a18640ae839f224e05a41978119012a08ec381439d812a0464264870302ea0e7411891cb0cea028c0e4439d812a1c0c07a84752ce9057604a811909924c8c381861902ba0cbe07a846d2ce9057608c80950e0606ac30c839f224e05a41ce916f02ba112433a8399046211b48ba8d7b054e135c495830f2df60cbc003884f0b3e176c48285d708fd112622481cf023202540d5854d8e0603a41cc80b504624b4c0b48619224e0e841cf916f09920cdc7b54449823202540d59323039e153422491268a9b046404a870309db02d4b2286d0899f43c42cf92e0852b046404a8703035621b423f844903560a548b7807b01b602540a9811909da219c4308851017259cc1878539275e45b414d94d71072462c26d84cf21e113b60d5895105b7168c8c4429581b6046404a81c309ca06ac14a8313090e1864276832f10a622cc1c3916d05b60d52276c1ab089307cc8c443b78356223a1c5c4ed09590d5e1ab86850cee3c821abcf1d0cfe3eea000c5f50d12480c8619153244e000491e42f784860ba4ac541598732056215ac2b503fa18b471d42b58c2a186c707424784220edc45b423389e61a4c8f441a3a6d6191a0cbc0f300310566248854d0d6252bc36982470a921cca06cc2b5034502662f681fc812f07fc409402b846629441a888b7046a00ac02bc057012e07740f08feb119a41f204bc1d9119a413a02bd1d1225e40340f988cd213500ae11a88b70466041c5288351060a00ac1ab803d012e595c11091d100a647340f981590b46426c2eb8089120e06640cb85fb05ee015c7a680d9013240dca18940d0646251c2a7852f0b8216ca17bc29105ee46dc1c48381071628cc3d895b32d3e463217bc73505420a5cad9903711fe467204bc8b7046a0d5c1a88305012e06fc0ee925c812f08cc182823508920e2445b8357007a00ac0838a5106a2474402991b72cae07cc0ab8735239a426c2d1808900ae066406c80e3012e50c4a0690370eee142c94582f721811cd614e838d2325112604a97eb147d0d5e8978449060908ce1a8830506ae08d41198c1486af08d41a88357119a07521abc7fd0ff60d5a119c8b703a208cc07487299e8a06b60d681ed03d241f20d6d08b03e644820d3c1ad034e06e486c4357a00a3bca182d57d057b2e4c41282bc84bf0d441148526814f0d5c162875520fe0c14053825f003119be337866b17010af615e8b908c6f04047be42bf857e55f45c045d18b16009a15fcb3d0ba20afc413856516f10afe21687450ea60ec4ac18b01286e2df434c82bf0b6650f44138b78857f0afc5af880f0e82290c646910522f9061634881848c430d6c16297948b5b15b4c108bd5215916862b485f68a271684039862087cf1a4413942b98eb65b2c15c851287af0f5c653957d104e32aa1ebc3d70cea028c0038b2087af55f465585ad07ae35441f38729194250f464e957d1956028cac18ca30c6e1cd465243e7aafa0f9c65543d78aca2eccabe8cab08d20f5a394c827194d0f5e6538235061506560ca83d68e2f09740dd81f730411c5617683c08cc33ae48b541d3a11242b408c81d2838f071c83d45b987be2a34b9345afa1ee4da42dc41ada2c206b487545ad951a0ee2295c9271d45129e0ba92d3247603a4b0097d287ef0a947ae431f87a2097c00143198fb228620cfc5ad033d0a3e0768a00809b0c640268caf0b5e367c5888d99051e34f487e8cfb106a0c7a147c319162236642d78d9f009a32bc3ae93e719f609b4217828f189224ec4559315105e0c7e98d8d8c851f16bc6cf804d195e0c649f38cfb04da2c446cc87670e92106ca2b9685094e0a3c22c8afb03fa2f74330812b22790c666d187170fee01346578da30b5e367c9b58405083a108469e8c49169a0c7c1a5831919f60f543e694b513021b245e18ee908d2209c295404d809a368441294071b450136394804d07ee2f7440f8da3169a209c00343f78e5234f438a804d1b3216bc6cf83f719f611746d1875926d62d34210889f18910fde6cc874b1b46607c031865507ed1d2e6cc866d07ef0fdc5a647298e2a0db4bb58aa30e5236843a294691cf61e7c2fe817e8e532a8c4fa47158e2a1ca45518da28e531c54acf87168e2b07f40268d991a7a1c546d18825085a36849b59583169a101430594948e2b07f40268d9908ba2d3440f8cfb17ba19841fb46fb8e8a4dac0058a6327f101360268b111b450136051804c8b5f16bcabe8da28b5f0ec438b431f8e2e0c7c37d81fc863f0ec46cf842d0b5e25ac942831e8b5f1eec41397d700c615946c6431f969a10b43fb86fb03fa3c9c2d7831e8df7560c31b804c863f0c7c65744f1a6ae162427883d686a7527407841fd86a607f46ac957d1c061bec33a83b1014637fc5b68df5000e1d645fb889f0f291beeabe86fa8e1b1994bbc41fd83fa4dac1a9ce01104a55f470141fd83fa0d4c70141fd96da07f45888df483fb4f9c689931b1b8e506c5fb870d198e106c63281fd298e22b443d470d8e1a2a8c701470d8e1a) (ReplayFast.packedGroup 6 0x3e647c58fbb00860f8499a822d15c65402016c07b27b659943aa802d0792039c13780a702de213411d86750f960722053c3710722045c8e585870e31010e11d80a70cea139c3b881c8807f000c7409607042d00b6a2983272939007e00f807b0e21007e001801d27b6007c466960f11b206d42538c42803f00749ed80030102039c10b801f0476472c385401f863e0dac33a864d03921f642ed85c30c3a1e9c4e84003803a4f6cb3287550102039c00f803f04120844b42802d01b2036c90d846502320c7c74085590aa204fc0218002823359949ed8755142503f690c84852455036e00e801f007e0824b32821101b2033419a40d9803a007c01f820927b606d457b8f1d05ea0e247b1808b890a3dda01fc8cd21d200ee3fe87f90ff617cc41293050075007e00e808101ce599477c88cd0412084400f802d8aba1b6200fc01f003a3be4466820904224f6cb4296651e7e0cd200fc01d1df22334b32820922d24f6c073845b2436007c8bb83d307a2156400c401f879a12148ba82f105ea000a00ec02d003a00fc00f403594ae176c3c7401f88960e248bb848922d1007601681ab08960e2400f81ab04fa00d400e802d01fa581c22592c50116581c2e084e70a9e167c36d81650c9e0c6c0e78211071a03642e0975301b6040409786c110d2226411f82930266046200fc1ab006a193c07e802d0f42091c00f812d0b821f542a792150a9258aa096c1ab005a1e8407e864f048e00d400e92c50117278c024401f835600b43d080fd0c9e091c06c810104fa00d436d8165003a0efc96285a3025e21ac422890b003e278c7a54035803a06ac327802d02e6260427989b4803b06ac13e808b003a070a017c49d077d007e8ec81a520ad007638e871f0aca06ac016844b071a036c14e80fd042203640ab8101007a0e140e786750c9e0724076859f025e21a44338899047e034c096801f003a04644778035005e169c35c84e70db6535cb1286b524cd022e33a81ab04fa193c22580fd005a159410281cf04220e3406c80db007a04040ab80ed0392167c0978869113208fc069801f011a022c09681190daa23bc01a802f853a00bc43393650ada22041c58489234904b60ab83a1025a21a412988ef035108fe1878337047e0462102c1ab04fa070e2b281ab01fa3b6484a41b18aa2225c3748934835703f401680e902de0824118415f8f3a1e9c2e1415da3fe16648a683a1246103f607e802d209a06948e79607229a06c49218389246205741cc83a123fe00b40b7815f125223fa0aec0fd005a4134b03914d0362490c1c49231071a47b414e810102ba073c04f415f890e48820aec02d209a069477891ce823323548d040fd807e00b42258471071209f206dd195034a407a06ccfef034a44da065c7cb00161f9a01fc02d01d205bc01f8205047619d40e480b98bba1e3a03cc0212a650146914846d247d00fe778802c80772174606402d805a1c0c074807b007600fc0808051039e0824264839f074a18640ba91cb0cea07242cf807914ae135c2ed8f4708fd01e681381ab21f501467db870301d208c40bb847f046a19d49698151005a01ec01f810103d2168c097886b1216175c26d90f1253e143201fd0cd03563fba01dc02d0e0603a401d84c9041257ac118823502ee19d423f805103563fbc01f905711b624047a5403f8e0603a401d84c9005a01440d58e7524a608249698619016a00fa028c70301d200ec264820904620544af5802d219a0404028812d03d24472028c02d1fc206c4272870301d200ec26495eb219a3acc10492d30c3208c40bb847f046a19d405a886b12163d2c878803f80a253cc2a98ed880771c0c074803f00f208ec2388475220e00ecb3a407980f21c0a01fc703007e01e60ba84710c3100fe01681ab0e0603a411d847108ea1864819803b85661042016c70301d23ffc86e803b007e08c41029127005a1a4c23f403f8076445c381403ba1ba3ffc381816902ee449c23f803b005a08d201dc70302ea186486e8fff0386139401d916d007e0146243967480771c0c1168169224e05dc23f817521ba3ffc01d80e9049e0e4c3d187af06d646242d192d10b862efc68d84450cce4ba4691403f85de0e0cb4b958312a500b60af8119012a1c0c074803b038613940d581cf041258542648fb710d2168c45f802d02ea186423683cf014245d414e916f22da0bbc6c0402d8232025401d961510c63d6c028883710d222fc07e803d02be1c0c0d5802d047619d403c803f0c3101e6236917501b2462c15180792e2500fe2bb918b09c63d1a01dc119012a1c0c0d58449007603a405c84c9007e11fc065912701fa0e7c1d2861922de05d48e58a570cea135c7be8fb68197046404a803b0e0601ee074820530c500fe38180e902ee01ec01f912680f702e4264807b073e186205cc7030412153203dc70301d205dc96991cb041219d426481c9074a176c52b916e8077046404a8703007621b423f403b8356046404a870300760574065912700f606ac08c80950e0600ec0ae80cb224e070c272838722da4c8c06d844912a2219ca6b8665231501ee0d582da8077046404a870302ba4c8c22481ab0c320e74af59127065e01ec42788650076254423f859f1e6e19d40e4407b823202540ae8703035618641ce95eb224e0e848b7932300f6036c22483990172))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4017804d09f6182cac180a31bf219a42ba85730a7e02ac4768d1712de39f2070c02f0ada016e138957d104a2dd2017c0e1051a00bc07085e50bce182cac1856d00b6513cbbc857500be155401884b10c02295c15797ce80b7182c01780e10d261594abe85e50bce560c0ce856d01460a142e3857500be012c3c1877d1af63eac7c388b900b61f34c1e86030aa9016e305870508ca155412e86348063513c29a402f81c200bc01885e50bce0a140aa819d0096016c3ed870111fa2eaa02dc04b1f563ccc02f402f81c2051c017805b08fa53d402f405b80620382017c1470c16560c2b680a330221554abe827d01c200bc148866d087207ecabe85e50bce1f84a2797790aea017c30086050156295c157953100521ebc126805b08cd00beabe860b2b0615b401786310c5e11f46e187e10cda042a0a3c69301c352d430580a301c21dac34a85650aea15cc2ab81472a62180430184cd094a216414987eb0e021e145269424852715cc34a857d00c2513a148d725173909f68ab852681c3182c34a81550ada12d42b985750c16560cabe80e10fd61c043c285090c9a05bc235829104f90386abe85750ae6155c2b2860b2b0615b4051857d02ea295c0308059289e1804070429195ba18c4af9427d8c16440c2439002846715cc2fb40e181c216cc13e82331b2909f641297168467370c6808cb5148236fa0aac56d0e5a182cac1838b2a621552070c6150c5a0ad470c8e3f19b2377c5208d26813b20945ad4031805e1a342f285e70ada028c33a85750aca1044284957d0062038424e809c81c3179c284944f0d1a179430085f71f0d027633a80a30ada179c2f2868d005e159420885750a1200c4119809d0ada1a34ac18554813b478c2459228806355f414882332b0606742e3828500961e0c3be89cd055a27e47d58f872b4200cc269972b04ba12740708b31066612bc04e91e302aa00c2070d657166100c68f1926520c2420493480e10061097615686032cae234a017c68d0bca179c2b680a3005e55f413e923b050a593c12e87030aca1bf4301849c84fb00bcabe868d0bce028c13e85750aca142424e944f0c0909f6017869304b909c6319863100990976346925701465324b2b95830ada15942df8bd52cd246b440881bb22ae14f42c68616805f1a3401796570d2616b2017c5e70bca0974142802f0d1a09c413e868d005e179c2f2825d050a16b4138c19d13021bf43ed944f0c0d0976017957d0d1a560c2f3856d04ba0a34085923b2c9e2c1c23582710e06228c9654271805e0a3408585e70d1a48ecb2b85ac84bb00bc2f285e70b8e09c4085c68d0bce028ca27810b04b90a362f38270805f55f4017856d0d1a560c2aa85e50bce028c14292290466122c8f1427d87663eda138c5750a1100be0518233005d09762ba82330d51094e14297c4805f1a342f3856d014616b42b2890904aa00ba123c47504e108fe24e8565180108f619b962e8423209c182420990520c12102c2bd13c617bc32141cd8386000a0d5c7cd035507264c094b48387080411a41aba96a26045e140d581aa1da442a41a9930252da0d3d20124460c4c85e4035940600d20cac1e90c6d06163d784f082cb028c37d415d83ce27f20abc1a70a8d04fe0b285d6827b09747eb413787be1c1a097c55d0ce104b65288a16823b000c991405b80b6065208cc7a7058d03ae21c83b881cf1bf436740db81d6503a06cc68d030901d6105921280df01bc03a40a781e614b2040c64b026d01e63f985ba80a30c0493d40438e4a0472020c13f143500fe5d586f91f5900ee59a8b2d10462cca01ac2cb0a2e1faa016c59902b9007e77c801d8fee00ea001c01d27b6000c00f82f5005a23347cc84751ec500b600e93db003e0bd4016807b006a00fc78e84731ec500fe00e802d27b6007c00194571d16581c01f81c900861b240204043a7b601ec1e492db11d205b44f1404180f60e8c3ef89e2807f00749ed801f005a581c1768e8b010259940a287cb007e1ebc0788393293a0f6c020833907810106073921b027a0a3201fc01d003e00b400193db00f60bd43d8837d039900d600e802d27b6007c03d800305ea16bc1c481cc805b00749ed801f00065994aa08217007e03340168f9924ba00d40e4867502461dd438a40359d1647b47cc93db0102599401a8f110082170201ac2f5244245347cc81cf05b208b402880a70b3e3e6453380f1222208f44a89535127100b601f80cd0006085c00e96652a824f6c00f945707920bd4176808101ce010c33a81c900a200b43e58079045a00d203cd49d067e03c439187b0805b007407380810006085c00f93db05ea0f24a2b96652a8200fc06680430cea07240288e8b072601e4078802d014f1f2c3d8402d805a3d8a028c7a30f5e1a4c2e140439e2208ec8e5816f25b6275c3d186cd0c3a048c028403f8006085c00e93db003e515c1e4966501ce486c01f855b0476472c09a816f25b61f5c3d18eeb06cd00fe001801d27b6007c17696651f322102016c46d1eed007e00e93db000653b400f88cd21d21fe43fd8ef91f323e2c2f984391d35007e00f801d27b6000ca76803f005a029c02187f906ce3e62053c01d007e00b43b4921a8087599490d850127b6039c2ad823b239605bc93d402d8ed60074b32954127b60f2400194ed01ce01ec01687f91df2) (q (ReplayFast.packedGroup 6 0x9361c3947904990a760359394851b07a40f6908284fb000c851424380064d748b441e5895e0792102c5b70631079610a852683bf1bf435741a386fa1ec20cac6290c4a0132032c4c500ca01120c1c511004d05e63298d888243088412f411b800e567c08d40d58ffa4dbc076898901a901a67d2834b00d1041623c90211f8903e618a90a9062242ca079c1e51bc9010616a802680630414018807300d60f7475e869b020a00c41ee947302de4dac020855d0aca09f2020c03107ba51cc1b6838f020a03cc501874900620f741b6838f0ffa1de43c28041059103ce0b780710ffa280c3bc86f904ce090c03e8ad111e2064a018c10515da00c2034c1210ca6541a018d36b020a0db42f7841100621f2c0c1872103be293431e80f9072201a4208936b2afa1704273801901e63f5c10240f98f961ff447e4031882217bc9b5810506da1ff4abe803101f2379432b92ed080229340c985fd0c8500c6abe84110bde041401895690346064a018c44302f255f420885ef26d604141b681950a125de4018828c832b03dc321819282f355f420885ef26d604141b69473071e05e407b80f301da064c16481950886190a0cad36b2a8a0654465872c832b09ac8ee826704861bfcad94179820a057628487ea820b0db4082815d07220e540bc804b055e3954a6287e12ef226f49768a3906824fac235415d86da05cc0ca815c852702ac3d9419583ca145a0aec0e70f9a0db43ef838f137a1f2c3ed87c702ba05cc08284f32ef2100451c846b068216fc2b285e882bb0db43fe945725da557c4c087df0fb60e3c9c79778820b0414a419657020a4bb439395b328ae0db40ca41058d7a13cc1b68459020a21b41518191041e0c041c8839502ba012c14980f30ad215c49b58643114e3f5c994829c8603595c151c10509e60db43fe9685080254dc39389ad032b0e441ca804b055e59b4133410586da13cc2ba815d0aca1a4c35e87fd130204140ca41e585663cca082c2d507f2211c1ac8105042906561b684f30aea0574b2b840082bb17dc1c8415982e6064a09fc0ef1409044e29884330bb104062e5805481f703ec44240ff8d9e1b2c00240e58af6257425d85cd2605015602d87ea809f0e44a398bab02261d0c0964043809e1a4402a804f03ca05a40b7804301ca3f9c7e9817d206a168c2098597205e14a4b1186b70c7d03960ba8177013f1e143f54043809e01540bb90311ce205d481d806b00e201cc3c2809f00862034238904a813f05dc0ba903b00aa40c43c2905f009e0a8c0f281692f2e3fb4080903b0842057404f847b20960c94072405582ea05dc02a804f0d2203fc243816f02ea3f5402781e502fa01cc09f84130b2e40e42948ad10c7e512ca8a413f82ea168c81f40ff82ea05a42438fe880ab121c81d404f809e08b409f819500aa0c1433e906080ab06540b48fef027e01542d1906080ab013c0b7819502fa05a47f78175027e08b40f280550cfa3eda033d7050fd21f2486940559fc203fc0338869117e40f420980a1204e165c82a886b1216494c73a81391e8e3d2c02a857920ae056404f4195809e08b40be819502724bc4ac180c6832b1a0c09fc04f045a05bc0bb905b1fbe06bc182867920b9013e0f2817d02de013c7db8526809f07940b78177063e0c040f28195009e19f41a8404f86263f240ba903d03ca04042d1806710d6242c433885110d222fc0a88675027e399c02784df09c6415cb20905520c6028429c84911122409a0cac1e5060204042d1806710c63d6c0be816902de05dc03585ed0cee22341a881952a8202e45ff430183ca05a40b78300862707940b4816f06260c061808526862707940b7817706260c7e82d8fdf035e149a189c07302ee05a40ba83130b822b8c2a786e306350c4e0f2817702de05f418985a326de18140588bff0bda04742934313a0c23edc82e8fe30de2167c2d2850d20b107960b481e5039e05a40ba8071064e3fa47df8ff103de3fac18f8312864f07a40f38326863f3dec18f94f2864f073c0ba8071207e3f2c827832b29e60c9a195ce79063e0c9e2439034863f0cac3a4867283cb07940f68ff08627121c7f341959fbe065426f84db1fb659fc7ee43019fde06bc7e641ad835a07d40fb81ef20e90bc63ec94f907890b6e0fb81f521050b2e84881f3224d0b1e05194e8856b2a342dc8bd881871ebc06142ada4ba07cc85d429d8a3a48a490289192189084e10981fc852b4be4a3942938d7a11449d7428d80fa09f63238192838342040e0907a84bb5a2c589906503ba1a82053c533014d08ce25e836082ab024461a86e6828f1a1c3d58c208243336c3248cd48217028c070c6750e6e1c6202fc03d1709016e2ba823280634bb411c8400805f00bc2b6805b01c200c4017814703fa182cac1957d1c26216425b86f300be04849448dcd0ebe042a02fc0e100b200c4154805e8063182cac1802f01c2051c0fe80a31bf255f470987bd00b209a43b286f31f0e1fac94485e70bca00c46e682530b8e19a463589691995051e30595830ada17ac2aa40e1828e182cac180a3005e03846fc8e0f0f8215b402685651b9a13ec25d875b2afa384c334877b0a7e1b8447588ed0fd63eac9c2931512de172c988837b0b6209a421283a52a22345a0a3c0e1005e182cac1957d1c2615946e68e0f0eb2028c6fc84bb0217) (ReplayFast.packedGroup 6 0x31b42e680bb0aba31820b8c753104e32420aad57d0ea60c040aa817118ed05563a2815482f355f43a98009060231e44138c8082e3209c6384165801652d2026c1430ea20134acf82bf02ab188c158414380120c041f641139cfe4cfa061c329050202dc399404d809a10949a7812d084a5eac089404d86020c14004804d0a82030c9a7404d809a030c18083050ea6560c9a7860b104e2c2c0968b351186232441994013062050c5ad412d8ea61fdc084cb070df206aa026c10906020c14061934f0099042606197aa816706c405940c381860024084957d17150426084957d025a05f42cf83b117361f04a6c95830c160ec4004830108ca52d42e5851f0c7e140418a412d8ea60424abe8b0b060205f41828009025a2d242f9845b166a230c464883328022d6cac1860b3062050e2ae8b68825b1154227817e8213107c2bf8301060a19243a985f1122e4dfc084957d1616519c5a44109aafa0c0418286490afe17c448b887f02122c8448988ad0ea62c2c0968451166a103c1d88b9a825b0c041828009046a612c8b5947126d5042622a8457089e149c59a822503f100a6123802881cb209c09c40c386020842026c8271691011600483010465005e0048301046a12f409091d08013005c4138008802f005c180804480130c040048017008b0c0c09c4009808a55f40048b6916ea4fdc5ad959f009a2cd41d88b9b0f86030c0b282be818705e4072404d808a55f400493f716b62dd45b48301134a2e0437583d9172d0116abe936b27ee1084484804500120be4210822906020ec40b2804d0186026c44a90130cfa405a061cc6d18c231dc64886510f820392026cd97009a16cc6e086510b9a237c21d406586fa2922022c0090602125a00bc74500ca005c00483010fee4dacac1959f107608d4090957d01ba474423484670ed61f34061804481bb320c6ec40c38bf213fa022c2d50e6604b416882cd00890196abe936b083a0c0429383510012019406183b12b06307c31c8be708422fcc27d8baf11521d041f488e081870c04265406586020d444138bd8802f4dac21280090fee4d3c00b80eb00461f3403282d50186037401180eb084a00243d7858302e208dc1348439021210ac6aa4109860210ac6b081091afe35b425d87c12622320c98792aa81870c041a8882706020d443fb8425269e005c01187cd001203ac03282d517fa030c06ec6010c1220143b5815481872fcc3d7858302e208dc6028269183e19442e6856f2621019639887250a22143cbc9837707c6162c3d84023941a0bfc21c8920802f109426380170e3a17f44034017884a131c00b85fb2b05005e21284c707e61c849a780090602180450888850c721ee43e48017087210c46888d2f1a06346469b8d230cb2039200bc30106a2209c3cf855e8013142cac1936b100a002400b87690d59005e28595832afa008c9b58805001217ec0d18301046a1fdc00b8065141a28c40a18226802f008c00495832d4a4dac402850b0fee002c06187c90fb63e743b480170d46491a061d36b0046560c00488050a161fdc16a80dc80cb142cac1957d00464dac40280090bf6068c18082350c7202fc03287cb0e42599c065816b01864e52032c30106a208d43fb806500ae4d44057c7cd0879019618082bd00ca025418082bd06a208d43fb842114621254015866d090501961808421098100261808023046a55f43fb92812a2a1e8421e800900ca0744263835104f602fa032c009004655f4acf824a8013008c3fb958326d62014180957d0a161364004806508d20e6c0c54065ab064dac40286390ea602bc0324009ab06545437e830126d6136401187f725021e8421e82352afa18e40e884c70a4e09ec60a8009015d09eeab282fe834f05b415741a3834611ac4dc846683471fdc518418b8ed21cca032c50b00c9050e17f830b124103763b486e68047008c9b540a186ce119405f4023862e560c31c850b06021fdc0d388050842008c3d09515031602843ed8c5109b23cdc49b9247101a5e641b240a18ad20c5cac183010c72069c285957d0626108401187a30f921e84a8a818f014204e440280dd0f0a158c2fb87ea81bb073c2858143041e119457d827b128e611426183310bee000600086810cfa03720a1c0bf06ce033415a879a817f322c8e8868924b5028618087f70402080c97c80f723961fac1c9878516462202011d583060218e43fb81a7062e0c4cabe80230fce1f8c1ed83dd03460e8c2fd82a31e7d008eac183010c721fdc0d3813908420c5c18981cf2afa14e426c8f37015e0c7c79f85fb031e00143d8895713be068c011830f04f603343c292e102862c5c1148eab0bfe02fc4278853117a22cc19291a7225602848cd4325890e46441aa431f82da27da18bc50b134a0c563e683010fee1d143b4878d0b021ccc58394b505ee26043644313883a110a15ac0710e0903ae07582b48083537c020840284c7098c54a430187ce560a00cc30100310c46117864d060327ec14942afa8f61f34503425f855e119a11fc1cf047d0486090825f044a0c12012c301004a377c5278df2860330345238c2085ab008400d8927008902ee3e080ba855f1f341d6414d934a05341f392f1055e542a164c0e9094a4402157c0972c6601f2151c4f501ee00620d3c83b0c7d03e607c81a6806f0c5c39480372125))) (q (ReplayFast.packedGroup 6 0xd0e00493ce867f0024b1d4137801204da19ac00913ad0cce0048e90830f00240c3433180122aba197c00909010cae00492da86530024965432780122be2192c00923e509460048250863f00244f8431b801220fa063c009018d0c5e00487a4862b0024be8431380125ed2185c0092d510c0e00488a68603002496042ff8012427217dc0090aa90be6004881a85ef002472842f58012108a170c0091a410b560048c0285a300246ea42cd80122fc215ec00917710ad60048bc4856300245c442af80122c22155c00916650a9e0048b7e854700245a3429f80122dca14cc00917310a3e0048b66851700245ac42818012190213dc0091c2509de0048d2c8497002472542478012308211bc009173908ce0048d38845300246be422580122f5a0fdc009183907e60048db683cb002466e41d5801233a20dfc0091c5906f60048d8a8377002472941b9801237ca0d8c0091b85068e0048c928317002471f41838012191a0bfc00917c905e60048bac82e3002460c415980122e5209dc0090c8504ce740852b1fad030e25f866f16d102a60048644810b002405482f5010a4b2a05bd4412a8a52da045c2d907aa030c12d80b9296e106c17d82ef02b205440b88a3102f2022c099957d016d04ce3e68abf2ac902de0048469111602dc09986df0c82031c600868f258a149a045c0c302b20dac09d86c708b6117c045417982b20f54061836b046a05dc0b486c708b63af4045417180120f541b583990ff619040638eb31eee3d8c73a82a101c60f3c45d84851eb6548c78e83b7003e1b5c77c41599f8652d2099c49b0b16060a05cc7cd017252d206dc16f02b1030ea5a83d506d60e4c3e680b9833a2602045c36b0f9a0f541e390ab0e9202647748f030eca21644ce80b9296e25f417482ef08d221b404589df0e6604cc05b8214811700243fd80c70c823d8c0458f1c817313a4ab1409986ea5b9a00dc01b229a453c76681cf219602640e88057225e495c0f0867b20fa036c2df85610ab60f9425691488133073c11a90cb013205c40b18959017102660e7914d046a453c0d680e901321654349914a8037453c0e780c3046a4be4a9981ad00361594bc740c383a2595c06141718aca129204cd14d229e073c0d6912125a2026206dcecd039e036a061d14d229e452c33e8ecd039e030c06dc305274a015c0df912e8187073c4bc86948173453c83e81e1225e073c4bc914f20fa078489780f7229a452c86583690b2a02e49a78b6b0cda2dd2048c92d283a074203cc1d51d46159a01dc57f0ec6197403c87890f2e1a7201cd0a30076066c01c81410e5606e40de907126023f2201cd607007100ee85181292122581c170401f94a2007a01cd39d037500b620d803080231d1c3b582cf12861ff401c856d0aba0f04008845508ae0a3c25e84550ffa00c411a9471077e0794182840d13c5004600482cf0ed615c42b587471312141c4a18537007215b42ae840328420244565804727fa00448e584a50d864e641a3824111a500463a389890aba15b401c876b059e250c283856b0a6e100ca1080911596011c2b880110f0e0cfcaa581550bee04e4155965713c500462ae85710ed61d1c29b82cf080600e42b594210ada250c4c485070ffa0f040488acb008e004446b85c713b216f41c6838702f600ecc10802c8077178c091402d801200ec063802c80230b3c3b5821b0eae0d1c13b80110b8e0a0c0b390d28123262416787fd0ed60c6c9b88343054e584405b828b0f921b3a01cc56d0aba1dac3a381710ffa0b3c22794d1012215ac043803906364dc41a180c3110900e62ae94d109460dcc3a38aab159600e496785bd070e036a0b8c5710ad61d1c055817102f2178c77341798ed614242e3878682e300240ce845d0ada15743b5817114362be42119001018e3eba0b8c0090ad615742b880ab08ba15b41ad89670246031c91f84872451050e004829f053218445bf412d801204b472586551c5904b6004865b0cda3882092c7c9024a126436740e5919e552205dc0090d5d013600488291455011600483511052209c61040179a4619246944013870e12ca004d57d26d601140aa8009060204b40a1812300263cdc27985f703f5004e180800926d601140aa812d0286048c02680170272560c0098753069e02ec11d80e481770f743f586f92b064dac05d804500ca0c040048155025a050c09187f70ef223c417b839302de07ea0aac7cb0016144a096c045002e560c3a2875306021fdc0b8812d07ba5a5c05d87850a461fac4988f3702da086a096c143025a560c180823b0e0a487400483010fee05544774171808a005c096936b083a560c3a2800906021fdc232832102ab148c31f412d8ea6256c7c1812c81cb08a40fd901723660e1c4a6404580d601b4ac18009060217bc31f401780124dac20e819b060208d400b85f302aa12f433040178602203c9b5841d01ca01140aa801708ce1364a5a41558ad20116ac1800906025e2c004804d26d610740cd8301046a1d4c3fb801708ce11a43e694b5107a26040224017a6d610740968023002d050eac1800906025e2a072d36b2b06002418080e50f96002c28985710c7d039618080e48027004c0a140bb8602002431f4013ab06567c0aa859f0c1605e4abe875300120c0405d8049191230fc21c801281770ec43a98171104e) (q (ReplayFast.packedGroup 6 0x3449cc82f500c2481c26a803e80c30184386939684bf1f5c1fb86f6848f02ec0e78351048e07443d087a70879091e05d87a7039e091c0c1425980721132123c52f016503fe31d848f01fd08961718aba834b3c8477e81a51cf107ee413811a837f06fc413811b054d06c6114824b087e09da06ec0dd18f505fe0d8862f04f505e608d809c82e3153ca73405586860f5c21b81bc80671c8c397986e801b01540fd80550d2600cc0b8800d00aa1c0417a85652afa016c37986f90dc210142b6819d0ba652d412f825929ce0b0202ac033005e016c139829e8067003420281710ada00bc3c280550bce1a342f282850b8e2c1c2318bb1269e3e540198565048e05fc1128179056a0a3418a84dc855b0bbc1c9400d801a0ab415e80550bce48ea15ec78500190ab600682ad0f0a0152156c00d02e200bc2f3868d0bca0a142e3831f238a11dc921957d08d10036006805b08f907ee3498054801b05c4017805b001a07ea127c16f28e507ee3489219090e48aa0b8c0310ada028c156957d049e091c0bf82d50fe21ef40b880550bce179414285c702f20af43a0843705761594146838309f65f544b4896f04d25b2c02c81fa82e3028c12782d50ada05fcabe86e10df21bcc0b881fb05960d32127d57d055a10142b688250066015437086f906e900ce2b6882517ce1cf40518c05069200bc2e585e70bca0d3414285c70f6a1d842bd8129177625844af82bb114223cc16e859b049e12a40198c1a855b55f415686f30df21b84202856d01460d341ba882502e205fc16a81fb05974ddc49288f91cda159414642c18aca15b4051892f06f620941ba42ad805e015434685e50d2615d42fb829e85470e0c0a68024853f42548de848b24190a36166957d0d75090e156914c83bb07d40ee91ce83b703a43c741a18cea06820e9c7cd054506860a6811a825b28ec08d412981ce55f441488251912028c2b68c7718aa31b43b0895f11e604a402a85cb0c1e127c25482c082531b8437c916482330eac1d7835281cf039c202803081cf105c04e406f80de1f8a068c42501d60d9c4d2870e808f161c0238118815b076c14682ca808301048b490a303da478a020d3670d1500e60e787fd046a010414080c7015a00e496280d10f8e5304588832c81a3031c14081cf046a31cc09091e28073073c11a8038815b031c14081cf060a00e6001803903a607b41214041839e08d4b428041062604a403180d10c62131c19980ad0f4214149af80e681a3010418981cf046a131c19987a126be04b406881830bf2039a094c829034102b60e78183015a04a20d0c0410626073c11a81a103a65b8432c865505a106861898333098e073c0c185f92afa039e1c280e586da1ff4a5a8b070f9a0f5407380e50df225f41e3404184220c140e7823506da5a143fe8209046e0be4157829f0f8e5e1ca6787b1054e2c842c585890b9a0d2c020845305560cb40959135225613646288364813b0e7c04e830503420e6215fc07300d6178c34d409d8ada068404e839f046d02760d0828b0522203c05182bf0aca0a3c04e87cd0f920ddc14c8b210d320dfa0d0c82510520c14148839f06ae028c3e681a1057d0e7e3e38356873b031c1408f8a873720a41cc41a9833a022ca5a83d5019606a21ccc827046d0d5e1ab809d04110d5e04e82c3860a209c1cc415980b621b43f3409d8aca15b40ac828b26be02720acc2a301460afc1488357051e13ec0ac86970e720b0c590837f073355f411b437f89f61d7c334842d2faa25bcbd682af2b861b84379877b05310b0e3fa82c30ec610a4abe891d08c208da1abc357104a55f45b44357904a0a44205802f2afa0a8c5cb8a3512c22394c118b74854715b40ce872d00661be49cd84ef0fca512c1bf4291854655f442d422f85222dd2116c357073204e4116822f0a123c221ccc3570cea04d4a6f86c310da29243f583fd07261be420d826686af05d41ab867510f90d5e02d8138863715948be42c587e200c213ec4af07e20702110c76b0e920b14043862083432cd45ba8237078600bc18d418b86ae3eca021cb8b073200a6021804d034238d4640827301461a542f385e50aca0a1424e818b005104a600181290e05062e60782210086062c20b827d1aee066c2f984690dba03448b48edf05ea127431989551b6509f60c5827d238a471c319849d0aba36ca13ec7fd181e062ca3883ef01a212744208db30c6609f40f6916880870e6c71a80a3073638d40218c81031607f4b7f87b5082e60242b68db321561d8471c895f0952164c479859b0dc204021cdc8290315087e3c594568343062c25082d90736303c1108273014615b401781a1015a4052021c18b0942087c0c5841505b2042c2b6802f1b6653ac0d081fd0152504c822896310ea49dc021859c87372e2c1ccc18b105238d4051811a866355f409141f9866236e441281f8866320a441381b084eb0cc46dc82d704950026b2b8008832f217c13a94f52f8a13d40cb439583e610221c6c4832c0e0762094d60702510e2e3f386650fc50e1623381cb08d5077e2b185a0800b1fec2e88004801300240ef4025801200920a3c009028d0e0e00493c485230024148437b80120f2a1bbc0090dc90dd600483b486d30024343434d80120d321b0c00911950036004800c86b30024249435580121b121a8c0092781) (ReplayFast.packedGroup 6 0x1040068039006d010600f804107ce007c006802f01590106013801d0262058c05940398072172c00f80270262174c01980408073009c436801f07ce00bc9354025804a007c1f3802f2311009601c8025003e0034021805d805e0f9c0564043804e0b1c00f4039803e0f9c01c40418ada02a201cc0412afa00e2020c02701d208c40bb807b03b500e601380e925a200340208043000500960139645016a1b4400f83e70072009c05a9645001a009407489c325a201740208809033e4ac411e405d804e03a4118817725a2270c01c96450006010c0cf85c1066e05c2021c00d028e04ac30f8042804b00340568025001a55f402089a505f6157440440418d3e5b840614025803e003402095a700ba0094588855b04260cbc3358316804b156c012405d8c62187c0fe4041803e0bec13883eb2dc20a8c0bf4039804e003401b813101d208c40bb82f1048a3bc49a7801d06d652dc37b825f25ce0904a6883390f420bd4019811713d2017424e4033aa2a0b2200ec01d1dfa010401c87fb0ff2009c00f800d00662b8c1b4812b00860f9c0d840338ff21ff423387a7001a48ec11880e900663a0c0f98eba803b007401c4041804e00340208f9f1dfa07ac0f38e9700f63b6a020c027001a01040f781ed03d23b3403d8e8c8083009c0068ef303ea07dc75d807b1d0500e63fe809c804f003400f80270ada1fec17d80a926f1009e00f80cf003e009c34a8027003e00340d3802f2589009e1f3801f846a009c006801f0502010200fc093007208d400f96070376027201cc093003e581c08880b1004e031c4668281023a0c1411a89e30126007c088800d0292048401c414986e61032090c16d016613cc38f80c9080104460138281046a00340138041818e010200fc235001a3a1c00687f90ffa009c00f951d097a069477e8305052217cc411830a803f007c0908f20803f1fe4013800d225a157409d8303003d024e013800d046a0a0406392c4804f003412c814f022218242c58583029205ac51187fb2c0e08d43d786b7013a52dc37b81bb05ea0cd419582e90126009a0a7c111046a003425782470c09044611a811114aa0032088c1112c0e14140a781ad134a052404e959900d61a940ad41ad84b200320a7c313029d0446088833282b7060c381415382b6054c8974033912613dc1dd8032826f06f409b907d03c244ba01bc1ad006d07660fd81d8811b02342a58846838f071c84042019dca093c91d41fb93c223420f8c13b0bf61fec3d841d183a2085c00641e584860b6c86281f122a901e6528800d00f2159c086809500ad07560c18fd68267066c52887a10bf604ca0dbc1e120de06dc7e341bf9fca185a0dec13703c607dc83b416382c61dfc3f541bb801a2334123870282ff08bc138817e8373068404e41b18c3e007a006d57d00190656a0d81951052209466f80a301c22c820cac19503724d3c0d841b9832a11640d8c1d503f62c820cad34b03aa028c41381e4830f06540c3403980720ff20d1c66313cd067e1b58292828711bc4d4413783ea0e52087c7fb073902de33a8142810b173c0424045816e043a006c00d008904ae407823e82130f9c1b040eb8baa119a072c425067903463e5819e814f1f2c275409b814e2422003c675000d0156153812b0555012602480550136209c21c825681374d3c022842b086a10c404d876b01ca06f4068823281cb4d3c022843501361dac218842b105235fc0688d2e8137337c41481d480ab0124006847508ee0152030c7cd2aca52d4102843c80ab4d3c051802f0ada01840be8055033a10c421c860d166a08cc68182b70e7a04a404d927705be21cc38995f080c3067421c934f00c2008c30683ff059e0adc194406181464d3c02ac05501ca03aa02ac1d3033a0adc0d54049809201540308825086610dc085809d16425344155406180aa4d3c085856d013a08dc5ad824900860184040c7ed16e9018612480a302164d3c18d405580924d3c02a876b2df6020408488251afe109c0308d2e821308a4216824a81031dac4138829037a04dc030c7cd0b021f340ce81a9035501569a7808100aa012e51d870e8093012c0be8049269e0184084839b060904262b68109008608dc5ad881916e904264128433086e0aac590876b01a10186024809c80ab015441489ec80934d3c03087fd28ae0124085810901030204413977681030cfc4148cdf085e34ba024c061031a012c0be810b0ed6073c068820100921dac0689457060211dc413804d0c2620a40d18233037e06c432495d70f9221c448881bb03f24e1404081cb0a0206e2100c76b0d7a032c03f8155070e0de4141835f2f7506c6a2b88271052068c3b5858105ee1cec367861301a20b3c0df86492bae21c448981f903965c7445784f903720ae40dd40d1a8ae1ff40d587cd0b010186025847508e211dc068806105ea06740d88827105206f44a481368363042c0ce82f501a21dac08d87cb12920cec4f2826303621d1c412861f02763112068c0551052046c05189ec80c34e641ad8201234e46a478283870441012e0c8809d00964d3c0d080d12732259cae1822b2f79012e0c8809d00964d3c0d080d0809701849fe847703220bd423891b5013a06841ea847708ea46a423891b5238e2054b0b91c70cfa012c8e140618322027423a847104024d3c0d0851b026a)))) (q (q (ReplayFast.packedGroup 6 0x240108009003a042c03b806080f3002400c8465064e1c2203bd61908f655fc1c883971e925be2037d61929010186386886d05e5013639887270e5e27a4172870d10da00ce032839280430bd439382d3059e0db409a847b2cda1c345a1400980420f9c0048381006601340ce87b0809b1e9c48d403380421e8405d4009806600243d08332801300cc20c80210012174cb8a403385020086030801d0216006401992930042085400e4021803a0084b3280032afa00cc09c862b0c4a0134b7083592435013609c8613009900ce3e5819d057e23f2010c06108960e24010806f00c2112c1c480330aba032caa08fa280df15b40194061806615b43614033803a00cc8c2810b0d8500ce00182fb0066061a025c03b027900e609a851b075205bc04040278bf60a02010c7c70ff2260475e40198032009ca6240198032008417a87fd00c20072013c021004e0bd43fe8076804f006403c82350f9a009c4c087fb14a201ba013c36b2c0e012c3e6801900f208d40108a5100f6246c3768a3104d6269401c8185004d01ee0838a510f9a066ca9584a3123655c4ab69705078e1acc0894079809601e497c804b0042006452894c500c30c94030407984e6012c00c807b00f21594a0e407b8032012c0278a51089e018203cc0190096013c010800d00f601e40419517061901e600c804b009e00cc03c407bac0e0064025804f00420034b14807a810709f401240798032003403c807b273a009412e83f1038d01ee38b8fd680f3008400c800d01124f6c0cc813d021a00ea010c01900f200640258a51146200b400c823500f6012c010819b026626942fd80db04a901ee00c804b004200343e98b1f2d4a4e1c0cd8893000a17ec0198083011208d40e09607026501e6016804e8097006400e40218042059404540218032106c0274019809619d408d814506d601e418c85870032170403e84e70621006603d804b0cea04b417a811b00f20c642c3858503ae00840a2803306d6176c2ef8311003209e404686f7023202941b19794811b012cba18675023601e418c8587028a04b4019836b0bb60c4413c845b0bbe006403d82f5070e096c17e8f8f01e23ba406086a7043101e603d804b0cea046c09682f5004205143ec836b0e361c8c3d385c900f20e4c4188f8f05de1e1c19a86b880f3012c33a811b028a057c2ed8575015500860a287d906d60e2403c88311f1e0234391815f02e6176c09380210d72094a046c981116a01f2040ca090655012e04084510095020603d82f50f9a06a203dc0b9298901e62e086fd0b9101de3e681c8809f013c00e4027801a00740138a510fde041c7609607146217ec0e0406f850206d2031c00d004a072c2ae809080ab003c011846700f22334614403bb042078c0fa81be801f003cabe82370076003421c800f2afa08dc02a8565042101560078077054e01ec04e803b001a55f411b8063055e0a3cbea896f12da22b4476937d270a531c590876b059e250c07d828b00aa020414c86f30f9201bc092408180760034007957d046e19b43de84bb1cda25742d886e102020c1203bc0a300ed01ee007957d046e0ac403b80a3005e0a9c3de857f01025d8403d408180760034007957d087208da01dc09d001e55f411b82110146003c01982b106da55f411b8063055e0a9c3de865f007610cc0408b2112d209a4136805905310206007803305620a9c2bf957d046e1ef4ad4817d034601ee2b2828e8077003c3fe82ab08a2018c01d4077801e0b0a031c02d0139003e4128209013a018c01687fd001e114401dc1d30355003eabe856d16b6018c0198b8b09fa027401681290e7e039c59a803b16425bec0be800f16e900eeabe80a317021f140198b8b005e027401681290e7e039c15d803b0aca2da2031c0e7006655f42b68b5b01462e2c2c7808080bb10441ae8756808b011407a805d06da03cc976405d80ba018c07a886d03fe19d43c7817880c703d411d957f239605bc179405d846a0804027c0330335011607a823904060d14a398391296e1e8c28c9324808722744ea8107072101063b5835b01d64e62019c3e70082010c01986030f420562021c0410aca003400e80b52c8a1294368802f149a0792020c14d0082010c0708033013a15141f3808d0c09010e02085650b7e0072020c04100860032020c04100660852021c04107ce00bc840404180820f9c2588695004205b40a5831d0371010600e94c900f900e60228099071d00de17a804e806706840c8809c80530adc0168466804f066c0134025826e076200fc943105a1cca003c00703a202ec3d0838a800f07444368033004a460492e81d1003e003410e80e9005206cc0d7904f22264e9c0b7802d000e08ea014c1d1003e00dc0064025803e00340e880250cea00a408d8037845a0272014c1d1004a1f2c0ac402583a2007c006821d004a00a40ed403383a2007c00681db043900a60e8801f001a4e7c10e4025a69e007c0068029004a5504b70827505fe00cc2d9862705ad00ce329866900c618b46c94025804a04e2014c1d1003e003410e81cd13d60034124809c804b27ac05b865307f5007e0e7801d804e02d4b22800d004a00dc00f80a30052007402e80e9006601dc2ab401d803a02bc0214029aafa028c006869f025606040144037804e13b40068041003e00dc0178f22806f) (q (ReplayFast.packedGroup 6 0x1e03883dd000e0bd401f8015000601ac00382f5064e0f74038810702de05cc0b38ebd002600140878017003e009c14085fd06aa060c00d818f0e6615744cc8a2d02121644396951904ce2ca200fc3dd000e0bd40b781731d7a004c15f80da802f1d1c0c3818301fa471200ac015002e1e045014017800e0bd41ee801502e63af41938003008a004c524838f021e5a5c3b580430e42064c08485fd002e1e141124015800e5a5c3b582f5064e000c022806b061a0f740388bab0722178405e80370e86292444e85fd064205b4498821a800f001c3c283dd002a1faa00ec39305de0e4200ac00707ba05cc7d582ad1f59001e3a4957d07ba01c400180190012005402c86f30eca1f247aa87e902ee05cc00b8281113a031c00389e4802f1fec00f4015802a01ac00c8005003a05b400b8281030615744b38a92802f01ac00a801d02da006c03883dd003205cc869949d000a178c09c874900e6000c25886bf113a031c26883910656185c29d827f304220441d085a9002e208c170401d802a0014038800300320afc09c801d0416083449780a0803b00143a482bf02720f74035800302f6041c00d801d05022754063818a803b006c00280030032063c00e836708ca086c069880b0aba060a00ec8031001006e00280190ed61da4549401587ba01ac03880030032025c526817702de070c11a934f21a6073c0728793293a005405387bf01a100561ee81cf269e039437780df0cfa04e2002c019002a119c00a8003000a041c7608019116e00940064005802a0064233801d002a000cb5293870336294400680130032009404488cd080e001400d85fd0042008c11387210fba120c61480dd05ea00ac3a492468047008400180150336003400e8a51004a233400d85fd044626140118057185243ac8978387007a464c0158153206e038c14d80288057000c528940f11060c8c41082f48053014c0018a51119a0d242da91d5061e4c5a011c0150032008a010c003002a066c006801d14a20094466801b0bfa3b0408a96a50112101c07f839305ea222c17489ff01ad00760018015270e003400c963300ea4e54a159351129e0584038859f003a008417a802300820e3414381b7233a47348db8053201a426c14b8a8f120e02fc2eb402180320054233401d8006005400c8a5100a9005600182c50029006e01d893e802b0054018840528ae00340018a510032012400d8747003a04f404a830d053a015a00ec00d003222dc06a8024803700340098003003255cc0fc893f116e00ac00d82230c5207748f140158062004c00a883b050100560068003002600649a8802503064dbc031401381b2000c009965700f9004e001801900121ff4085856d005e028c0069351002600540a09573005211aa009c003021600640519351001a1ff4466804a8013042c027400787223c74759832b04c1000e0268009050200740308013046a087c28d8003003255f4ac6846506ce47a407b80070475002600e9541006600740308021007200247578387008d002601c8061002608d410f800901023c440324047807200840ce801d1082004c11a8061043e000c00480192afa032c232836702461bd201cc03300c2004c3a4802100120c240778f1123960bca019c01300125864abf82f3002655fcb0c806100120bbc019400782d2001a00ec183003a01840098235043e000c00480192afa11941b38187099100760308013046a087c09a851b000606743a48019075204fcb3281690ece16aa001c19d00c2222c0098009046a146c09a821f0006141c2818407003a0ea401c8175072100760098235033a018444580030a0e140c203876b12ca0084420835b0e920024183801d04b608ec1378169022e1e8402382810d9a01da001c013046a00843b5806106b6146c0ce888b0e92002409f9791060e0e1c12d82652c9a007479b823b02a205a40c186190962031c004906b00c20d6c18782d9000611fc41b9675074e017c1508848803b03dc009c19d00d201843a4802100120074bc883070026268200ec061003a1d2401080872afa0184b42876b030601ba00ed57d00c20074b4280210032210403c876b0a86014203cc021001201e41e0870280f30084478406980c25a141ad957d00d101be004801906ce11942d7406980c2002400c97f700a20d9c042815680c30084004806100de007408582f50ffa01a438182810306141431188ef1da901a600e806100420ca4085851b040e01a400581551e2615a48984069803a042c28d91e9003a042c4bb806880ef048c7db4069803a042c09c806105ea0db4ad4847b283601bc00485d306660a040638fb700d259d2037c01d00c201bc03b80ca80df01bc03bc623121101be03082f506da1ff4004839302162424292811f0ef2026c62887ea80c30024030804d001204d403780ef1e22472c1c88bab0df25be2037d57d0042522c03c876b009a04d40108009003200fc436961923963c4c0748b1906810186740834f0d550136085801c804300243978727004201340308a1b0d55018602687270e5e286c0108009080a013417a83ef00923052026c0210e621c9c39784e111160134176957d00a3002400c846506ce3052026c7310e4e008439780090d560b9c175805107ba065a010c009003a042c010804d00de0182026c02100120132010c01d0216) (ReplayFast.packedGroup 4 0x5414a40078006000407b800702ea00548e59547082201740c8941b01b215b415982a9001a0652003c86d013e00640018097000e55f406c8565094a0022006c2fb05110026085802f03ca0032003c0070002000c00c81c3046a04d49a7874d043e0644004892b032a0ef407c8143020a071414480cb153204ea00ac05b046900260188000800f4be40014001800600040838007024d000600a957d0012000400181df0c462f5424b81d505ea0e1c3104015aafa00240008017000e000c00c836708ca077c311808f17aa125c382893f18521f2c1be81f0800300540008a49003a0bd41c84001802a001c00080ed02b9000600b801500364a7c09c80010006001c00c8b0d0435000600f8003000e006494f8b0d039e083c000401f803e1c0415296f90725007e00c90d30de6019a00dc00710f9005600b80150016110400b80150016000c0038019161a0bd43a4833500360cac25c82ed0f521e8c3d78371091a13fc44584652436086a00dc017002a000c00383350036007c22385fd0bf63a64064401f8502006e00b801500160bd43a483350006608425883310ed2157444e8251003a0a7a00bc2350009005600a801710da3f5a00bc39106de0dc400184b12d7100561c8837100060dbc3d78397000e0a040c1818f0a5216447d685712cb9))) (q (ReplayFast.packedGroup 3 0x86c1a383dd02da019a009c00700260d740008003032206340668123000e00043c28011304204bc09d4011871200d2006c0050002000c003803107e20fd40c4836d0ffa0064b4b8b0d0e0a60946c08563246a17144774009800a0004a0d811b0006001c01883f107ea004c0c88019001a002428a813b13c64384081808f03be12aa006c0070002506c009800303221d5c98c80c5001a04ecc0989e2801b1dac00087fd11e214840084009800a001c000941b002600c4001819105020004a0d811b000e004c001801913c64384081808f0aba07e2002c007000a00043e3800300620fc440e40078002000c003820307e2) (q (ReplayFast.packedGroup 1 0xfd41f8800700fe0554065800b00da3c4c126876b06be5ee2003c0030002001c01883f107ea0014a0d80190012221c006876b06ba1e1400880130e0a) (ReplayFast.packedGroup 0 0xf000200b40008003000a06341b680190062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40074 : (runProg 6 (evenMask 217) (s40074,get4 s40074 0) p40074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40074 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3174 64),(R Z6776 u111 111),(R u1 Z12 1)⟩,⟨Z733,Z4222,(R Z7602 u111 111),Z733⟩,⟨Z1498,Z5022,Z1498,Z1498⟩,⟨(R Z2342 u111 111),(R Z5766 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3469,Z6910,(R u65 Z202 65)⟩,⟨Z954,(R Z4570 u106 106),Z954,Z954⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5171,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u64 Z2464 64),Z6038,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3725,Z7114,(R u1 Z398 1)⟩,⟨Z1122,(R Z4759 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1900 117),Z5452,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 (R u120 Z2710 120) 124),Z6298,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨Z603,(R Z3982 u78 78),(R Z7367 u111 111),Z603⟩,⟨(R u90 Z1317 90),(R Z4875 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2102 57),Z5572,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2898 120),Z6538,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u111 111),Z6806,(R u65 Z31 65)⟩,⟨(R u32 Z761 32),Z4364,Z7656,(R u32 Z761 32)⟩,⟨(R u90 Z1544 90),Z5056,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2359,Z5800,Z2359,Z2359⟩⟩,⟨⟨Z251,Z3531,Z6941,Z251⟩,⟨(R u4 Z987 4),Z4626,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1720,(R Z5225 u106 106),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z464 u26 26),Z3759,Z7179,(R Z464 u26 26)⟩,⟨Z1157,(R Z4782 u78 78),Z1157,Z1157⟩,⟨(R u104 Z1951 104),Z5479,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2742 117),(R Z6340 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z651,(R Z4022 u78 78),Z7419,Z651⟩,⟨Z1349,Z4907,Z1349,Z1349⟩,⟨Z2194,(R Z5670 u106 106),Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z6594,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3357,Z6839,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z840 65),Z4403,Z7733,(R u65 Z840 65)⟩,⟨Z1567,Z5109,Z1567,Z1567⟩,⟨(R (R Z2397 u78 78) u106 106),Z5838,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨Z309,Z3589,(R Z7019 u111 111),Z309⟩,⟨(R u53 Z1033 53),Z4686,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1790,Z5266,Z1790,Z1790⟩,⟨Z2613,Z6184,Z2613,Z2613⟩⟩,⟨⟨Z532,Z3808,Z7239,Z532⟩,⟨Z1178,(R Z4819 u78 78),Z1178,Z1178⟩,⟨(R Z2000 u40 40),Z5524,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u53 Z2763 53),Z6424,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z668,Z4076,Z7444,Z668⟩,⟨Z1388,Z4958,Z1388,Z1388⟩,⟨(R Z2237 u111 111),Z5701,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z6716,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,(R Z6878 u111 111),(R u68 Z163 68)⟩,⟨Z903,Z4512,Z7799,Z903⟩,⟨Z1599,Z5147,Z1599,Z1599⟩,⟨Z2414,Z5981,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z345 4),Z3671,Z7068,(R u4 Z345 4)⟩,⟨Z1101,(R Z4739 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z5301,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z563 4),Z3877,Z7298,(R u4 Z563 4)⟩,⟨(R u120 Z1221 120),(R Z4851 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u104 Z2061 104),(R Z5550 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2821 53),Z6478,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z714,(R Z4150 u106 106),(R Z7480 u111 111),Z714⟩,⟨Z1450,Z4994,Z1450,Z1450⟩,⟨(R u124 Z2276 124),Z5731,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3098 124),Z6744,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u122 122) u128 128),Z6782,(R u1 Z17 1)⟩,⟨Z739,Z4246,Z7634,Z739⟩,⟨(R u32 Z1503 32),Z5030,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2347 u111 111),(R Z5772 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3489,Z6920,(R u65 Z212 65)⟩,⟨Z966,(R Z4588 u106 106),Z966,Z966⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5177,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u64 Z2473 64),Z6052,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3730,Z7128,(R u65 Z421 65)⟩,⟨Z1126,(R Z4766 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1909 117),Z5456,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z6308,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z637,(R Z3994 u78 78),(R Z7392 u111 111),Z637⟩,⟨(R u90 Z1326 90),(R Z4881 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u121 Z2126 121),Z5580,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2916 57),Z6554,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u32 Z3280 32) 64),Z6818,Z35⟩,⟨(R u32 Z774 32),Z4376,(R Z7682 u111 111),(R u32 Z774 32)⟩,⟨(R u32 Z1555 32),Z5067,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2363,Z5809,Z2363,Z2363⟩⟩,⟨⟨(R Z275 u78 78),Z3538,(R Z6968 u111 111),(R Z275 u78 78)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1729,Z5233,Z1729,Z1729⟩,⟨Z2580,Z6132,Z2580,Z2580⟩⟩,⟨⟨Z493,Z3780,(R Z7185 u111 111),Z493⟩,⟨Z1162,(R Z4802 u78 78),Z1162,Z1162⟩,⟨(R u104 Z1961 104),Z5487,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2747 117),Z6362,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z656,(R Z4030 u78 78),Z7424,Z656⟩,⟨Z1364,Z4914,Z1364,Z1364⟩,⟨Z2207,Z5678,Z2207,Z2207⟩,⟨(R u121 Z2941 121),(R Z6618 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3376,Z6848,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z851 65),Z4418,Z7744,(R u65 Z851 65)⟩,⟨Z1571,(R Z5128 u106 106),Z1571,Z1571⟩,⟨Z2402,Z5846,Z2402,Z2402⟩⟩,⟨⟨Z321,Z3595,Z7038,Z321⟩,⟨(R u117 Z1058 117),Z4702,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1802,(R Z5270 u106 106),Z1802,Z1802⟩,⟨Z2639,Z6194,Z2639,Z2639⟩⟩,⟨⟨Z541,Z3833,Z7257,Z541⟩,⟨Z1182,(R Z4825 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2004 104),Z5531,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6440 u111 111),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z672,Z4096,Z7453,Z672⟩,⟨Z1392,Z4967,Z1392,Z1392⟩,⟨(R Z2241 u111 111),(R Z5710 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6727,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3428,Z6886,(R u68 Z167 68)⟩,⟨Z917,Z4522,(R Z7827 u111 111),Z917⟩,⟨(R Z1603 u96 96),(R Z5151 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2418,Z5990,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z365 68),Z3682,Z7072,(R u68 Z365 68)⟩,⟨Z1107,(R Z4743 u78 78),Z1107,Z1107⟩,⟨(R u68 Z1853 68),Z5312,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2690 u60 60),Z6250,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z577 68),Z3881,Z7303,(R u68 Z577 68)⟩,⟨(R u57 Z1248 57),(R Z4858 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5554,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6494,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z718,Z4168,Z7504,Z718⟩,⟨Z1471,(R Z5002 u106 106),Z1471,Z1471⟩,⟨(R Z2290 u106 106),Z5737,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6753,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3219 64),Z6786,(R u65 Z22 65)⟩,⟨Z748,Z4322,Z7643,Z748⟩,⟨Z1510,Z5036,Z1510,Z1510⟩,⟨Z2351,(R Z5782 u106 106),Z2351,Z2351⟩⟩,⟨⟨(R u65 Z219 65),Z3498,Z6928,(R u65 Z219 65)⟩,⟨Z970,Z4594,Z970,Z970⟩,⟨(R u65 Z1689 65),Z5186,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z6072,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z428 65),Z3737,Z7141,(R u65 Z428 65)⟩,⟨Z1134,(R Z4772 u78 78),Z1134,Z1134⟩,⟨(R u117 Z1917 117),Z5463,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6316,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z641,(R Z4008 u78 78),Z7400,Z641⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4887 u78 78),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2145,Z5655,Z2145,Z2145⟩,⟨(R u57 Z2921 57),Z6570,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3335,Z6824,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z4388,Z7701,(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1559 32),Z5094,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2367,Z5818,Z2367,Z2367⟩⟩,⟨⟨Z281,Z3546,Z6978,Z281⟩,⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1762 u106 106),Z5250,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z6154,Z2598,Z2598⟩⟩,⟨⟨Z517,Z3787,Z7194,Z517⟩,⟨Z1166,(R Z4808 u78 78),Z1166,Z1166⟩,⟨(R u104 Z1965 104),Z5497,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2751 117),Z6402,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z660,(R Z4046 u78 78),Z7430,Z660⟩,⟨Z1373,Z4922,Z1373,Z1373⟩,⟨Z2214,Z5685,Z2214,Z2214⟩,⟨(R (R u121 Z2945 121) u122 122),Z6674,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3386,Z6856,(R u4 Z155 4)⟩,⟨Z877,Z4482,Z7769,Z877⟩,⟨Z1591,Z5132,Z1591,Z1591⟩,⟨Z2406,Z5862,Z2406,Z2406⟩⟩,⟨⟨Z329,Z3615,Z7053,Z329⟩,⟨(R u117 Z1065 117),Z4729,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,Z5278,Z1815,Z1815⟩,⟨Z2648,Z6206,Z2648,Z2648⟩⟩,⟨⟨Z546,Z3854,Z7268,Z546⟩,⟨(R u32 Z1193 32),(R Z4841 u78 78),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u104 Z2013 104),Z5537,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u117 Z2787 117),Z6454,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z706,Z4118,(R Z7458 u111 111),Z706⟩,⟨(R u90 Z1422 90),Z4972,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2264,Z5717,Z2264,Z2264⟩,⟨(R u121 Z3037 121),Z6733,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3451,Z6897,(R u68 Z171 68)⟩,⟨Z940,Z4548,Z940,Z940⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5158,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2423,Z6012,Z2423,Z2423⟩⟩,⟨⟨(R u68 Z372 68),Z3707,Z7078,(R u68 Z372 68)⟩,⟨Z1114,(R Z4749 u78 78),Z1114,Z1114⟩,⟨(R u68 Z1860 68),Z5423,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2694 124),Z6258,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z586 68),Z3885,Z7332,(R u68 Z586 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4863 u78 78) u106 106),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5560,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u117 Z2845 117),Z6502,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z722,Z4186,Z7568,Z722⟩,⟨Z1476,Z5010,Z1476,Z1476⟩,⟨Z2318,Z5746,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6761 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u111 111) u128 128),Z6791,(R u65 Z27 65)⟩,⟨(R Z755 u111 111),Z4342,Z7648,(R Z755 u111 111)⟩,⟨Z1520,Z5045,Z1520,Z1520⟩,⟨Z2355,Z5794,Z2355,Z2355⟩⟩,⟨⟨Z243,Z3505,Z6936,Z243⟩,⟨(R u4 Z980 4),Z4618,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),Z5220,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z440,Z3754,Z7163,Z440⟩,⟨Z1151,(R Z4776 u78 78),Z1151,Z1151⟩,⟨(R Z1945 u40 40),(R Z5472 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2738 117),Z6330,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4013 u78 78),Z7409,(R Z647 u78 78)⟩,⟨Z1341,(R Z4896 u78 78),Z1341,Z1341⟩,⟨Z2154,(R Z5663 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2928 57),Z6588,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3351,Z6831,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z809 u96 96),Z4398,(R Z7715 u111 111),(R Z809 u96 96)⟩,⟨(R u32 Z1563 32),Z5101,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2382,Z5827,Z2382,Z2382⟩⟩,⟨⟨Z302,Z3581,Z7004,Z302⟩,⟨Z1023,Z4670,Z1023,Z1023⟩,⟨Z1770,(R Z5258 u106 106),Z1770,Z1770⟩,⟨(R Z2608 u122 122),Z6170,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z523,Z3799,(R Z7199 u111 111),Z523⟩,⟨Z1174,(R Z4815 u78 78),Z1174,Z1174⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u53 Z2759 53),Z6414,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z664,Z4054,Z7437,Z664⟩,⟨Z1381,Z4935,Z1381,Z1381⟩,⟨Z2223,Z5692,Z2223,Z2223⟩,⟨Z2999,(R Z6690 u111 111),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3413,(R Z6866 u111 111),(R u68 Z159 68)⟩,⟨(R Z890 u26 26),Z4494,Z7787,(R Z890 u26 26)⟩,⟨Z1595,Z5140,Z1595,Z1595⟩,⟨Z2410,Z5966,Z2410,Z2410⟩⟩,⟨⟨Z334,Z3641,Z7059,Z334⟩,⟨Z1076,(R Z4733 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5290,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z6222 u111 111),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z555 4),Z3873,Z7294,(R u4 Z555 4)⟩,⟨Z1211,(R Z4847 u78 78),Z1211,Z1211⟩,⟨(R u104 Z2057 104),(R Z5543 u106 106),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2817 53),Z6462,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z710,Z4134,Z7470,Z710⟩,⟨(R u124 Z1430 124),Z4978,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2268 u60 60),Z5725,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3041 121),Z6739,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨Z175,Z3462,Z6905,Z175⟩,⟨Z947,(R Z4558 u106 106),Z947,Z947⟩,⟨(R u32 Z1617 32),Z5165,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u64 Z2457 64),(R Z6020 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3716,Z7098,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1118,(R Z4754 u78 78),Z1118,Z1118⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6280,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3974 u78 78),Z7353,(R u68 Z592 68)⟩,⟨(R u121 Z1279 121),(R Z4869 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5566,Z2083,Z2083⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6522 u111 111),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z728,Z4206,Z7593,Z728⟩,⟨Z1487,(R Z5014 u106 106),Z1487,Z1487⟩,⟨Z2326,(R Z5759 u106 106),Z2326,Z2326⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6769,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3183,Z6779,(R u1 Z13 1)⟩,⟨Z734,Z4226,(R Z7624 u111 111),Z734⟩,⟨Z1499,Z5027,Z1499,Z1499⟩,⟨(R Z2344 u111 111),(R Z5767 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3470,Z6913,(R u65 Z206 65)⟩,⟨Z956,(R Z4582 u106 106),Z956,Z956⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5172,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u64 Z2466 64),Z6040,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z401 1),Z3726,Z7120,(R u1 Z401 1)⟩,⟨Z1123,(R Z4760 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1903 117),Z5453,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z609,(R Z3984 u78 78),Z7373,Z609⟩,⟨(R u90 Z1319 90),(R Z4876 u78 78),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u121 Z2121 121),Z5575,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6544,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3267 64),Z6809,(R u65 Z32 65)⟩,⟨Z762,Z4366,(R Z7657 u111 111),Z762⟩,⟨(R (R Z1550 u78 78) u96 96),Z5064,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2360,Z5801,Z2360,Z2360⟩⟩,⟨⟨Z254,Z3533,Z6942,Z254⟩,⟨(R u4 Z990 4),Z4642,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1723,Z5226,Z1723,Z1723⟩,⟨Z2560,Z6122,Z2560,Z2560⟩⟩,⟨⟨(R Z466 u26 26),Z3763,Z7180,(R Z466 u26 26)⟩,⟨Z1158,(R Z4783 u78 78),Z1158,Z1158⟩,⟨(R u104 Z1952 104),Z5480,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2743 117),Z6342,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z653,(R Z4024 u78 78),(R Z7420 u111 111),Z653⟩,⟨Z1355,Z4909,Z1355,Z1355⟩,⟨Z2196,(R Z5671 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2938 121),Z6602,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3359,Z6840,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z843 65),Z4404,Z7737,(R u65 Z843 65)⟩,⟨Z1568,Z5110,Z1568,Z1568⟩,⟨(R Z2398 u78 78),Z5841,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z310,Z3591,(R Z7028 u111 111),Z310⟩,⟨(R u53 Z1038 53),Z4688,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1792,Z5267,Z1792,Z1792⟩,⟨Z2623,Z6186,Z2623,Z2623⟩⟩,⟨⟨Z535,Z3809,Z7244,Z535⟩,⟨Z1179,(R Z4820 u78 78),Z1179,Z1179⟩,⟨(R Z2001 u40 40),Z5525,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6430,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z669,Z4080,Z7448,Z669⟩,⟨Z1389,Z4959,Z1389,Z1389⟩,⟨(R Z2238 u111 111),Z5707,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),Z6718,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,Z6879,(R u68 Z164 68)⟩,⟨(R u90 Z905 90),(R Z4514 u106 106),(R Z7800 u111 111),(R u90 Z905 90)⟩,⟨(R Z1600 u96 96),(R Z5148 u106 106),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2415,Z5982,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z346 4),Z3674,Z7069,(R u4 Z346 4)⟩,⟨Z1103,(R Z4740 u78 78),Z1103,Z1103⟩,⟨(R u4 Z1838 4),Z5302,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z6242,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z564 4),Z3878,Z7299,(R u4 Z564 4)⟩,⟨(R u120 Z1224 120),(R Z4852 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5551,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u53 Z2822 53),Z6480,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z715,Z4158,(R Z7483 u111 111),Z715⟩,⟨Z1464,Z4995,Z1464,Z1464⟩,⟨(R u124 Z2278 124),Z5732,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z6745 u111 111),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u122 122) u128 128),Z6783,(R u1 Z18 1)⟩,⟨Z742,Z4248,Z7635,Z742⟩,⟨(R u32 Z1504 32),Z5031,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2348,(R Z5773 u106 106),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z213 65),Z3491,Z6923,(R u65 Z213 65)⟩,⟨Z967,Z4590,Z967,Z967⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5181,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R Z2476 u40 40),Z6066,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R u65 Z422 65),Z3732,Z7132,(R u65 Z422 65)⟩,⟨Z1127,(R Z4767 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1911 117),Z5457,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6310,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z638,(R Z3996 u78 78),Z7393,Z638⟩,⟨(R u90 Z1328 90),(R Z4882 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2128 121),Z5586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2917 57),Z6556,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,Z6819,(R u4 (R u1 Z36 1) 4)⟩,⟨Z780,Z4380,Z7693,Z780⟩,⟨(R u32 Z1556 32),Z5071,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2364,Z5810,Z2364,Z2364⟩⟩,⟨⟨(R Z276 u78 78),Z3539,Z6972,(R Z276 u78 78)⟩,⟨(R u68 Z1006 68),Z4650,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1734,Z5234,Z1734,Z1734⟩,⟨Z2581,Z6134,Z2581,Z2581⟩⟩,⟨⟨Z512,Z3782,Z7190,Z512⟩,⟨Z1163,(R Z4805 u78 78),Z1163,Z1163⟩,⟨(R u104 Z1962 104),Z5489,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2748 117),Z6370,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z657,(R Z4032 u78 78),Z7425,Z657⟩,⟨Z1368,Z4915,Z1368,Z1368⟩,⟨Z2210,Z5679,Z2210,Z2210⟩,⟨(R u121 Z2942 121),Z6622,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3382,Z6851,(R u4 Z152 4)⟩,⟨(R u65 Z854 65),Z4420,Z7750,(R u65 Z854 65)⟩,⟨Z1572,Z5129,Z1572,Z1572⟩,⟨Z2403,Z5852,Z2403,Z2403⟩⟩,⟨⟨Z323,Z3596,Z7044,Z323⟩,⟨(R u117 Z1059 117),Z4704,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z5275 u106 106),Z1808,Z1808⟩,⟨Z2645,Z6198,Z2645,Z2645⟩⟩,⟨⟨Z543,Z3835,Z7260,Z543⟩,⟨(R u32 Z1184 32),(R Z4838 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u104 Z2007 104),Z5533,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2784 117),Z6442,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z675,Z4102,Z7454,Z675⟩,⟨Z1393,Z4968,Z1393,Z1393⟩,⟨Z2242,(R Z5711 u106 106),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6728 u111 111),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3430,Z6888,(R u68 Z168 68)⟩,⟨Z926,Z4526,(R Z7843 u111 111),Z926⟩,⟨(R Z1604 u96 96),(R Z5155 u106 106),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2419,Z5992,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z366 68),Z3683,Z7073,(R u68 Z366 68)⟩,⟨Z1108,(R Z4744 u78 78),Z1108,Z1108⟩,⟨(R u68 Z1854 68),Z5420,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2691 u56 56) u60 60),Z6252,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z580 68),Z3882,(R Z7304 u111 111),(R u68 Z580 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4859 u78 78) u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5557,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6496,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z719,Z4170,Z7522,Z719⟩,⟨Z1472,Z5003,Z1472,Z1472⟩,⟨Z2295,Z5741,Z2295,Z2295⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z6755,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3220 64),Z6788,(R u65 Z23 65)⟩,⟨Z752,(R Z4332 u106 106),Z7644,Z752⟩,⟨(R u32 Z1514 32),Z5037,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2352,(R Z5788 u106 106),Z2352,Z2352⟩⟩,⟨⟨Z225,Z3500,(R Z6929 u111 111),Z225⟩,⟨(R u4 Z973 4),Z4596,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),Z5192,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2498 104),Z6076,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u65 Z430 65),Z3738,(R Z7142 u111 111),(R u65 Z430 65)⟩,⟨Z1135,(R Z4773 u78 78),Z1135,Z1135⟩,⟨Z1919,(R Z5465 u106 106),Z1919,Z1919⟩,⟨(R u53 Z2735 53),Z6318,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z644,(R (R Z4010 u78 78) u106 106),Z7402,Z644⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4888 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2147,Z5656,Z2147,Z2147⟩,⟨(R u57 Z2922 57),Z6582,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3337,Z6825,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z806 u78 78),Z4390,(R Z7702 u111 111),(R Z806 u78 78)⟩,⟨(R u32 Z1560 32),Z5095,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2368,Z5821,Z2368,Z2368⟩⟩,⟨⟨Z289,Z3550,(R Z6979 u111 111),Z289⟩,⟨(R u68 Z1013 68),Z4666,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1763 u106 106),Z5251,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,Z6156,Z2599,Z2599⟩⟩,⟨⟨Z518,Z3789,Z7195,Z518⟩,⟨Z1167,(R Z4811 u78 78),Z1167,Z1167⟩,⟨(R u104 Z1966 104),Z5498,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2752 117),Z6406,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z661,(R Z4048 u78 78),(R Z7431 u111 111),Z661⟩,⟨Z1374,Z4923,Z1374,Z1374⟩,⟨Z2215,Z5686,Z2215,Z2215⟩,⟨(R u57 Z2951 57),Z6676,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3388,Z6858,(R u4 Z156 4)⟩,⟨(R Z885 u26 26),Z4486,Z7772,(R Z885 u26 26)⟩,⟨Z1592,Z5136,Z1592,Z1592⟩,⟨Z2407,Z5868,Z2407,Z2407⟩⟩,⟨⟨Z330,Z3620,Z7056,Z330⟩,⟨(R u117 Z1067 117),Z4730,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,Z5283,Z1816,Z1816⟩,⟨Z2649,Z6208,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z548 4),Z3861,(R Z7284 u111 111),(R u4 Z548 4)⟩,⟨(R u32 Z1196 32),(R Z4842 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2016,Z5540,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z6456,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z707,Z4120,Z7459,Z707⟩,⟨(R u90 Z1423 90),Z4973,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2265 u60 60),Z5718,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u121 Z3038 121),Z6736,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3455,(R Z6898 u111 111),(R u68 Z172 68)⟩,⟨Z941,Z4550,Z941,Z941⟩,⟨(R u32 Z1614 32),Z5159,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2424,Z6014,Z2424,Z2424⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3710,(R Z7079 u111 111),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1115,(R Z4750 u78 78),Z1115,Z1115⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5424,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6260,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z3886,Z7333,(R u68 Z587 68)⟩,⟨(R u121 Z1274 121),(R (R Z4866 u78 78) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5561,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u117 Z2846 117),Z6508,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z723,Z4188,Z7574,Z723⟩,⟨Z1479,Z5011,Z1479,Z1479⟩,⟨Z2319,Z5752,Z2319,Z2319⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6764,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3259 u128 128),Z6794,(R u65 Z28 65)⟩,⟨(R Z756 u111 111),Z4344,(R Z7649 u111 111),(R Z756 u111 111)⟩,⟨(R u90 Z1531 90),Z5046,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2356,Z5795,Z2356,Z2356⟩⟩,⟨⟨Z248,Z3527,Z6937,Z248⟩,⟨(R u4 Z982 4),Z4620,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),Z5221,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6106,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z453,Z3756,(R Z7164 u111 111),Z453⟩,⟨Z1153,(R Z4777 u78 78),Z1153,Z1153⟩,⟨(R Z1948 u40 40),Z5473,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2739 117),Z6334,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4016 u78 78),Z7411,(R Z648 u78 78)⟩,⟨Z1343,(R Z4897 u78 78),Z1343,Z1343⟩,⟨Z2157,(R Z5664 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2929 57),(R Z6589 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3352,Z6834,(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),Z4400,Z7723,(R (R Z810 u78 78) u96 96)⟩,⟨Z1564,(R Z5105 u106 106),Z1564,Z1564⟩,⟨Z2388,Z5830,Z2388,Z2388⟩⟩,⟨⟨Z303,Z3582,Z7005,Z303⟩,⟨(R u53 Z1027 53),Z4671,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5259,Z1782,Z1782⟩,⟨Z2609,Z6172,Z2609,Z2609⟩⟩,⟨⟨Z525,Z3801,Z7223,Z525⟩,⟨Z1175,(R (R Z4816 u78 78) u106 106),Z1175,Z1175⟩,⟨Z1990,Z5521,Z1990,Z1990⟩,⟨(R u53 Z2760 53),Z6416,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z665,Z4056,Z7439,Z665⟩,⟨Z1384,Z4936,Z1384,Z1384⟩,⟨Z2224,Z5696,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R Z6692 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3415,Z6874,(R u68 Z160 68)⟩,⟨(R u90 Z895 90),Z4506,(R Z7788 u111 111),(R u90 Z895 90)⟩,⟨Z1596,Z5141,Z1596,Z1596⟩,⟨Z2411,Z5970,Z2411,Z2411⟩⟩,⟨⟨(R u4 Z335 4),Z3642,Z7063,(R u4 Z335 4)⟩,⟨Z1088,(R Z4734 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5291,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R Z6224 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z557 4),Z3874,Z7295,(R u4 Z557 4)⟩,⟨(R u120 Z1212 120),(R Z4848 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z2058 104),(R Z5544 u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2818 53),Z6464,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z711,Z4136,(R Z7471 u111 111),Z711⟩,⟨(R u124 (R u90 Z1435 90) 124),Z4991,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨Z2273,Z5726,Z2273,Z2273⟩,⟨(R u124 Z3086 124),Z6740,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3464,Z6907,(R u1 Z176 1)⟩,⟨Z948,(R Z4562 u106 106),Z948,Z948⟩,⟨(R u32 Z1618 32),Z5166,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2458,Z6022,Z2458,Z2458⟩⟩,⟨⟨Z387,Z3719,Z7103,Z387⟩,⟨Z1119,(R Z4756 u78 78),Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R Z5444 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2706 124),(R Z6282 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z595,(R Z3976 u78 78),Z7358,Z595⟩,⟨(R u121 Z1280 121),(R Z4870 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5567,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2892 120),(R Z6524 u111 111),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z729,Z4210,Z7597,Z729⟩,⟨Z1495,(R Z5019 u106 106),Z1495,Z1495⟩,⟨Z2328,(R Z5760 u106 106),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6770,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3204,Z6780,(R u1 Z14 1)⟩,⟨Z736,Z4228,(R Z7627 u111 111),Z736⟩,⟨Z1500,Z5028,Z1500,Z1500⟩,⟨(R Z2345 u111 111),(R Z5768 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3471,(R Z6914 u111 111),(R u65 Z207 65)⟩,⟨Z961,(R Z4584 u106 106),Z961,Z961⟩,⟨(R u32 Z1623 32),Z5173,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2467,Z6042,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z415 65),Z3727,Z7123,(R u65 Z415 65)⟩,⟨Z1124,(R Z4761 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1905 117),(R Z5454 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6304,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z615,(R Z3990 u78 78),Z7379,Z615⟩,⟨(R u90 Z1320 90),(R Z4877 u78 78),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u121 Z2123 121),Z5576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6550,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3268 32) 64),Z6813,(R u65 Z33 65)⟩,⟨(R u32 Z768 32),Z4368,(R Z7670 u111 111),(R u32 Z768 32)⟩,⟨Z1553,Z5065,Z1553,Z1553⟩,⟨Z2361,Z5805,Z2361,Z2361⟩⟩,⟨⟨Z257,Z3534,(R Z6943 u111 111),Z257⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1724,Z5227,Z1724,Z1724⟩,⟨Z2576,Z6126,Z2576,Z2576⟩⟩,⟨⟨(R u90 Z469 90),Z3775,Z7181,(R u90 Z469 90)⟩,⟨Z1160,(R Z4799 u78 78),Z1160,Z1160⟩,⟨(R u104 Z1954 104),Z5481,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2744 117),Z6350,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z654,(R Z4026 u78 78),Z7421,Z654⟩,⟨Z1358,(R Z4911 u106 106),Z1358,Z1358⟩,⟨Z2198,Z5672,Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z6610,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3373,Z6844,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z845 65),Z4414,(R Z7738 u111 111),(R u65 Z845 65)⟩,⟨Z1569,Z5113,Z1569,Z1569⟩,⟨(R (R Z2399 u78 78) u106 106),Z5842,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z315,Z3593,(R Z7031 u111 111),Z315⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,(R Z5268 u106 106),Z1796,Z1796⟩,⟨Z2634,Z6188,Z2634,Z2634⟩⟩,⟨⟨Z538,Z3823,Z7253,Z538⟩,⟨Z1180,(R Z4821 u78 78),Z1180,Z1180⟩,⟨(R Z2002 u40 40),Z5527,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6436,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z670,(R Z4084 u106 106),Z7449,Z670⟩,⟨Z1390,Z4964,Z1390,Z1390⟩,⟨Z2239,(R Z5708 u106 106),Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6719,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3425,Z6884,(R u68 Z165 68)⟩,⟨(R u90 Z908 90),Z4518,(R Z7812 u111 111),(R u90 Z908 90)⟩,⟨(R Z1601 u96 96),(R Z5149 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2416,Z5983,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z351 4),Z3675,Z7070,(R u4 Z351 4)⟩,⟨Z1104,(R (R Z4741 u78 78) u106 106),Z1104,Z1104⟩,⟨(R u68 Z1848 68),Z5305,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,Z6246,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z566 4),Z3879,Z7300,(R u4 Z566 4)⟩,⟨(R Z1229 u96 96),(R Z4854 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5552,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6484 u111 111),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z716,Z4162,Z7492,Z716⟩,⟨Z1469,Z5000,Z1469,Z1469⟩,⟨(R u124 Z2285 124),Z5733,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z6749,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3208 u128 128),Z6784,(R u65 Z20 65)⟩,⟨Z743,Z4250,Z7639,Z743⟩,⟨Z1508,Z5034,Z1508,Z1508⟩,⟨Z2349,(R Z5778 u106 106),Z2349,Z2349⟩⟩,⟨⟨(R u65 Z214 65),Z3493,Z6924,(R u65 Z214 65)⟩,⟨Z968,Z4592,Z968,Z968⟩,⟨(R u32 Z1627 32),Z5182,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u104 Z2491 104),Z6068,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u65 Z424 65),Z3733,Z7133,(R u65 Z424 65)⟩,⟨Z1128,(R Z4769 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1913 117),Z5458,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6312,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z639,(R Z4004 u78 78),Z7398,Z639⟩,⟨(R u90 Z1331 90),(R Z4883 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2131 u106 106),(R Z5653 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2918 57),(R Z6558 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3331,Z6820,(R u4 (R u1 Z37 1) 4)⟩,⟨Z791,(R Z4382 u106 106),(R Z7694 u111 111),Z791⟩,⟨(R u32 Z1557 32),Z5072,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2365,Z5816,Z2365,Z2365⟩⟩,⟨⟨(R Z279 u78 78),Z3540,Z6973,(R Z279 u78 78)⟩,⟨(R u68 Z1008 68),Z4652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u106 106),Z5247,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩⟩,⟨⟨Z514,Z3784,Z7192,Z514⟩,⟨Z1164,(R Z4806 u78 78),Z1164,Z1164⟩,⟨(R u104 Z1963 104),Z5492,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2749 117),Z6374,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z658,(R Z4042 u78 78),Z7426,Z658⟩,⟨Z1370,Z4919,Z1370,Z1370⟩,⟨Z2212,Z5680,Z2212,Z2212⟩,⟨(R u121 Z2943 121),Z6634,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3384,Z6852,(R u4 Z153 4)⟩,⟨Z859,Z4470,Z7759,Z859⟩,⟨Z1573,Z5130,Z1573,Z1573⟩,⟨Z2404,Z5855,Z2404,Z2404⟩⟩,⟨⟨Z327,Z3613,Z7049,Z327⟩,⟨(R u117 Z1062 117),Z4706,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R Z5276 u106 106),Z1813,Z1813⟩,⟨Z2646,Z6200,Z2646,Z2646⟩⟩,⟨⟨Z544,Z3837,Z7261,Z544⟩,⟨(R u32 Z1187 32),(R (R Z4839 u78 78) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u104 Z2009 104),Z5534,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u117 Z2785 117),Z6450,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z676,Z4114,Z7456,Z676⟩,⟨Z1394,(R Z4969 u106 106),Z1394,Z1394⟩,⟨Z2243,(R Z5715 u106 106),Z2243,Z2243⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6731,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3443,Z6889,(R u68 Z169 68)⟩,⟨Z935,Z4528,Z935,Z935⟩,⟨(R u32 Z1611 32),(R Z5156 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2420,Z5994,Z2420,Z2420⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3684,Z7075,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1110,(R Z4745 u78 78),Z1110,Z1110⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5421 u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R (R Z2692 u56 56) u60 60),Z6254,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z581 68),Z3883,Z7316,(R u68 Z581 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4860 u78 78) u106 106),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5558,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u117 Z2843 117),Z6498,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z720,Z4182,Z7535,Z720⟩,⟨Z1473,Z5004,Z1473,Z1473⟩,⟨Z2299,Z5742,Z2299,Z2299⟩,⟨Z3105,Z6759,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3221 64),Z6789,(R u65 Z24 65)⟩,⟨(R Z753 u111 111),Z4334,Z7645,(R Z753 u111 111)⟩,⟨(R u32 Z1515 32),Z5040,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2353,Z5789,Z2353,Z2353⟩⟩,⟨⟨Z228,Z3501,Z6934,Z228⟩,⟨(R u4 Z976 4),Z4614,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z5208,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6088,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3739,Z7148,(R u65 Z431 65)⟩,⟨Z1137,(R (R Z4774 u78 78) u106 106),Z1137,Z1137⟩,⟨Z1924,(R Z5466 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z6322,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z645,(R (R Z4011 u78 78) u106 106),Z7407,Z645⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z4892 u78 78),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2149,Z5661,Z2149,Z2149⟩,⟨(R u57 Z2926 57),Z6585,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3339,(R Z6826 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z807 u78 78) u96 96),Z4394,Z7707,(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 Z1561 32),Z5096,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2376,Z5822,Z2376,Z2376⟩⟩,⟨⟨Z290,Z3575,Z6997,Z290⟩,⟨(R u68 Z1015 68),Z4668,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1764 u106 106),Z5256,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2602,(R Z6158 u111 111),Z2602,Z2602⟩⟩,⟨⟨Z520,Z3792,Z7197,Z520⟩,⟨Z1169,(R Z4812 u78 78),Z1169,Z1169⟩,⟨Z1968,Z5501,Z1968,Z1968⟩,⟨Z2753,Z6410,Z2753,Z2753⟩⟩,⟨⟨Z662,Z4050,Z7434,Z662⟩,⟨Z1375,Z4929,Z1375,Z1375⟩,⟨Z2217,Z5688,Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z6678 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3390,Z6859,(R u4 Z157 4)⟩,⟨Z887,Z4488,(R Z7773 u111 111),Z887⟩,⟨Z1593,Z5137,Z1593,Z1593⟩,⟨Z2408,Z5956,Z2408,Z2408⟩⟩,⟨⟨Z332,Z3632,Z7057,Z332⟩,⟨(R u117 Z1069 117),Z4731,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z5284,Z1817,Z1817⟩,⟨Z2658,Z6214,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z551 4),Z3866,(R Z7287 u111 111),(R u4 Z551 4)⟩,⟨(R Z1205 u56 56),(R Z4843 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2022,Z5541,Z2022,Z2022⟩,⟨(R u117 Z2789 117),Z6458,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z708,Z4122,Z7461,Z708⟩,⟨(R u124 (R u90 Z1424 90) 124),Z4974,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2266 u60 60),Z5723,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3039 121),Z6737,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3456,Z6901,(R u68 Z173 68)⟩,⟨Z942,Z4552,Z942,Z942⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5163,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2454,Z6016,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z377 68),Z3712,Z7086,(R u68 Z377 68)⟩,⟨Z1116,(R Z4751 u78 78),Z1116,Z1116⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5429,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u120 Z2699 120),Z6262,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3951,Z7339,(R u68 Z589 68)⟩,⟨(R u121 Z1276 121),(R (R Z4867 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5564,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u117 Z2847 117),Z6518,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z724,Z4196,(R Z7575 u111 111),Z724⟩,⟨Z1481,(R Z5012 u106 106),Z1481,Z1481⟩,⟨Z2320,(R Z5753 u106 106),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6767,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u111 111) u128 128),Z6797,(R u65 Z29 65)⟩,⟨(R Z757 u111 111),Z4346,Z7650,(R Z757 u111 111)⟩,⟨(R u90 Z1533 90),Z5049,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2357,Z5796,Z2357,Z2357⟩⟩,⟨⟨Z249,Z3528,Z6938,Z249⟩,⟨(R u4 Z984 4),Z4622,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,Z5223,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z461 u26 26),Z3757,(R Z7167 u111 111),(R Z461 u26 26)⟩,⟨Z1155,(R Z4778 u78 78),Z1155,Z1155⟩,⟨Z1949,Z5474,Z1949,Z1949⟩,⟨(R u117 Z2740 117),Z6336,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4018 u78 78),Z7414,(R Z649 u78 78)⟩,⟨Z1346,(R Z4903 u78 78),Z1346,Z1346⟩,⟨Z2161,(R Z5665 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2935 121),(R Z6590 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3353,Z6835,(R u4 (R u1 Z90 1) 4)⟩,⟨Z811,Z4401,(R Z7724 u111 111),Z811⟩,⟨Z1565,Z5107,Z1565,Z1565⟩,⟨(R Z2395 u106 106),Z5831,(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨Z304,Z3583,(R Z7006 u111 111),Z304⟩,⟨(R u53 Z1030 53),Z4672,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1787,Z5260,Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z6174,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z526,Z3803,(R Z7224 u111 111),Z526⟩,⟨Z1176,(R Z4817 u78 78),Z1176,Z1176⟩,⟨Z1995,(R Z5522 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2761 53),Z6418,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z666,Z4062,Z7440,Z666⟩,⟨Z1385,Z4952,Z1385,Z1385⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨(R u57 Z3011 57),Z6713,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3417,(R Z6875 u111 111),(R u68 Z161 68)⟩,⟨(R u90 Z899 90),Z4508,(R Z7791 u111 111),(R u90 Z899 90)⟩,⟨Z1597,Z5142,Z1597,Z1597⟩,⟨Z2412,Z5974,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z339 4),Z3644,Z7064,(R u4 Z339 4)⟩,⟨Z1098,(R Z4736 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1828 4),Z5296,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,Z6234,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z560 4),Z3875,Z7296,(R u4 Z560 4)⟩,⟨(R u120 Z1215 120),(R (R Z4849 u78 78) u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5546 u106 106),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u53 Z2819 53),Z6468,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z712,Z4142,Z7472,Z712⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z4992 u106 106),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u124 Z2274 124),Z5727,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3087 124),Z6741,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3465,Z6908,(R u1 Z180 1)⟩,⟨Z950,(R Z4564 u106 106),Z950,Z950⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5167,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u64 Z2460 64),Z6034,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3721,Z7108,(R u1 Z389 1)⟩,⟨Z1120,(R Z4757 u78 78),Z1120,Z1120⟩,⟨(R u53 Z1879 53),Z5446,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2707 124),(R Z6284 u111 111),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z599,(R Z3978 u78 78),(R Z7359 u111 111),Z599⟩,⟨(R u90 Z1315 90),(R Z4871 u78 78),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u57 Z2089 57),Z5570,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6526,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z730,Z4212,Z7600,Z730⟩,⟨Z1496,(R Z5020 u106 106),Z1496,Z1496⟩,⟨Z2330,(R Z5761 u106 106),Z2330,Z2330⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6774,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3205 u122 122) u128 128),Z6781,(R u1 Z15 1)⟩,⟨Z737,Z4230,Z7633,Z737⟩,⟨(R u32 Z1502 32),Z5029,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2346,(R Z5769 u106 106),Z2346,Z2346⟩⟩,⟨⟨(R u65 Z208 65),Z3472,Z6917,(R u65 Z208 65)⟩,⟨Z964,(R Z4586 u106 106),Z964,Z964⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5176,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u64 Z2470 64),Z6044,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3729,Z7124,(R u65 Z418 65)⟩,⟨Z1125,(R Z4762 u78 78),Z1125,Z1125⟩,⟨(R u117 Z1907 117),Z5455,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6306,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z621,(R Z3992 u78 78),Z7388,Z621⟩,⟨(R u90 Z1325 90),(R Z4878 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u121 Z2125 121),Z5579,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6553,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u32 Z3274 32) 64),Z6814,(R u65 Z34 65)⟩,⟨(R u32 Z772 32),Z4374,(R Z7679 u111 111),(R u32 Z772 32)⟩,⟨(R u32 Z1554 32),Z5066,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2362,Z5806,Z2362,Z2362⟩⟩,⟨⟨Z270,Z3536,Z6967,Z270⟩,⟨(R u68 Z1002 68),Z4646,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1726,Z5228,Z1726,Z1726⟩,⟨Z2579,Z6130,Z2579,Z2579⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3778,Z7184,(R (R Z488 u78 78) u106 106)⟩,⟨Z1161,(R Z4801 u78 78),Z1161,Z1161⟩,⟨Z1957,Z5486,Z1957,Z1957⟩,⟨(R u117 Z2745 117),Z6358,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z655,(R Z4028 u78 78),Z7423,Z655⟩,⟨Z1363,Z4913,Z1363,Z1363⟩,⟨Z2200,Z5673,Z2200,Z2200⟩,⟨(R u121 Z2940 121),Z6614,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3375,(R Z6845 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z849 65),Z4416,Z7739,(R u65 Z849 65)⟩,⟨Z1570,Z5114,Z1570,Z1570⟩,⟨(R (R Z2400 u78 78) u106 106),Z5845,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨Z317,Z3594,Z7037,Z317⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R Z5269 u106 106),Z1797,Z1797⟩,⟨Z2635,Z6190,Z2635,Z2635⟩⟩,⟨⟨Z540,Z3830,(R Z7254 u111 111),Z540⟩,⟨Z1181,(R Z4824 u78 78),Z1181,Z1181⟩,⟨Z2003,Z5530,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6438 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z671,Z4092,(R Z7450 u111 111),Z671⟩,⟨Z1391,Z4965,Z1391,Z1391⟩,⟨(R Z2240 u111 111),(R Z5709 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6722,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3427,Z6885,(R u68 Z166 68)⟩,⟨Z913,Z4520,Z7813,Z913⟩,⟨(R Z1602 u96 96),(R Z5150 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2417,Z5986,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z361 68),Z3677,Z7071,(R u68 Z361 68)⟩,⟨Z1105,(R Z4742 u78 78),Z1105,Z1105⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5306,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R (R Z2688 u56 56) u60 60),Z6248,(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩⟩,⟨⟨(R u68 Z574 68),Z3880,Z7302,(R u68 Z574 68)⟩,⟨Z1235,(R Z4857 u78 78),Z1235,Z1235⟩,⟨(R u104 Z2065 104),Z5553,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6486,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z717,Z4166,Z7502,Z717⟩,⟨Z1470,Z5001,Z1470,Z1470⟩,⟨(R u124 Z2287 124),Z5736,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z6752,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6785,(R u65 Z21 65)⟩,⟨Z745,Z4252,(R Z7640 u111 111),Z745⟩,⟨Z1509,Z5035,Z1509,Z1509⟩,⟨Z2350,(R Z5781 u106 106),Z2350,Z2350⟩⟩,⟨⟨(R u65 Z218 65),Z3495,Z6925,(R u65 Z218 65)⟩,⟨Z969,Z4593,Z969,Z969⟩,⟨(R u1 Z1663 1),Z5185,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2493,Z6070,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z427 65),Z3735,(R Z7134 u111 111),(R u65 Z427 65)⟩,⟨Z1129,(R Z4770 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5462,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6314,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z640,(R Z4006 u78 78),Z7399,Z640⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z4884 u78 78),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2138,Z5654,Z2138,Z2138⟩,⟨(R u57 Z2920 57),Z6564,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3333,Z6821,(R u4 (R u1 Z38 1) 4)⟩,⟨Z793,(R Z4384 u106 106),Z7700,Z793⟩,⟨(R u32 Z1558 32),Z5091,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2366,Z5817,Z2366,Z2366⟩⟩,⟨⟨(R Z280 u78 78),Z3543,Z6977,(R Z280 u78 78)⟩,⟨(R u68 Z1010 68),Z4654,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,(R Z5248 u106 106),Z1761,Z1761⟩,⟨Z2585,Z6150,Z2585,Z2585⟩⟩,⟨⟨Z515,Z3786,Z7193,Z515⟩,⟨Z1165,(R Z4807 u78 78),Z1165,Z1165⟩,⟨(R u104 Z1964 104),Z5493,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u117 Z2750 117),Z6394,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z659,(R Z4044 u78 78),Z7429,Z659⟩,⟨Z1372,Z4920,Z1372,Z1372⟩,⟨Z2213,Z5682,Z2213,Z2213⟩,⟨(R u121 Z2944 121),(R Z6642 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3385,(R Z6853 u111 111),(R u4 Z154 4)⟩,⟨Z864,(R Z4474 u106 106),(R Z7763 u111 111),Z864⟩,⟨Z1590,Z5131,Z1590,Z1590⟩,⟨Z2405,Z5856,Z2405,Z2405⟩⟩,⟨⟨Z328,Z3614,(R Z7050 u111 111),Z328⟩,⟨(R u117 Z1064 117),Z4708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,Z5277,Z1814,Z1814⟩,⟨Z2647,Z6202,Z2647,Z2647⟩⟩,⟨⟨Z545,Z3840,(R Z7262 u111 111),Z545⟩,⟨(R u32 Z1190 32),(R Z4840 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u104 Z2010 104),Z5535,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u117 Z2786 117),Z6452,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z705,Z4116,Z7457,Z705⟩,⟨(R (R Z1418 u26 26) u60 60),Z4971,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2244,(R Z5716 u106 106),Z2244,Z2244⟩,⟨(R u121 Z3036 121),Z6732,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3445,Z6892,(R u68 Z170 68)⟩,⟨Z938,Z4546,Z938,Z938⟩,⟨(R u32 Z1612 32),Z5157,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2421,Z5998,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z371 68),Z3686,Z7077,(R u68 Z371 68)⟩,⟨Z1113,(R Z4746 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1859 68),Z5422,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2693 120),Z6256,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3884,Z7328,(R u68 Z583 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4861 u78 78) u106 106),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u104 Z2071 104),Z5559,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2844 117),Z6500,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z721,Z4184,(R Z7536 u111 111),Z721⟩,⟨Z1475,Z5005,Z1475,Z1475⟩,⟨Z2316,Z5745,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6760,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,(R Z6790 u111 111),(R u65 Z25 65)⟩,⟨(R Z754 u111 111),Z4338,Z7647,(R Z754 u111 111)⟩,⟨(R u32 Z1516 32),Z5041,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2354,Z5791,Z2354,Z2354⟩⟩,⟨⟨Z242,Z3503,Z6935,Z242⟩,⟨(R u4 Z978 4),Z4616,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),Z5215,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6092 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z436,Z3741,Z7154,Z436⟩,⟨Z1146,(R Z4775 u78 78),Z1146,Z1146⟩,⟨Z1942,(R Z5471 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6324,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4012 u78 78) u106 106),(R Z7408 u111 111),(R Z646 u78 78)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z4893 u78 78),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨(R u57 Z2927 57),Z6586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3341,Z6827,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z808 u78 78) u96 96),Z4396,Z7708,(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1562 32),Z5100,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2377,Z5826,Z2377,Z2377⟩⟩,⟨⟨Z301,Z3579,(R Z6998 u111 111),Z301⟩,⟨(R u68 Z1016 68),Z4669,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,Z5257,Z1765,Z1765⟩,⟨(R Z2607 u122 122),Z6162,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z522,Z3794,Z7198,Z522⟩,⟨Z1172,(R Z4814 u78 78),Z1172,Z1172⟩,⟨Z1975,Z5502,Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z6412,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z663,Z4052,Z7435,Z663⟩,⟨Z1379,Z4930,Z1379,Z1379⟩,⟨Z2219,Z5691,Z2219,Z2219⟩,⟨(R u57 Z2954 57),Z6682,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3412,Z6865,(R u4 Z158 4)⟩,⟨(R Z888 u26 26),Z4490,(R Z7779 u111 111),(R Z888 u26 26)⟩,⟨Z1594,(R Z5138 u106 106),Z1594,Z1594⟩,⟨Z2409,Z5958,Z2409,Z2409⟩⟩,⟨⟨Z333,Z3633,Z7058,Z333⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨Z1818,Z5285,Z1818,Z1818⟩,⟨Z2660,Z6218,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z554 4),Z3868,Z7293,(R u4 Z554 4)⟩,⟨Z1209,(R Z4844 u78 78),Z1209,Z1209⟩,⟨(R Z2029 u111 111),(R Z5542 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,Z6460,Z2806,Z2806⟩⟩,⟨⟨Z709,Z4130,Z7466,Z709⟩,⟨(R u124 Z1429 124),Z4977,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2267 u60 60),Z5724,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3040 121),Z6738,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3458,Z6902,(R u68 Z174 68)⟩,⟨Z944,(R Z4556 u106 106),Z944,Z944⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5164,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2455,(R Z6018 u111 111),Z2455,Z2455⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3713,Z7095,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1117,(R Z4753 u78 78),Z1117,Z1117⟩,⟨(R u68 Z1864 68),Z5430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2700 124),Z6278,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z590 68),Z3967,Z7349,(R u68 Z590 68)⟩,⟨(R u121 Z1277 121),(R Z4868 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2078 104),Z5565,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2848 117),Z6520,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z725,Z4198,Z7584,Z725⟩,⟨Z1485,(R Z5013 u106 106),Z1485,Z1485⟩,⟨Z2321,(R Z5754 u106 106),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6768,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3261 u111 111) u128 128),Z6802,(R u65 Z30 65)⟩,⟨Z758,Z4362,Z7655,Z758⟩,⟨Z1535,Z5050,Z1535,Z1535⟩,⟨Z2358,Z5797,Z2358,Z2358⟩⟩,⟨⟨Z250,Z3530,Z6939,Z250⟩,⟨(R u4 Z986 4),Z4624,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,Z5224,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z462,Z3758,Z7173,Z462⟩,⟨Z1156,(R Z4779 u78 78),Z1156,Z1156⟩,⟨(R Z1950 u40 40),Z5476,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2741 117),(R Z6338 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4020 u78 78),Z7418,(R Z650 u78 78)⟩,⟨Z1347,Z4906,Z1347,Z1347⟩,⟨Z2189,(R Z5667 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2936 121),(R Z6592 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3355,(R Z6836 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z814 1),Z4402,(R Z7727 u111 111),(R u1 Z814 1)⟩,⟨Z1566,Z5108,Z1566,Z1566⟩,⟨(R (R Z2396 u78 78) u106 106),Z5837,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z306,Z3586,Z7012,Z306⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1789,Z5261,Z1789,Z1789⟩,⟨(R Z2611 u122 122),Z6182,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z531,Z3806,Z7228,Z531⟩,⟨Z1177,(R Z4818 u78 78),Z1177,Z1177⟩,⟨(R Z1998 u40 40),Z5523,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2762 53),Z6422,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z667,Z4068,(R Z7441 u111 111),Z667⟩,⟨Z1386,Z4957,Z1386,Z1386⟩,⟨(R Z2236 u111 111),Z5700,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3012 57),Z6714,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,Z6876,(R u68 Z162 68)⟩,⟨(R u90 Z901 90),Z4510,(R Z7794 u111 111),(R u90 Z901 90)⟩,⟨Z1598,Z5146,Z1598,Z1598⟩,⟨Z2413,Z5978,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z340 4),Z3647,(R Z7065 u111 111),(R u4 Z340 4)⟩,⟨Z1100,(R Z4737 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1833 4),Z5297,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z6236,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z561 4),Z3876,Z7297,(R u4 Z561 4)⟩,⟨(R u120 Z1218 120),(R Z4850 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u104 Z2060 104),(R Z5549 u106 106),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u53 Z2820 53),Z6474,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z713,Z4146,Z7479,Z713⟩,⟨Z1447,Z4993,Z1447,Z1447⟩,⟨Z2275,Z5730,Z2275,Z2275⟩,⟨(R u124 Z3088 124),Z6743,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3467,Z6909,(R u1 Z186 1)⟩,⟨Z952,(R Z4566 u106 106),Z952,Z952⟩,⟨(R u32 Z1620 32),Z5170,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2461,Z6036,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z392 1),Z3722,Z7109,(R u1 Z392 1)⟩,⟨Z1121,(R (R Z4758 u78 78) u106 106),Z1121,Z1121⟩,⟨(R u53 Z1885 53),Z5447,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6294,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨Z602,(R Z3980 u78 78),Z7366,Z602⟩,⟨(R u90 Z1316 90),(R Z4874 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2095 57),Z5571,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6534,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z732,(R Z4214 u106 106),Z7601,Z732⟩,⟨Z1497,Z5021,Z1497,Z1497⟩,⟨Z2339,(R Z5763 u106 106),Z2339,Z2339⟩,⟨Z3158,Z6775,Z3158,Z3158⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40074 ok40074)
