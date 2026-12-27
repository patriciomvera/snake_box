import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s19573 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117005965339246620) (lf 155653) (lf 155653)) (node (lf 33538930286629) (lf 1117019159881777254) (lf 33538930286629) (lf 33538930286629)) (node (lf 107598678076773038304280644) (lf 1044919782925008922) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 1812062219) (lf 113256409186334) (lf 1812062219) (lf 1812062219)) (node (lf 5973352521) (lf 124804636573718) (lf 5973352521) (lf 5973352521)) (lf 15906480301) (lf 94567060045854)) (node (node (lf 10256777027746147745798) (lf 126452293746734) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101553901350691461298487368) (lf 15234203696) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8523800679) (lf 963882479369502796)) (node (node (lf 10625756950164884652056) (lf 1117004865827799116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711950553) (lf 76969840869388) (lf 16711950553) (lf 16711950553)) (lf 3277079) (lf 131949851967495))) (node (node (node (lf 1335435) (lf 1135030259721961500) (lf 1335435) (lf 1335435)) (node (lf 1405154423310975000) (lf 124803965485068) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 66528037642341) (lf 1044925280483147812) (lf 66528037642341) (lf 66528037642341)) (lf 3482023)) (node (node (lf 112709673787531) (lf 138546787336222) (lf 112709673787531) (lf 112709673787531)) (node (lf 6107537483) (lf 124804905009178) (lf 6107537483) (lf 6107537483)) (lf 62129454063665) (lf 8455962629)) (node (node (lf 14563877013) (lf 1080962874132430900) (lf 14563877013) (lf 14563877013)) (node (lf 8855446076609772716176) (lf 138002668585020) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1007707) (lf 113258623877198)) (node (node (lf 15503515811) (lf 113258154197070) (lf 15503515811) (lf 15503515811)) (node (lf 68725718491165) (lf 78068547059726) (lf 68725718491165) (lf 68725718491165)) (lf 3244337) (lf 123151745007644))) (node (node (node (lf 319495) (lf 94564711235614) (lf 319495) (lf 319495)) (node (lf 33538661785629) (lf 124804099604494) (lf 33538661785629) (lf 33538661785629)) (lf 811051) (lf 3359103)) (node (node (lf 1140973581) (lf 1117024657037197342) (lf 1140973581) (lf 1140973581)) (node (lf 121510062301381) (lf 15234203680) (lf 121510062301381) (lf 121510062301381)) (lf 679987) (lf 98964972404782)) (node (node (lf 33537051025429) (lf 131948912263226) (lf 33537051025429) (lf 33537051025429)) (node (lf 14832672917) (lf 1044959921408114758) (lf 14832672917) (lf 14832672917)) (lf 16712081633) (lf 1135024762768031830)) (node (node (lf 1400875) (lf 1117010363788755030) (lf 1400875) (lf 1400875)) (node (lf 8523571287) (lf 936830091722489876) (lf 8523571287) (lf 8523571287)) (lf 3547567) (lf 123151745138716))) (node (node (node (lf 1384583) (lf 6040272926) (lf 1384583) (lf 1384583)) (node (lf 98531217785703672605851654) (lf 124804502355988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1663147) (lf 8926216220)) (node (node (lf 1812127763) (lf 9298122878036193493036) (lf 1812127763) (lf 1812127763)) (node (lf 114912858300559) (lf 124805576097828) (lf 114912858300559) (lf 114912858300559)) (lf 9224480056518695862450) (lf 98964972716084)) (node (node (lf 18144022454295) (lf 9150512914241415659596) (lf 18144022454295) (lf 18144022454295)) (node (lf 972895731106496662) (lf 675616912067182604) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301) (lf 131948912345095)) (node (node (lf 1062944631225090188) (lf 136347898544218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332555800609) (lf 8117261029244364079126) (lf 53332555800609) (lf 53332555800609)) (lf 3293521) (lf 138546787074076)))) (node (node (node (node (lf 548871) (lf 1008923970718318620) (lf 548871) (lf 548871)) (node (lf 93091568025198314593337380) (lf 1135043453995942008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 57731273252903) (lf 990876586591354906) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 13624254603) (lf 113258154016798) (lf 13624254603) (lf 13624254603)) (node (lf 14027399367) (lf 1130517865746268182) (lf 14027399367) (lf 14027399367)) (lf 7584211023) (lf 9060171806)) (node (node (lf 1677910037) (lf 98962086772788) (lf 1677910037) (lf 1677910037)) (node (lf 101553901350691461298454544) (lf 124809065988144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2040055) (lf 112159246549068)) (node (node (lf 2617548835) (lf 1035940072937799756) (lf 2617548835) (lf 2617548835)) (node (lf 6107521051) (lf 990868890009960460) (lf 6107521051) (lf 6107521051)) (lf 3244321) (lf 136348368355448))) (node (node (node (lf 1089541) (lf 136347495727132) (lf 1089541) (lf 1089541)) (node (lf 11511308765289616048152) (lf 1022431474018287628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136905372803303) (lf 120952453562416) (lf 136905372803303) (lf 136905372803303)) (lf 3408249)) (node (node (lf 918813498284261508) (lf 1117015860944044062) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 13758980235) (lf 1022431474957811738) (lf 13758980235) (lf 13758980235)) (lf 132507057856721) (lf 94566925844524)) (node (node (lf 50031738724379) (lf 9150620987438333214772) (lf 50031738724379) (lf 50031738724379)) (node (lf 1761491) (lf 138003473989692) (lf 1761491) (lf 1761491)) (lf 14020088513050675347548) (lf 1080977169192976462)) (node (node (lf 3288670247) (lf 1008923970718351446) (lf 3288670247) (lf 3288670247)) (node (lf 138553499295948) (lf 7969741115451901263886) (lf 138553499295948) (lf 138553499295948)) (lf 3473717) (lf 136347495153692))) (node (node (node (lf 1368199) (lf 123151745138718) (lf 1368199) (lf 1368199)) (node (lf 11658900734476825231388) (lf 1022425976594284558) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1941731) (lf 3473791)) (node (node (lf 2214731789) (lf 136347898544158) (lf 2214731789) (lf 2214731789)) (node (lf 121509793800333) (lf 124807857881120) (lf 121509793800333) (lf 121509793800333)) (lf 2007267) (lf 117656670355502)) (node (node (lf 51131384569883) (lf 1117015860944044090) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098999269854691476) (lf 1130524466708447312) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 138555110064352) (lf 131950321729626)) (node (node (lf 11611234467) (lf 1135030259721961562) (lf 11611234467) (lf 11611234467)) (node (lf 8523571231) (lf 738671706776043540) (lf 8523571231) (lf 8523571231)) (lf 3342661) (lf 8456093724))) (node (node (node (lf 1384581) (lf 136347495383070) (lf 1384581) (lf 1384581)) (node (lf 7896134315035445444742) (lf 1022431474555158548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194637) (lf 8926298140)) (node (node (lf 7748434236364146507923) (lf 94566456524844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 936862535504150670) (lf 1022435873675477028) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121131061) (lf 1135006071070359604)) (node (node (lf 2214846487) (lf 8265105227498765598796) (lf 2214846487) (lf 2214846487)) (node (lf 1108003719927611542) (lf 693631312455745548) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162383) (lf 138547391594596)) (node (node (lf 26941189316623) (lf 1117015860944076896) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709890961617) (lf 891795194289553430) (lf 123709890961617) (lf 123709890961617)) (lf 3277145) (lf 1008918473160097820)))) (node (node (node (node (lf 286739) (lf 6711623708) (lf 286739) (lf 286739)) (node (lf 134152566751380) (lf 1022401787203895308) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076870067985174806694) (lf 4026925088) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 1155085) (lf 1080981565829988382) (lf 1155085) (lf 1155085)) (node (lf 14564270277) (lf 124804904779802) (lf 14564270277) (lf 14564270277)) (lf 8523735119) (lf 6040043527)) (node (node (lf 2214797333) (lf 9298122882434240004148) (lf 2214797333) (lf 2214797333)) (node (lf 114912858316945) (lf 124807723647032) (lf 114912858316945) (lf 114912858316945)) (lf 2039929) (lf 1117004866700378188)) (node (node (lf 88253503491431971867082756) (lf 1135019264740130892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68725987057755) (lf 666610812324053006) (lf 68725987057755) (lf 68725987057755)) (lf 3227941) (lf 138546921832455))) (node (node (node (lf 565253) (lf 126452293746716) (lf 565253) (lf 565253)) (node (lf 94905178115550791936065562) (lf 1022398488803180558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117020816129196200) (lf 1044949469739221052) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3187075)) (node (node (lf 81604190059559036492267526) (lf 131948912345118) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 42336231399437) (lf 1022438072027676698) (lf 42336231399437) (lf 42336231399437)) (lf 958563) (lf 927836090164428844)) (node (node (lf 1269906) (lf 9298276004821570879540) (lf 1269906) (lf 1269906)) (node (lf 14430134419) (lf 1130517868833275972) (lf 14430134419) (lf 14430134419)) (lf 114852565098911132447113276) (lf 1008923973201428566)) (node (node (lf 3825541157) (lf 117656200626262) (lf 3825541157) (lf 3825541157)) (node (lf 6510305311) (lf 693635710233821204) (lf 6510305311) (lf 6510305311)) (lf 3309881) (lf 94561892663324))) (node (node (node (lf 204807) (lf 98959939239966) (lf 204807) (lf 204807)) (node (lf 55530505150531) (lf 1044959917650018318) (lf 55530505150531) (lf 55530505150531)) (lf 1958115) (lf 9060515845)) (node (node (lf 5436088337) (lf 7896017206044386557996) (lf 5436088337) (lf 5436088337)) (node (lf 8707854109071898132620) (lf 124809065988128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023651) (lf 136348368306222)) (node (node (lf 33537319477261) (lf 126452293746746) (lf 33537319477261) (lf 33537319477261)) (node (lf 1761367) (lf 1044959922884509788) (lf 1761367) (lf 1761367)) (lf 3178761) (lf 123154228609120)) (node (node (lf 26941055082509) (lf 8456536154) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843297) (lf 972858889278521364) (lf 1843297) (lf 1843297)) (lf 3260743) (lf 98962757812252))) (node (node (node (lf 1646737) (lf 112156226453534) (lf 1646737) (lf 1646737)) (node (lf 1646665) (lf 1044959918052671508) (lf 1646665) (lf 1646665)) (lf 7315693613) (lf 131948911755271)) (node (node (lf 10182836929063844724740) (lf 1080958477025542188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071970524325265550) (lf 124805710315558) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2040053) (lf 8926298170)) (node (node (lf 2080595983) (lf 1080976068271882316) (lf 2080595983) (lf 2080595983)) (node (lf 12691900407449987498056) (lf 76969035431948) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3178773) (lf 1117019159478976517)) (node (node (lf 11216124826914795094032) (lf 1080987064327864416) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709823844560) (lf 84666153697306) (lf 123709823844560) (lf 123709823844560)) (lf 3391835) (lf 1117004865827602460)))) (node (node (node (node (lf 1597573) (lf 8456454172) (lf 1597573) (lf 1597573)) (node (lf 1466519) (lf 1022407284762116108) (lf 1466519) (lf 1466519)) (node (lf 57731273498697) (lf 118753161871392) (lf 57731273498697) (lf 57731273498697)) (lf 3375473)) (node (node (lf 81000834017446539126980612) (lf 123151745499166) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15638143177) (lf 124804904910874) (lf 15638143177) (lf 15638143177)) (lf 16175194319) (lf 136348502523934)) (node (node (lf 5972959257) (lf 1135006070466101300) (lf 5972959257) (lf 5972959257)) (node (lf 8855446076609906966728) (lf 124809334456376) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16712016089) (lf 112159112544332)) (node (node (lf 774711505958748292) (lf 1135020364117262414) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 68725718605853) (lf 8117243010447808053262) (lf 68725718605853) (lf 68725718605853)) (lf 3375405) (lf 112155286552604))) (node (node (node (lf 1613957) (lf 136347898544156) (lf 1613957) (lf 1613957)) (node (lf 68723570860085) (lf 124804099473422) (lf 68723570860085) (lf 68723570860085)) (lf 892971) (lf 3416479)) (node (node (lf 927820697673220230) (lf 1080990361923141662) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 51132458639373) (lf 124805710135328) (lf 51132458639373) (lf 51132458639373)) (lf 974931) (lf 1080958476085460999)) (node (node (lf 18143888236557) (lf 1117010363385823290) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443482329) (lf 1022431477910601798) (lf 16443482329) (lf 16443482329)) (lf 16980582641) (lf 1035945571099918422)) (node (node (lf 7046897705) (lf 1080981565830103126) (lf 7046897705) (lf 7046897705)) (node (lf 8523620431) (lf 8559982885914686996500) (lf 8523620431) (lf 8523620431)) (lf 3522875) (lf 1135001672419213340))) (node (node (node (lf 598057) (lf 1080962874132037662) (lf 598057) (lf 598057)) (node (lf 13758963909) (lf 137998641659924) (lf 13758963909) (lf 13758963909)) (lf 1859787) (lf 8925855772)) (node (node (lf 14026940557) (lf 1008900880973905964) (lf 14026940557) (lf 14026940557)) (node (lf 5436465223) (lf 127558583386144) (lf 5436465223) (lf 5436465223)) (lf 2056371) (lf 98964972453940)) (node (node (lf 51129237020685) (lf 927853679464792140) (lf 51129237020685) (lf 51129237020685)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (lf 3293449) (lf 123154228822112)) (node (node (lf 90673421238059478307651596) (lf 1117024657037197402) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510288977) (lf 1044916484390223892) (lf 6510288977) (lf 6510288977)) (lf 3178833) (lf 98964502642716))) (node (node (node (lf 7379454317793767374980) (lf 112158642372638) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7047028807) (lf 137998775877654) (lf 7047028807) (lf 7047028807)) (lf 16175177933) (lf 8455946245)) (node (node (lf 12147957909) (lf 98964502642734) (lf 12147957909) (lf 12147957909)) (node (lf 62127843418185) (lf 1022435873809694758) (lf 62127843418185) (lf 62127843418185)) (lf 2007221) (lf 8926511162)) (node (node (lf 53328528777241) (lf 9298167931624653324364) (lf 53328528777241) (lf 53328528777241)) (node (lf 15101272279) (lf 972854491231813644) (lf 15101272279) (lf 15101272279)) (lf 3293461) (lf 126452293746695)) (node (node (lf 1482931) (lf 131949851967588) (lf 1482931) (lf 1482931)) (node (lf 1892579) (lf 990876586591125530) (lf 1892579) (lf 1892579)) (lf 3318163) (lf 113255738097692))))) (node (node (node (node (node (lf 90119) (lf 1135020364117164060) (lf 90119) (lf 90119)) (node (lf 33538930286613) (lf 1135033558391292006) (lf 33538930286613) (lf 33538930286613)) (node (lf 107598678076773038304280612) (lf 84666422329370) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 9597722763) (lf 1080977167783411742) (lf 9597722763) (lf 9597722763)) (node (lf 7047094345) (lf 1022424877619511318) (lf 7047094345) (lf 7047094345)) (lf 1957999) (lf 8925855774)) (node (node (lf 14429659287) (lf 131949851967534) (lf 14429659287) (lf 14429659287)) (node (lf 101553310987325458780586000) (lf 124807723647024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800663) (lf 112159112249420)) (node (node (lf 10625756950164884652048) (lf 112158642569292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16711884953) (lf 76969840934924) (lf 16711884953) (lf 16711884953)) (lf 3490077) (lf 1135043454465704056))) (node (node (node (lf 1597579) (lf 123153758814236) (lf 1597579) (lf 1597579)) (node (lf 1405189058262892584) (lf 137998105018380) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66527500738633) (lf 936838887815741476) (lf 66527500738633) (lf 66527500738633)) (lf 3424627)) (node (node (lf 112711552835723) (lf 8456454174) (lf 112711552835723) (lf 112711552835723)) (node (lf 6107553867) (lf 137999044542490) (lf 6107553867) (lf 6107553867)) (lf 13577312605488510992464) (lf 8926511134)) (node (node (lf 1269787) (lf 1116991671688265780) (lf 1269787) (lf 1269787)) (node (lf 1728595) (lf 124809065988156) (lf 1728595) (lf 1728595)) (lf 1007675) (lf 1008919575154917454)) (node (node (lf 1035920284480454790) (lf 1035941172449427534) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15101305037) (lf 78069352366094) (lf 15101305037) (lf 15101305037)) (lf 3260721) (lf 6711132188))) (node (node (node (lf 581639) (lf 1135001672419213342) (lf 581639) (lf 581639)) (node (lf 68723570810925) (lf 124804099670030) (lf 68723570810925) (lf 68723570810925)) (lf 614443) (lf 3383707)) (node (node (lf 2214731791) (lf 1135039055815114782) (lf 2214731791) (lf 2214731791)) (node (lf 114912724033677) (lf 16844816416) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586) (lf 8925954094)) (node (node (lf 51129237069845) (lf 136347495645242) (lf 51129237069845) (lf 51129237069845)) (node (lf 16443285653) (lf 1022435876628267088) (lf 16443285653) (lf 16443285653)) (lf 2040049) (lf 117656670683222)) (node (node (lf 3154485291) (lf 1135024762298269782) (lf 3154485291) (lf 3154485291)) (node (lf 6107619359) (lf 972858889278324756) (lf 6107619359) (lf 6107619359)) (lf 3178821) (lf 6711263260))) (node (node (node (lf 1646727) (lf 123151745237022) (lf 1646727) (lf 1646727)) (node (lf 98531217821732469624815622) (lf 137998641889300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023323630321834) (lf 9060433948)) (node (node (lf 10134659219) (lf 94564711612460) (lf 10134659219) (lf 10134659219)) (node (lf 114912858267791) (lf 1022424878559035428) (lf 114912858267791) (lf 114912858267791)) (lf 2007157) (lf 98964972798004)) (node (node (lf 18144022454287) (lf 9298086866831360507980) (lf 18144022454287) (lf 18144022454287)) (node (lf 1108004270019068054) (lf 693631310576697356) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260685) (lf 136347495727109)) (node (node (lf 129753983303820) (lf 138546921832538) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555735073) (lf 82466593570838) (lf 53332555735073) (lf 53332555735073)) (lf 3342673) (lf 8456192028)))) (node (node (node (node (lf 155659) (lf 117654455762972) (lf 155659) (lf 155659)) (node (lf 93091568025196665124454420) (lf 1022395190134030348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 108203214782563847118798918) (lf 1044919782925107226) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424615)) (node (node (lf 10403045515) (lf 117653784674334) (lf 10403045515) (lf 10403045515)) (node (lf 14564270279) (lf 1022435872735952918) (lf 14564270279) (lf 14564270279)) (lf 7584210991) (lf 113258757996574)) (node (node (lf 2214797335) (lf 1116991671687921716) (lf 2214797335) (lf 2214797335)) (node (lf 101553901350691461164236816) (lf 124809334456368) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16577781975) (lf 1035940073407561804)) (node (node (lf 11208532131) (lf 1080976069211586636) (lf 11208532131) (lf 11208532131)) (node (lf 104576584816600607743361050) (lf 1044912086343712780) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277089) (lf 136347898544135))) (node (node (node (lf 106501) (lf 8456536092) (lf 106501) (lf 106501)) (node (lf 11585104750433446281258) (lf 1022435872064864268) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1117024664621465800) (lf 120952453562424) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424633)) (node (node (lf 918828891447050372) (lf 1135030259721961502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 13893198019) (lf 1130517866014703642) (lf 13893198019) (lf 13893198019)) (lf 16175145169) (lf 810742499852582956)) (node (node (lf 50031738740763) (lf 1035926878798266420) (lf 50031738740763) (lf 50031738740763)) (node (lf 1728707) (lf 127558583386172) (lf 1728707) (lf 1728707)) (lf 14020088513050675347516) (lf 1117005966212005966)) (node (node (lf 3825541159) (lf 1080981565830021206) (lf 3825541159) (lf 3825541159)) (node (lf 6510305367) (lf 990869989521588238) (lf 6510305367) (lf 6510305367)) (lf 3211577) (lf 138546786844700))) (node (node (node (lf 1630343) (lf 131948911902750) (lf 1630343) (lf 1630343)) (node (lf 4765294659) (lf 1022431474152505358) (lf 4765294659) (lf 4765294659)) (lf 2056429) (lf 9059942405)) (node (node (lf 3288473613) (lf 138546921832478) (lf 3288473613) (lf 3288473613)) (node (lf 8707854109071898132676) (lf 138001997414432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007251) (lf 8926216238)) (node (node (lf 18143888187405) (lf 1135030259721961530) (lf 18143888187405) (lf 18143888187405)) (node (lf 1098997070428668052) (lf 1044959922079203408) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3227907) (lf 136348368306266)) (node (node (lf 11611234443) (lf 123153758814298) (lf 11611234443) (lf 11611234443)) (node (lf 8523538511) (lf 8560027921910960783380) (lf 8523538511) (lf 8523538511)) (lf 3162439) (lf 98959939239964))) (node (node (node (lf 1646725) (lf 138546787074078) (lf 1646725) (lf 1646725)) (node (lf 8486430125394151096454) (lf 1130517865612050452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194605) (lf 6711115783)) (node (node (lf 1220629) (lf 8855473077860397006892) (lf 1220629) (lf 1220629)) (node (lf 8781587041621250719886) (lf 1022438072698765348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566565) (lf 98964973010996)) (node (node (lf 2214846479) (lf 8855401037858544992332) (lf 2214846479) (lf 2214846479)) (node (lf 1777753) (lf 7969687071156861091852) (lf 1777753) (lf 1777753)) (lf 3211535) (lf 138547525812324)) (node (node (lf 62125695688749) (lf 123153758847072) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101305049) (lf 972859988790181910) (lf 15101305049) (lf 15101305049)) (lf 3293529) (lf 112156897542172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948912263196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098977826827436180) (lf 1130488178260787212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1908841) (lf 4026990624) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 42334217805837) (lf 1117010363385823262) (lf 42334217805837) (lf 42334217805837)) (node (lf 15638012101) (lf 137999044313114) (lf 15638012101) (lf 15638012101)) (lf 8523735087) (lf 9060433950)) (node (node (lf 3825410069) (lf 1008905279020679220) (lf 3825410069) (lf 3825410069)) (node (lf 132505178595529) (lf 124807857881144) (lf 132505178595529) (lf 132505178595529)) (lf 66527500640313) (lf 1117004866834595916)) (node (node (lf 88255274414894044227608580) (lf 8265105228598277226574) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 53332555816989) (lf 666610814203101198) (lf 53332555816989) (lf 53332555816989)) (lf 3309861) (lf 138547525828732))) (node (node (node (lf 1155205) (lf 1117024657037197340) (lf 1155205) (lf 1155205)) (node (lf 11585104749883086422042) (lf 1022399588314824718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9150666052579047833768) (lf 3219847)) (node (node (lf 81605370651179753903570950) (lf 136347495727134) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 51132727140421) (lf 1130524463084568602) (lf 51132727140421) (lf 51132727140421)) (lf 958547) (lf 94566926204972)) (node (node (lf 1269898) (lf 1116991672091082804) (lf 1269898) (lf 1269898)) (node (lf 14832787653) (lf 1022435875822960708) (lf 14832787653) (lf 14832787653)) (lf 16980484317) (lf 1008923973335646294)) (node (node (lf 7046766629) (lf 1008923970986836054) (lf 7046766629) (lf 7046766629)) (node (lf 6510272591) (lf 693635710502256660) (lf 6510272591) (lf 6510272591)) (lf 3359035) (lf 94564040146972))) (node (node (node (lf 204817) (lf 927840484519739422) (lf 204817) (lf 204817)) (node (lf 55530505183301) (lf 1022399588717477908) (lf 55530505183301) (lf 55530505183301)) (lf 2056431) (lf 126452897726469)) (node (node (lf 5436219409) (lf 810742497637990444) (lf 5436219409) (lf 5436219409)) (node (lf 8707854107422429315212) (lf 138003205521440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635) (lf 138547391594542)) (node (node (lf 51129505521677) (lf 131949851967546) (lf 51129505521677) (lf 51129505521677)) (node (lf 5973401683) (lf 639588115048153100) (lf 5973401683) (lf 5973401683)) (lf 3211529) (lf 123154362826848)) (node (node (lf 33538393350157) (lf 1080990361923141722) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510321753) (lf 936830091722719252) (lf 6510321753) (lf 6510321753)) (lf 3391821) (lf 1035926877187244060))) (node (node (node (lf 1384601) (lf 1080976068271767582) (lf 1384601) (lf 1384601)) (node (lf 4899528773) (lf 1022401787874983958) (lf 4899528773) (lf 4899528773)) (lf 8389501005) (lf 136348368306204)) (node (node (lf 10182836931263069331460) (lf 1116987274044571692) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1712209) (lf 1022424878693253158) (lf 1712209) (lf 1712209)) (lf 16712114357) (lf 131950321729594)) (node (node (lf 2080563215) (lf 1117004865827717196) (lf 2080563215) (lf 2080563215)) (node (lf 12691792317210438467608) (lf 76969572302860) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195157) (lf 1117019159478976519)) (node (node (lf 11216124826914660876304) (lf 1117015861346893920) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1859683) (lf 84666422132762) (lf 1859683) (lf 1859683)) (lf 3440987) (lf 1135019264605519900)))) (node (node (node (node (lf 1138823) (lf 123152013983772) (lf 1138823) (lf 1138823)) (node (lf 1368215) (lf 1022408384273760268) (lf 1368215) (lf 1368215)) (node (lf 57731273498665) (lf 120952453562400) (lf 57731273498665) (lf 57731273498665)) (lf 3408241)) (node (node (lf 81000834017453136196747268) (lf 6711623710) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8560262142083443769540) (lf 137999044444186) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911055) (lf 138546786844677)) (node (node (lf 5973155865) (lf 98964502954036) (lf 5973155865) (lf 5973155865)) (node (lf 8265082710607389065360) (lf 127558583386168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1121531563521933528) (lf 112158642372615)) (node (node (lf 810740302977712260) (lf 113258154115150) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 68725987057741) (lf 693632410088325134) (lf 68725987057741) (lf 68725987057741)) (lf 3391789) (lf 113254932398108))) (node (node (node (lf 1105927) (lf 138546921832476) (lf 1105927) (lf 1105927)) (node (lf 33539064438813) (lf 137998239006734) (lf 33539064438813) (lf 33539064438813)) (lf 909387) (lf 3441021)) (node (node (lf 113259362508934) (lf 1117019159478976542) (lf 113259362508934) (lf 113259362508934)) (node (lf 100344827939109294114947140) (lf 15234105376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974899) (lf 1116987274514333740)) (node (node (lf 33537319477275) (lf 117656200593466) (lf 33537319477275) (lf 33537319477275)) (node (lf 14832836757) (lf 1130517868967493702) (lf 14832836757) (lf 14832836757)) (lf 2072825) (lf 1080981567239487574)) (node (node (lf 11342766245) (lf 117656200708182) (lf 11342766245) (lf 11342766245)) (node (lf 6510207007) (lf 81367081943060) (lf 6510207007) (lf 6510207007)) (lf 3195197) (lf 94566456066076))) (node (node (node (lf 79791760605869320014184452) (lf 1135006070465789982) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 918844288368394372) (lf 1022407285298987028) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859755) (lf 9060073500)) (node (node (lf 1204243) (lf 1135001672419328044) (lf 1204243) (lf 1204243)) (node (lf 44535523106831) (lf 1022408385884373028) (lf 44535523106831) (lf 44535523106831)) (lf 1859795) (lf 918833288956182580)) (node (node (lf 51131384569877) (lf 927853680135880780) (lf 51131384569877) (lf 51131384569877)) (node (lf 5839052823) (lf 666609712812425228) (lf 5839052823) (lf 5839052823)) (lf 3326217) (lf 123153758814215)) (node (node (lf 90673421238057828838834188) (lf 1135039055815114842) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510288929) (lf 693636808134836246) (lf 6510288929) (lf 6510288929)) (lf 3211601) (lf 113254932627484))) (node (node (node (lf 1138699) (lf 963883575726948382) (lf 1138699) (lf 1138699)) (node (lf 5436416069) (lf 1022407285433204758) (lf 5436416069) (lf 5436416069)) (lf 16175177901) (lf 8926511132)) (node (node (lf 810731505810817156) (lf 117656200593454) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62128917192781) (lf 1022438072832983078) (lf 62128917192781) (lf 62128917192781)) (lf 8523817079) (lf 8456192007)) (node (node (lf 53328528777233) (lf 1008918475173527628) (lf 53328528777233) (lf 53328528777233)) (node (lf 16711885015) (lf 990868890009731084) (lf 16711885015) (lf 16711885015)) (lf 3326229) (lf 1135039056419192944)) (node (node (lf 12148170899) (lf 136347898544228) (lf 12148170899) (lf 12148170899)) (node (lf 1859779) (lf 1044919782924877850) (lf 1859779) (lf 1859779)) (lf 3490145) (lf 1008919572671741980))))) (node (node (node (node (node (lf 155655) (lf 113258154016796) (lf 155655) (lf 155655)) (node (lf 31339638464533) (lf 1117024657439916144) (lf 31339638464533) (lf 31339638464533)) (node (lf 107598678076771388835266596) (lf 936833390257602586) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 10403029131) (lf 1117005965339246622) (lf 10403029131) (lf 10403029131)) (node (lf 7047159881) (lf 1022425977131155478) (lf 7047159881) (lf 7047159881)) (lf 7584211047) (lf 9060073502)) (node (node (lf 14429642899) (lf 138546921832494) (lf 14429642899) (lf 14429642899)) (node (lf 101553901283135817486237712) (lf 124807857881136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791) (lf 1008918475643289676)) (node (node (lf 10625756950164884619280) (lf 8855473095452583051340) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9150593986187843141784) (lf 936825693676208140) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3178785) (lf 1135043454599921784))) (node (node (node (lf 1335443) (lf 126450683117596) (lf 1335443) (lf 1335443)) (node (lf 11511308765289616048152) (lf 1022424876948422668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66527500738601) (lf 8117504231320823922724) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 112711552868493) (lf 123152013983774) (lf 112711552868493) (lf 112711552868493)) (node (lf 13893214411) (lf 1022424877887946778) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510992432) (lf 8455962631)) (node (node (lf 32437673631771) (lf 98964503035956) (lf 32437673631771) (lf 32437673631771)) (node (lf 6107619411) (lf 138003205521468) (lf 6107619411) (lf 6107619411)) (lf 2072827) (lf 1008919575289135182)) (node (node (lf 1384489) (lf 1117005965742243918) (lf 1384489) (lf 1384489)) (node (lf 16980386013) (lf 936826793187606542) (lf 16980386013) (lf 16980386013)) (lf 3309873) (lf 126450682544156))) (node (node (node (lf 1171591) (lf 94566456066078) (lf 1171591) (lf 1171591)) (node (lf 68723570810909) (lf 124804099702798) (lf 68723570810909) (lf 68723570810909)) (lf 109412288176133264657432618) (lf 3408255)) (node (node (lf 3288473615) (lf 131949851967518) (lf 3288473615) (lf 3288473615)) (node (lf 130306960662733) (lf 124807723647008) (lf 130306960662733) (lf 130306960662733)) (lf 2023669) (lf 112159112134702)) (node (node (lf 33537051025421) (lf 138546787336250) (lf 33537051025421) (lf 33537051025421)) (node (lf 1098999269854691524) (lf 1130522267685158992) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2040033) (lf 123154228576346)) (node (node (lf 3959791659) (lf 1080987063388209242) (lf 3959791659) (lf 3959791659)) (node (lf 8523571279) (lf 990873288056242196) (lf 8523571279) (lf 8523571279)) (lf 3195205) (lf 126450682675228))) (node (node (node (lf 1187973) (lf 126450682773534) (lf 1187973) (lf 1187973)) (node (lf 118211393167559) (lf 1022424877485293588) (lf 118211393167559) (lf 118211393167559)) (lf 7584194661) (lf 123151744991239)) (node (node (lf 10403094675) (lf 94566456442924) (lf 10403094675) (lf 10403094675)) (node (lf 131405666967695) (lf 1022425978070679588) (lf 131405666967695) (lf 131405666967695)) (lf 8389599349) (lf 1080962875541815348)) (node (node (lf 2214846491) (lf 927853681880711244) (lf 2214846491) (lf 2214846491)) (node (lf 9076770979996205891734) (lf 693631311650439180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293453) (lf 136348368306276)) (node (node (lf 1062944631225090188) (lf 1035951066443448416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287299617) (lf 82467398877206) (lf 53332287299617) (lf 53332287299617)) (lf 3178841) (lf 963882476215304220)))) (node (node (node (node (lf 286731) (lf 117656200593436) (lf 286731) (lf 286731)) (node (lf 99517749035156) (lf 1022398488668962828) (lf 99517749035156) (lf 99517749035156)) (node (lf 108203214782563847118798886) (lf 8117540254620284813338) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457383)) (node (node (lf 11476787339) (lf 1008923970718318622) (lf 11476787339) (lf 11476787339)) (node (lf 15638012103) (lf 1022438071759241238) (lf 15638012103) (lf 15638012103)) (lf 8523735143) (lf 117656804573214)) (node (node (lf 3825410071) (lf 1135006070465839156) (lf 3825410071) (lf 3825410071)) (node (lf 123709085573325) (lf 127558583386160) (lf 123709085573325) (lf 123709085573325)) (lf 2023655) (lf 1035940073541779532)) (node (node (lf 1351717) (lf 9298276018015710412876) (lf 1351717) (lf 1351717)) (node (lf 1810525) (lf 8117504218126684389388) (lf 1810525) (lf 1810525)) (lf 3326241) (lf 138546921832453))) (node (node (node (lf 172037) (lf 1080990361923141660) (lf 172037) (lf 172037)) (node (lf 11585104750433446281242) (lf 1022438071088152588) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1117024664621465768) (lf 936856480001851452) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3449251)) (node (node (lf 918828891648401540) (lf 123153758814238) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13893197963) (lf 1022435873004388378) (lf 13893197963) (lf 13893197963)) (lf 1085498367919587536) (lf 810742494416699399)) (node (node (lf 10403070090) (lf 9150666023434607001652) (lf 10403070090) (lf 10403070090)) (node (lf 1728659) (lf 1022425980218163268) (lf 1728659) (lf 1728659)) (lf 14020088513050675216444) (lf 113258624172110)) (node (node (lf 7046766631) (lf 1117010363385856086) (lf 7046766631) (lf 7046766631)) (node (lf 6510305359) (lf 693635708623208468) (lf 6510305359) (lf 6510305359)) (lf 3227961) (lf 8455962652))) (node (node (node (lf 57349) (lf 138546786975774) (lf 57349) (lf 57349)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (lf 1941707) (lf 8925855751)) (node (node (lf 5435957261) (lf 94566456082476) (lf 5435957261) (lf 5435957261)) (node (lf 8117504253868195217548) (lf 124808529051680) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007219) (lf 8926298158)) (node (node (lf 33537319477269) (lf 123153758814266) (lf 33537319477269) (lf 33537319477269)) (node (lf 1098999269451923604) (lf 1022438076188426328) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3416479) (lf 138547525812314)) (node (node (lf 1417261) (lf 131948912345178) (lf 1417261) (lf 1417261)) (node (lf 8523538463) (lf 81367887380500) (lf 8523538463) (lf 8523538463)) (lf 3211591) (lf 927840484519739420))) (node (node (node (lf 1253521) (lf 8456192030) (lf 1253521) (lf 1253521)) (node (lf 8486466154191170060422) (lf 1022435872601735188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501029) (lf 126450682527751)) (node (node (lf 83417800140907063963435012) (lf 9150620983040286703660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071971074416656526) (lf 1044959919126413348) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389566517) (lf 112159112134714)) (node (node (lf 17044242358287) (lf 963882478899740748) (lf 17044242358287) (lf 17044242358287)) (node (lf 66526963769431) (lf 8117261023746805940236) (lf 66526963769431) (lf 66526963769431)) (lf 3244303) (lf 8926511204)) (node (node (lf 11215841098488869093392) (lf 8855473106447699329120) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101305041) (lf 990874387568099350) (lf 15101305041) (lf 15101305041)) (lf 3342681) (lf 1035940071326973980)))) (node (node (node (node (lf 1138821) (lf 136347495645212) (lf 1138821) (lf 1138821)) (node (lf 1098977826827436180) (lf 124803965255692) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 62129454243941) (lf 118753161838624) (lf 62129454243941) (lf 62129454243941)) (lf 3539307)) (node (node (lf 80999653353768227677749252) (lf 1135024762163740702) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 14564335817) (lf 1022407285701640218) (lf 14564335817) (lf 14564335817)) (lf 7449731119) (lf 9060515870)) (node (node (lf 5972893717) (lf 1080962874132348980) (lf 5972893717) (lf 5972893717)) (node (lf 132505178595473) (lf 124808529051704) (lf 132505178595473) (lf 132505178595473)) (lf 13872496543863466164312) (lf 1135019265209892940)) (node (node (lf 99517413499043) (lf 1008919572671840334) (lf 99517413499043) (lf 99517413499043)) (node (lf 68725718605901) (lf 5682272792713718054926) (lf 68725718605901) (lf 68725718605901)) (lf 3227943) (lf 3087253532))) (node (node (node (lf 1220741) (lf 131949851967516) (lf 1220741) (lf 1220741)) (node (lf 33539064504365) (lf 1022401787338113038) (lf 33539064504365) (lf 33539064504365)) (lf 1117024664621220008) (lf 3375485)) (node (node (lf 81605370723237347941498886) (lf 138546787418142) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 44535388872717) (lf 1044959918455324698) (lf 44535388872717) (lf 44535388872717)) (lf 958515) (lf 94566926286892)) (node (node (lf 10403070090) (lf 1135006070600597556) (lf 10403070090) (lf 10403070090)) (node (lf 14161584277) (lf 1022438074846249028) (lf 14161584277) (lf 14161584277)) (lf 1139548161054703836) (lf 117656804687958)) (node (node (lf 3825606697) (lf 9298167937122211463254) (lf 3825606697) (lf 3825606697)) (node (lf 8523620439) (lf 7674539170375017906196) (lf 8523620439) (lf 8523620439)) (lf 3391803) (lf 1008900880973791260))) (node (node (node (lf 598033) (lf 98962086723614) (lf 598033) (lf 598033)) (node (lf 11953832472922519257092) (lf 1022401787740766228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958091) (lf 131950455947269)) (node (node (lf 9731956877) (lf 9297969755648862617644) (lf 9731956877) (lf 9731956877)) (node (lf 8707854109071898083468) (lf 124809334456352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056419) (lf 138547525812270)) (node (node (lf 51131384602653) (lf 136347898544186) (lf 51131384602653) (lf 51131384602653)) (node (lf 5973401671) (lf 639588116121894924) (lf 5973401671) (lf 5973401671)) (lf 3227913) (lf 1080987064797626464)) (node (node (lf 33538124849165) (lf 1135033558256894042) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510321745) (lf 972858889278554132) (lf 6510321745) (lf 6510321745)) (lf 3457357) (lf 1116991671687872540))) (node (node (node (lf 1646745) (lf 1117004865827602462) (lf 1646745) (lf 1646745)) (node (lf 5436416071) (lf 1130488178931875862) (lf 5436416071) (lf 5436416071)) (lf 8389500973) (lf 136347495137287)) (node (node (lf 99516071190675) (lf 1135001672554086444) (lf 99516071190675) (lf 99516071190675)) (node (lf 62127843434573) (lf 1022425978204897318) (lf 62127843434573) (lf 62127843434573)) (lf 2072821) (lf 138547391594554)) (node (node (lf 53328528793629) (lf 1135019264605634636) (lf 53328528793629) (lf 53328528793629)) (node (lf 12691900407449987498008) (lf 76969840738316) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227925) (lf 1135033558995271782)) (node (node (lf 1466419) (lf 1135030259856408672) (lf 1466419) (lf 1466419)) (node (lf 827491) (lf 936833390257373210) (lf 827491) (lf 827491)) (lf 3473755) (lf 112158642372636)))) (node (node (node (node (lf 1204359) (lf 1035951066443415580) (lf 1204359) (lf 1204359)) (node (lf 2023575) (lf 124803965386764) (lf 2023575) (lf 2023575)) (node (lf 66528037642343) (lf 127550328635424) (lf 66528037642343) (lf 66528037642343)) (lf 3441009)) (node (node (lf 81000834017453136398098436) (lf 131948912263198) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1663051) (lf 124804904976410) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 138546786844679)) (node (node (lf 10268893333) (lf 1008905281033994292) (lf 10268893333) (lf 10268893333)) (node (lf 8855446076609906966672) (lf 124807723647036) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1024123) (lf 963883578881130574)) (node (node (lf 810742502000967812) (lf 1008919574685155406) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53332555702301) (lf 693632411967373326) (lf 53332555702301) (lf 53332555702301)) (lf 3457325) (lf 117653515780124))) (node (node (node (lf 122887) (lf 94561892663326) (lf 122887) (lf 122887)) (node (lf 68723570860077) (lf 1022407284896333838) (lf 68723570860077) (lf 68723570860077)) (lf 909355) (lf 3473789)) (node (node (lf 113259295359110) (lf 1135033558256893982) (lf 113259295359110) (lf 113259295359110)) (node (lf 100344827939109294114947084) (lf 16844718112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811091) (lf 1135001673023848492)) (node (node (lf 51129505521691) (lf 123151745499194) (lf 51129505521691) (lf 51129505521691)) (node (lf 14564237461) (lf 1022435875957178438) (lf 14564237461) (lf 14564237461)) (lf 2072817) (lf 1117010364258517078)) (node (node (lf 15637749927) (lf 1035945570495938646) (lf 15637749927) (lf 15637749927)) (node (lf 8523620383) (lf 81367618813972) (lf 8523620383) (lf 8523620383)) (lf 3244349) (lf 98959536537628))) (node (node (node (lf 1187975) (lf 98964502642718) (lf 1187975) (lf 1187975)) (node (lf 1630279) (lf 124804502257684) (lf 1630279) (lf 1630279)) (lf 2056395) (lf 98959536390151)) (node (node (lf 1543675923) (lf 94566456180780) (lf 1543675923) (lf 1543675923)) (node (lf 5436465167) (lf 124805575999524) (lf 5436465167) (lf 5436465167)) (lf 1859763) (lf 927840488210939956)) (node (node (lf 51131384569869) (lf 8486430127586663841868) (lf 51131384569869) (lf 51131384569869)) (node (lf 119311441649815) (lf 666609714691473420) (lf 119311441649815) (lf 119311441649815)) (lf 3178765) (lf 126452897726564)) (node (node (lf 95119165653132) (lf 131949851967578) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223393) (lf 693636809208578070) (lf 6510223393) (lf 6510223393)) (lf 3244369) (lf 6040272924))) (node (node (node (lf 1006739467) (lf 113255738097694) (lf 1006739467) (lf 1006739467)) (node (lf 5973286981) (lf 124804636475414) (lf 5973286981) (lf 5973286981)) (lf 16980484301) (lf 8455946247)) (node (node (lf 10256524826167014998022) (lf 8456454190) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62127843418129) (lf 1044959919260631078) (lf 62127843418129) (lf 62127843418129)) (lf 8121147495) (lf 927853682350473292)) (node (node (lf 10625473221738958618640) (lf 1035940071327170636) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 136903762043033) (lf 738667308729532428) (lf 136903762043033) (lf 136903762043033)) (lf 3162391) (lf 131949851967493)) (node (node (lf 1482805) (lf 138546921832548) (lf 1482805) (lf 1482805)) (node (lf 1859747) (lf 8560036932408750424090) (lf 1859747) (lf 1859747)) (lf 3514795) (lf 113256409186332))))) (node (node (node (node (node (lf 286727) (lf 117653784674332) (lf 286727) (lf 286727)) (node (lf 33538661720085) (lf 1135039055949430896) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892455) (lf 972862187813437466) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 11476770955) (lf 1135020364117164062) (lf 11476770955) (lf 11476770955)) (node (lf 13490512069) (lf 1022431474689376278) (lf 13490512069) (lf 13490512069)) (lf 8523751535) (lf 8925954078)) (node (node (lf 963853893275631750) (lf 927840484519788596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101553901350691461298487312) (lf 124808529051696) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16712130775) (lf 112159112331340)) (node (node (lf 10625756950164750401552) (lf 9150621000632472748108) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6241869851) (lf 972854491232043020) (lf 6241869851) (lf 6241869851)) (lf 3211553) (lf 136347898544133))) (node (node (node (lf 7158066364012550996100) (lf 131948912345116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1405189058262794264) (lf 1022425976460066828) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 108807751488355205487591464) (lf 990883183661121574) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375481)) (node (node (lf 774698310208405636) (lf 1080987063388209182) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 13758980291) (lf 1022425977399590938) (lf 13758980291) (lf 13758980291)) (lf 13577312604388730732592) (lf 9060728862)) (node (node (lf 50029859676187) (lf 8855473082258443518004) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107586627) (lf 124809334456380) (lf 6107586627) (lf 6107586627)) (lf 2072701) (lf 113258623959118)) (node (node (lf 2751782949) (lf 1135020364251758670) (lf 2751782949) (lf 2751782949)) (node (lf 16980353229) (lf 990869989521358862) (lf 16980353229) (lf 16980353229)) (lf 3424565) (lf 131948911771676))) (node (node (node (lf 1237127) (lf 6040174622) (lf 1237127) (lf 1237127)) (node (lf 68723570745373) (lf 1022424877082640398) (lf 68723570745373) (lf 68723570745373)) (lf 1958125) (lf 3441023)) (node (node (lf 5435957263) (lf 1135043453861691422) (lf 5435957263) (lf 5435957263)) (node (lf 121510062301325) (lf 138001863180320) (lf 121510062301325) (lf 121510062301325)) (lf 2056437) (lf 113258623778862)) (node (node (lf 51129237069837) (lf 8456454202) (lf 51129237069837) (lf 51129237069837)) (node (lf 990910679371776148) (lf 1022438075651555408) (lf 990910679371776148) (lf 990910679371776148)) (lf 1974497) (lf 8926298202)) (node (node (lf 3959808043) (lf 1117015860944044122) (lf 3959808043) (lf 3959808043)) (node (lf 6107553823) (lf 1044916484389994516) (lf 6107553823) (lf 6107553823)) (lf 3227973) (lf 131948911902748))) (node (node (node (lf 1253509) (lf 131948912001054) (lf 1253509) (lf 1253509)) (node (lf 127008023109831) (lf 1022425976996937748) (lf 127008023109831) (lf 127008023109831)) (lf 8389533805) (lf 123154362794012)) (node (node (lf 10403111059) (lf 9298167914032467279916) (lf 10403111059) (lf 10403111059)) (node (lf 1071971074416656582) (lf 1022431475628900388) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8121131109) (lf 1116991672560844852)) (node (node (lf 18144022421519) (lf 963882476483821644) (lf 18144022421519) (lf 18144022421519)) (node (lf 1108004270018969750) (lf 693631312187310092) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326221) (lf 136347495727111)) (node (node (lf 129753983254668) (lf 1080987063388242016) (lf 129753983254668) (lf 129753983254668)) (node (lf 12986944727638820388896) (lf 990874387567869974) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227993) (lf 112156226453532)))) (node (node (node (node (lf 548875) (lf 123151745499164) (lf 548875) (lf 548875)) (node (lf 134152566751396) (lf 1022399588180606988) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076870068535266394310) (lf 91263223513120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309929)) (node (node (lf 13624270987) (lf 117654455762974) (lf 13624270987) (lf 13624270987)) (node (lf 14027399365) (lf 1044959918186889238) (lf 14027399365) (lf 14027399365)) (lf 7449927759) (lf 6040043525)) (node (node (lf 5972893719) (lf 98964502691892) (lf 5972893719) (lf 5972893719)) (node (lf 132505178595533) (lf 15234203704) (lf 132505178595533) (lf 132505178595533)) (lf 2023639) (lf 1080976069681348684)) (node (node (lf 55528894341157) (lf 1117004866230616140) (lf 55528894341157) (lf 55528894341157)) (node (lf 53332555817037) (lf 5682263785514463297550) (lf 53332555817037) (lf 53332555817037)) (lf 3195173) (lf 138547391611004))) (node (node (node (lf 303109) (lf 1117019159478976540) (lf 303109) (lf 303109)) (node (lf 11585104750433446215706) (lf 1044959917515800588) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1080992019110232232) (lf 972886377069330492) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3473785)) (node (node (lf 1171471) (lf 126450683117598) (lf 1171471) (lf 1171471)) (node (lf 1679437) (lf 1130522264061280282) (lf 1679437) (lf 1679437)) (lf 974965) (lf 94566925942828)) (node (node (lf 10403070090) (lf 1080962875072053300) (lf 10403070090) (lf 10403070090)) (node (lf 14430134467) (lf 1022431477776384068) (lf 14430134467) (lf 14430134467)) (lf 14020088513050138345532) (lf 117656670388310)) (node (node (lf 3288670245) (lf 1135024762163773526) (lf 3288670245) (lf 3288670245)) (node (lf 8523620443) (lf 693635709696950292) (lf 8523620443) (lf 8523620443)) (lf 3277113) (lf 810742494416699420))) (node (node (node (lf 139271) (lf 8456093726) (lf 139271) (lf 139271)) (node (lf 1613893) (lf 1022438071222370318) (lf 1613893) (lf 1613893)) (lf 1941675) (lf 113258757996549)) (node (node (lf 3288604689) (lf 810742494819418156) (lf 3288604689) (lf 3288604689)) (node (lf 8707800064226900869260) (lf 138002668584992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056439) (lf 131950321729582)) (node (node (lf 51129505521685) (lf 8456536122) (lf 51129505521685) (lf 51129505521685)) (node (lf 1098999269854576788) (lf 1044959922616074328) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3514795) (lf 8926511194)) (node (node (lf 33538393350181) (lf 138546787418202) (lf 33538393350181) (lf 33538393350181)) (node (lf 8523472927) (lf 81367887446036) (lf 8523472927) (lf 8523472927)) (lf 3227975) (lf 98962086723612))) (node (node (node (lf 1384593) (lf 963882476215304222) (lf 1384593) (lf 1384593)) (node (lf 8486466157489704943750) (lf 1022438071625023508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315693645) (lf 131950321729564)) (node (node (lf 10182728842672787832836) (lf 1035922480751755308) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1071971074416623758) (lf 124805710217254) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7852564533) (lf 8926216250)) (node (node (lf 2080595991) (lf 1008918473160212556) (lf 2080595991) (lf 2080595991)) (node (lf 66526963769369) (lf 8559982881516640485388) (lf 66526963769369) (lf 66526963769369)) (lf 3326223) (lf 1080990361923141639)) (node (node (lf 91882494582086001678942224) (lf 1035951068054077536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272273) (lf 84665616826394) (lf 15101272273) (lf 15101272273)) (lf 3359067) (lf 1080976068271767580)))) (node (node (node (node (lf 1204357) (lf 138546787336220) (lf 1204357) (lf 1204357)) (node (lf 134152566636692) (lf 137998104789004) (lf 134152566636692) (lf 134152566636692)) (node (lf 66527500755045) (lf 114354578489376) (lf 66527500755045) (lf 66527500755045)) (lf 3285391)) (node (node (lf 81000833945388945089052676) (lf 117656200593438) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15638077641) (lf 1130494776270176282) (lf 15638077641) (lf 15638077641)) (lf 16175194343) (lf 131950455947294)) (node (node (lf 3825475609) (lf 1116991671688183860) (lf 3825475609) (lf 3825475609)) (node (lf 132506252353741) (lf 124809065988152) (lf 132506252353741) (lf 132506252353741)) (lf 13872496543863466164280) (lf 112158642372613)) (node (node (lf 99517413531813) (lf 1080977167783510094) (lf 99517413531813) (lf 99517413531813)) (node (lf 51133398229021) (lf 675618011578810382) (lf 51133398229021) (lf 51133398229021)) (lf 3260711) (lf 3892559900))) (node (node (node (lf 1351813) (lf 1135043453861691420) (lf 1351813) (lf 1351813)) (node (lf 33539064504349) (lf 1130488178395004942) (lf 33539064504349) (lf 33539064504349)) (lf 909421) (lf 3391869)) (node (node (lf 79174434898054) (lf 8456536094) (lf 79174434898054) (lf 79174434898054)) (node (lf 51132727140365) (lf 124805575901216) (lf 51132727140365) (lf 51132727140365)) (lf 974947) (lf 1080958477495304236)) (node (node (lf 18143888236565) (lf 113255738097722) (lf 18143888236565) (lf 18143888236565)) (node (lf 14832836805) (lf 1044959921273897028) (lf 14832836805) (lf 14832836805)) (lf 1720444884832141422) (lf 1035945570965700694)) (node (node (lf 7046832169) (lf 1008923972731666518) (lf 7046832169) (lf 7046832169)) (node (lf 6510272543) (lf 8117261028144852451348) (lf 6510272543) (lf 6510272543)) (lf 3473723) (lf 1080958476085461020))) (node (node (node (lf 598041) (lf 1008905279020367902) (lf 598041) (lf 598041)) (node (lf 13758931139) (lf 124804502126612) (lf 13758931139) (lf 13758931139)) (lf 1958059) (lf 9059942428)) (node (node (lf 14026940559) (lf 810742499382820908) (lf 14026940559) (lf 14026940559)) (node (lf 1695823) (lf 138003473989664) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 8926511150)) (node (node (lf 33537050976269) (lf 138546921832506) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973401623) (lf 7674485122781442850828) (lf 5973401623) (lf 5973401623)) (lf 3260681) (lf 1135030260326170720)) (node (node (lf 90673421238059478307651620) (lf 126452293746778) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510321697) (lf 990873288056471572) (lf 6510321697) (lf 6510321697)) (lf 3490125) (lf 1135006070465789980))) (node (node (node (lf 1646761) (lf 1135019264605519902) (lf 1646761) (lf 1646761)) (node (lf 5973286983) (lf 124804636344342) (lf 5973286983) (lf 5973286983)) (lf 7315497005) (lf 138547391594524)) (node (node (lf 12147925139) (lf 1116991671687872558) (lf 12147925139) (lf 12147925139)) (node (lf 62128917192783) (lf 1022431475763118118) (lf 62128917192783) (lf 62128917192783)) (lf 16980549813) (lf 138547525812282)) (node (node (lf 53328528793617) (lf 112158642487372) (lf 53328528793617) (lf 53328528793617)) (node (lf 12691900407449987383320) (lf 936825693675978764) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077) (lf 126452293746693)) (node (node (lf 3959857203) (lf 126452293746788) (lf 3959857203) (lf 3959857203)) (node (lf 843875) (lf 972862187813208090) (lf 843875) (lf 843875)) (lf 3539291) (lf 963883575726948380)))) (node (node (node (node (lf 1204363) (lf 1117015860944044060) (lf 1204363) (lf 1204363)) (node (lf 135251876954262) (lf 124803965452300) (lf 135251876954262) (lf 135251876954262)) (node (lf 66527500754985) (lf 90163980402724) (lf 66527500754985) (lf 66527500754985)) (lf 3457393)) (node (node (lf 95117487743115) (lf 136347495645214) (lf 95117487743115) (lf 95117487743115)) (node (lf 5302231115) (lf 137999044509722) (lf 5302231115) (lf 5302231115)) (lf 62129856913457) (lf 138547525812254)) (node (node (lf 14563877015) (lf 1035926877187637300) (lf 14563877015) (lf 14563877015)) (node (lf 8855446076609906933904) (lf 124808529051708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1040507) (lf 963883579015348302)) (node (node (lf 10846892702916925472774) (lf 1080977167783592014) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 68725987057693) (lf 8559982882616152113166) (lf 68725987057693) (lf 68725987057693)) (lf 3211569) (lf 6040043548))) (node (node (node (lf 188423) (lf 963864884028997662) (lf 188423) (lf 188423)) (node (lf 68723570860061) (lf 1022408384407977998) (lf 68723570860061) (lf 68723570860061)) (lf 811083) (lf 3506557)) (node (node (lf 1187857) (lf 126452293746718) (lf 1187857) (lf 1187857)) (node (lf 100344827939107644646129676) (lf 15234170912) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 811059) (lf 94566926499884)) (node (node (lf 15944730714125) (lf 126450683035706) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443482309) (lf 1022438074980466758) (lf 16443482309) (lf 16443482309)) (lf 2072801) (lf 1117010364392734806)) (node (node (lf 15637749925) (lf 1080981566769725526) (lf 15637749925) (lf 15637749925)) (node (lf 6107619407) (lf 81367887249428) (lf 6107619407) (lf 6107619407)) (lf 3350935) (lf 6040174620))) (node (node (node (lf 1253511) (lf 117653516009502) (lf 1253511) (lf 1253511)) (node (lf 98530627489893313900199942) (lf 124804502323220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2056363) (lf 113258757996572)) (node (node (lf 1812111379) (lf 8265105209906579554348) (lf 1812111379) (lf 1812111379)) (node (lf 5302181903) (lf 124805576065060) (lf 5302181903) (lf 5302181903)) (lf 1728691) (lf 963869285229969460)) (node (node (lf 85837127663781805736230924) (lf 8855365009061525962828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1108004270019068102) (lf 5682272791614206427148) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149) (lf 131950321729636)) (node (node (lf 129753983303844) (lf 1135043453861691482) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332555800657) (lf 693636810013884438) (lf 53332555800657) (lf 53332555800657)) (lf 3260753) (lf 123151745237020))) (node (node (node (lf 1812045835) (lf 1008919572671741982) (lf 1812045835) (lf 1812045835)) (node (lf 7047028805) (lf 124804636540950) (lf 7047028805) (lf 7047028805)) (lf 16980484269) (lf 9060728860)) (node (node (lf 84023517438318590189256710) (lf 1117015860944044078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62128917192777) (lf 15234170928) (lf 62128917192777) (lf 62128917192777)) (lf 8121147479) (lf 927853682484691020)) (node (node (lf 87046200935750735069642768) (lf 1080976068271964236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15101272265) (lf 7674584201973245181964) (lf 15101272265) (lf 15101272265)) (lf 3227927) (lf 131950321844336)) (node (node (lf 31339638579237) (lf 1080990362862747750) (lf 31339638579237) (lf 31339638579237)) (node (lf 57731139018789) (lf 84666422263834) (lf 57731139018789) (lf 57731139018789)) (lf 3391845) (lf 1035941170838618140))))))
set_option maxRecDepth 524288 in
private def p19573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41a679c4f909c133c624d850b04ce103a677c18f09de100a676c1f918a5183e11c860e99d707e41074ce9847e20d2673c30d054a333e24d8cce99cb020c0134ce3848a3386276852c98f331e40be4cdf89ca31aa66ec4f30421336e23081e299b301c412d4cd786520d2266ac1250459334e0fb823099a311b42758528811b023405e4ccf84ce0b9a2e7c5cf0bb93336632852a999714ac640822c988704946214cc986520d12663c2550b7e016a313c5150bfa189a662c08b016d330e2a68628994b16942a941f18aa616940f8454b8afa152a64ec30d054a0b9a119c1f7046531ae1cd8c5988e614a2621c1c7047e14c461bcc81045d190e06b80ba8c7306d462e46338aa616940f9462d88da14c2315c36d0a2918960e3823285d311541744621849a09b230fc02b19490cc602283308b830a842e046178066310a30ac0d118d5180e0a686028c1f148c61b4607807e3162300c3f7193911ee23d81e6869f148c1a7422f8a4608ba200c3f5080103b601680ec88170fdc2054191805e064212ac03104a902660158098813700ac04d40958056025204bc02b012d0276015809c820300fc08040ff807e03fa07ec03f01f903c601680f0816300f405840b5807a02d2059c03d0165067e020819e81e700b40794193805e064a077c02d01dd0986021826084c7010c131425f8086097a206c3f70819166e31c859a8ba718e42e945ff8c7217fa2fec6430c0d165e30b85968ac7185c2b145a38c2e168a2efc6170bbd174630b85d08027189400945c78c4a171a2cac6250b2915fe312857e8aeb18942ba45cf8c4a173a2ebc5fd0bad160e2fe85828bf718842fd45f98c42187a2f6c62d0c55169e31685a68b9318b430045bf8b7e17222f1c5bf0bd917162df85e28b7717e430745a58bf216922c9c5f90b25156e31985c48ab318cc2dd44458c2a111202dc55b00b5154e2ac805a8aa3154c02d454b8aa2016a009c54b002508ae291822a8467148c119422d8a4608b2118c523046114a628e85288a631474298452f8a3a14ba1c5c5210715100e1fa8402880b0fd42024cbd861e32f2630c47918c110b6292842c842f012c10b4c5583763152625c0351895068e02481a284db012c136426f809609ba135c04b04d509a60258268833300dc0cc40ab806602aa054c033015103ee01a80fa817b011405e441187f21042083c047020d02ee02280ba816f011405b40b9808a02e2056c0330159103e1fc840e833700dc0cd419d806e067212dc03904b530ee28e8c3a8a6b149429a4c73809231ca628c03918a10cc605b808d011e118a197c32f0662009a660ccc1077a0ebc4504cc193920f24455437d87fa116c0cd81e08207040c1be4cbf86520d2a64fc4f1193d32f624c82a505d90df61be83609977006c00e812e997300d401c838d069932de0e38cb5892614de28e85369967044c62e4cb189d611b4295c51d0a551676310859c98c300cc01c831705a904fe09f8a908a5b14742964c37838e30da29bc52b18c214da657c60316ea04fc5f94603826e052c5b445a98c0618842d44cad89e632ae01a803703f2084a654c18f15c1329e0d38afc9927324c02d4ca580b6324c04e4ca386f60d7a650c6210c05327e1c0834a993b12342054c9b8bbe185c2c545558c4a155402d4c9986121906320805a990b016c6428190992f062c10f4c958c0218b431d46318bca15f6318857c991705fc645857e8ae718cc2b94c939912154a648c589030d323e08b8c5c98b3037407f455f98b2157a311c4ef098718b431184c28bcf18942f34c8d8b0a15a63188568991718942c44c898c66157a643c0470092087a3a9c23d04721aaa3a8c7510ea601e2642c58f0aa5320e1bb84cd80b613342f446418c821552635c28102320f941bb830b1883179c320c6250bb916462b686250b21184606b807882670dec1b141318266007c098434f838a08f41174347868e132c1a7460d888a128c63586108b83148c0948397188116e62e085b88b67188430645378c8216cc28f8537097608aa640cc3f0c6931fe18782ea98fb0a941654c7b852601e263cc58b0c6f133402d46138b1216b631285ac8bd717ac2d8c5f90b6117be1bc85ee8bf7184c222454d8a9a18da2f7c32906c5155e32185ee8a9f153c2fd436780b6155c114432b86560cb4013436186ce134c1b042ab855a0aac0134c778a3e14a4632851f0a02123429b4c7587f2126c133850b082131ce1fc83fd034517c631c85f0854f0aa4153802698e30fec1fe80268bab18842ea4c6f894a31b631b86390c3531ae321861898d3121c633c51f0a6d319663086408c1718b43054c638bde3186321863498bf142428d4c5d844e016c2abc5af099b185c2ab4217849a09aa0c5c0370376062c0cd420d841a133410b4c5b8ae63166319858698af03240be4c5583160662629c4f9042131461fd825a989f06ec0ef4c4d850e0a241654c4b81ca03ea624c1b50441311e2558320988b012c14680789887029c054848103bd029e01980a68b1f18cc2c745cb8c62172a620c23109820e2a61fc6430b650c7661f89d286330c64038831c987f0ebc4ff4c3587ea13bc2388c34987b065c03c4c3b89da11d4121852a987319142dac6390b6930de0fb822a986b063c2024c338ad218c42ec44f58c861902216c4f50a6910ae21580770859) (ReplayFast.packedGroup 6 0x292a124c53b0491261e2508acc9247136c264824f0695248620a8986923f0fe448f8923083a24823eacc85166e09ec5a545bd95b6329c57645598c6e15dc0774249839a149c3ea892d0b7a368c6dd8d731b62045c6da8dab161a2ad40678d83151e36f412485590b0e34dc69a8a509b7b07f41018d5714e1360e08b80e102c2360c0be4db59b562caa6b9c47f08b6077c6d28db5032e11fc22d8c510f7e03e407b8d9b1ae536d61fe847f033601bc0398db49b6f2a8409c8a209b47116c23f81e308fe36dc03784c91b4614d26dbc47f099214d46db805d1b4636ee23f8db988b6078a6dbc47f15010d9e0a88a2f144a28ac505828503720d9a6c2cb0f02a2287a628c037006607922dec47f00c601dc54085bc86cf00c4289803d01860d9a540c45b09ba0ff426481e303be20cc6c245bd84e201dc038892d0faa11fc264853508b60ff40e685bd1b4a36cc08b81e303be31440cd81fd150204ec55a8a99154a06e40678031074e02a40418a35067600f41128aac9503045c138807100d6018c5958b01163a06e406780311b6e02a463882c701c62c7c54084a1007e18ca6dbc1b904e2020c522833b007a2c8c112c6370a2608926dac0fb003e1efc0544db3961e04ec54e45bd88b601dc49687d508fe0ff40e6852703be066c0fe8db1022e14f44128b2b161a09242de85ad189136c658d8dab8a7a2092496c3f91b551f5623f84c90a6a24b419d84dd0422116c1fe81e303be35bc0cd806f0f7e347426e84c904222afc5608ad91522295c0a082030fa924b623f84c90a6a31444964daf874e096a6c2c2110335314622d84dd07fa13240f181df05920d04628821100ee066a496c3f908fe132429e842b15b22b1455f8ad10a26361401b81b904fa00c408d84db0f7e0d2c6c08abb08b6078c6cd81fd01ee08a463885af010628e401e80c50c6d24a649689289b5b36b4530820114b536b6101820515c108962d782249b0b2b0455f84dd09922adc10782011b0934ae1f68d2a9b5714f42154da9963e0f945914da781ae020c6bec2c701511f561fc8d7d0fa92b6e0d981ad15b53216141827f165d06260c48c849b4b36940a6813b14a9369653081371541368e1d38d1c9b4327b440f4d9f8aaa15442b08d218ae634826cec7ed082e1faa6c9cd931442052c5304d93829a364a6cdc01b00ba02a26ccc8251569365e5a583e5169d3656020803d147d364e0a88a0c83df12840f74aef95de2c340d48afc95df06dc0d68aee9b23363c56883d91599363e1ee83db1685363653683e514d1362e5668137155136260f48a509b0f2d1c414c4a11615209e0a78a8c904b0fe4412463181fe18c41b948259052209c20e8421104924b620a892c9b0b0ffc4914d57823a355a6c1c5850afa03f26c0c3fd0316066c0398d571a2d27b61fc881d082e206a4f3cb190a262d324f2c9e713ca10844f649e7882e10744f34d7f85c609aa6bec7d3082e1f426bdc3ff158935e608580fe9aef033c3194d75808600fc542482d8152007c07d482787f220b420b88269ae701e404f8c709ae335c41f283e3169935c65a383e1168535be1fe81bf03350df6032806f01b20df22ddc5bb0aa507be0f481ee9adb196432d80789abf0b04147825a990f134426e8c86906700d46af482f95da29c41028b1a90530fe44148833082a20ba6b5c6450b6a08b26b4c3f900c601842174d679ace28b40a58a6e9acf053c0a98a0c9ac32d4409e8d609a5703646954d558aaa3552652cca503d9359606c831a9ac72afc55b820514ad358655a8b51029e054c5388a2f1abf03946aec08518e1356e1fc807580ea01cc2174d59890e13ec63344cd899a0dca2e8c5d10bd1355e07180fa9aab16240c24d4189ce35026a9c34b05920d22679c32919e5318e631838a998714a466185149aa3102c28a825d06d60d7a2fec5fd0c69353e31e85f909453536133850b06bd32462aa8c909a97108428a47c98ac202523dfc3a708591816633843d0455175e2eb86048f2b1efc3e483c90f2935260e2822a98fb0c3463e4d478c9235166508403031a083a69dcd3b0c91350e2ff861a9a1b34343234d418842100269fc1e703c606540e580269a7b10542004d3b8bf2129269cc4ed047214aa18ec31d13d934de061816302f934d604182d581aa02da166c2d5089a0b32699c0ed044216c42bc457b84e6092c077857b04a934c606885dd06060b5c68c4d2f829603ba696c0df026e03ba177c24b04a90ba617482ee83df154c2d281ee9a570b1c1904d2981fa00440cf4d27898a134c1a445bf888e1154168457b8b7e15ea637c46718dd349613c85549a47113423081de89ef13dc29a45938afe040202cc0dd01dd015602b805500b206442c985790aca3486076800b0129347e02b8055001a004404a8cf901dd0936126825a9a3b0214054456b80fa02cc04b8c890ad5346e03e80b49a33020c06a80b89a2f1374268821e9a2b319c689cc39045531be63785289a230e541cc87e89a1f059c085830701c215b42bf80fe98f700e463d4d0d8bda145a195c4f906560d2a685cc9508010c1e04080b286030c0402a83069a1314342084d0785022d2a310c2870c413416538820715d9340e2758c768047008c0534d01807200cc1674cff893606842084cfd81aa02b267dc4e50a5933e62b1857699ef11cc2974cf581ce)) (q (ReplayFast.packedGroup 6 0x3342099c329026506260d381888aff15fc2ca8d289ce70a9418782ca80db007c03680fa84bf09dc12f4e719bfe3254668400184b200042664e6f81ba1562721c4dd1c8537ce0638df2830731840c14e3788f238da677c47119dd0d9e08b83669a8f139c6a34e6d80de10d2704c2a1071e0af2216c47f085917de6508e088be708dc11d88d68b730b943108e36888317cc2fb84c30b7211041184e6b861e0b9a734c48905ee128a733c4850945399645e841d118539562858e549cc73254294463199e2223a12cc10f0c6103e627c83450692096407c437f86920d341bf825a9cc3148c24981c70bf5397e092889c9a97139c6a540f981f201e2237c4e708de100a72ec3cd135d396e1b1850b042d396619483791a99395e0948e0d872e383221fc129087d3956133836897072e0c60981391805324e28a84a306d6324a729c41d08f939461b88ccc9c9f071c1154e4d83a605443da45318252226218dc23b03b108ae1158c810a61060e23c8039006638dc18d418188ce14a2029c18100a6060a725c0c50c65392620e840a8b53063c67785a90415345624981c71a2935ae0928d6b18cd07fe20181ff0a2d12560b18c7885470a8c24a4e4788ae078a302c63509ea30fc3024cb5847a071423a8cb4986f0f04446452d986e14b2722c1c70461390e2648437041d2f5609b8bd4842b00dc01a82149c830f344d44e3f893238f618784ac9c77124c6334e2f89ea3562680c30f1c5e38e24cec1bb034521fe43f899d079e0f244ca499d93960f1c4ce487f915a22641e2887e8beb0c3c2fa431b80d600e401980650636340271cc479061e385271bc30f1c6b0a941674e3382ae2d8a718c417131138be17282ea810f021c0554e2d861a0fc2649c2f307e1176e0958125103113ce28484f30a35165e2ad85da8a0b324c6ee440f8a0a103a24ac4950bf51046024804b0821067e0cf85970b0138462428e109c57121420e84fd08193236646817e9c53107427e851685770bd415d4e2789e633aa712c4891341388e1c58443045d38860688c8a9c3f0bd42514d439a86128a21fc38b087e130a70ec12911451186226846103c9383e1528e0e9c3700dc01981009c33049409588169c2f0c3470ac2a505a10766049847703b12f8e5f7816f17c52e9e5d3817317cd384e0a08bf09c2310742524e0f861a0bb2706c2a10715382e232842118aa350c2524455888e11541654e09849e31525c0cb811821381e5f7814516e12e065c0813917fd378606c8de09c0b10545014e03883a27da2fac2a508f232f417282d0888b0a8422285fb0b7217d42e04e01810a02aa6ffc46d09d6100a6fec465084232842fc8c550566128a686cd0d1ab134ee24384651ab2108469d43758c6a10f41ba4b7d812609045be4ccd999a319a6fdcd391902183a66ac1f7046e33526a4c1f7046a35226e5c1111b95373e0858dce8bd7046c2f54df986d6248a6dfc1b11b7d37361398dcc950311245404d33822634ca6f9c2811bf937261428dfa991703846454c5b87ae316a6e3c2851bf1370e0898df29b83044c6e144a9818e12a26a0c0c71b8d34be0638dc8994f00cc6534d1b822234ba2b5c0c10ad534461c88d10868706fc1a1401781ee005a083c11d020d33fe0df8dc086fb11241be4c5588ca35023dfc50d19fd181e0608d1a8c030424303447d8a021802172c08305c910e623e87be842f0a1c10b4437806e31521bacc3f04550dc621b84391a29015e1b8805706e9174606c80ac86870a4c2184335866a0d0c270425f86aa0f6412f85d106e5097e1aa82d904bd37f61ec82dd060537ee0dc811b0aa937e608d851306ed37de01885c70aaa37d600482549867030403e82dd07ba372461983029a3f347c02a4df3840a03ca6f8c55f030d37be06c82c71a392d660b18b589bdb111c22b81de8143028401342bb853e0aea6f5c3fb07f2136c268835f1bd30a241354de7877e228a6f2c23d0fbd378e31e8ca1080934f62328d3c9bc302140534059821201626efc1cd0339377603e80c1012d35f6018827b0c6d12a60408dc68657010c64841e781b235f20eec4a9086904060ee844f03cd00961a88100802f007c00e8017004a0caa6edc28d04d902a616480a89bb301fc04b4c5b822205a462d4c8b8216058464580fe843b03040594219843208742704dd78b0e061a62dc0dd18b51a9e04180d50151041e07181068d471a9c35180789bab021430b4d25808634926e9c017003a01e200ac015003601e26e8c27505b20c0a690cc891a41373e01f816118f13736021824b198d311e14b83ed188d35e60b48d789a5b04446964087810e02242314dcb805a061c2c385890ae6155400280ee8bd70ddc2f582289b930b740b580b29b8f0b6c0594559805a156267ac11f19e937163cd879f078a1eb2172c0d5014d0b8617082e508c51736139824b04be09542ad85cc9b87037c10280ec9b830a4c21a45538aa636fe2d882209b770ca41bd84f1069535560678d5486370c7c18d847905a5316e0a7817f18b603ba6dbc03104fa18da5acc0810161180e3018b5902762d726dacdb702a204ec5084db186b22a3a2ffc5ff0c1136b651483e5145536ae6ae813b1b51368e1ed8b4e9ae7022c6384d0f8186343a6aecaad07ca2aa269bcb2b02762ad2653cd9b1ab932166d68adf161e081c52f4adb8186) (ReplayFast.packedGroup 6 0x66457e8077034a01046d7833b161a2b6459b8b4f019e045c6db85ba82f3092448785f30fb105de4fe818f11e9057e08b80cf18b9000623883f90002057c17b84131d0a10340bb85450a321d6c4f7848502f2355c0fe89fb16662c5c2888467127e129425181b501a6088c2d78d7d022e2b420bccb1709ba13241088a6d1ade24741028ae882ef0bdc0af851908e2103417b841302be1444000846707f22c5c568811702f220c433e86790f5a12140bb893f0946129417f863882f32b44275846707f20e7c0ba8cd1117e18f42428ca10bf231bc20081b507f22b440bc817502f6089c35288bf0b5e12146be84a2881b0bdc0af8001105610344f588b702ea1464568440d8a8a057a17bc15f08e2132462f8545081a20bc17b88f91c0627ac1cf833b164d23e6238815f081a20bc2a2846707f213ac20a89ef073e23e217bc15f081a11c41fc82f71a2e160c0c58c85124a105449542f788e2057c206882f0992151462f800108ce114422c89011c0627ac1cf852f0c7e153c45b817507ce0bcc17b83b713420b9c1ae89ba920311c40af840d105e13242a28c5f00020fe420a89ef073e334431f854f117e114422c83f902ea0f9c17982f7076e268c27789bc91f324042ca8c43117d20be1fc8831082a20aa206c4c90a8a317c26e840d104620bc10887d91d022caa417c33b16a20e4440c440d8992317c56c8b2b029a0554538833b16a1057e64380010a4e11c41fc842b130e15245a7815f09b613241f58ad916a232e46b0415f8a4e11c44c3854907a200041fc842b169e2c6c41c883110561214741840d07de3a040d58ad916960344309400186d611c423384db0992057c0008c5f1ade3a146ab8349071a321449287d911f2243c42e84eb188500060af8001049e0dac6c3852708e2136c1fc83fd07f613242158549189e0d2441783a31306066a627c3411aae2d4468b8a8f18e601bc0398c4b01f62ad400f80b714a205b43d68399114520be23384db099220bc1a48925071a13ac4ffce630801057e000836b02be27ee64384c918be356c4ff8c7b037e389a0afc4dd0992057c108498380ee096a0afc0010682149c1b58d870a920f441fc842b163607f4643803908e22b6423383f91ac220c44158485127e128c25280d1036a184a000c36b1b0e11c423384db09ba1324000815f09d60d141c685291a8a18f22c1c45b08920fe41fe8d171c86313c0d1415f80020dac6c3847108ce116426e844907f227dc41584851c063a0c4fd854513d60e7c297863d0c7e17e42c184a305e60bec1f28983059e02440af80eb19b93a0e1fc851108562caa701c23f129d00061b58d870a4e136c2648e830002152462f8e031d0b312468b4e8386d6134426d84dd0992062c10f8e039aae0d2a6c3c4710992104c62f898680030fe42a2842b166e09f457683d106d6136c2648b1b023606c41a2834b07da355c5a58ad9151e03440b4803f06ae00026b9cb39165a0ad45134ce9941e2a1c15a8a82927f186c2a6861d0b92136c26484eb19a210041c6893e841307dc11c8208905320a45a84c49837a31ca4ffc3f913d301c4037842e851b0fe41fd828c930f0fe44c38421082a28024c3c3f91c0627ea497cd8716a123c656c898715751e0621b8d168efb2bac1ff8b348c4f0a441a445a38016346a238c95308e227e43be878107f227fc2d18b0f15822c0459581b9022e033c20b841918b9168e2d1892f046a08e44788249140d168e4fc83f913fe168c20b88c10a7633a22d1c1fd15b22c6c5868117036a033c62485af0b4607cc11d883488e30fe421589f908b6254c2388249140e11b42098449120623140e381df031a37fc65089e9106916a60738d7289df0d74173440d89fa139c20b8627081911c620989f907fa23c472884711c4e24bc2778c8503ee08d407585a899d333a4503431587f201bc18a842e9b13362457e4e8184721f8a73fc29711fd24ce4998925082e24aa73ec8391056105c4184e7b883a22fa308c2950c2119de33b82410dd1330e23984e5083a353c62c4c7f89ca330a214c499009601141528c7e881f10a42074e6b848a39aa73cc04700960da273bc30d0599344e2408c7c940b0adc16e856a93b3276444f83bd13c127661d783b11191230650288c10792276229bc4930a6d334e1ca8c5893e70a24136422b83ee13b411549e9847e16dc31e8e77096a14aa4e3c2370252334a117c1c7045d252606c8c4691ff0fe4218481f903e11b44f4481f9292207c4f989c7092623fa4e3c9f3129214dc0e388fe8a6f14dc4e384b51a25271e63384af0a6d22a64f989c7079222a2735c4670a5539460df81989c3f13d46344d03810a009a1bac46d1a050dc61b88e5106ea14aa028c4f90429004e2ba801300a203b2640c2a51cd50d3e11e834f190232c2315c4ff0c5512262448e1e851b0a341354e77824a08c26a8c4fd1aa139d62a3883487770eec4cd447d84ba105c23e4e1f8842387a733c1db0196075a309c117030e184c110481f847e207a3dfc2671caa333c3df810505550a8e0e382a2999b08fc0928ccd0976332a715c415117534a620a8e66881716cc2054cc389fa119c20e8cc28bfb119c71585fd0a5116ee2d78220884f16ec2134951851609b249fc24f068921960f881b5036e145a09ac0e7011604d22cac95110ca0f2449f41a78722))) (q (q (ReplayFast.packedGroup 6 0x2bcc0028b110b42062c57182050cb916c6138828104ea235c59945a183fa34ca02ac055154a037c588811306fa03b42bc85b1044307b4110437d84222c4202acac500aa033c5814055962207b402a821184062c720f6c1b51605015647c85610b4207b407584dd0992084c5718b1102262c0c10880551bc2289202ac02d03a2025469086ad001a01542a8421189b6116c22484c903c237bc1a641ed87fa2c0c108819d031607341be8af303da07a46628a46842303ac26e84c9042123e658885ad0226088247ac1b71a4923ce2b98d2c91df034c58148dd86a20fe41fd835706b62ccc4a88b2c835b01040d68550883309c420c827911af0244596421d80fa0fe41fd8d2f043a2cbc16b82df1bd22cb2466c0c3019e2902417c1bd1cfd207e20b8415118105b60b6816102c628ca3c5ca7d01c629723c3c3f90a8a151c215416d94ee05b451c4779806a0ff41fd808b01ca009a2edc5db1c3a1eb23bbc58502f91d6e3528935121e08fc3ec46a58d4a091411b89568d4b3a0441d467d961e2afc0a68d851066297a31fcd570bdd10262048b3888e311c4564463985ae085a2f9c5f3050a0a0c5a145f39a0e2d3a2ddc27904ee2d3a2a7c3fb1abd10265a5840915ed11c655c840915b1108e23684eb1bc6334220cc27f050a2cca0bdc3ff15d1005e0bd8ad88003000429e8016827f04fc0a5813914a9103651282b7165d101655d81cf158110066a9825a8767288458e82b5163d0dbe50a8abb03a22ada1a7c1e915710bde5398a3502ce2a4214fcab7157e0804560413f827e295a0d8c29911fd05e6038806f11fd05de5858aeb03a228b20afc1b1036a2b7200bc45b0992005c26e820f0892077c0af8177126a2494487885d069e04943ec4177853e255c0bb8178853f30ec121863515c230fc0c78d49129d057e47488f511ae233446e846d1bf5005e00b8001093a134426e83fd02be066c0ce818b1ade06940e6821f16362c345958ad90626045c2d085ad1b7a08820afc4dd0992084417b8037190e005c000849d08a2116c2248401163612b45868b2b0a8e11c40da811d01c631c40af84050f1a1e444fa8a09081a07340f1829f0766020c1388b4f14a20dbc725440d802e10dc47a81d3145e24140418d88880b2c6c58681b5165607f40c68e7115b2033c0aa83d70c25057e0af89fc8803116c26e84c904220bdc01b8c870002136c22483f907fa0d0c72881bf1d0a078c47f80e3053231c41a2854701460ea21f3c4d1099212ac28d43b3852a1374264821102420a7a189c1b5019e07ca00bc0010a86005a14fc03708b611240f1819701b201e2111c2c304b502461fc83fb06ba09b200bc0170002151c048415f9c0620aa048c8b713d60ec44e8401787f2088c209800108a2112425682f30a8e005c1b58091071a334431f854f053e105c40f88c902be0f9a14fc3f913de0f9c45f815f82ea39f2048c36b082611240008451095a0bcc1fc829f01220ecc20b841b08321e1c3c5881f0626334458c8b0b0c7e153c0af83e687670bcc23683f913de0ecc668863d0baa275c70483ad13120c3c4d1429f86d6104c224800108a212b417984eb093a11641fc829f05a616ec2008417084610943bb877913de0ecc6358b19145a2c2c31f80cb0a9e0f9c08b8d770126275c1d88c78880313ac1fc8a010f0e1e2c40f841b083231ac1cd863f163228b4585854f0196323c1f3429f800212741fc824f067a0a7c50087870f16207c20d841906262c645168a6f1616032c659429f89d611b41fc8417084610943bb87790766334458c8a2d14de2c2c31e80cb0226328431981d10809005e0008413089211442a384ad07f6005c147825b05820b0c14f841713ce0ece1fc831313dd0a7e1fc8a010f0e1e2c40f841b08320a7c189c39f1cf90a7e58c8a2d169a2c2c08d80cb18b9005e0008413089211442a384ad002e0c3c14f881f134a0eb44f0429f87f2105c4f783f913460ecc6f589bc802f0004209844908a212b4179846d190e136c1fc83fd07f613242dd834b068a10342008035071a360403b831319a2005c0cc863d1a7e175404882bd053e269420b89a28b7738c44c74401882611240008451095a13ac2368c8709b60fe41fe84c906960d1401a838d19a218f4650840d031a1014018827f08e2038c08e8d811cfa160c0cc8401086e17440d2824715e22c3c5108b0116460104065811b0a2631722c1cc7108920fec69f809f187911c668b858303151036224845b03be132426e83f90802083c499824319511006479841711dd0bfe1d1825a85ef150c0004223800227f41fc8a03082e150c504417b9af62ada028cda9158100061fc8471000201444c3853b1c0a27f2028c3fd00a207f40bd8b1b044609240ce8aed04022caa111c00112ae00040bd8051165608dc41d417b80a207f47428d6f1aae32120bcc23515c101460bc817b09ba014474283f90856321c000847108b611241fe84c90422083c0718e51037e31c42a2824903c62a0421780a313ea255c465883b052e26440ba812505f62fd20bdc3f90856000429d893482f3000426e84c902f224d4108820f02f6065c000845b0f1e321c26884dd08920fe41fe8b0d03c6068c482821f1b12038c0418c7082f7000423888f5161a07ac482417996562c6c26e844907fa0fec26482490a6a05e4108820f1c86) (ReplayFast.packedGroup 6 0xabc02c85590aee069420d85df15b20c1424e842e8acf0e342c743df871a031c179845908920fec1688a1504b601f415b80970522159c56885c507be0c0a2b7c45904ba114405782f305d615bc2d083910ff116861c6845904ba114405782f305d6200c22484c90a6915be22c808104ba114405782f305d609d406383f907f616c415782b704b601c414985a11a8215bc2e283090ff20e543fe87ff1006105412480ad145d16c622c825d08a202bc17982eb04ea031c18185d90ad212a42d0c7db02561fe2012c011004a2a443bc8223159a235c56a814314ae0cf42d882af0cba1684564465d815e114422c83f90cb916c61118acd015e114422c83fb04b601c414380ad05d62b2412485b091af0d0452b814115811de65488a15027e051c1a08ad48b630b6c2d8465d85da085a2d8c5b112c60e644ac45b1872e0e844cc45a182e2031c254856f0b8a37cc6e883d51699163e26484db0691088e1fd828f04451036275846d13fd0b7616e835506ae2a1216ecb3d06b62a2a012c0250022295c16e80a9142a055c56040a987f602141648cd901510b7652b8ad50587056c56040e7808e039c0f7415987f60a3c2a7825b15aa0b0c0ac8a1484231464215419189b60fec264829308010096008834115aa0844012405585be2b22012ca1502ba2b0200ac2dd05be2ce2008cac500aa00541f7840d154a009459a85a10322291c0b5801114ca039422c8449165e0b2c502858e881b015400a83ef004a2cd4562813d0322291c1c3845908a22cbc17682dd0ff106462068025089211640c882cb008a00445328779154a2cd40a3865c881b009459a8045002229943bc8aa5070e112422c819105961a9c20687e683db0a2c048419180aa0fbc00a418b86b2322a02ac0ed004b2b1400a802507da2cba012c055154a00541e8802480ab064400a818b166607b41d183ed008e0044532803501c631c403d8165002a0f4459780550b6203441b985e50bce15a42c48d2f02fe291c09c865c83db05940c8801507a22a0c0f6857d0b0a0fb459780d103090646008819114c91fce26884db008e012c1b247e9808a33922d0c1551639163e6538a2489ef048414a838488470fe44f2437d81c631c218acd1106fa0c5220cc3f91b390e3e1f181530fd10df61c9839712f10c566888821071e1fca132c4ab0855088616385d0843b205c1cd87e683cb0e741cf8974802b005459a81e5154a0e1c10e8a25028e203c1eb8ac4843b005459a81e5154a0e1c22c84db0022299401a84d108920fe41fe83fb043a011404182e50d4e009c12482cb01c62a0c46e822106d20a246bf42219352201c1cf89ae843b0794552801508a21164523821d05ae0bb4178828904420d441328a831a1e2b12132c4db099202441a2421d948e00540088a6509b6132410e8d57068a099416e82df165e2cb414a809084cb005459a81e5154a0e1c22489950ff20e7c27b8998843b07945528a4702e2005459a838709b613441fc83fb1506237444c888b07aa0d8c1b48b2f052a09aa0f2c01114ca07945128211997620ca0f2c01114ca015c52380c1002a2cd4562816b07ae054c10e85690b0a05fc08b8b1081db136c2648344802b0044532833b002a2ccc1ed8ac480af01143bc401583162ccc076801114ca00d426884db07fa07941a883631cf237ac1af811d01c60b8c1328c71148e00f402b8249074e1744512802b018208440cc8015158a2b8c18a811916062cdc0d7841909990846037853d0641015e0c584db09a203b40f2835f1bd60b8c523803d1cf20044532803506c6038c638807b05ae0d4459983a9058e32f4512802b0182015c2b680b302d62b1202bc3f90bce015c288842b166e372458841e596660e341108b2d06aa20244d98211136a0ea4163837d11be07940c6842283cb116c22481e486fb091c58e4211901209241d385d104222892110c3f907f627ca108c8df012625a20c5c01106762992076c0ed165e004453283d9031503b60768ac483db038446e80fe81db004453280ed032304640c540ed965e0094552816501a2004453281850b12179c076818b86762cca076cb2f05020dcc02ac01114ca0d4446e810715050096068801114ca0cec5998119050201540c285890b5a179c07681fd004a2c42076c01114ca355c54188dd06e501560088a65006a05a40b58a83148e011c2d4402582320882008c02500222b140a68b1c804b07b4588401180aa2cbc588811300222a0c06e837d01da23bc06e803f165e2c44089802d07f20fec2b885770afa18dc1388275165a0094136401180aa2cbc5888113005a011c2d885a10aee23bc1088a47007a15442c7818b15c608146e080ed154a036c008819103de28940e88b0283df0ff41fd80331a05062e02a8b2f11de00b42d88b1102260844523803d0aa232242d08577008e114422483fd07f600dc581818b03fa03b406d800b01be009c5528085144a02540e68e51086e2cdc2568af3094207a43e3418b960600f45888113005a0ff40c58d6f033a2bcc59b81cd03dd08462d08577008e2c4408988d715c600dc2d48aa501be084407648d78b4215dc5818055165e23bc2d880471622044c01682051b8203b45528005002216a42a880330b1e28940e881908b43015459788ef005a015459785b11622044c2d086368cbb1a9c51245a18082)) (q (ReplayFast.packedGroup 6 0x2840398d5b0a8623fa050c3fb00220a4c12d82af032200941118d7107f2035408c80a10096085c310883305ae38b41a8818b168e2aa409e858a83170a041818c4106e5028601280d502320fec008829304b60abc0c882231ae2028459c8b3f0502062c03081a5037a06fc4198af515ca2a9c020802f027a3242050c0d507f60044149825b055e064401282231ae2134426d83f9014209dc47f842f03162aa4073883306ca2a1c1ac85410e6509de13b8043023201840d281bf10662a5401784cd06a20d640838a728143035401280110322088c6b880a1062704f409d8b2683170fe447f842f0a22127430a40a1824609dc021802502320fec008829304b60abc111803907f20ff4189858f11fe10bc288849d0316011c07180a118f5163e0d281bf0b422b9a189c2770086009408c83fb00220a4c12d82af07f20c4c24e830b0c2a177428885e708620d0c1b981a506a20d642aa8107005e29ea189c277008604641fc842f085606940df851106ee17942f485e70ad218dc69884a9005e28f206ac3fb00220a4c12d8191004a088c6b883f916862d341898833155a04f42c78b3d008609d406a842f034a06fc1c18ae90b4300bc648458f804a2d3409e801107f2085c716858b870e203a06ac49d0022064401282231ae20a4c1fd825b062620cc5568b43055e09d418585d90bc215a42d284a9149a03541728c7b039a06940f98b088953058c254431396860184022804b1ad210a447f8a4d167a0b6c2a08724831718545548b3903162a1a113c3f915d2074458b8313044e1274288842a8af3033c0648a1c82ff159c0bf85511912025c51583e1145915de2dd8b3d050a2d022b3c11902162a2a0bfc6370aa2162c644817f012e283c0b08a108ac7128452082db1609109e021804115e90f4e15b8ddc87070464161c117162d06ce017802b1431062601e802500220fe40b1817f0b0a162c2b4830705ae085c0c48637005e2b9c2548ae48313069463985bc82b3058c6468b58827f034456d410988a211641738d1881e32ad45a58a8f1c42026e5a78db1168102661fc891f0ace207c2108926804b009400884db099228e404d81090132153c2d08348813300440128a390212295c55f8113159a00b41fd809b0526096c157841309b60fe42648abb01a606d409f88ff085e146429c8ad103220d241408a150b1e0e340ac8ab71ade07f46248ab90082154464485730132002c078415988b6137422484c9031a081410981e111aa1034469413f957e2b3452b811307f60a4c12d80450072116422483fd037a06fc55c8ab71ac604fc568833705a2020c01380db01e236fc2bc413f80822aec0698a57005a0dac14081910b1e0622084c3fb01360a4c12d845908920d040848d3505a104261fd809b06822b5402b8a91067a2b44149825b055e0fe411184ab0ade28542178ac9157e2aec2c78147034a010c13b811b07a5026e084828f0446153c1618ab709b613241b7809b14ae0d240ac85628137088c161836f15b20cf404d8abe8213042419e865d15a104265668383142a033452b8ad905060b0c55b81b3005e011401c845108b6112455d88f1095a0dbc0f086b9027e16a453b81090c6504fe50a813f0f6d0e0e52b838302262afa1c1cacd070610060698aba87072b641618ab7036600bc5668283070615442b9804507f60ff401c8083004e036c52b8d6301e10e0e26d83fb0992010c01f8ac914ee0a1c048840085872b64022803908a2116422483f907fa0fec2bb8acd05062afc0dc877915aa197c52b83df005a044c55d88f1095a0b4406980d50106009c06d865d15a20e0c28882c30ab21dbc40f876087070a445668abb01a623c456c828300720fe4313837b0706188403c8ac90376010c23884268cbb2afc56c84d109920dac32e465f957e2b642bb84d109920cf432f477995b22afc2bb84d109920cdc32fcad10cbb146c289862788a2112447884ad118116c616486a68aef088c50a85771576074c5604577957e06e41fc856f159209e402183fb051e096c1578223142a026c19e8a5702b2044c55d83d38196187a04dc3fb051e096c1578223142a153c56a84db09922b441a480571522051c03f809b0ac2179c1e98dc68ac70cf41fd825b055e28542d885770ac602740658aba8b63295c6e18abe8b43088c147858f142a2aec06583fb04b60abc19e8a57157e0564089809d0ac215d407981fd1ade358a2c7c3fd039a39441b742ff87f60a4c17f456f85c6085a2b3c3f91252247a20dc4231151015614382fe804b004402a8024815f2d2c16d8b4080fb0b5c1dc887e80ab0fe416b821700a90096012801100fa2b24057865c83df114422c82ec815f0fec564828704b60abc1118a150ad605c40988a9080fb009400880af00f902d60848e6e80fb0fec566828f0446096c50a82af005601f406080970ac215742b480b503de312455c81e9157507be01e8ad904f207bc568833d14ae2afc08981b90aa907be01e8dc9157d02be12e8025015e114422c82f305d607bc0088ad5066e0fec3fe841b08260a4c6d7840d1005106e1fc87ff0ffa13442648ad9082e146c40041ef84ba09d401280110ade07ba1efc4db07f61324313825a83df116422880af05e60bac063803d07f20fec54883df01ce29dc3fe87ff0cbe20cc0f78a5701b604242b3829104b6) (q (ReplayFast.packedGroup 6 0x29b45158d2d01522ab2050c0a1029706dc0dc8afe81432c6c0da8b0c80ab06cc01280c9002201fc2a785f300aa02841a08dcb14e10286012801102960d04538405580fe009400880550142052c1a08a5e8143004403f854f00aa06cc01280c900561344264851b070617cc132832b162501560d9802509a2132428d8383002201fc2a785f3014201541a08a6c80ab0094064802b00220fec28988a900aa0d04641804314cd02860d98025019200ac26884c90a360e0c008807f0a9e17cc0a582650142144c33a8c908143028459e426587f60a1c12d83a31b4106ce012801100fe153c6c740a1837200940a580c900560ff40218d250aa215842b98d1b01e6370c00581fd15d2377c04a407f80fe00940508153062506b628981b91905028603f80a1004a0ddc51641a387f209920bfc771103e1d8a0acc3f9034623fa05bc55f013901fe03f801103660a3c1fd825b004a056405b8303161a0c5c58540b782b2009403f811907f600440d9828f04b60abc26480a109a20fe4067827102fe035c2b78577035a109c05b851b06c902de01585550ac2025c03d80b6835b05641fc8011036605fc2b7857709b61324147834900ae09c401280cf00fe04641fd825b055e02841818365035a010c335866d0cea105c5a041ad8056187c2aa81cd03a2158421b8dd9152905fe00881b3051e05641388025019e01fc08c83fb04b60abc050817f05b60c0c1b281ad056d0d965178a2d062f0f8441283171b410c0e26884c90a350b6e1fd828f04b60fe4021803d0cd619b45248a51082a085c1878670835b0a140d68a50856f00ac2aa861f0ac207340e88ddd086e28f2138c1b7044f06d458d41ad87f60044147825b055e00941fc8577042e0b5c138417f804a033c0ac807f02320fec00881b3051e096c15780a115de36540bf802b035a2bf451f82850a0906b601280a103660fec008828f04b601fc0ac817f0056365457780cf02320abc0d68a51149e0a141f08c90835b00ac1fc8ddd03d215842ae85550ad215dc31c860682ff0fe45178a2d1416286c1f081e90f861f143e08415062e1f1a0acc02500fe046426d84c9002206cc1a480a10af206b415b817f1436282c5168a1d03d20f840ac8131142105fe008828f004a04641fd825b055e05fc585822714810ade0d684db09920d2426884dd07f215bc10f835f020d05fe012811907f60044147825b055e05fc57d8a3f044f0f846f88ddc82ff06a40bf81e90f2905fe01284d109ba293c1f08a43043e355c0fe861280ff0fec00881b3051e096c15784db09920d2405080251456032403f85610aca16b42d2817f16120adc52682270092196c0f48af8856f06cc008828f02fe136c264834907f6096c15780a114560094064807f0aca16942b085ad008a089e0d98011051e2c240d68af9035200940508a2b09b613241a4803909a213741fe8383043e089c6ab80e3023a160c72841ad851e0fe441781bd03470f9c217417f89b6132400881b3051e0d241fd825b055e02845158025019201fc64482b700562d3c0bf857715f20e0c0d6407f812e377403f8a4d00ae2ab20bfc1b3014228ac15b8577169e2cf40218025019200ac1fd8011051e096c15784db09920d2401c80490346293406b8057155a2c2403f81b7012e05fc2b08d5705b603e20d1c0c900560fe41fe8ddd0ac2068c16dc1a50706349215bc3fb00220a3c12d82af004a0fe410b856f05ae2934138c16b0ad506ce05080250022116422483f907f60b4412d829305b606cc5a78b4d14560adc1c781530fda1fac20c84150fe215043f741b3804a0b6c00883fb0892028422c82d104b609c46b8811903660dcc2f3858906060d940a9837782aa28821b2ca2d06270544593430381a2061a0d9c02505b600441fd844901421164168825b050e0a4c138807707be0d440d98107013506ce224845905a2134426481b30372287c28d8b1902a60adc20c87f08367112422c82d1062635c41fe8303005606cc0cd8a1f03fa144c2f54313808635d459f8a270626355c0a984f30ce90c0e08c80d11ae218dc2a885e919120ddc1818db51ae20fc44f64313967e289c0a982b708310c0e02b8355167e289c524815307a50b6e00883fb0892028422c82d104b60a1c1498271004a35c45a18a2916962ce408c802b0192010c16d835509990b6e0dc8b14814300940088223014209de06880cf160d028626d84c901420d220c8c191156204dc5374191827a053c52a40d5968e053c53440a181420044111802508a2116406a805701ce20cc02587f31b360bac157819114a2026c057871e8323012c07385670be635c40c8827705b617142f1830b16862ce4543835906e50b6e01d82db082e107c328805a85b700ec1fc875d0ca6109402d427787f2108420e875c8323012c07385670be635c40c885c50bc60ddc5a18a4d167a0b6c181419188b2114402582eb009200ec07385670be611241fc84ad15de016c32786550ca6158c2044189862609da078c04706f903560088223014217cc0128d71007213441fc83fd07f6132428d838301e2064406a8825008e038c55a8027010629440ac8189161a26746c4419183220042078c02501e209de55881551541035606a8d988323088c2288449095903c6189802481ab2094012801107f22a3c0788c8b06a21882050c0110526) (ReplayFast.packedGroup 6 0x1c0028003009e081c0ab80130f9103561d787dc817f1f8c3cb83c90fb902a616383a880b3004412784c900b1007e01280a90136007c008824f09b613246f780bf01ca0d3205fc025017d007e04d8025003e02fe0508a39018a2aea00fc4db003e137407484d101ee325c04d80bf08b6185a05ac0250153100456640a180660ff41fd87e88137026c065802515750276008824f01d9026e0128a1481230d5c070816f04b10216491801080b70b8c02a405989b60d3202ac3f907f637a2029c19f01f9009606780d1119a15e45838083004a079c5854025819e15e4466804500a60e340688b07004a05a4008824f09b613241a6883315320e1c3cf4053829e04f452e8833153100960228033010631c4008824f09b613243c580eb1b4e0d32008c011004a014c2bc82230151014e01280530222004402a8337067a016402d8d6702fa02140088055066e009419e83df055e014c02d8a2d01362ac401c8091151a011c2d4816b149d02460b4802480ff0fe404e405b8022088c02d802500aa0cdc03f8085827e016a02cc05b004a014c0088055066e0cf42c380591ace053c111807f87ba2d1a02cc01100aa014c01285731a5a016c19b833d07be0abc03f8059010a088c04880e7150e0f8c546409180b6004402a8337004a2aa41f18ab0810b016c0088055066e00941eb8a2c80b700940298111005a004402a8337067a0f7c157805b044615e46b38085012202842c3858900fe287447a8a26814300940088055067a0cdc02d82231ace15e40298111030d0246042805b0022015419b833d07be0fe410b8621061e0c341bd841a810b00940088055067a0cdc02d82231ace15e40298111010a02446eb409d89560842048c0250022015419e83371ace15e4029811107be0abc2b9807f01e6287c0fe82051ade2862042c0250022015419e833700b6088c6b3857900a604441ef82af145e375c03fcc890ae6028202dc01100aa0cdc19e83df08b2112416880a9013a01fc5a58b0d044e016a03fc085029601fa042c01107f20a0c13c80db167216240258085042d01fe03f80a900a6372c012407f813a02a4224801100aa0cdc19e83df08b20b440128053022200b4157807f01aa053c0738283161620a454681b7061600fc320405b80a6004402a8337004a2d44048814f008609d401280530222016c05a8ab501ce2a3a048c0530022015419b8291004a2d445a0809102fd027602a83f9042202a40128053022200b40088055066e0a4419e83f9093a14641a1843100c206940de809d042e109c07785750aaa042413a80d5162a370c573410980a6004402a8337004a2cfc5728b13029e370a077c0a9004a014c088801100aa0cdc19e83df055e16242ee80db061609d459f814f030d036e054802500a604440088055066e0cf406a8186815309dc012409d804a014c088801100aa0cdc19e83df055e0b5c04e85890bba0c0406a8b07019e061a04ec45908a20b9c042c5750892004402a8337067a0f7c22c82d1004a014c0888291007211441fc862101220d44176808318e2036c0778827004a014c088859280a7004402a8337067a0f7c1578291004a0fe45378a5d019e014c10b862101220b5c1bd8a5307ae05a40858085085612741878a69030a326c1804085802201541fc80530c420dec1bc8025066e0cf453783d71152085c1ef8451089229c471e842280a700940088055067a112419b83df08b2299c04e82d100a601fc0738a53021602141578a5d019e29a413a8a6f07c602a418585c50b1a06140b382d51461014e0088055066e0cf41ef82af004a29740678a67013a29a413a8a6f07c602a418585c50b1a112422c82d100a6061c0858a5301ce29540b18109146102a60088055067a29741fc849d09420844538409d804a004402a833d14ba033c19b83df055e0ff41118d67141a06445388a5f022e02a40c38587191202740e681d11ca2296a0c8c01100aa0cf452f82790022015419e8a5d036e088c506802b004a0cdc6b38043019e29bc08b83d7192105fe62d8a8e827f0f5c012409b819234b467c809a8153004402a8337067a00941eb8a6e80ff004402a8337067a06440124055802201fc02a8293004a0fec12d82c90682364c03f805508260e34054840d004a004403f854f00aa0bfc6c7881a81530094008807f0a9e0fec02a82931b5e0bfc6c788208143168c04b409b8272376202dc137056d0156008807f0a9e17cc01283fb0706028402a805b169e2d2c5178d9701a20d041648a7104b600b41438b41008613342a8809b0ae6039c6968ab480b7004403f80a100aa00941c1854f0be60fec1a0805b162e2c5450f8a5f07ca0344164802d04b60a1c5898043099a15441ac857314fe34b40738a9c80b7004403f854f068205fc050805509a2132428d8025070617cc02d803d04ca06cc1f28a290b62292a02dc07f00220d042a78025027e2d0c5368a2b01a202a402d855111e6357209fc07f00220d042a780250a260a3c1f28d8d14520b2405486a71b16357409f82b781be1562147c07f00220d042a7802500b622a4068813f07461a9c514417f89a2132428d845108920fe40168a6d0a2612b40bf4265802201fc050805509a2132428d83f9007a06cc28988a90ece1dcc2a3881e836728ac2d88a4c80b701fc01280110aa2016c2b985e31b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4c69f422780260cba111c0130555085e00982a6842b004c638421380263112013c013004d01e600980788423074c319420f83a6073c5bf420b89d618b201ac1f7006908262328488840f148415141c38932070a0e0c1c10021056614b815883cb0e4c0f2420589da39aa101c4e50bf900160ea8004840313e467541e789f2083a0edc0251b05075e27c8d4683870a9468041c181d637e20dcc0311b99025e23482ba803306d46aa400f856a37dc2b080970006003c00c41b7847e14b20d9c125045d01ae194837b00d506461d08c58831f0c3464e82e91a6a16fa0c1c4f9042503f60fc80fc82c30b5c03e887f075a228a07fc315101d03f62878cf281e7058407f4039807220dc4ef8397131900e601c83a1072a2052076c3290a0e328a06dc07100de10ca035c4f1069101a627f836d1a95019e0d482810236034c2664037827200da01cc7f1073225ca01bc02b0192373a00cc031056a09ec66340138026006201ac4ed0472393a019c4ed0301006600c86d70df2071c01a878f007208e40fb80330efe119c33d80371a71013e2338dfa8073006437540378c6a30fc11881290e9d00ce00c86eb00321db4019803708f6006435f818f0cf6006435f8037006600e45be871904b638dc3ac874f075a1cb201ac0190eda14ec3c4853d0efe108436b806900d610d400986eb006a386c35f4035806e07ac0c78c208053148422240199c3600d400c80db0052013c0338019006a07ac29d88c080cf0064009803500ce14ec3734067806a006403380db8a761aea033c019006a019c01b818f0a76085c60f40678a761d9201ac069009e01ac288843509f6004c0148035006e036c03381eb1c361ad435786ab09ce10840328d0d0402080c5e540db89f6013c01486f30dca019411b866e80cf13ec00980291a761bc43718065046e19a200cc019009e1dec014806703d6036a033c019009e1dec033878301da03be717861881db03b400c804f0ef600a42498205094903b600c804f0ef611ac06dce1b0d79019e00c85450eae006401a80391b760ed43a0404f8a86006429e8029009e004c374878309f6019437a404f803214f402780db0032019a06dc0130dd1019e0fe867680cb07dc68a404f803214f4019803708f61af2014c01300321b4c014853d0d9d00a636080190da61b3428f806700ca01a4035848708ca00a40c786a91ada013c032806b00d2019c6b6847f0d961b341fa843918a21b140e084450d85013e11b86c28053006436980291c361aa2014c033006e10e43628b7d0cb100660148019093a149c01a8039036636ec2a44029809e036c1038029074603ba06dc02909e2013c1d183390e22079c383404f8052013c019803901de39dc0764029803200a406d84e30302334c07e40db8052006406d83c101e6060407ec3a10cc103ce275874681b7081c01a80390e5e334c27284ed0e7a1b7c0798214805300a407e82070306036c1e080130dc1060e31a84f51ab2006207ec63509ea006427c84f11ab21b9a014c02907921a0c31a83c9187e183c34340298c6a30fc365860f0ddd006601480fd0dca13b4367801908e619bc1228cb70de503f601484f901fa081c39d83c10e9103f60148cad118213e400c8755036e0ee43af83b503221ca2079c4df193d00a60c1801301fa0064239802903721abc07986f083731d4c65b40f387ea124c239851f0386084465a863d0db232842ce85fb0486063c61a82b103b500a600c84730052193436086a90d9a1b0c07982431876063c0e281f70c7a18ec650859d0b4e17b461a8cef03ae399c104820b04a606e4089886518b9060e019803708f503f627584ed0dc503ce01a803909f6140c3688dbb0d9100660798013044e006436d870708da1b146fd86ec803300cc01c8e370032088c3584019803211b401980391c6e019c032806900d6096c39383b90ea1006601980391c6e006436e83c50dc10066019803709da006411586450a9a14a41c684610305006601980391c6e00d427d85030a0203f46dd801900d609a439b8497081d089e00980f30e1e1b9435b875f08da0fd41134223878a1aca0c3c1c70a6d03ce00980f281fb00cc01c87111c6e061a079c24d04b2088c079825b0e221c1c0f3837901dd03ce07980fc84b70e8c630425989ca13b4373424d806a00e42a18dbb0e7615141da8754845700cc01c8e3b18ce1b142488e370d8d089e36784930a3e00cc01c84810de6071c3078239045616dc1c685fb053a0b4a111c6cf196a1bca0d9c22303661cc2111c3b507821d1210bc2410ce5084661d852b047a1b62103c03500720ca41bc834a840b1da4210877a83cf139c01a8039068e0e341d287030e2a0f0423685290e020f1431e83290dfa16cc1a58e59098a1c2c23e835e836f13ec01a803909ca337c31d85ed0a2a18ac1b5834b065206ce1d7872e833f0bec6a741918826108420b873b19e20c720c3c72b078a1d2a079c033007238dc079418587ea188a0bfc4670a5d059e0b78b96827f2d745df81391765042608b8bd081df1c041e0870281db03b407740f381e61d141dc872081fb1c141d7870281e70ebc1e2872281df1cbc1e5872081db03b41e083bf0e5903b63a183c50e39036e39e8cad0dbd013e01a803906f20d1a026c46718ed004e27c8caa80130f143494007850e0932002c04d0012) (ReplayFast.packedGroup 6 0x24d218ec0d91a39090e0388e6c8393091c46740c3847a090c3e540278392009a040c0c30101022617280ab0ba2022417642ff87520cdc71b42b980220ae41598a2885530ef4154420b88f238fa103c20b08da081c31e42a9875e227205cc2a90171059e18e8ba68247048c0b3816905fd0e4e1c78a9302e228ea1c7c16502d628da079ce65118d038607080f2870f0d940b0c16110460f24407416187620ef440c407d82c221fc03e888882e71394637400f819a003a084c1110211048e091817284f311b413c40f3821603ca1c2c4671cd10e0e24c8c8084a70114129437d890a330a1bbcad702ca2aca1b2c79f0f5a0ebc3d0431d82d205ac5cc42eb90fe01f4175431386260c7440283af0ff10c761d683b910310c4e41187fb078a203a15bcd4308050a0e15b82830ff20f2c40342b7901a20641df880483270c740c942918d4e344c172414f829e208c189880c829f0a4418982b682870ddc0a1814f178a04ec5db414f829e05245d6414386ee050c0a6836486ef0ddc5df814f17ad0dde0a18c1b026e30220aac377027605545594377965204f4551436f973e07a45fe434f869e05940b48be0869f2fe40b78be685ef2d8c0b78b60832724844c040cb8b22064a060c0cb01810afe1f4831882b70afc5f1414382b6053c0a18bf282db05b417b40cf869e28e2065c0cf0195031624081e2801703140054315862a0e8418a839711410d360f2834d18350dae09d813717b10d66031805f0709087614a832080a7014c10e414f829e055409e8bb2821b0b3c1d4400b821a002a0f2c1e506b22e2409c8c0882bb05240ae8b6283cb04ec0aa81e4862b21dc1cc88708597112422c82ca85a7112422c82d2843b0c5410e880e86cb05045fc42d59a460bb215fc16905a90aee0578a50827f0afc09f82bb1c662eb21acc153027a2da20f2c15116d9014e0f28052869b2dec0a28bf8816f02dc62b434395aa2b040a48a90867b11246dc433997a604dc602432f889a336a195c4471c8d0c76210841d12f90c5e21088ec860b005c1b7826483ab00440808a1d16022c340ea8adc816702cc459841d115d02ce2108e2a810302040594301836a06a460742ff82d62e52142c03101a20a1216ac16517b90a1613d8c9082130ab408440c1850a2e840608b70818f0b5417f80cd018e2d4a17fcb7701822e9216ac0c901a2030c5ab428f8a4a1522142c0c901862d5213cccb109d6342a0e8c1d104f1032e06280cb16a502ce05985690eed089601882290b5616bc2ad8df50c6d0256142822480073224001809481bf11e473940dd87a2149406e8acf05aa0f5456b83a906760cdc1578a59158e09ec06f8a79051e0bfc1d883ad06010bfe14780dd159e0f5456b82d507a2149419d8a5901be29e419b8ac704f60ea415782ff077a0ee4180c6010b02177c134852506f6152424e830501a62af217fc52510320bfc4a3428f81ba14941a883b507560c4c14782ff93c608fc56140df87a2037c1a8826881bf037c06e8acf07aa2b5c16a83d10a4a0cdc56383a9055e0bfc1d783ad0b9a2b2c1ae828f025233d454942ff81ba2b3c16a845d08a60bfc4d8835d05ce2b2c16c899a85ff037456783d515ae0b541e88525066e2b1c1d482af07721734565835d04d1037e06e8acf05aa1174229831301be206440383b906ba0b9c3fc40df81ba0c4c56782d508ba114c1d783ad100a13bc40640dd8a4a0f44180811107b60f7417f8b4507520cdc1578b3102622aac09b80df1a5a15ec2b88b3b0afa0c4c06e8a8906ba201c1d7880c86270ed41d5881886030f6c1ee82ff168a0cec53542ff87ba0f5c5a442eb87620eea16dc44908b20b3a16ac3d915a50b265bc814517ed0afe09f81510c050aee0a0814516b504fe657813e801707a4005417382ca059e0b9817102cd05ce5cd817317b5003e13d800e856f0ebc4034217842e0b3a158c41d1aa10ab608a811902362ef2155c45308ba0baa153c45908a20baa151c02d1b3d02c6058810681bb03746bc429d8252219a149c5db10d90a4640483c1101d0a3e49d83ab128d0a1e14387a10a62218a143c2870fbe049c49e4287824a04ac407426984d20a1c45689b70786272a13bc049037a01e200cc117003101f61e8807c841f083c13b4287850e390444c4287879230da141c3c1078a1fda0eac1d504f30ffc13241338a0e04ca13bcc2303a22e12014c23b005109a613483bd076e0ec44d8426984d2228c1d5889684d30ed41d7888a80fb01f41d783bd10f900a60e284770051019611b806484cb23a447183c9108109662708345049e0042126c4e70b92100c0c681e6845b11a417d84a6844f0eac4dd40ff8bae0af2078c1f7122502c607e8d5680a70c544b782af01fe0e84078400d9bfa1922005c1a90afe15b4058800b001a014a111c4c10459077608d8552836f04a41cc81b683430a84669839518c5047e194810482070ec41d788bf04ca0ebc00083b10756225c286849b082231d41338cf1034206f408284d7044e0ab466782f1052e035c03c833102060772082ccf118ea06f40d082670a1a126c208824d06be3954082811f044609641784265875a0ec41d7888884b711cc015803105420e5415f41b3847e06ca078c31503ca2722009c01301e10966009861084a7004c2d4424d80261efa07cc01301f108c60098d608457)) (q (ReplayFast.packedGroup 6 0x7bc13782dd107e1e74445885f086a04a4550409f89b613441b1810f04fa004401883f907f61a9c0f7812304de35d416e84cd10f60054526408188b611240f0817704c901ce5858afb03d2293a036c01115c20ffc5954051867a065c6cd8079013e085201bc1cf03a62862015c02b006e0dec073814e806f0e04015c4d5060600ac042805102b200dc12c405189ba01ca01bc08500560c0c2308036808700440dc8339044a2c4a01bc54501ce00441278459089211ec086402b89aa0964042802b09ba0c0c0ac81bf03ce06f46ab8d16805709f422d84dd010a0b0c18180e708920ff41ba80510086078c2238e5103ce057c01b8acd157e0a7c55b840515761ab4015403784fa357401b8d5708fd010e1ba80b504fa1374042838d05860c0c073801100620ff40218e5105ca079c0af84451aae01b401e816d18f2000414f847c80870dd405a808505860c0c073845b0892077c6b781bf03fa010c0d58081157e06d455d40819ade357407b80a1088a02040b182d702fa0a342c28c490ad22bd42548af6835706ac0d48afe808702d413e82c30606039c28880110062010c55f82290b5e18dc62480411571010e13e8011006235746e7847f00260474041809f04261114021849486eb0e342a280e707f2206c40e853b10420dd4000447f950e0f94545447d87f21f443e983750fad005e55b8017080a099223dc8331b22199a0e8c01114422b840e88b2a88ab0f6c59144479b5a2852222ca3914960f945264339867200420e0cb23038229820afc44502be06bc56f410f8ace043a161c44705862b42021c043007a292213ec01104f609f45a1434383120d0a073c0e70a8a11361bd826888672d1c1ee8ad482772c0454c813b1575039e042854509ba039c2198057060611340ac807380e61152226c011049e134422c84db0892364416781ef051a0d7c08382dd111a264c4b4801519d205a451c4433886e039e042854509a2114422c84db09aa113402b883301ce018c0258e7905ba0bc412c873308663642226c0850a8a1354181846b089a0962235c4d109b611ac009810701060d7c0f7828c88d73644268845108b2136c1fc83fb06c6376c17382dd1a32048c4464455837e1152230c4dd07fa092429c8e511ab611560f38c4a87bf0f7c5684301802200c46528301036a36ca226c2c71291111e08d8119157d11160af8afe822736540088031004a044c266856d168634bc52644418002136c268835f020e048c16e843f90f60f14445410f95a2043c53b43df94560544591414187be3694548814114ad10de6da8437142a051454841c5847607120aac06300ba0c820a4c15515ae2a4c0a48ac2886b08ec123886a884b018c03088fe870b0b94155430989ca0e12036c43900d90b362128b8084eb0b345c141579b262854560815714ad098613a82610b9e0c221c5c38b174510ce1638d64867309cc13e8b3c826f04dc19c813b029a2eba09bcc11179a04dc5ff42c980de01cc416413982720b240a8813b16d510be1f083a8881312041888e15068238d2135cc4d04d507fe46088911186216443381ff11390f8671b83411c710eee1cc8c08869b0d3420443739aae143c2f740cf819e2aea1adc329085d0b361ad82cd16e50d6e09d815116cd0d3621a814d1c250b360a28bf085230b3422a82911c1d079626284cb06c505761a681e502ba0eea144c0d705110ce62198bee85ab0f8419c41138bce15541b98041007a2ea2084c109055a044a120cded05a900be21f8c18805b00b40178bc883930d6c12081c88273306409c8c0685030a0422040b99c6a02e4167428985c60a22089cc150226045c5e1444184fa30b219cc339182d10fe5ea8c06886f36d4560413982722e1a21acbb102762ef2219c14117750f861f0813b029a2ed21f0cbf502822f021b5c3e106d510be6ab842986760d8a20fc281099910266018bcf026e304a1c5cb93026e2e7218fc40912310a26144831e870b10740c08c6d0709072611f81c8845f242c1178129122d08be485893111ee08fc11741d9871607621adc241083e2432120c241046e091446d435586aa0d6c5f542b788ca0ada213cbab17da30ac614800b184d01b6055806d01591096703813b02a22d92211c5f11c19022624c82e5197a02221c5c245048e23420ecc911048223820e2c1c503b216642ab8c3f0b8100a61508029047612c41c5441f846e08ec46a441989ca14521f4c4fb0a0624e20ffc4e509fe0e640fb81ff19c50e2e25e84b7097e0fa41c5441198ca33ea207c4fb1c750d5e617835717d107fe31a85570c7614741928399087d06162f684e908ca10840ff818488130914201c23f1211088e1118e2281d303dc0744401884233ba126c42104990fa6291844087cf0c9472b438388f232f42dc838284b3134412c43e3849e09e21f0c3e1027605045e343e1977205345fd436b98160dac60e43df9b4a2b021eac4291b3508be71d8c39045d05be5f9816f17c90f4e5d1817117e500ae01581b503a60f4a16dc011049e0b6a12cc4c909ba136c12c43d381a60f4c17d8632842306d410843d381a606d430f408182c602020ebc42103ad032606483d3048e08fc46c43d391ce08ec4a543bb96ea051c5f94195832a0802064c8211bca1ed205bc0c9016d0d162698344846b1f843eb82350f710ede352890f047e) (ReplayFast.packedGroup 6 0xd4403c8ab1034a004c546803f0216152c070401386a2000c00881ed00262cfc04185cd05be293a00ac003001e0164090800b16a22b540008015052a007c0018a2d002a004400780590242002c5a8827f15aa009400080311616006458c8117006e01bc0dd821d15f612740208211164d00de001805908920ff41fd819b033203dc115401f804a000c008824f01b20c746b286a70ba201e455882d7149e07340d282c9032e058c18381fd0efa032c575401980060044127877d01010056001800f00b2000c090800b000210cc0018b510056114422484ad0835002e0018ad5004a00ac0088031049e0fe4215809f05320054585849d04ee06940df8b1915f6045c020800b0c6607c400c817700e6037c68c400b80060044139827b167e2d1c02d81ed02ce293c0058a8c8033000c57d804116160044018863303e207340bb8cfd00e5005601581b0800300041f7800e800300540018011049e0b2c0008019003e366c15c401f80560fe4389870d082e1c2200cc04500960a9c0018011049e0b2c01584251696294415980af0dfd005600783ef001e0fe41fd801f0f0e00040018011049e0b2c015845108b20fe400a8ad9159a2b2415982e705b225744ad841712c100563c380010006004412782cb001e0f4426d83fb09920de41bf8547004a00ac008801505720acc4198b4b155204f4412401588b2114417380030022093c3ea82cb00560fe400a8b4b032625ac4af83bf12e10056015801107f200540c98b41049637442cb8254802b00ac00883f9056600544bf89850bba207c2e382ef16810006001800f07f20fec56a80250002006400fc37912a10066001845908a2112459f82e7095a000c5a382d916a20f444978011049600ac4608261082e267a000c01100062d1c13d802507a200ac01883f908560a64585849d11fe000458c81a5037a045c57d804100320f3c64c401585660c2a007c09d0007000c007802b084a012c024804709a2136c1fc8e7906b20b7439f87330e6a1ce420b8da308e1003e1f684510006011422c804b05e2136c2688e790056109402383f907d60b7439f87350e721c7c20b82ba8007005429e80150492000c1108043006e003c1fe801f00a2066403b806f074e0c82028c011049e0c140ea845500f6368a00fc02b08362c3456c8a2f1c9a2caa001c043006e000c007802b08a211242568d9108362b64595806d003e05444198a2e80870cec001403780ae00560018037001e00ac00a83fd08920044028845b03c6066419d82c3033a07f40d2809b08a2152425683a9085e0abc02a81b900862d0201bc015002e014422d844903c607540e8803704ca000c007833b019200446d183db02f5005600a8051801e000c19d80910056114422480a9000620cc007846a802b00ac0d182db0141001620b89cc80070044018845b0892021404c81e302ae026c00a801703aa074401b8265000a09fc0a5805107fe127450c8a5b03e604442cf80031aed001601b8aed14e228bc68281af000a044468f82a28133021404c80150492003c015845108920244054c4ad0a91026604284dd18a6005c642845b0892077c007802b08a208842568099161a2cac5a58aed14e2073c1ee814d0f69028e0158da0810b00ac0d183f90856021416d853d0143003c1d4408580560fe405081bf08620a6404240a1813e00ac1fc842b08b611240ef8dd50112050429e845b09ba11240ef8183071a0fcc64287af0fae1f443e787cb0f9a08f410387bc813f00ac0bc4091801e02a203dc03700a101b62248451095a00ac0088825161a2d2c5a78d9704e20464332828480af00ac496405180560fe4132881f062e23aa021c0110372010c58985131679005e22d844903be00441278016803f00ac69b8dab0835005626e83fd18a60672007c3ed07d60e9413e801f002a021419e806d04a6031c028800f04a6355c1e881fd09ba0ff40f38e5100ad01b621b800f9aae00ac22884dd08920ff416181e71c86394457784ad104a003a02bc2c3002200c412783df0cfa0d9c51c8ad9007a06b2028c011049e2b0458f8a21076630cc522400f80222d2c0078a2e802b007c16d8011049e134426d83f907f6043c1b1806d00f6015c0f7826f05ba01443f287f7101635cc00a8251149a097c525405180da007c19e807b0f0e0fec1fc84db09a20d8c02b81ef04de0b742288449095a1e0426e805103ce076203dc27d07a200ac21b87870a8e20945a78ab501222a3a036c01f0f0e055c087802b0022114422484ad104a070456c8b4b145e2c3454781d3056a05a405b405185b600ac008824f07f20ecc0368b2b032625fa00fc0851066007c1d180130106355c26e83fd03ce01440cc806f015901466ab84dd03ce0b0c05a81ef01c6047413e83d100560044018824f07f20fec028807b0f0e151c14d8825043609bc5a78d9515de0d44266407b9aae13740f3811d01c601440e682c3016a07bc009807b04fa0f44008824f07f20fec09d809f053609c41378351043636541808113019d027e1468440803f021441980a10056007c3c38547104a2b6455a8a8f03b62c6a00fc45b0892077c073819709b613441b1801f10660f44008824f08a20fe41fd813b0f0e09c404f80a3014a085407a8dd3053609bc69a8e0e81cf0ff40cd83a30591028626d84d106c60fe41fd82e502da))) (q (q (ReplayFast.packedGroup 6 0xde000833480630004170402f80020cc2016c00108c500161f680048057010445f40058746001200ac1c704650016002802b049e0ccc2a2802f005a151c1c68014805b0f441c6883b0fea20e40168e74805f0014014402d89ca316431e85d50cf20d440208097106235344024015805a020400a83c900e500b603b88168053014401f40158f3e015c3d540058a8a0014015838d06820ccc00a4017825200a200ac015002e00c200ac015047e09146768850802b151c00a80178a1e001e003835e802b005c31a84f5010a33b400a81fe802f33dc00b40058a8e00ac002824f071a0d04199854500ce00b401784fb0a1e0d7c12e83c913b625d42438c670c9217542d980971ca6026c4cc402f86a2151409883d1005e281a016c0370105004e4ee83c3137d0016015854506820e34199833f007a004c1e4800512e1004e09883d100260d4409f82d5069a04dc08486a701a612840da836b19fe0834016809504820722009c4870262029426c801318a612bc27284ed045d00f609880a8805f0b541a68137021206d406984a106d633fc10683b7005b0284017802d007a107a054c0a509b204fc62986a7076e0e3c56140a58002086409186a7027d028e0938e19128902461238090814304fc353838a813f1f9c1e487988087010c3ce83c10f3d027606187b104721eba04dcd4d13a9019e03389de813303340c54095847e091418f83c5120d024611f883c8057151c0154085912e232c46488a310f20c9427280550341020e4e183c313c501b60fc821e809b04a4111404189ca060431d85ed0c7a17e42338c7f04060df47088e29008206a417e806c805700ac02689db140e0f24461404d80560134040c8130f4e0f2441a404d8a8a00ac026897113ba001644e88c109ca064431e863b0b6617b41e78997079a26ac1948d4d13a6123428780051aa101362a2802b118213940268873118a334c1e083c50c7a18ec44888830b6617b41948d4d117212342878d51082e22c2026c545005601341e4898a809b23042728cd30c6a30fc1e489530366240a015c545009a00ac03dc817107601de1e487aa80570e34015881900e7205427281811c5e18d2015c38d0056015e3d484e5030218ec2f6863d0b661eb401f8487078a0ca43cd8d4d00f61e92015c38d00560f243fa402b80ae0144194802b02560f243f1402b89ca0f241e381a1100a12e41938d4d005620c202bc3c9107100ae27281810c7617b431e85b318fe0df40158e290236097a026c54507a2013402b89751142277c4f18469128a356432386450b6a335448c81f9049a273a02bc05706a20ca403b88c711961a7443b869b090e13ec234808101e622f4435850f02520d7c12e80731ca502066a6807f878a221a03bc32906a2049c03383c90f1a26443c88469078e269c6a68a03090a13f420e850f06be097401580738c12182c2d985f10c3a18bc7068e11094612cc17e8e290a2a06d403640678792282202bc03107920f0c4e1404d88ce013402b88a300b3218411f8187108d015e2a2804d00ae0ca4233838d00ce13940c0863d0c7618d42d985ed187e01642438ccd079e24dc6a6850f05621652033c46713c2121c4a1823f199a05fc25784b50c09015e1c68057113e222c45184e509fe01ca02bc38d00ae13940c0863509ea35641c684e5030218d461f8059928e06cc47e4057935a0f344f0404d8a8a0e3402b8059009a01dc033407b883a143c6a8407789f60e3427280738302387c31a406790f2015427281810c6a30fc0d084c110da08fc722884e809b0ca443a88c9078a22146a688bb10d204a4280804d18d212cc211864480b30f4402b8329024e0f2402c84e5030218f42ea85b3078e019c12d81a10972130409884e506a2119c1e8807300ee355c1db82d5026e00bc156834d19960a0417e81b50df6133203bc00103fa13e465f80b104362aac5578a9b152e2a7c17c82fd036a01040ee40738bde0d8400c850b04ba08fc015859480cf13940c0863b0bda18f42fc835108ce1c6c38b89651a9a2624242841d18fe080c7088e2900ce128a036c11b083d01660938955047e05fc31a8557187e088a02bc05700b213940c0863509ea01b400ac01518d101b62ab889710f2016e1f3886c80b323241e0889280af049c02b84e5030218d42ab8c3f07920f0c49d823f0445015e1e483c3138100c601888ca80ab049c1494051808620341e1881880870f241e68806807f1e7c3ce83c10f5900de1e48e5c806322841e0889480571214724402582d60e2a00fce7b1191004e2338012803305bc0b2816917bd005e67d8874802b13ec281889280270604666863507d2387a008c4fb0a2d003e186829080170294204400382360252000cc8700060044127801305960b4c06c800f052a0abc000802b08b211241fc83fb0016007c56c827f002a048427b883300f20d441a1882501be09ac564824b04aa170c2e5826308e206ec00b400b80060044127801305a6002c0008019002a20cc1eb80030312028a00cc00b07ae006200fc0030022093c00982cb00fe003a00cc0030022093c00982d30002003c00582cb002a20cc03f80030462162c55a401580060162009c00b0002000c22484c90a6a014a005c00f0002000c01580110062093c56a802500b204840058b5104fe005415782cb05a60a5427b80d91066) (ReplayFast.packedGroup 6 0x2e245c58243188d01a62098421083a27dc4e8894f015e33c47128016803f027404280a3003e02a4057808d0842139c17d82b708de122c650862f00d223ea057c22713a1029e23484e708420adc237843b01fd007e051801f108a0ec4472401f813a14ec21680550262007c052c0c710d9007e00f88a3123605d411b8bf2803f0bec15783ab0762217444b8237065230140028105003e302c06d8c46814727741d888c4813b10e443c89770a7e0ec44bd409993ba231429f8097876227c2044c13f058e0b52042c53b0a7e27644544083808e14fc02388690262231c021809680eb0e64013406b8086152201bc3c110e1006e3dd80751032006c40a808910261ecc0418487006e201c03585490506003c3ca824f03d6382c408406b8a7e0ed405e4037806e10e440b403790262054293854906f2204421080a500f213e466487dd049e08f413c401b80361fe440c85450109006e40c84f10106151405e83b5100e03b4099806b06f6141c1338d571992006c0fc80368113022404185f48113151c1894083810620641d180bd0762009a041c0830746035405e4083874602f41d38083075e205a041c0890746020a044c7b3047a037a042c3b90179020e1d780bc80f31f643e780758792009a006c4fb090e0034634401d87ca0072024c04900f900ee22f803a80e317240c2406d90da08e44654067886a210a031c4fb082238ea011c0a3004501861bc80ca806300ec018404180ce397c4a040238082228200ec11901a2062a00dc02300c6006c00e82d70a4a025459284d7099e131c157826906a20d6c6a9834b14c6288c160811501ba0264590401d8036018c011809d1aae135c267836304d1006e011806109b2135c26784c700da146c4f4801b003a06fc0f3401b80c2131c267806d0046146c4f4807509b2112c66e81e7068206fc728801b0042029c71a406d80c60184147406388a6112c1d18e1705ca383a011c0610a4a008c1bd83790a91008e011830d04d1008e036844b00c60a2c310826d004638d2031c44b05560b9403180b880db112c188806d074631f41bc8e170c420e12036c061089a0a3a031c3371c290186030806f00e20c3c229844b0a8610c4256406180c202241f0406180c20c3c26b84c7054a0d241d18383098e135c1a4834b099e149406e8085019a032409a80c280c30c3c229844b00c601b403084ac80db018c18784cf08960d7404485f5019a38d2031c30f0a4a0aac0e182e507460bfa030c6211bb6008c71b401b852e0c4400d40078652001a02fc329007e10a202ecc6d0411001618c82bf0009015e23281d68007095c001404b808e0aa44e24047875e011a024c11f04d1011e1e480b6808b122c0e380ae8077115c22780d7005d009e3ca8797008a1eac0138635187e13d431e87ad00761e9c23380831c7612ec31283890f3d00ee3d680450f56009c31a84f5081e00ea022c53f06c9010e1f683eb0161009e1b280270f46334402187a5008a15143d440458f3e0e543cc838d09d61eb46e2800f031e093c12e8d3d0bfe394a021c79f072a1e643d68dc519ce010a01dc5430f51009e2a387a68007000c013401d800603e200dc00300f10026001834101ee085a001c0450096000c17480e700be017403080630d1600243514003803a000c00d812c8007017c00e800301f603d2001c047000601b429f842d074e0552001c0e70d12192c036869701c6011c07a81fd00760114031869f047e03840bf863d19420124695833b020209d406082cd027206340da80031bfe1a52023c0f501c6017400d80a702ba0cec07380e30d121a0411d80e70096011c1b080570d1903d6071813f02860b1c6cd404980920114023842680db006c00e812f00d9038607183990d2501b6022804700da048c07086890d32139434280e3038e06dc349406d81c6017c02e801d008a011c030806300da03ec09f83d50a82048c07a80b707721a8a070c0e10a761a7c3c983c90e9903860718049003a006c022806100c614f437b87850daa04b434f812501c21dd43b58431082e0dbc60040fd88ca34a207ac045008e048c34540f389f60dc2036c049008e142403640e7808a011c65d812281c7195c33f83c90cc503860258049092e342206fc475030e1e52003cd27000e0d1a06cc3cf078e278a069c89d019f227c210889a819b0ca419b836281970d840f283291cb63322063c3b1128d02f60b080b6811f048c01f808e814300645f9803f02d6028205bc8490f4202f44558863047e02dc23381871159030e1438aa2817b14ec45488ad09f614943d0886311320f04446803d10ae01944244017872e005a05bc8ad114e14f43d08863115608fc452846d030e212205ac4c5068901f6175807c812b072404a40b392da21bc1e48966816300141f8408d831a0802039c08d00e602f2057c3f508421832054c5250079004e04380131189029661d8c950801027626384d70691026e1bc8e2c812f08fc09483ba804f072c0134095813a08d2047c08f172205c45d6408f82d605945c740558bb61f8c02a8946810b12641764013810a004a043c08511220f341e0889c810b0f241e689aa8107398425b8c6880ef104c4408631016501ce047802c800b0e940024067824e0a7202bc35506ad01461e4807e8083049c094886a80030004043403f800202c201ec00101f9)) (q (ReplayFast.packedGroup 6 0xbcc07e8044803f00d44518407020602da005c0350016012445f400b804602dc00a803511460e4442e8033009a01b4670801f064a225c19188c909da002c0178417116d002e05b8015006a228c1c8885d006601340368ce10c6a30fc31d85ed0c7a16cc436801f064a225c2878323119213b400580270826271c21e8d50804700d442e802310d900be31d85ed0c7a16cc2878059091e3542011c035004602da00fc0350066013446484fd016e0054451839107ee217428e886d00da007c0174033816e00d445183ab006a00cc20a88b6806700d444b80b7002a21744518391008e00d405b801509da121423388a3072200cc31e85f9094623242848ca100ae0dec02a8131155e018c02f8c0c80c700d46dd824f1a7a22da02bc3d9016d011e05b8015006a2174242846709da13f41848c7f083a0db406580c1116d00d601a804710c100d605b801500ae009c1cf83af108e018c0c38035113d015e0648014806b119c0264023802a21e401a884e802b0274039806f014613ec63380930c8a16d403780a3004602040528625002a07d4042805700fd020604e8041015101ce04e8493014901be04e85450151000624e800080cf12740684039893a00e202ec49d0511002e105800a809b150c005404b88f2002a022c30f001501062a3800a80770e8c04d4013865a02e2005c03b0102002c1cc8045002601044a986350aae30fc02640458016011411f8080808b254c009c013079200ea009c8c50096002c2a288c109ca13ec00988730186316431a84f51c76212a009c04b0086011402c809b002501060058cb113f100ee01d89410016017401e8131102608fc0208aa280bb27740058915018e13b411c889d077a27142a280f3118100ee04389dc805f18ec670400b811a02241e4808a801334d400c813f00ba010c00580090129002e69a832b00f61204039800b005d002602e804300f634d4037805d00860cec09c803f001202b40338175000a05141ec8bf5058a00c2004cd35032a0314240803b0011017669a806f02b9012e02589dd012e2312011c023004d00060008045913a0f1446240018002011416b804301b1011627184f10042017402283c510e10116010846705ea0f14069804480bb21e445188b7072a017462c400185ae000206cc37919ae009c032803f00c1029e45b83c5113501ae02c80a71bce01aa06accd1116d029e03583cb00b101ae21f889680b3222402c806b016d0166444805910f60f0443e40598a8e029c2a28043110a0164013806106f2151c44180a710a6355c10283470c7a17dc44040d18a8a0162035c3af10f9016601e8059113a009c0988041073201ac5594059807a119c013813100b2009c1d780b700860522027c0bf00f2013c3ca40cd876202f2065c19f18d5032611f8026818f25040fb8914818722741ca887281833344206863d0b9a102a05cc1fb01d10246032803c80cf0244033403999a206044dc4001800200e2006c001001901ae000806a8047000401140678002019a04ac001012902be000875a815b000406440ab80020c52029c00100a502a60008cc0814f000444340a580022132051c001118d02860008816813f00044a2409d8002232a04cc0011075024e000886a811b0004461408b8002281a044c00113b50216000885a8107000448c407f800222d2002c2f702ca0012036c00100da217203dc001075101be04580e5025d01a60348a93028e285a034c13d02a6284a032c1310291000629f8000806300c432140518112050a01ac473073600d2022c48701de128a01cc03901b2266402889a68073228403f88ca8043009c4648083113d007e0fb84e90985003603d800d072a027c3fa400d8fce014c2a2854700722064409800d1021005e0838cec8003000401083af0a7a00040108017077a218200bc00100420aa404280010042007c00b8045046e07dc27d8065090e35ac4234045877a2152010c021008a14f44e24045808e0002010c001010a13ec2438017003e01140108237008e244a022c0471279008605b83c901e235aa00fc525007a09a200bc53f070d000600087e30a46021400b809d08d220ac29f8819017a0a8417d80450f29005e29e8098800314fc000400582d22d7a000c0010262015405b894d013a0abc29280a1046e09a401e891c800314f404e801f012600144a9823b004214cc0468953013a073415785250002120c00b89dc8043007c00289530476073404e839d055e00847008c0902522772010c01f000a254c11d809d01260e745c44005803e073404e82af073a024c17d8069000a00842e8813100aa2db2010cb8d184a02b4055806f00420662002c131014e0ca4051809d055e02940028085003e0414054841d093e275c00b859481530ca404e82af000a041400f81cd0442024c29d805508562dba053c01f013a02141ce82fb012601a405380ae8147007c052809d055e0014042839d05f6024c03480a70146104c20e80a919e202ba054c9d7038a1652052c533010a02741ce82fb003e024c03480a7039a0abc29280a50002120c4a7801713a1029604e82fb003e024c5c2823b0149023602a813116d101a604e801f010a01a405182fb01260e74157853b039e073404680ad0ba2090c61840a385f6024c23b839d045a186c2e9859b1c120af44a38443063502360c681cf041e) (q (ReplayFast.packedGroup 5 0xc1c9844b0012117469a8e170c860b42004c04307261a9c1bb80690019001e0008009011e03ac0034009800e00fc000800b001200a2005c007007e000c00580b106c20b8c321400b86f2000a003cced000d00160218003800e00140018017007a001a002c001072601f400582e300160bcc26b84cf00020584134835f000a052419d805080171174229800301ba02f41438aab04d201f41a882d705ce0d745578a93003a0abc002c07b00c9000e00380130002002c0078001024634d40ad800509020cbc19580310005003e00780010246133c26b801101ba01741b48268801f0004005800f0246004406e80d7008a02ea008c001050e29d40b48a92801f012c000815b0246001c0098d3500620014197832b0005001600081231a6a001400c800903a6006a001c2cf000600b2005c07b00a60d3a003c1310002003c00c8d570022001c0058d3500490046003813f1aae003c00c8000801f02bc00380010792003c2018082801f091411b809e8017001c000801907a6355c69a813e800f000405f807903ee002c026800709da08e4008800f0199004640a80f31031003e0058040800f001c000400b8002013c003c0a107920262000c00b0082009c00a8007001e21e41d080d50c6a155c000889700b6228a000c015004e001c007887907421a8400583d106a2000402c85451cb200ac010400f804e007c00a800700160044451839901aa18f4650806b116e0e8c011800e8023007c00583a3004e001c00a88a3116e0e6406a863d19420044011c24f18aa1514464401186f2332405a834709f218fa003c00b003e001c02c806b0002002c2a28015003e001c02c8027078a002c1d1806b00c20de401080110842019c42a8d57048a0f8c1a34011800e029c02c40078016001c008803b00450046013801511360044658823f10c1008e1e0801f002a223c275802300ea00e2011c88f0023002c00383a3003e008c31e8ca118aa093c00740078016010c0088007006e02ca003c00b003e0de4003800b005e0052008c00b003e00540088379000e00be03383728023002c2a2802f0022007c00a802109ca121c23380330c7a17e406784a2806700d400a4011801600542a2802109ca13ec017801f008e222c24382fd05f200cc20c80110d1e1a4400a84e50a3a0d4c01380ab032205cc31d81b503ba01c444d4047802a18a42a680358322009a019c0cf003d00be0058545004213ec00a84e505ae007c24384670782334c31e863b0bf217b4649842100ed008e2a28020803f0104005c035116e00d44518015006a007c45f800b016e069c31e85f9004e0eac1d6889700b200f404880dd00f6) (ReplayFast.packedGroup 0 0x4c40008007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19573 : (runProg 6 (evenMask 217) (s19573,get4 s19573 0) p19573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  intro h47 h64 h78 h91 h95 h96 h106 h109 h114 h128
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19573 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4856 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1299,(R Z5867 u127 127),Z1299,Z1299⟩,⟨Z2581,(R Z7341 u88 88),Z2581,Z2581⟩,Z3778⟩,⟨⟨(R u1 Z186 1),(R (R Z5006 u79 79) u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z1836 4),(R Z6194 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2789 117),(R Z4052 u79 79)⟩,⟨⟨(R Z517 u27 27),(R (R Z5306 u87 87) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z2051,(R (R Z6454 u88 88) u94 94),Z2051,Z2051⟩,(R u57 Z3010 57),Z4478⟩,⟨⟨(R Z781 u32 32),(R Z5695 u114 114),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u106 Z2280 106),(R (R Z6819 u88 88) u94 94),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3427,(R Z4719 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4887 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5990 u94 94),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2677,(R Z7510 u88 88),Z2677,Z2677⟩,Z3830⟩,⟨⟨Z258,(R (R Z5034 u79 79) u109 109),Z258,Z258⟩,⟨(R u53 Z1879 53),(R Z6254 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2878,(R (R Z4117 u79 79) u127 127)⟩,⟨⟨(R u68 Z587 68),(R Z5404 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2082,(R Z6548 u94 94),Z2082,Z2082⟩,(R u57 (R u53 Z3122 53) 57),(R Z4522 u109 109)⟩,⟨⟨(R u91 Z958 91),(R (R Z5742 u114 114) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2368,(R (R Z6934 u80 80) u88 88),Z2368,Z2368⟩,Z3547,(R (R Z4744 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4915 u79 79) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1517,(R Z6054 u88 88),Z1517,Z1517⟩,(R u53 Z2732 53),Z3880⟩,⟨⟨(R u4 Z335 4),(R Z5051 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1961,(R (R Z6310 u80 80) u94 94),Z1961,Z1961⟩,(R u57 Z2928 57),(R Z4190 u87 87)⟩,⟨⟨Z658,(R (R Z5562 u93 93) u109 109),Z658,Z658⟩,⟨(R u106 Z2180 106),Z6646,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u128 Z3307 128),Z4614⟩,⟨⟨Z1023,(R Z5815 u127 127),Z1023,Z1023⟩,⟨(R u47 Z2413 47),(R Z7076 u80 80),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3620,(R (R Z4777 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4971 u79 79) u93 93) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1788,(R Z6130 u94 94),Z1788,Z1788⟩,(R u117 Z2751 117),(R (R Z4018 u78 78) u109 109)⟩,⟨⟨(R u1 Z398 1),Z5163,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z2007,(R Z6362 u94 94),Z2007,Z2007⟩,(R u121 Z2945 121),(R Z4282 u109 109)⟩,⟨⟨Z706,Z5660,Z706,Z706⟩,⟨(R Z2237 u111 111),(R Z6749 u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375,(R Z4679 u114 114)⟩,⟨⟨(R Z1125 u88 88),(R (R Z5836 u109 109) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2467,Z7184,Z2467,Z2467⟩,Z3694,(R (R Z4824 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4869 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1310,(R Z5872 u127 127),Z1310,Z1310⟩,⟨Z2623,(R Z7358 u94 94),Z2623,Z2623⟩,Z3786⟩,⟨⟨(R u65 Z208 65),(R (R Z5011 u79 79) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1851 68),Z6212,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2809 53),(R (R Z4068 u79 79) u93 93)⟩,⟨⟨(R u4 Z548 4),(R (R Z5332 u93 93) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2055,(R Z6474 u88 88),Z2055,Z2055⟩,(R u121 (R u91 Z3029 91) 121),(R Z4492 u114 114)⟩,⟨⟨(R u1 Z814 1),(R Z5701 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u47 Z2310 47),(R Z6844 u94 94),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3471,(R Z4726 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z4891 u78 78) u114 114),Z35,Z35⟩,⟨(R Z1420 u32 32),Z6006,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2697,(R (R Z7648 u88 88) u94 94),Z2697,Z2697⟩,Z3859⟩,⟨⟨(R Z276 u78 78),(R Z5039 u79 79),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u117 Z1907 117),Z6270,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2897,(R Z4122 u87 87)⟩,⟨⟨Z609,Z5409,Z609,Z609⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6556 u94 94),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3179 u64 64),Z4538⟩,⟨⟨(R u4 Z976 4),(R Z5789 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6966,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3568,(R (R Z4748 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4930 u79 79) u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1526 u32 32),Z6074,(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R u117 Z2738 117),Z3884⟩,⟨⟨(R u4 Z345 4),(R (R Z5055 u79 79) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1968,(R Z6322 u80 80),Z1968,Z1968⟩,(R u121 Z2932 121),(R Z4218 u87 87)⟩,⟨⟨Z662,(R Z5569 u93 93),Z662,Z662⟩,⟨(R u106 Z2185 106),Z6660,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u128 (R Z3311 u127 127) 128),(R Z4634 u109 109)⟩,⟨⟨(R u117 Z1056 117),(R Z5821 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z2417 47),(R Z7085 u94 94),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3641,(R (R (R Z4783 u78 78) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4976 u79 79) u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1813,Z6146,Z1813,Z1813⟩,(R u53 Z2756 53),(R (R Z4026 u78 78) u114 114)⟩,⟨⟨Z436,(R (R Z5182 u114 114) u127 127),Z436,Z436⟩,⟨(R Z2025 u111 111),Z6382,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2950 57),Z4306⟩,⟨⟨(R u47 Z712 47),Z5673,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z2241 u111 111),(R Z6769 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3382,(R Z4686 u114 114)⟩,⟨⟨Z1135,(R Z5840 u114 114),Z1135,Z1135⟩,⟨Z2491,(R Z7250 u94 94),Z2491,Z2491⟩,Z3729,(R Z4842 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5966,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2665,(R (R (R Z7424 u80 80) u88 88) u94 94),Z2665,Z2665⟩,Z3801⟩,⟨⟨Z228,(R Z5025 u79 79),Z228,Z228⟩,⟨(R u68 Z1859 68),(R Z6234 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2820 53),(R (R Z4091 u79 79) u109 109)⟩,⟨⟨(R u4 Z557 4),Z5388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2060,(R Z6502 u92 92),Z2060,Z2060⟩,Z3052,Z4502⟩,⟨⟨Z885,(R Z5707 u127 127),Z885,Z885⟩,⟨Z2351,(R Z6886 u80 80),Z2351,Z2351⟩,Z3491,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4897 u78 78) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1472,Z6030,Z1472,Z1472⟩,⟨(R Z2716 u114 114),(R Z7757 u94 94),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3866⟩,⟨⟨Z302,(R (R Z5043 u79 79) u114 114),Z302,Z302⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,(R u57 Z2916 57),Z4146⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z5415,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u121 Z2125 121),Z6608,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3183,Z4594⟩,⟨⟨(R u4 Z984 4),(R (R Z5795 u109 109) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u47 Z2405 47),(R Z7057 u92 92),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3586,(R (R Z4754 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4938 u79 79) u93 93),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1718,Z6094,Z1718,Z1718⟩,(R u117 Z2742 117),(R Z3950 u114 114)⟩,⟨⟨(R u4 Z352 4),Z5079,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1974,(R Z6330 u80 80),Z1974,Z1974⟩,(R u121 Z2936 121),(R Z4242 u87 87)⟩,⟨⟨Z666,(R (R Z5580 u93 93) u127 127),Z666,Z666⟩,⟨Z2189,Z6694,Z2189,Z2189⟩,Z3351,(R Z4650 u114 114)⟩,⟨⟨Z1088,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1088,Z1088⟩,⟨Z2454,(R Z7123 u92 92),Z2454,Z2454⟩,Z3647,(R (R Z4793 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4994 u79 79) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,(R u53 Z2760 53),(R Z4035 u78 78)⟩,⟨⟨(R Z464 u42 42),(R Z5189 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z2029 u111 111),(R Z6410 u94 94),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 (R u106 Z2975 106) 121),(R (R Z4398 u93 93) u114 114)⟩,⟨⟨(R u47 Z720 47),(R Z5683 u109 109),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R Z2263 u42 42),(R (R Z6781 u80 80) u88 88),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3412,Z4697⟩,⟨⟨(R Z1207 u32 32),(R Z5849 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R Z7296 u80 80) u92 92),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3735,(R Z4846 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4882 u78 78) u109 109) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5974,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2669,(R (R Z7448 u80 80) u94 94),Z2669,Z2669⟩,Z3826⟩,⟨⟨Z251,(R (R Z5029 u79 79) u109 109),Z251,Z251⟩,⟨(R u68 Z1864 68),(R Z6246 u88 88),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2835 117),(R Z4112 u79 79)⟩,⟨⟨(R u4 Z564 4),(R Z5395 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2077,(R Z6518 u92 92),Z2077,Z2077⟩,(R u128 Z3095 128),(R Z4510 u127 127)⟩,⟨⟨(R Z913 u114 114),(R Z5730 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2358,Z6913,Z2358,Z2358⟩,Z3527,(R (R Z4739 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4902 u78 78) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1507,(R Z6042 u80 80),Z1507,Z1507⟩,(R u53 Z2725 53),Z3875⟩,⟨⟨(R Z329 u79 79),(R Z5047 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1942,(R Z6298 u80 80),Z1942,Z1942⟩,(R u57 Z2921 57),Z4175⟩,⟨⟨Z654,(R Z5556 u93 93),Z654,Z654⟩,⟨(R u106 Z2174 106),Z6630,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u128 Z3301 128),Z4604⟩,⟨⟨(R u4 Z990 4),(R Z5803 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z2409 47),Z7066,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3596,(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4948 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u106 Z1749 106),(R Z6112 u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u117 Z2747 117),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u68 Z373 68),(R Z5108 u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u47 Z1982 47),(R Z6342 u80 80),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2941 121),(R Z4258 u93 93)⟩,⟨⟨Z670,(R Z5655 u109 109),Z670,Z670⟩,⟨Z2198,Z6732,Z2198,Z2198⟩,Z3357,(R Z4670 u127 127)⟩,⟨⟨Z1100,(R Z5832 u109 109),Z1100,Z1100⟩,⟨(R u47 Z2459 47),(R Z7135 u94 94),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3689,(R (R Z4798 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5001 u79 79) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z1828 4),(R Z6176 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2782 117),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u106 Z482 106),(R (R Z5207 u87 87) u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z2042,Z6430,Z2042,Z2042⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z771,Z5691,Z771,Z771⟩,⟨(R u106 Z2269 106),(R Z6788 u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3418,(R Z4707 u127 127)⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5859 u114 114) u127 127),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7303 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756,(R (R Z4851 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4857 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1300,(R Z5868 u127 127),Z1300,Z1300⟩,⟨Z2582,(R (R Z7343 u92 92) u94 94),Z2582,Z2582⟩,Z3780⟩,⟨⟨(R u65 Z202 65),(R Z5008 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z1837 4),Z6202,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2806,(R (R Z4054 u79 79) u87 87)⟩,⟨⟨(R u91 Z529 91),(R (R Z5309 u87 87) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z2052,(R Z6462 u88 88),Z2052,Z2052⟩,(R u57 Z3011 57),(R Z4482 u109 109)⟩,⟨⟨(R Z782 u32 32),(R (R Z5697 u114 114) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z6829 u92 92) u94 94),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3456,Z4722⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4888 u78 78) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5992 u94 94),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2680,(R Z7525 u94 94),Z2680,Z2680⟩,Z3837⟩,⟨⟨Z264,(R (R (R Z5035 u79 79) u109 109) u127 127),Z264,Z264⟩,⟨(R u53 Z1885 53),(R Z6256 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R Z2880 u64 64),(R (R Z4118 u79 79) u127 127)⟩,⟨⟨Z599,(R Z5405 u114 114),Z599,Z599⟩,⟨Z2083,(R Z6550 u94 94),Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57),Z4526⟩,⟨⟨(R Z966 u87 87),(R Z5746 u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u106 Z2385 106),(R (R Z6936 u80 80) u94 94),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3548,(R (R (R Z4745 u78 78) u79 79) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4919 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1518,(R Z6058 u92 92),Z1518,Z1518⟩,(R u53 Z2735 53),Z3881⟩,⟨⟨(R u4 Z339 4),(R Z5052 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1963,(R (R Z6312 u80 80) u94 94),Z1963,Z1963⟩,(R u57 Z2929 57),(R (R Z4198 u87 87) u93 93)⟩,⟨⟨Z659,(R (R Z5563 u93 93) u109 109),Z659,Z659⟩,⟨(R u106 Z2182 106),Z6654,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u128 (R u96 Z3308 96) 128),(R Z4618 u127 127)⟩,⟨⟨(R u53 Z1027 53),(R Z5816 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u47 Z2414 47),(R Z7077 u80 80),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3632,(R (R (R Z4778 u78 78) u87 87) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4972 u79 79) u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1789,(R Z6132 u94 94),Z1789,Z1789⟩,(R u117 Z2752 117),(R (R Z4020 u78 78) u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R Z5166 u109 109) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z2010,Z6370,Z2010,Z2010⟩,Z2946,(R Z4290 u114 114)⟩,⟨⟨Z707,Z5661,Z707,Z707⟩,⟨(R Z2238 u111 111),(R Z6764 u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3376,(R Z4681 u114 114)⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z5837 u109 109) u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2469,(R (R Z7190 u80 80) u88 88),Z2469,Z2469⟩,Z3696,(R (R (R Z4825 u78 78) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4870 u78 78) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1313,Z5954,Z1313,Z1313⟩,⟨Z2634,(R Z7360 u94 94),Z2634,Z2634⟩,Z3787⟩,⟨⟨(R u65 Z212 65),(R (R Z5021 u79 79) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1853 68),Z6214,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2810 53),(R Z4080 u79 79)⟩,⟨⟨(R u4 Z551 4),(R Z5337 u93 93),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2056,(R Z6478 u88 88),Z2056,Z2056⟩,(R u121 Z3039 121),Z4494⟩,⟨⟨(R u65 Z840 65),(R Z5704 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2320,(R Z6846 u94 94),Z2320,Z2320⟩,Z3472,(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4893 u78 78) u114 114) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1469 u31 31),Z6010,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2713 u114 114),(R (R Z7693 u92 92) u94 94),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3860⟩,⟨⟨(R Z279 u78 78),(R Z5040 u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u117 Z1909 117),Z6272,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u128 Z2902 128),Z4126⟩,⟨⟨Z615,(R Z5411 u127 127),Z615,Z615⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6562 u94 94),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3180 u64 64),Z4542⟩,⟨⟨(R u4 Z978 4),(R Z5792 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u47 Z2402 47),(R Z6997 u94 94),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3582,(R (R Z4749 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4933 u79 79) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2739 117),(R Z3898 u79 79)⟩,⟨⟨(R u4 Z346 4),(R (R Z5056 u79 79) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1971,(R Z6324 u80 80),Z1971,Z1971⟩,(R u121 Z2933 121),(R (R Z4222 u87 87) u109 109)⟩,⟨⟨Z663,(R Z5570 u93 93),Z663,Z663⟩,⟨(R u106 Z2186 106),Z6666,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3321,(R Z4638 u109 109)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5822 u109 109) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u47 Z2418 47),Z7093,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3642,(R (R Z4785 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4977 u79 79) u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,(R u53 Z2757 53),(R (R Z4027 u78 78) u114 114)⟩,⟨⟨Z440,Z5183,Z440,Z440⟩,⟨Z2026,Z6386,Z2026,Z2026⟩,(R u57 Z2951 57),(R Z4310 u127 127)⟩,⟨⟨(R u47 Z714 47),Z5676,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z2242,Z6774,Z2242,Z2242⟩,Z3384,(R Z4688 u114 114)⟩,⟨⟨Z1186,(R (R Z5842 u114 114) u127 127),Z1186,Z1186⟩,⟨(R u128 Z2492 128),(R Z7252 u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3730,(R (R Z4843 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4879 u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1338 u92 92),Z5968,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2666,(R (R (R Z7434 u80 80) u92 92) u94 94),Z2666,Z2666⟩,Z3806⟩,⟨⟨Z248,(R Z5026 u79 79),Z248,Z248⟩,⟨(R u68 Z1860 68),(R Z6236 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2821 53),(R (R Z4092 u79 79) u109 109)⟩,⟨⟨(R u4 Z560 4),(R Z5390 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2062,(R Z6506 u92 92),Z2062,Z2062⟩,Z3072,Z4504⟩,⟨⟨Z890,Z5718,Z890,Z890⟩,⟨Z2352,(R Z6891 u94 94),Z2352,Z2352⟩,Z3495,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4898 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1473 u31 31),Z6034,(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2717,Z3868⟩,⟨⟨Z303,(R (R Z5044 u79 79) u114 114),Z303,Z303⟩,⟨Z1935,Z6280,Z1935,Z1935⟩,(R u57 Z2917 57),(R Z4158 u109 109)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z5416 u127 127),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u106 Z2167 106),Z6610,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u128 Z3198 128),Z4596⟩,⟨⟨(R u4 Z986 4),(R Z5796 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u47 Z2406 47),(R Z7058 u94 94),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3589,(R (R Z4760 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4941 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1724,Z6102,Z1724,Z1724⟩,(R u117 Z2743 117),Z3954⟩,⟨⟨(R u4 Z353 4),(R Z5082 u114 114),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1975,(R Z6332 u80 80),Z1975,Z1975⟩,(R u121 Z2937 121),(R Z4246 u87 87)⟩,⟨⟨Z667,(R (R Z5583 u93 93) u127 127),Z667,Z667⟩,⟨(R u47 Z2190 47),(R Z6716 u80 80),(R u47 Z2190 47),(R u47 Z2190 47)⟩,Z3352,(R Z4652 u114 114)⟩,⟨⟨Z1090,(R Z5828 u109 109),Z1090,Z1090⟩,⟨(R u47 Z2455 47),(R Z7131 u94 94),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3672,(R Z4794 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4998 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z1822 4),Z6170,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2761 53),(R Z4038 u78 78)⟩,⟨⟨(R Z466 u42 42),(R Z5191 u127 127),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,(R u121 Z2976 121),(R Z4406 u93 93)⟩,⟨⟨(R u47 Z723 47),(R Z5684 u109 109),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z2264 u42 42),(R (R Z6782 u80 80) u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3413,Z4699⟩,⟨⟨(R Z1208 u32 32),(R Z5851 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2507,(R (R Z7297 u80 80) u94 94),Z2507,Z2507⟩,Z3737,(R Z4847 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4883 u78 78) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u95 (R u91 Z1384 91) 95),Z5978,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2670,(R (R Z7449 u80 80) u94 94),Z2670,Z2670⟩,Z3827⟩,⟨⟨Z253,(R (R (R Z5030 u79 79) u109 109) u114 114),Z253,Z253⟩,⟨Z1865,(R Z6248 u88 88),Z1865,Z1865⟩,(R u117 Z2844 117),(R Z4113 u79 79)⟩,⟨⟨(R u4 Z566 4),(R (R Z5396 u109 109) u127 127),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2078,(R Z6526 u92 92),Z2078,Z2078⟩,(R Z3102 u92 92),(R Z4511 u127 127)⟩,⟨⟨(R Z914 u114 114),(R (R Z5731 u109 109) u127 127),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2362,(R Z6917 u80 80),Z2362,Z2362⟩,Z3528,(R (R Z4740 u78 78) u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z4903 u78 78) u127 127),Z88,Z88⟩,⟨Z1508,(R Z6044 u80 80),Z1508,Z1508⟩,(R u53 Z2728 53),Z3876⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z5048 u79 79),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1945,(R (R Z6302 u80 80) u88 88),Z1945,Z1945⟩,(R u57 Z2922 57),Z4178⟩,⟨⟨Z655,(R (R Z5558 u93 93) u127 127),Z655,Z655⟩,⟨(R u106 Z2175 106),Z6632,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u128 (R u96 Z3303 96) 128),Z4606⟩,⟨⟨(R u68 Z999 68),(R (R Z5806 u114 114) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z2410 47),(R (R Z7070 u80 80) u88 88),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3599,(R (R Z4767 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4950 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1761 u114 114),Z6114,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u117 Z2748 117),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨Z387,(R Z5113 u93 93),Z387,Z387⟩,⟨Z1984,Z6350,Z1984,Z1984⟩,(R u121 Z2942 121),Z4266⟩,⟨⟨Z671,(R Z5657 u114 114),Z671,Z671⟩,⟨(R u47 Z2207 47),(R Z6733 u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3359,(R Z4671 u127 127)⟩,⟨⟨Z1101,(R Z5833 u109 109),Z1101,Z1101⟩,⟨(R u47 Z2461 47),(R Z7173 u80 80),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3690,(R (R Z4815 u78 78) u93 93)⟩⟩,⟨⟨⟨Z175,(R Z5003 u79 79),Z175,Z175⟩,⟨(R u4 Z1831 4),Z6178,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2783 117),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R Z487 u78 78),(R (R Z5284 u87 87) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z2044,Z6434,Z2044,Z2044⟩,(R u57 Z3000 57),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z773,(R Z5692 u127 127),Z773,Z773⟩,⟨(R u106 Z2271 106),(R Z6789 u80 80),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3420,Z4714⟩,⟨⟨(R u121 Z1271 121),(R (R Z5861 u114 114) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7305 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762,(R Z4852 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4858 u78 78) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1302,(R Z5870 u127 127),Z1302,Z1302⟩,⟨Z2585,(R Z7356 u94 94),Z2585,Z2585⟩,Z3782⟩,⟨⟨(R u65 Z206 65),(R Z5009 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z1838 4),Z6206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2807 53),(R (R Z4056 u79 79) u87 87)⟩,⟨⟨(R u91 Z535 91),(R (R Z5312 u87 87) u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z2053,(R Z6466 u88 88),Z2053,Z2053⟩,(R u121 Z3027 121),Z4486⟩,⟨⟨(R Z783 u32 32),Z5698,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2293,(R Z6842 u94 94),Z2293,Z2293⟩,Z3469,Z4724⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4889 u78 78) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1418 u27 27),Z5998,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2681,Z7553,Z2681,Z2681⟩,Z3854⟩,⟨⟨Z270,(R (R Z5036 u79 79) u114 114),Z270,Z270⟩,⟨(R u117 Z1900 117),Z6262,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2881 u64 64),(R (R Z4119 u79 79) u127 127)⟩,⟨⟨Z602,(R (R Z5407 u114 114) u127 127),Z602,Z602⟩,⟨(R u57 Z2095 57),(R Z6552 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3136 117) 121),Z4528⟩,⟨⟨Z970,(R Z5751 u127 127),Z970,Z970⟩,⟨(R u106 Z2386 106),(R Z6940 u80 80),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3550,(R (R Z4746 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4920 u79 79) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1519,(R Z6062 u94 94),Z1519,Z1519⟩,(R u53 Z2736 53),Z3882⟩,⟨⟨(R u4 Z340 4),(R (R Z5053 u79 79) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1964,(R Z6318 u80 80),Z1964,Z1964⟩,(R u121 Z2930 121),(R Z4206 u87 87)⟩,⟨⟨Z660,(R (R Z5564 u93 93) u109 109),Z660,Z660⟩,⟨(R u106 Z2183 106),Z6656,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u128 (R u96 Z3309 96) 128),(R Z4622 u109 109)⟩,⟨⟨(R u53 Z1032 53),(R Z5819 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u47 Z2415 47),(R Z7078 u80 80),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3633,(R (R Z4779 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4974 u79 79) u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1796,Z6138,Z1796,Z1796⟩,(R u53 Z2754 53),(R Z4023 u78 78)⟩,⟨⟨(R u65 Z418 65),(R (R Z5171 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z2013,Z6374,Z2013,Z2013⟩,(R u57 Z2947 57),Z4298⟩,⟨⟨(R u47 Z709 47),(R Z5662 u127 127),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z2239,(R Z6767 u88 88),Z2239,Z2239⟩,Z3378,(R Z4682 u114 114)⟩,⟨⟨(R Z1127 u94 94),(R Z5838 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2472,(R (R Z7192 u80 80) u94 94),Z2472,Z2472⟩,Z3725,(R Z4840 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4875 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1335 u92 92) u94 94),Z5958,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2635,Z7388,Z2635,Z2635⟩,Z3789⟩,⟨⟨(R u65 Z213 65),(R Z5022 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1854 68),Z6218,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2817 53),(R Z4088 u79 79)⟩,⟨⟨(R u4 Z554 4),(R Z5338 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z2058,(R Z6486 u88 88),Z2058,Z2058⟩,(R u121 (R u91 Z3040 91) 121),Z4496⟩,⟨⟨Z864,Z5705,Z864,Z864⟩,⟨Z2348,Z6870,Z2348,Z2348⟩,Z3475,(R Z4729 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4894 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1470 u31 31),Z6014,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2714 u114 114),(R Z7742 u94 94),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3861⟩,⟨⟨(R Z280 u78 78),(R (R Z5041 u79 79) u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u117 Z1913 117),Z6274,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R Z2908 u88 88),Z4127⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z5412,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6602,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3181 u64 64),(R Z4550 u127 127)⟩,⟨⟨(R u4 Z980 4),(R Z5793 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u47 Z2403 47),(R Z7053 u80 80),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3583,(R (R (R Z4750 u78 78) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4935 u79 79) u87 87),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2740 117),(R Z3907 u87 87)⟩,⟨⟨(R u4 Z347 4),(R (R Z5072 u87 87) u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1972,(R Z6326 u80 80),Z1972,Z1972⟩,(R u121 Z2934 121),(R (R Z4230 u87 87) u114 114)⟩,⟨⟨Z664,(R (R Z5571 u93 93) u127 127),Z664,Z664⟩,⟨(R u106 Z2187 106),Z6674,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3331,(R Z4644 u109 109)⟩,⟨⟨Z1076,(R (R Z5824 u109 109) u114 114),Z1076,Z1076⟩,⟨(R u47 Z2420 47),(R (R Z7108 u88 88) u94 94),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3644,(R Z4788 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4978 u79 79) u93 93) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,(R u53 Z2758 53),(R Z4031 u78 78)⟩,⟨⟨Z461,Z5184,Z461,Z461⟩,⟨(R Z2027 u111 111),Z6394,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 Z2953 57),(R Z4374 u93 93)⟩,⟨⟨Z716,(R Z5679 u127 127),Z716,Z716⟩,⟨Z2248,Z6775,Z2248,Z2248⟩,Z3385,(R (R Z4690 u114 114) u127 127)⟩,⟨⟨(R Z1203 u32 32),Z5843,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u128 Z2494 128),(R Z7253 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3732,(R Z4844 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4880 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1339 u94 94),(R Z5970 u80 80),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2667,(R (R Z7439 u80 80) u92 92),Z2667,Z2667⟩,Z3809⟩,⟨⟨Z249,(R Z5027 u79 79),Z249,Z249⟩,⟨(R u68 Z1862 68),Z6238,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2822 53),(R (R Z4100 u79 79) u114 114)⟩,⟨⟨(R u4 Z561 4),(R Z5393 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2066,(R Z6510 u92 92),Z2066,Z2066⟩,(R Z3073 u64 64),Z4506⟩,⟨⟨Z895,(R Z5725 u109 109),Z895,Z895⟩,⟨Z2356,Z6901,Z2356,Z2356⟩,Z3501,(R (R (R Z4734 u78 78) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4900 u78 78) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1505,Z6038,Z1505,Z1505⟩,(R Z2718 u114 114),Z3873⟩,⟨⟨Z304,(R (R Z5045 u79 79) u114 114),Z304,Z304⟩,⟨Z1937,Z6286,Z1937,Z1937⟩,(R u57 Z2918 57),(R Z4166 u114 114)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5417 u127 127),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u106 Z2171 106),Z6614,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3209 u94 94),(R Z4600 u114 114)⟩,⟨⟨(R u4 Z987 4),Z5800,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u47 Z2407 47),Z7062,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3591,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4944 u79 79) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1734 u42 42),Z6106,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u117 Z2744 117),Z3958⟩,⟨⟨(R u68 Z361 68),Z5086,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1976,(R Z6334 u80 80),Z1976,Z1976⟩,(R u121 Z2939 121),(R Z4248 u87 87)⟩,⟨⟨Z668,(R (R Z5585 u93 93) u127 127),Z668,Z668⟩,⟨(R u47 Z2194 47),(R Z6719 u88 88),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3353,Z4658⟩,⟨⟨Z1093,(R Z5830 u109 109),Z1093,Z1093⟩,⟨(R u47 Z2456 47),(R Z7132 u94 94),(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3675,(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4999 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z1825 4),Z6172,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2762 53),(R Z4039 u78 78)⟩,⟨⟨Z469,(R Z5192 u127 127),Z469,Z469⟩,⟨Z2033,Z6422,Z2033,Z2033⟩,(R u121 (R u106 Z2978 106) 121),(R Z4414 u93 93)⟩,⟨⟨Z762,(R Z5685 u109 109),Z762,Z762⟩,⟨(R Z2265 u42 42),(R (R Z6783 u80 80) u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3415,Z4704⟩,⟨⟨Z1235,(R Z5852 u127 127),Z1235,Z1235⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7301 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3738,(R (R Z4848 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4884 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5982 u88 88),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2671,(R (R Z7451 u80 80) u94 94),Z2671,Z2671⟩,Z3828⟩,⟨⟨Z254,(R (R Z5032 u79 79) u109 109),Z254,Z254⟩,⟨Z1871,(R Z6250 u92 92),Z1871,Z1871⟩,Z2859,(R Z4115 u79 79)⟩,⟨⟨(R u68 Z574 68),(R Z5402 u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2080,(R Z6538 u94 94),Z2080,Z2080⟩,(R u57 (R u53 Z3110 53) 57),Z4518⟩,⟨⟨(R Z915 u114 114),(R Z5737 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2363,(R Z6922 u94 94),Z2363,Z2363⟩,Z3531,(R (R Z4742 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4907 u79 79) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1509,Z6046,Z1509,Z1509⟩,(R u53 Z2729 53),Z3877⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z5049 u79 79),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1948,(R (R Z6304 u80 80) u88 88),Z1948,Z1948⟩,(R u57 Z2926 57),Z4182⟩,⟨⟨Z656,(R (R Z5559 u93 93) u109 109),Z656,Z656⟩,⟨(R u106 Z2177 106),Z6634,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u128 (R u96 Z3305 96) 128),Z4610⟩,⟨⟨(R u68 Z1006 68),(R Z5810 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z2411 47),(R (R Z7071 u80 80) u92 92),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3601,(R (R Z4768 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4951 u79 79) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1765,(R Z6122 u88 88),Z1765,Z1765⟩,(R u117 Z2749 117),(R Z3987 u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R Z5114 u93 93) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u47 Z1986 47),(R Z6354 u88 88),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2943 121),Z4270⟩,⟨⟨Z672,Z5658,Z672,Z672⟩,⟨Z2224,(R Z6738 u94 94),Z2224,Z2224⟩,Z3372,(R Z4676 u114 114)⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R (R Z5834 u109 109) u127 127),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u47 Z2463 47),(R Z7176 u88 88),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3691,(R (R (R Z4818 u78 78) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5004 u79 79) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z1833 4),(R Z6186 u88 88),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2787 117),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R Z514 u27 27),(R (R (R Z5291 u87 87) u109 109) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z2046,Z6442,Z2046,Z2046⟩,(R u57 Z3001 57),Z4470⟩,⟨⟨(R Z779 u32 32),(R Z5693 u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2278,(R Z6796 u94 94),Z2278,Z2278⟩,Z3422,(R Z4717 u127 127)⟩,⟨⟨Z1288,(R (R Z5862 u114 114) u127 127),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763,(R (R Z4853 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4868 u78 78) u109 109),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1305,(R Z5871 u127 127),Z1305,Z1305⟩,⟨Z2613,(R Z7357 u94 94),Z2613,Z2613⟩,Z3784⟩,⟨⟨(R u65 Z207 65),(R Z5010 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1848 68),Z6210,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2808 53),(R (R Z4066 u79 79) u93 93)⟩,⟨⟨(R Z541 u79 79),(R Z5329 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z2054,(R Z6470 u88 88),Z2054,Z2054⟩,(R u121 Z3028 121),(R Z4490 u114 114)⟩,⟨⟨(R Z784 u32 32),Z5699,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u47 Z2299 47),(R Z6843 u94 94),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3470,(R Z4725 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4890 u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6002,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2691,(R Z7593 u94 94),Z2691,Z2691⟩,Z3858⟩,⟨⟨(R Z275 u78 78),(R Z5038 u79 79),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u117 Z1903 117),Z6266,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2885 u64 64),(R (R Z4120 u79 79) u127 127)⟩,⟨⟨Z603,Z5408,Z603,Z603⟩,⟨(R u57 Z2100 57),(R Z6554 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3158,(R Z4530 u114 114)⟩,⟨⟨(R u4 Z973 4),(R Z5752 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2391 106),(R Z6942 u80 80),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3566,(R (R Z4747 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4929 u79 79) u87 87) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1520,Z6070,Z1520,Z1520⟩,(R u117 Z2737 117),Z3883⟩,⟨⟨(R u4 Z341 4),(R Z5054 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1965,(R Z6320 u80 80),Z1965,Z1965⟩,(R u121 Z2931 121),(R Z4210 u87 87)⟩,⟨⟨Z661,(R (R (R Z5565 u93 93) u109 109) u127 127),Z661,Z661⟩,⟨(R u106 Z2184 106),Z6658,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u128 (R u96 Z3310 96) 128),(R (R Z4626 u109 109) u114 114)⟩,⟨⟨(R u53 Z1038 53),(R Z5820 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u47 Z2416 47),(R Z7080 u80 80),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3635,(R (R Z4780 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4975 u79 79) u93 93),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1808,Z6142,Z1808,Z1808⟩,(R u53 Z2755 53),(R Z4024 u78 78)⟩,⟨⟨(R u65 Z424 65),Z5176,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z2024 u111 111),Z6378,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2948 57),Z4302⟩,⟨⟨Z710,(R Z5672 u109 109),Z710,Z710⟩,⟨(R Z2240 u111 111),(R Z6768 u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3380,(R Z4683 u114 114)⟩,⟨⟨(R (R Z1128 u88 88) u94 94),(R Z5839 u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2480 u64 64),(R Z7198 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3727,(R (R Z4841 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4876 u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5962,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2660,(R (R Z7412 u80 80) u92 92),Z2660,Z2660⟩,Z3799⟩,⟨⟨(R u65 Z214 65),(R (R Z5023 u79 79) u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1857 68),Z6226,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2818 53),(R (R Z4089 u79 79) u109 109)⟩,⟨⟨(R u4 Z555 4),(R (R Z5339 u93 93) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2059,(R (R Z6494 u92 92) u94 94),Z2059,Z2059⟩,(R u121 (R u91 Z3041 91) 121),Z4498⟩,⟨⟨Z882,(R Z5706 u127 127),Z882,Z882⟩,⟨Z2350,Z6885,Z2350,Z2350⟩,Z3489,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4895 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1471 u31 31),Z6022,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2715 u114 114),(R Z7749 u94 94),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3862⟩,⟨⟨Z281,(R (R Z5042 u79 79) u114 114),Z281,Z281⟩,⟨Z1924,Z6276,Z1924,Z1924⟩,(R u57 Z2914 57),(R Z4134 u93 93)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5414 u127 127),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u121 Z2123 121),Z6606,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3182 u64 64),(R Z4590 u109 109)⟩,⟨⟨(R u4 Z982 4),(R Z5794 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u47 Z2404 47),(R Z7056 u88 88),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3585,(R Z4752 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4936 u79 79) u87 87) u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,(R u117 Z2741 117),Z3930⟩,⟨⟨(R u4 Z351 4),(R Z5074 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1973,(R Z6328 u80 80),Z1973,Z1973⟩,(R u121 Z2935 121),(R Z4238 u87 87)⟩,⟨⟨Z665,(R (R (R Z5576 u93 93) u114 114) u127 127),Z665,Z665⟩,⟨(R u106 Z2188 106),Z6682,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3337,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z1087,(R (R Z5826 u109 109) u114 114),Z1087,Z1087⟩,⟨(R u47 Z2421 47),(R (R Z7118 u92 92) u94 94),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3645,(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4993 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1817,Z6154,Z1817,Z1817⟩,(R u53 Z2759 53),(R Z4034 u78 78)⟩,⟨⟨(R Z462 u42 42),(R Z5186 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z2028 u111 111),(R Z6402 u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 Z2955 57),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u47 Z718 47),(R Z5680 u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z2261,Z6777,Z2261,Z2261⟩,Z3390,Z4695⟩,⟨⟨Z1205,(R Z5846 u127 127),Z1205,Z1205⟩,⟨(R u128 Z2497 128),(R (R Z7295 u80 80) u88 88),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3733,(R Z4845 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4881 u78 78) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5972 u80 80),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2668,(R (R Z7447 u80 80) u94 94),Z2668,Z2668⟩,Z3823⟩,⟨⟨Z250,(R (R Z5028 u79 79) u127 127),Z250,Z250⟩,⟨(R u68 Z1863 68),Z6244,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2833 117),(R Z4108 u79 79)⟩,⟨⟨(R u4 Z563 4),(R Z5394 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2070,(R Z6514 u92 92),Z2070,Z2070⟩,(R Z3074 u64 64),(R Z4509 u127 127)⟩,⟨⟨Z901,(R Z5728 u109 109),Z901,Z901⟩,⟨Z2357,(R Z6902 u80 80),Z2357,Z2357⟩,Z3503,(R (R (R Z4737 u78 78) u79 79) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4901 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1506,Z6040,Z1506,Z1506⟩,(R u53 Z2721 53),Z3874⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z5046 u79 79) u114 114) u127 127),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1939,(R Z6294 u80 80),Z1939,Z1939⟩,(R u57 Z2920 57),Z4174⟩,⟨⟨Z653,(R (R Z5534 u93 93) u109 109),Z653,Z653⟩,⟨(R u106 Z2173 106),Z6622,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3233 u31 31) u64 64),Z4602⟩,⟨⟨(R u4 Z989 4),(R Z5801 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z2408 47),Z7064,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3594,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4945 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u106 Z1743 106),(R Z6110 u80 80),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u117 Z2745 117),(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u68 Z367 68),(R Z5087 u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1977,(R Z6336 u80 80),Z1977,Z1977⟩,(R u121 Z2940 121),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨Z669,(R (R Z5586 u93 93) u127 127),Z669,Z669⟩,⟨(R u47 Z2196 47),Z6725,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3355,Z4666⟩,⟨⟨Z1098,(R (R Z5831 u109 109) u127 127),Z1098,Z1098⟩,⟨(R u47 Z2458 47),(R Z7133 u94 94),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3677,(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5000 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z1827 4),(R Z6174 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2763 53),(R Z4042 u78 78)⟩,⟨⟨(R u106 Z476 106),(R Z5205 u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z2038,Z6426,Z2038,Z2038⟩,(R u121 Z2979 121),(R Z4416 u93 93)⟩,⟨⟨Z767,(R (R Z5686 u109 109) u127 127),Z767,Z767⟩,⟨(R Z2268 u42 42),(R Z6787 u80 80),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3417,(R Z4705 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5856 u114 114) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7302 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3741,(R Z4850 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4886 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5986 u92 92),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2675,(R (R Z7502 u88 88) u94 94),Z2675,Z2675⟩,Z3829⟩,⟨⟨Z257,(R (R Z5033 u79 79) u109 109),Z257,Z257⟩,⟨(R u53 Z1874 53),(R Z6252 u92 92),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2866,(R Z4116 u79 79)⟩,⟨⟨(R u68 Z581 68),(R Z5403 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2081,(R Z6546 u94 94),Z2081,Z2081⟩,(R u57 (R u53 Z3116 53) 57),Z4520⟩,⟨⟨(R Z938 u27 27),(R Z5739 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2364,Z6930,Z2364,Z2364⟩,Z3546,(R (R (R Z4743 u78 78) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4912 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1510,Z6050,Z1510,Z1510⟩,(R u53 Z2731 53),Z3878⟩,⟨⟨Z334,(R (R Z5050 u79 79) u127 127),Z334,Z334⟩,⟨Z1949,(R (R Z6306 u80 80) u92 92),Z1949,Z1949⟩,(R u57 Z2927 57),(R Z4186 u127 127)⟩,⟨⟨Z657,(R (R Z5561 u93 93) u109 109),Z657,Z657⟩,⟨(R u106 Z2179 106),Z6638,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u128 (R u96 Z3306 96) 128),Z4612⟩,⟨⟨(R u68 Z1012 68),(R Z5813 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 Z2412 47),(R (R Z7072 u80 80) u94 94),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3613,(R (R (R Z4776 u78 78) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4970 u79 79) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1787,(R Z6126 u92 92),Z1787,Z1787⟩,(R u117 Z2750 117),(R Z4008 u78 78)⟩,⟨⟨(R u1 Z392 1),Z5158,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u47 Z1995 47),(R Z6358 u92 92),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2944 121),Z4278⟩,⟨⟨Z678,Z5659,Z678,Z678⟩,⟨(R Z2236 u111 111),Z6748,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373,(R Z4678 u114 114)⟩,⟨⟨(R (R Z1124 u88 88) u94 94),(R Z5835 u109 109),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2465,(R Z7178 u94 94),Z2465,Z2465⟩,Z3692,(R (R Z4819 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5005 u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z1834 4),(R Z6190 u92 92),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2788 117),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨Z515,(R Z5295 u87 87),Z515,Z515⟩,⟨Z2047,(R (R Z6450 u88 88) u92 92),Z2047,Z2047⟩,(R u57 Z3002 57),Z4472⟩,⟨⟨Z780,(R Z5694 u114 114),Z780,Z780⟩,⟨(R u106 Z2279 106),Z6800,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3425,(R Z4718 u127 127)⟩,⟨⟨Z1290,(R Z5865 u127 127),Z1290,Z1290⟩,⟨Z2576,(R (R Z7333 u88 88) u94 94),Z2576,Z2576⟩,Z3776,(R Z4854 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19573 ok19573)
