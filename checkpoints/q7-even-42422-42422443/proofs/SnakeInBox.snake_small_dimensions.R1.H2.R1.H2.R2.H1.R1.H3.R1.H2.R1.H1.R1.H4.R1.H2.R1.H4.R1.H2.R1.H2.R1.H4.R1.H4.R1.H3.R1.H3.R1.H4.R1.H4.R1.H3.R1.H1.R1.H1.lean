import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s34406 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577781943) (lf 1022418281489170468) (lf 90117)) (node (lf 35736342749201) (lf 1035922479140667397) (lf 846759197344530454) (lf 35736342749201)) (node (lf 35738356244511) (lf 9298194927933650157598) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066907) (lf 9372081009808703979598) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1646737) (lf 3326221) (lf 882806688678707256) (lf 1646737)) (node (lf 12416524453) (lf 1135009369739460666) (lf 891809487940616224) (lf 12416524453)) (node (lf 14161633475) (lf 837769590141796404) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 1022401787203895308) (lf 843875) (lf 843875))) (node (node (lf 14027202705) (lf 3391803) (lf 138003608223832) (lf 14027202705)) (node (lf 1071961176731369614) (lf 119860995244039) (lf 1044939574134636606) (lf 1071961176731369614)) (node (lf 14698537163) (lf 1144030865799495734) (lf 14698537163) (lf 14698537163)) (node (lf 892971) (lf 81370504495124) (lf 892971) (lf 892971))) (node (node (lf 10404369013426501148690) (lf 3441003) (lf 6936669404126758780942) (lf 10404369013426501148690)) (node (lf 105015642742935) (lf 1144046255808168048) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948559) (lf 9298086860234290741312) (lf 16174948559) (lf 16174948559)) (node (lf 7584161873) (lf 137999044313114) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1335431) (lf 2089211) (lf 990882084619517988) (lf 1335431)) (node (lf 12013854883) (lf 14362386484) (lf 792716003695263766) (lf 12013854883)) (node (lf 17114341567) (lf 963870387358580780) (lf 17114341567) (lf 17114341567)) (node (lf 1810651) (lf 1135039061720793200) (lf 1810651) (lf 1810651))) (node (node (lf 13624270987) (lf 3277079) (lf 1130517868296405052) (lf 13624270987)) (node (lf 12550758563) (lf 981890277923356677) (lf 936853181466918944) (lf 12550758563)) (node (lf 8412634141899923931268) (lf 1026926274868150324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644005) (lf 1022421578413490188) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7748434236364146507923) (lf 3293511) (lf 6124994649384040972300) (lf 7748434236364146507923)) (node (lf 16174686377) (lf 139652204838919) (lf 16174686377) (lf 16174686377)) (node (lf 100344827939107644646129676) (lf 963875885856325690) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 1130507970007253012) (lf 1859787) (lf 1859787))) (node (node (lf 12684845205) (lf 3441021) (lf 999877188910317582) (lf 12684845205)) (node (lf 106115288719513) (lf 1080950779504132126) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698602707) (lf 9298140903429819285568) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 1022431474957811738) (lf 958547) (lf 958547)))) (node (node (node (lf 1351813) (lf 115457101795695841518534718) (lf 1022425978204897318) (lf 1351813)) (node (lf 1026915284114751620) (lf 918834384642424837) (lf 891795195497594902) (lf 1026915284114751620)) (node (lf 35738356228145) (lf 8412580083304722071596) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 9298194960918998990938) (lf 1826911) (lf 1826911))) (node (node (lf 7527046280383705464964) (lf 3260709) (lf 1130517868430622782) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 927853682484691020) (lf 855774095059959844) (lf 103915460059301)) (node (lf 8486430125394151096454) (lf 138552827412532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 1022399588314824718) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 100615985504407) (lf 3227993) (lf 7010501415318493364236) (lf 100615985504407)) (node (lf 12550856883) (lf 139652339114110) (lf 12550856883) (lf 12550856883)) (node (lf 44535523106831) (lf 1080980471284629562) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315497005) (lf 1022401787874983958) (lf 7315497005) (lf 7315497005))) (node (node (lf 18144022454287) (lf 138547525812229) (lf 8560280120191559106574) (lf 18144022454287)) (node (lf 105016045559963) (lf 954868684722536478) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976631495) (lf 1035944476218802252) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 101161713991712) (lf 2023651) (lf 2023651)))) (node (node (node (lf 598033) (lf 3293443) (lf 1022424879364341808) (lf 598033)) (node (lf 1384489) (lf 1135007170716205110) (lf 7010609509406131847194) (lf 1384489)) (node (lf 106115691421873) (lf 1144030865128407084) (lf 106115691421873) (lf 106115691421873)) (node (lf 122610245099727) (lf 16845135904) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187857) (lf 3260721) (lf 1022438074846249028) (lf 1187857)) (node (lf 11879669927) (lf 1144026464464650316) (lf 8117414165925346115632) (lf 11879669927)) (node (lf 14027399367) (lf 8855274924974350483510) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 1130506870092955662) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214797333) (lf 3424613) (lf 5682272792713718054926) (lf 2214797333)) (node (lf 34638441930775) (lf 1135032459483644004) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609439694991) (lf 9298239979323086733370) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735143) (lf 855766399216762902) (lf 8523735143) (lf 8523735143))) (node (node (lf 87421577519247) (lf 1144001175831429150) (lf 990873288056700948) (lf 87421577519247)) (node (lf 68723570860077) (lf 981901277603250206) (lf 68723570860077) (lf 68723570860077)) (node (lf 189121973256216) (lf 9372026965513663807564) (lf 189121973256216) (lf 189121973256216)) (node (lf 2007253) (lf 6644498464) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 155655) (lf 16510779624) (lf 855774095798157348) (lf 155655)) (node (lf 1297071879269629968) (lf 1144008871808172037) (lf 82469277925398) (lf 1297071879269629968)) (node (lf 69823350956063) (lf 9372080983420424912926) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029675162) (lf 138552828133500) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7379454317793767374980) (lf 3260687) (lf 124806918504504) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 918839882200645637) (lf 999895880608120864) (lf 15637881001)) (node (lf 55530505183301) (lf 1144014369366392884) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 738667311346778124) (lf 1892579) (lf 1892579))) (node (node (lf 1812111379) (lf 3522875) (lf 5534662810227242549260) (lf 1812111379)) (node (lf 62126769446957) (lf 126458065108997) (lf 990899676335767620) (lf 62126769446957)) (node (lf 8043708269824413548682) (lf 8855419040162426601526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007659) (lf 1022407285298987028) (lf 1007659) (lf 1007659))) (node (node (lf 12550660251) (lf 3441009) (lf 7674539167076483022862) (lf 12550660251)) (node (lf 9076653869361651925158) (lf 1144052852877934716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432081) (lf 1026937276158738496) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074449) (lf 1022413882771505178) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597579) (lf 8389566557) (lf 1044959919126413348) (lf 1597579)) (node (lf 55528894275619) (lf 125353251864628) (lf 7010609507207108591638) (lf 55528894275619)) (node (lf 140200551866551) (lf 7084387488397454164012) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832853197) (lf 1135026967227105370) (lf 14832853197) (lf 14832853197))) (node (node (lf 1155085) (lf 3244315) (lf 990895278759051324) (lf 1155085)) (node (lf 33538393350181) (lf 1026926277217255488) (lf 108857557303328) (lf 33538393350181)) (node (lf 1630279) (lf 117661435002932) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 891789698677653516) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10182836929063844724740) (lf 3457357) (lf 675616915825278988) (lf 10182836929063844724740)) (node (lf 106114751766697) (lf 125358687682565) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301381) (lf 8855301948771138011194) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 1130512368053829652) (lf 1663147) (lf 1663147))) (node (node (lf 14832607387) (lf 3383707) (lf 7010555459613533536270) (lf 14832607387)) (node (lf 12953526441) (lf 7084369466302363254814) (lf 12953526441) (lf 12953526441)) (node (lf 14698569875) (lf 9371972915721065496640) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 999883786316136474) (lf 974931) (lf 974931)))) (node (node (node (lf 188423) (lf 1148555360443678910) (lf 1130525563401519142) (lf 188423)) (node (lf 10846928731713944436742) (lf 981884780365135877) (lf 8560280124589605617686) (lf 10846928731713944436742)) (node (lf 4362592305) (lf 954875282731925548) (lf 4362592305) (lf 4362592305)) (node (lf 69825364353055) (lf 9298194966416557129828) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 9961376916589078724614) (lf 3211559) (lf 1130524465500487742) (lf 9961376916589078724614)) (node (lf 130304007577765) (lf 116561923858508) (lf 891802892078989348) (lf 130304007577765)) (node (lf 1646665) (lf 1135026961187029044) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 124804099473422) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 118209782145171) (lf 3359067) (lf 792710506137124876) (lf 118209782145171)) (node (lf 12550824083) (lf 1035947767908483077) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465414) (lf 1080981570796257338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 738672808904917014) (lf 16175177901) (lf 16175177901))) (node (node (lf 34636831121431) (lf 864777998933950494) (lf 8117243013746342936596) (lf 34636831121431)) (node (lf 105015911211163) (lf 9371810767442782191646) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804653068439) (lf 981902380201885772) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 138001326243872) (lf 2056403) (lf 2056403)))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 1022431476434206768) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 864793391962521658) (lf 8560280126788628873242) (lf 7046766631)) (node (lf 869299194305118384) (lf 1144031964640034860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122609976598687) (lf 138001058127928) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 5435957263) (lf 3424565) (lf 1044959921273897028) (lf 5435957263)) (node (lf 11879637135) (lf 1026933971449659397) (lf 8560280138883256778800) (lf 11879637135)) (node (lf 15638077641) (lf 954868686333149238) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 891790798189281294) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972959257) (lf 3359079) (lf 6789077437138304417806) (lf 5972959257)) (node (lf 105015777091763) (lf 1080990361923141637) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092016033906830) (lf 954875284074102848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114734831) (lf 1022425977131155478) (lf 17114734831) (lf 17114734831))) (node (node (lf 122606218076303) (lf 864785690750451717) (lf 6789095455934860443670) (lf 122606218076303)) (node (lf 68723570810925) (lf 1080981568917209118) (lf 68723570810925) (lf 68723570810925)) (node (lf 52233044189259) (lf 1035944476353019982) (lf 52233044189259) (lf 52233044189259)) (node (lf 2023543) (lf 124809334456352) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548883) (lf 16510681272) (lf 1022424878559035428) (lf 548883)) (node (lf 2617548835) (lf 102263507337268) (lf 6936714444521079078934) (lf 2617548835)) (node (lf 69823216672799) (lf 116559775694892) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1080983771564343386) (lf 1810525) (lf 1810525))) (node (node (lf 2885787659) (lf 3195157) (lf 1022421581634715708) (lf 2885787659)) (node (lf 3959775243) (lf 927847085414924352) (lf 101160975794208) (lf 3959775243)) (node (lf 117111747289283) (lf 981886979388424244) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971941) (lf 792710506875322380) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10403094675) (lf 3178821) (lf 6789041407241773760524) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 131955623501936) (lf 990900775847395398) (lf 11216124835161333661712)) (node (lf 51132727140421) (lf 9298185933928534933558) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 792714904921833492) (lf 1941731) (lf 1941731))) (node (node (lf 12550627467) (lf 3424627) (lf 792711602964267022) (lf 12550627467)) (node (lf 9076653868811560468630) (lf 963864888860835870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 1144030866470584384) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057660081) (lf 1022420479841370138) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054703836) (lf 828753597545512998) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 138547391594548) (lf 846759199223808022) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 8855274919476792344620) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 1144039664040001636) (lf 1810645) (lf 1810645))) (node (node (lf 9887797121270128132100) (lf 3277089) (lf 1130525564877914172) (lf 9887797121270128132100)) (node (lf 90671650296583557193433100) (lf 1080969471201902597) (lf 1044957166320730144) (lf 90671650296583557193433100)) (node (lf 98531217785703672605851654) (lf 1135020364117164084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 76972458442764) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14295441557) (lf 3457359) (lf 792710503452639244) (lf 14295441557)) (node (lf 132503030833297) (lf 126458199597158) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793800333) (lf 963882482926190650) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 124804502585364) (lf 8389533805) (lf 8389533805))) (node (node (lf 14832607373) (lf 3506559) (lf 7010609502809062080526) (lf 14832607373)) (node (lf 34638710399003) (lf 9371765731446508404766) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510330671253) (lf 9372026958916594040896) (lf 121510330671253) (lf 121510330671253)) (node (lf 679987) (lf 124805575901216) (lf 679987) (lf 679987)))) (node (node (node (lf 1237127) (lf 8523849841) (lf 1022418282294476848) (lf 1237127)) (node (lf 10847144912192639614982) (lf 1035927976698888197) (lf 846761396367786010) (lf 10847144912192639614982)) (node (lf 35738221944865) (lf 9298077842039919706156) (lf 35738221944865) (lf 35738221944865)) (node (lf 17114587355) (lf 9372081021903331885156) (lf 17114587355) (lf 17114587355))) (node (node (lf 9731956875) (lf 3326247) (lf 891820485003231300) (lf 9731956875)) (node (lf 130304812884133) (lf 981896878013235276) (lf 8560081975002093977638) (lf 130304812884133)) (node (lf 7047028807) (lf 1144039658134208564) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1130493675953225742) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026202252887867526) (lf 3539291) (lf 8117396131735627300876) (lf 7896026202252887867526)) (node (lf 93089501971846011145191444) (lf 1144034160575987717) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609573945547) (lf 8855419042361449857082) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484301) (lf 792716004433461270) (lf 16980484301) (lf 16980484301))) (node (node (lf 52231030448159) (lf 1026907583170199557) (lf 990873288056242196) (lf 52231030448159)) (node (lf 9224218816401005428890) (lf 9298077834343338311710) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108007568553951382) (lf 1144031966787518540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 107758783856672) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1384583) (lf 3260681) (lf 990888681689284656) (lf 1384583)) (node (lf 3825606697) (lf 116560715268101) (lf 90165859352608) (lf 3825606697)) (node (lf 106115490054320) (lf 8855464070661142249516) (lf 106115490054320) (lf 106115490054320)) (node (lf 14967087313) (lf 639588119544446988) (lf 14967087313) (lf 14967087313))) (node (node (lf 3288604689) (lf 3424567) (lf 138001997561926) (lf 3288604689)) (node (lf 16040468623) (lf 1135020364117164037) (lf 8560145037491505184828) (lf 16040468623)) (node (lf 6107537483) (lf 9371810780636921724982) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388457) (lf 124804099932174) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12416393365) (lf 3178857) (lf 7305586271203111387150) (lf 12416393365)) (node (lf 105015777091735) (lf 1144040757645852677) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901283135817486237712) (lf 8855355995265201438784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 124804636803094) (lf 16040911055) (lf 16040911055))) (node (node (lf 122608365592727) (lf 927836086473162757) (lf 7305604289999667413014) (lf 122608365592727)) (node (lf 12685107373) (lf 8855419026968287068190) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 1080981572138434638) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089207) (lf 127550328954912) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1335429) (lf 1040507) (lf 1022431475628900388) (lf 1335429)) (node (lf 11208532131) (lf 105562176487476) (lf 7305658333195195957270) (lf 11208532131)) (node (lf 12953575607) (lf 1135001672419278892) (lf 12953575607) (lf 12953575607)) (node (lf 191323345494092) (lf 1135032464651026532) (lf 191323345494092) (lf 191323345494092))) (node (node (lf 10403029131) (lf 3326229) (lf 891816086956720188) (lf 10403029131)) (node (lf 11611234443) (lf 116561118552128) (lf 990895278289027104) (lf 11611234443)) (node (lf 125907840344261) (lf 918839882200645684) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 1022418279878557708) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 12013723795) (lf 3342661) (lf 8117206980551277395980) (lf 12013723795)) (node (lf 12953460909) (lf 138552693194759) (lf 12953460909) (lf 12953460909)) (node (lf 59929625468941) (lf 9372026953419035902006) (lf 59929625468941) (lf 59929625468941)) (node (lf 1958115) (lf 846758100450377748) (lf 1958115) (lf 1958115))) (node (node (lf 102815008776331) (lf 3219847) (lf 882783596853854222) (lf 102815008776331)) (node (lf 35737953542185) (lf 9371720695450234617886) (lf 35737953542185) (lf 35737953542185)) (node (lf 14430150867) (lf 1135024766727454784) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 882790196004290586) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 303109) (lf 9335178535360133824700) (lf 855775195309785126) (lf 303109)) (node (lf 125905692598437) (lf 139647037456436) (lf 8117423158830949711894) (lf 125905692598437)) (node (lf 9371810785588751548574) (lf 7600923344060025405484) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 139103053717709) (lf 1144052858179534972) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 112711552835723) (lf 3457315) (lf 1022424880303865918) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 1135012668274344000) (lf 7010591500505180471332) (lf 90673421238059478307602444)) (node (lf 127008023060679) (lf 131955623329844) (lf 127008023060679) (lf 127008023060679)) (node (lf 65427989127239) (lf 1044959917515800588) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10256524826167014998022) (lf 3260753) (lf 891789696731185164) (lf 10256524826167014998022)) (node (lf 1466419) (lf 138552827486332) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9371864826031473524794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 999880487781253140) (lf 7315693645) (lf 7315693645))) (node (node (lf 120958896783500) (lf 125353386082309) (lf 8117423154432903200782) (lf 120958896783500)) (node (lf 94905178124558541550600218) (lf 8855274911780210950174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098999269653364884) (lf 8855365009061525962828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 137999849668640) (lf 2007267) (lf 2007267)))) (node (node (node (lf 204805) (lf 3162371) (lf 855780692867924016) (lf 204805)) (node (lf 15503515811) (lf 1080963973643681799) (lf 990876586591125530) (lf 15503515811)) (node (lf 4362543153) (lf 981901278542774316) (lf 4362543153) (lf 4362543153)) (node (lf 14967038111) (lf 137998105337868) (lf 14967038111) (lf 14967038111))) (node (node (lf 113810124955787) (lf 3506477) (lf 107758784020548) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 1080976068271767557) (lf 7010591507102250238000) (lf 8707655931444491223180)) (node (lf 5973352521) (lf 1144046255204073524) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 1130500273023090702) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1677910037) (lf 3162463) (lf 8191210129628363997196) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1035953267681312868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858267791) (lf 9371972912422530613306) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 1022418280549646358) (lf 1957999) (lf 1957999))) (node (node (lf 34636696870927) (lf 1134993975837704197) (lf 7674701299961603538964) (lf 34636696870927)) (node (lf 35738222026797) (lf 8855364983772758523934) (lf 35738222026797) (lf 35738222026797)) (node (lf 23086178376) (lf 8855464088253328293964) (lf 23086178376) (lf 23086178376)) (node (lf 8389566517) (lf 124807857881120) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384581) (lf 3195149) (lf 1022439173015715888) (lf 1384581)) (node (lf 11879653543) (lf 1035930177802911802) (lf 91265370996768) (lf 11879653543)) (node (lf 13624713411) (lf 9371981911925203976236) (lf 13624713411) (lf 13624713411)) (node (lf 14899970256) (lf 1022398488668962828) (lf 14899970256) (lf 14899970256))) (node (node (lf 11879456911) (lf 3277113) (lf 124808529117264) (lf 11879456911)) (node (lf 16040583311) (lf 14363033607) (lf 8191246185913173721150) (lf 16040583311)) (node (lf 13758980291) (lf 8855364996966898057270) (lf 13758980291) (lf 13758980291)) (node (lf 16175145129) (lf 1044913185855660046) (lf 16175145129) (lf 16175145129))) (node (node (lf 50031738707987) (lf 3309929) (lf 8191029986742780477454) (lf 50031738707987)) (node (lf 135802102669463) (lf 1135039056553410672) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027448525) (lf 963883582840488000) (lf 14027448525) (lf 14027448525)) (node (lf 1958095) (lf 1044917583902171158) (lf 1958095) (lf 1958095))) (node (node (lf 999903581552459926) (lf 117659288002604) (lf 8559982887014198624278) (lf 999903581552459926)) (node (lf 16980091053) (lf 8855464062964560855070) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825607806998102042) (lf 9298140911126400680014) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 792723701014855716) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 16577650871) (lf 846766896543399972) (lf 155653)) (node (lf 10625612834976808763408) (lf 1035922481221517356) (lf 855766396733489174) (lf 10625612834976808763408)) (node (lf 69823350956091) (lf 9371981904228622581790) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245001371) (lf 119861130461274) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1384601) (lf 3162383) (lf 1022424879901212728) (lf 1384601)) (node (lf 15637749925) (lf 1144016568389681157) (lf 936845484885409824) (lf 15637749925)) (node (lf 8338874188302428700867) (lf 864791188308672564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 76972457984012) (lf 811075) (lf 811075))) (node (node (lf 936845489248256140) (lf 3440955) (lf 127550328954968) (lf 936845489248256140)) (node (lf 1071961176731336846) (lf 119860995612762) (lf 8191345265104976052286) (lf 1071961176731336846)) (node (lf 13893197963) (lf 1080981570527821878) (lf 13893197963) (lf 13893197963)) (node (lf 909387) (lf 124804502126612) (lf 909387) (lf 909387))) (node (node (lf 10404369013426501148682) (lf 3457387) (lf 7010456380421731205134) (lf 10404369013426501148682)) (node (lf 135802505322647) (lf 1144052852273938437) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027448465) (lf 9371873836529263165504) (lf 14027448465) (lf 14027448465)) (node (lf 7584161841) (lf 738675007928172570) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597575) (lf 2056411) (lf 1022438072698765348) (lf 1597575)) (node (lf 12013887651) (lf 14362402868) (lf 8117360108436166410262) (lf 12013887651)) (node (lf 140200686117023) (lf 8855256905078282829868) (lf 140200686117023) (lf 140200686117023)) (node (lf 121510733455565) (lf 1144046260975550576) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 11476885643) (lf 3293463) (lf 103360737509436) (lf 11476885643)) (node (lf 12550758539) (lf 981890280809250880) (lf 990896377800671264) (lf 12550758539)) (node (lf 8412670170696942895236) (lf 1080969471201902644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474179749) (lf 1130507969470382092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1220629) (lf 3342663) (lf 6789077436038792790028) (lf 1220629)) (node (lf 12953460881) (lf 139652204912766) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082885) (lf 8043645209526441345082) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 882786897469407252) (lf 1859755) (lf 1859755))) (node (node (lf 14832328853) (lf 3473789) (lf 6936714440123032567822) (lf 14832328853)) (node (lf 12953526455) (lf 1134993975837884446) (lf 12953526455) (lf 12953526455)) (node (lf 14430134467) (lf 9371927879724791709760) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 84669039837210) (lf 958515) (lf 958515)))) (node (node (node (lf 1613957) (lf 140204310257855) (lf 1022431475763118118) (lf 1613957)) (node (lf 1026915284316102788) (lf 918834388602028086) (lf 8117459187627968741398) (lf 1026915284316102788)) (node (lf 35738356228129) (lf 8855301941074556616748) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451407) (lf 9298239996915272777818) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1171471) (lf 3309861) (lf 104460249137214) (lf 1171471)) (node (lf 103915460059277) (lf 116561923375109) (lf 8117423166527531106340) (lf 103915460059277)) (node (lf 8486466154191170060422) (lf 139652339056692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 693632414584619022) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118208171548823) (lf 3277145) (lf 8117306059743079727116) (lf 118208171548823)) (node (lf 12282388643) (lf 139652339056647) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784527) (lf 1135023666813173818) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175177957) (lf 82470016122902) (lf 16175177957) (lf 16175177957))) (node (node (lf 34636831121435) (lf 86870344499230) (lf 675621310113693716) (lf 34636831121435)) (node (lf 103916399648939) (lf 963875883977277470) (lf 103916399648939) (lf 103916399648939)) (node (lf 122609976631447) (lf 1080980472492589132) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 124806918242336) (lf 2023635) (lf 2023635)))) (node (node (node (lf 335897) (lf 3326211) (lf 1130511270421233712) (lf 335897)) (node (lf 2751782949) (lf 1144014369366392837) (lf 8191210137324945391642) (lf 2751782949)) (node (lf 106115691389105) (lf 1026938374328188972) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245099679) (lf 137999715950628) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1140973581) (lf 3309873) (lf 999906876060319812) (lf 1140973581)) (node (lf 12819243179) (lf 116562058059854) (lf 8191210149419573297200) (lf 12819243179)) (node (lf 15638012103) (lf 9297996782744185028662) (lf 15638012103) (lf 15638012103)) (node (lf 15638257893) (lf 882783598934523918) (lf 15638257893) (lf 15638257893))) (node (node (lf 3825410069) (lf 3457381) (lf 675618011578810382) (lf 3825410069)) (node (lf 31339772698647) (lf 1144039658134208517) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609439662223) (lf 9372026955618059157562) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 882787996981035030) (lf 7449927759) (lf 7449927759))) (node (node (lf 105014032031895) (lf 94566925893676) (lf 8560280123490093989908) (lf 105014032031895)) (node (lf 35738221977645) (lf 1080980469405581342) (lf 35738221977645) (lf 35738221977645)) (node (lf 189121973256216) (lf 9372081008709192351820) (lf 189121973256216) (lf 189121973256216)) (node (lf 16980549861) (lf 15234433056) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 155659) (lf 135256306679992) (lf 1022421580024102948) (lf 155659)) (node (lf 10625612834976808763408) (lf 1144008872278605868) (lf 990874387567869974) (lf 10625612834976808763408)) (node (lf 34638576148511) (lf 819749693805723692) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029609626) (lf 139652339761278) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1138699) (lf 3293455) (lf 999900278990553144) (lf 1138699)) (node (lf 1400875) (lf 918839886025949248) (lf 846777889042399264) (lf 1400875)) (node (lf 11953832472922519257092) (lf 864793387331960884) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779))) (node (node (lf 5570207763) (lf 3350935) (lf 639588115048153100) (lf 5570207763)) (node (lf 11215908654132547092496) (lf 126458065363046) (lf 8560280149878373056580) (lf 11215908654132547092496)) (node (lf 1679437) (lf 9298140897932261146678) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 1130493676355878932) (lf 614443) (lf 614443))) (node (node (lf 14698143899) (lf 3457393) (lf 8117261024846317568014) (lf 14698143899)) (node (lf 9076653869361651925142) (lf 774706000816341022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579089) (lf 1035944475413495872) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 1130500273828397082) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1335443) (lf 8389501021) (lf 792724800526483494) (lf 1335443)) (node (lf 55528357437477) (lf 126450682724357) (lf 7231970436092025864214) (lf 55528357437477)) (node (lf 12819325087) (lf 954865387127128108) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 1144034166481862746) (lf 16980353243) (lf 16980353243))) (node (node (lf 9887652990688889487364) (lf 3178785) (lf 1022438074309378108) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1035933474257108997) (lf 120952453791776) (lf 26941055082509)) (node (lf 56630151028807) (lf 981896874993221684) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229092) (lf 1022425976460066828) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1243022086067363844) (lf 3490125) (lf 8117243009348296425484) (lf 1243022086067363844)) (node (lf 132503030833321) (lf 125358687952996) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306155323589) (lf 9298023806540972556346) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1022431474555158548) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12684796045) (lf 3408255) (lf 7674638246268285353998) (lf 12684796045)) (node (lf 12953526425) (lf 954863187164315678) (lf 12953526425) (lf 12953526425)) (node (lf 8043744303020015894674) (lf 9298194946625347829824) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 1044919782925426714) (lf 974899) (lf 974899)))) (node (node (node (lf 319495) (lf 1148555360443547838) (lf 1044926379995193382) (lf 319495)) (node (lf 10847144904496058220550) (lf 981884783251111990) (lf 8560289131788860375062) (lf 10847144904496058220550)) (node (lf 4362592289) (lf 963882481986666540) (lf 4362592289) (lf 4362592289)) (node (lf 1576329145188302878) (lf 9371981942711529554020) (lf 1576329145188302878) (lf 1576329145188302878))) (node (node (lf 81605370651179753903570950) (lf 3227943) (lf 1022439173955239998) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 117661435002885) (lf 8117504231320823922724) (lf 103915728511117)) (node (lf 4899528773) (lf 1144034160575987764) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 137998239006734) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 118209782210711) (lf 3391835) (lf 6936804511016068513804) (lf 118209782210711)) (node (lf 837769598262853778) (lf 1080983764853276677) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465358) (lf 1135024766324801594) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 1022407285433204758) (lf 16980484325) (lf 16980484325))) (node (node (lf 52229017165847) (lf 918821190502694917) (lf 8117261028144852451348) (lf 52229017165847)) (node (lf 9224227824150620029098) (lf 954875281792401438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804116066455) (lf 1035945575730430028) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056371) (lf 104460248924192) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1106053) (lf 3178761) (lf 96763667742768) (lf 1106053)) (node (lf 3288670245) (lf 864793392096739386) (lf 8560289133987883630618) (lf 3288670245)) (node (lf 106115624304824) (lf 8855419034664868462636) (lf 106115624304824) (lf 106115624304824)) (node (lf 140202699579551) (lf 138001326563388) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 2214731789) (lf 3473717) (lf 1130517868967493702) (lf 2214731789)) (node (lf 16040468647) (lf 1026933973664432206) (lf 8117414170323392626744) (lf 16040468647)) (node (lf 1044949476249747652) (lf 8412580088802280210486) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257833) (lf 1022431474152505358) (lf 15638257833) (lf 15638257833))) (node (node (lf 5973155865) (lf 3408231) (lf 6936651389728249266190) (lf 5973155865)) (node (lf 101717107957927) (lf 1135033558256893957) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712209) (lf 963882483328843840) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 1022431474689376278) (lf 16175194319) (lf 16175194319))) (node (node (lf 122608365592731) (lf 864785695381127212) (lf 6936669408524805292054) (lf 122608365592731)) (node (lf 106115557187757) (lf 1135024764445753374) (lf 106115557187757) (lf 106115557187757)) (node (lf 52233044189211) (lf 1080980472626806862) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523800679) (lf 138003473989664) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16376463544) (lf 891802892817186852) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 102263641554996) (lf 7010501420816051503126) (lf 2885984291)) (node (lf 106115691405495) (lf 117659287322668) (lf 106115691405495) (lf 106115691405495)) (node (lf 68725718605901) (lf 1135026967092887642) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1812062219) (lf 3227925) (lf 1130507972691607612) (lf 1812062219)) (node (lf 1417387) (lf 116561117970437) (lf 990893079265738784) (lf 1417387)) (node (lf 125907840311491) (lf 1080966172666970164) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 1022413881831981068) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3195205) (lf 6936615359831718608908) (lf 12013707411)) (node (lf 11216124835161333628944) (lf 131955623518320) (lf 1044943972181147718) (lf 11216124835161333628944)) (node (lf 44535388872717) (lf 9371972910223507357750) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022413882368851988) (lf 2056429) (lf 2056429))) (node (node (lf 14698111115) (lf 3252619) (lf 828740400520101902) (lf 14698111115)) (node (lf 1515577) (lf 8412490003615593103390) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 981902379396579392) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 855768598240018458) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1089541) (lf 1139548161054703804) (lf 846767996055027750) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 138547525812276) (lf 8117414151631694954518) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 9297996777246626889772) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 1135033564296872038) (lf 16980353229) (lf 16980353229))) (node (node (lf 9887797121270329483268) (lf 3293473) (lf 1044938474623098940) (lf 9887797121270329483268)) (node (lf 90673421238059478307651620) (lf 1080969472745799744) (lf 6936723459416915230756) (lf 90673421238059478307651620)) (node (lf 12027736542807803314182) (lf 14363033652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 124803965714444) (lf 1892455) (lf 1892455))) (node (node (lf 954846693886673028) (lf 3490127) (lf 828739301008474124) (lf 954846693886673028)) (node (lf 132504104607913) (lf 131955757547525) (lf 132504104607913) (lf 132504104607913)) (node (lf 8707854109071898132676) (lf 8043699252721969889338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 137998642118676) (lf 7584194637) (lf 7584194637))) (node (node (lf 103364428988556) (lf 3539327) (lf 8117414147233648443406) (lf 103364428988556)) (node (lf 34638576050203) (lf 7084387480700872769566) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704470204565) (lf 9372081002112122585152) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395718072385586) (lf 137999715434528) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1368199) (lf 8523849793) (lf 846773493613166640) (lf 1368199)) (node (lf 12282306727) (lf 1035927978779656246) (lf 855768595756744730) (lf 12282306727)) (node (lf 4362575921) (lf 9371864818334892130348) (lf 4362575921) (lf 4362575921)) (node (lf 14967070879) (lf 9298240003512342544486) (lf 14967070879) (lf 14967070879))) (node (node (lf 10671497359) (lf 3375405) (lf 1022425980218163268) (lf 10671497359)) (node (lf 130304812884109) (lf 1026932871938015237) (lf 8560118003799113007142) (lf 130304812884109)) (node (lf 5436416069) (lf 1135033558256894004) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 747675610113163278) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 3195229) (lf 7231970430594467725324) (lf 7896026205551489900678)) (node (lf 93091568025198314593337380) (lf 1144034161046044762) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858300559) (lf 9298140900131284402234) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484269) (lf 1022413882503069718) (lf 16980484269) (lf 16980484269))) (node (node (lf 17044242358287) (lf 1035914782559158277) (lf 7010501419716539875348) (lf 17044242358287)) (node (lf 9224227823600260169882) (lf 9371864810638310735902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108003719927611542) (lf 8412697194487219961932) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 124807723647008) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1646727) (lf 3293449) (lf 1022438073504071728) (lf 1646727)) (node (lf 7046832169) (lf 116560715882554) (lf 990882084149297184) (lf 7046832169)) (node (lf 4765294659) (lf 9298185928430976794668) (lf 4765294659) (lf 4765294659)) (node (lf 14899970256) (lf 1022395190134030348) (lf 14899970256) (lf 14899970256))) (node (node (lf 5436088337) (lf 3178809) (lf 1130524466037358662) (lf 5436088337)) (node (lf 12819194023) (lf 1144027563506122757) (lf 8560172059089269456956) (lf 12819194023)) (node (lf 6107553867) (lf 954875283403014198) (lf 6107553867) (lf 6107553867)) (node (lf 15638241481) (lf 137998239465486) (lf 15638241481) (lf 15638241481))) (node (node (lf 101165338640532) (lf 3211625) (lf 7674521152677973508110) (lf 101165338640532)) (node (lf 135802505339063) (lf 1144040758115811430) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716465226540220432) (lf 9298077853035035983936) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1958119) (lf 137998776336406) (lf 1958119) (lf 1958119))) (node (node (lf 122608365592719) (lf 116559775629317) (lf 7674539171474529533974) (lf 122608365592719)) (node (lf 16980091067) (lf 9298140884738121613342) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961242) (lf 1135024767666978894) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023655) (lf 127558583386144) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1597573) (lf 1007707) (lf 90166597976100) (lf 1597573)) (node (lf 11476967587) (lf 14227505157) (lf 747680007421476886) (lf 11476967587)) (node (lf 106115691372703) (lf 1144008871808237612) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 1144039663905783908) (lf 14832853205) (lf 14832853205))) (node (node (lf 11476770955) (lf 3162391) (lf 1130512370738184252) (lf 11476770955)) (node (lf 1400995) (lf 117660629598213) (lf 999902477677985824) (lf 1400995)) (node (lf 125908377215173) (lf 116561117970484) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 846753702403866636) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161207443) (lf 3162439) (lf 666609712812425228) (lf 14161207443)) (node (lf 11879686289) (lf 138552693284988) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947140) (lf 9372080996614564446262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056431) (lf 1022420479438716948) (lf 2056431) (lf 2056431))) (node (node (lf 120409073901723) (lf 3375485) (lf 936826793187606542) (lf 120409073901723)) (node (lf 94298575369917379513745432) (lf 837756396002246686) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698586323) (lf 1144031965982212160) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367650955440) (lf 1022424877887946778) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 565253) (lf 2089087) (lf 882796793074057254) (lf 565253)) (node (lf 774711505958748292) (lf 837769595174993974) (lf 8191210135125922136086) (lf 774711505958748292)) (node (lf 1581121) (lf 954868685662060588) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 8855464095949909688410) (lf 14832804045) (lf 14832804045))) (node (node (lf 11611021453) (lf 3178789) (lf 891817186468347966) (lf 11611021453)) (node (lf 97318390292645) (lf 1144019867394883648) (lf 7231970443788607258660) (lf 97318390292645)) (node (lf 127008023044291) (lf 138552693194804) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 666610816820346894) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256632912558071889926) (lf 3342673) (lf 76971719786508) (lf 10256632912558071889926)) (node (lf 3691421747) (lf 138552827412487) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 117661972774970) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 1044916484390543380) (lf 7315693613) (lf 7315693613))) (node (node (lf 120958896734348) (lf 125353251864583) (lf 8191210130727875624974) (lf 120958896734348)) (node (lf 94905178115550791936065562) (lf 9297996769550045495326) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1098995421161226388) (lf 117661972922444) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007251) (lf 96763667415072) (lf 2007251) (lf 2007251)))) (node (node (node (lf 335877) (lf 3195139) (lf 1022421580829409328) (lf 335877)) (node (lf 127005875298467) (lf 1080963975187660854) (lf 999883785980084250) (lf 127005875298467)) (node (lf 4362543137) (lf 1026937274816561196) (lf 4362543137) (lf 4362543137)) (node (lf 17114587343) (lf 137998239555598) (lf 17114587343) (lf 17114587343))) (node (node (lf 13892706443) (lf 3522861) (lf 124807723810884) (lf 13892706443)) (node (lf 8707709976289488486540) (lf 1135019264605519877) (lf 8117396151526836600880) (lf 8707709976289488486540)) (node (lf 7047094345) (lf 1144052852273938484) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 828740403405979662) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214797335) (lf 3318163) (lf 8117450174931155845132) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 1080989262411497477) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131406606508239) (lf 8855473085556978401338) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211047) (lf 846759199962005526) (lf 7584211047) (lf 7584211047))) (node (node (lf 52228882915343) (lf 1134993976442454046) (lf 8191210134026410508308) (lf 52228882915343)) (node (lf 68723839311931) (lf 9298086841542593069086) (lf 68723839311931) (lf 68723839311931)) (node (lf 189121973256216) (lf 9298185946023162839116) (lf 189121973256216) (lf 189121973256216)) (node (lf 7852564533) (lf 138001997414432) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1646725) (lf 3244301) (lf 1130525564072607792) (lf 1646725)) (node (lf 12416524455) (lf 1035930177937129530) (lf 828759092217905184) (lf 12416524455)) (node (lf 14161584323) (lf 9298239971626505338924) (lf 14161584323) (lf 14161584323)) (node (lf 1818832) (lf 675616916563476492) (lf 1818832) (lf 1818832))) (node (node (lf 14026940559) (lf 3309881) (lf 138002668650576) (lf 14026940559)) (node (lf 855780697633505422) (lf 14363033735) (lf 8560181067388035842110) (lf 855780697633505422)) (node (lf 14698520779) (lf 981901279213862966) (lf 14698520779) (lf 14698520779)) (node (lf 8855486620552901755048) (lf 1044959917650018318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 50031738707979) (lf 3342697) (lf 693632410088325134) (lf 50031738707979)) (node (lf 105015642841255) (lf 1144046255204073477) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 8043708263219759530048) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1044959918186889238) (lf 1974385) (lf 1974385))) (node (node (lf 999903581552459918) (lf 1026915279751708677) (lf 738672804677025814) (lf 999903581552459918)) (node (lf 1135012671898730668) (lf 9298185920734395400222) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 122610379350227) (lf 9298185947122674466894) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783959) (lf 1022413883442593828) (lf 17114783959) (lf 17114783959)))))) (node (node (node (node (node (lf 286725) (lf 16577798329) (lf 1022420480512458788) (lf 286725)) (node (lf 1297054836638023696) (lf 1080958476085460997) (lf 882787994900365334) (lf 1297054836638023696)) (node (lf 35738356211743) (lf 9298239963929923944478) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 125358688600164) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1646745) (lf 3211535) (lf 891813887933464632) (lf 1646745)) (node (lf 12416589993) (lf 1144016568860000314) (lf 96762929217568) (lf 12416589993)) (node (lf 1613893) (lf 1080963973643681844) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 124803965255692) (lf 811043) (lf 811043))) (node (node (lf 1204243) (lf 3473723) (lf 127558583386200) (lf 1204243)) (node (lf 1071961176328683662) (lf 125358553464837) (lf 8560289153779092930622) (lf 1071961176328683662)) (node (lf 14698504387) (lf 1135024766056366134) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 137998641659924) (lf 909355) (lf 909355))) (node (node (lf 10671579283) (lf 3539307) (lf 7231817309306648477710) (lf 10671579283)) (node (lf 135801968320663) (lf 1144052852743716988) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432137) (lf 117661972824128) (lf 14027432137) (lf 14027432137)) (node (lf 7583965233) (lf 747682207182929946) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1204363) (lf 2056379) (lf 999889283874275364) (lf 1204363)) (node (lf 8338730055520019054755) (lf 119852807651333) (lf 6936804516513626652694) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 9297978762848117375020) (lf 12819325111) (lf 12819325111)) (node (lf 139103053766869) (lf 1144052858045317244) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 13624369291) (lf 3326231) (lf 124807186939964) (lf 13624369291)) (node (lf 1417261) (lf 1026926274868150277) (lf 999903577189629984) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1135012667535654964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134706081079493) (lf 882782499422896140) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 10182836929063844724740) (lf 3375437) (lf 6936651388628737638412) (lf 10182836929063844724740)) (node (lf 16174817457) (lf 119861129461765) (lf 16174817457) (lf 16174817457)) (node (lf 114912724082829) (lf 8412580091001303466042) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 1022424877485293588) (lf 2056395) (lf 2056395))) (node (node (lf 12684845197) (lf 3506557) (lf 6936723447322287325198) (lf 12684845197)) (node (lf 12416639145) (lf 1144001175226843166) (lf 12416639145) (lf 12416639145)) (node (lf 14430134419) (lf 8486529200181396406336) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 990876587061379098) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1105927) (lf 140203773386943) (lf 91266109603878) (lf 1105927)) (node (lf 1368103) (lf 116560447447094) (lf 990874387568328726) (lf 1368103)) (node (lf 4362592313) (lf 9298023798844391161900) (lf 4362592313) (lf 4362592313)) (node (lf 52232909873183) (lf 9372026973210245202010) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 43432789811215) (lf 3326245) (lf 124807321157694) (lf 43432789811215)) (node (lf 103915728511141) (lf 116561923842124) (lf 8191210142822503530532) (lf 103915728511141)) (node (lf 8486466157489772093574) (lf 1026940568519524404) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 1022401787338113038) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 118209782161559) (lf 3293529) (lf 6936723446222775697420) (lf 118209782161559)) (node (lf 12282388627) (lf 139652339130494) (lf 12282388627) (lf 12282388627)) (node (lf 52232104534087) (lf 1144030866067931194) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980517101) (lf 124804636344342) (lf 16980517101) (lf 16980517101))) (node (node (lf 52229017165851) (lf 837756401035460638) (lf 6936651393026784149524) (lf 52229017165851)) (node (lf 103916399583387) (lf 8855301933377975222302) (lf 103916399583387) (lf 103916399583387)) (node (lf 118211661586583) (lf 1135023668021133388) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 103360737280032) (lf 2023603) (lf 2023603)))) (node (node (node (lf 598041) (lf 3416479) (lf 891809489886953520) (lf 598041)) (node (lf 3288670247) (lf 1144014369836744758) (lf 891797394520850458) (lf 3288670247)) (node (lf 106115557171377) (lf 1080981569856733228) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612319) (lf 137999850168358) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731791) (lf 3375413) (lf 1022439174357893188) (lf 2214731791)) (node (lf 11879669903) (lf 117661569236997) (lf 891809489148756016) (lf 11879669903)) (node (lf 14027399365) (lf 9371783759039157452854) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 1022424877082640398) (lf 16175145191) (lf 16175145191))) (node (node (lf 5972893717) (lf 3506533) (lf 6124994650483552600078) (lf 5972893717)) (node (lf 34638307581975) (lf 1144039658604183652) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781587041621250719886) (lf 9372080998813587701818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735119) (lf 1022424877619511318) (lf 8523735119) (lf 8523735119))) (node (node (lf 122606218076311) (lf 819749699107340332) (lf 693636808134836246) (lf 122606218076311)) (node (lf 68723839311925) (lf 1135023664934125598) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 117661972938830) (lf 1794139) (lf 1794139)) (node (lf 16980549845) (lf 16845045792) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286731) (lf 16510779576) (lf 1130507971080994852) (lf 286731)) (node (lf 1297071879269580816) (lf 1144008872412823596) (lf 999881586956828694) (lf 1297071879269580816)) (node (lf 69823216705591) (lf 837764092583641132) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 1026940576035799130) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1006739467) (lf 3326223) (lf 1044936275599843384) (lf 1006739467)) (node (lf 3959791659) (lf 918839886160166976) (lf 855785088431357984) (lf 3959791659)) (node (lf 11953940559313576148996) (lf 116560715268148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859747) (lf 747674510601535500) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 3547567) (lf 6124958620587021942796) (lf 1812127763)) (node (lf 11216124835161333661736) (lf 126458065379430) (lf 936857580050448454) (lf 11216124835161333661736)) (node (lf 42336231399437) (lf 8486529194683838267446) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 747678908648046612) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12550627475) (lf 3482023) (lf 8191048001141289992206) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 6862963501421172195358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16174948553) (lf 1080980471687282752) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 828747000475746330) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1597587) (lf 8389369917) (lf 1022413883576811558) (lf 1597587)) (node (lf 55528894308389) (lf 131948911951877) (lf 7305757412386998288406) (lf 55528894308389)) (node (lf 17114325179) (lf 963872586381869100) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 1080989269256700004) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797105876965343236) (lf 3211553) (lf 1130524465366270012) (lf 9887797105876965343236)) (node (lf 33538393350157) (lf 1035933476337795136) (lf 999920069864292384) (lf 33538393350157)) (node (lf 56630151012419) (lf 1080976068271767604) (lf 56630151012419) (lf 56630151012419)) (node (lf 8707908163813707907236) (lf 1130512367516958732) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 10268876947) (lf 3408207) (lf 6493947545257412608012) (lf 10268876947)) (node (lf 106114751766673) (lf 125358687969380) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 9371810782835944980538) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1130517865612050452) (lf 1941613) (lf 1941613))) (node (node (lf 14832279693) (lf 3441023) (lf 8117360104038119899150) (lf 14832279693)) (node (lf 864792845495894168) (lf 8855256897381701435422) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 121510330785989) (lf 9371981922920320254016) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 1044959918455324698) (lf 811091) (lf 811091)))) (node (node (node (lf 581639) (lf 1148555359906676926) (lf 1044959919260631078) (lf 581639)) (node (lf 88859811120682653817520134) (lf 1026920777309929477) (lf 792718200034033690) (lf 88859811120682653817520134)) (node (lf 35738222010401) (lf 8043699245025388494892) (lf 35738222010401) (lf 35738222010401)) (node (lf 14967070935) (lf 9298240002412830916708) (lf 14967070935) (lf 14967070935))) (node (node (lf 9961593089371192508422) (lf 3260711) (lf 1130525565012131902) (lf 9961593089371192508422)) (node (lf 130304812916909) (lf 117661435486284) (lf 6789194543922755797030) (lf 130304812916909)) (node (lf 5436416071) (lf 1035953265466703924) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 738668410858405902) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6715326495144419672198) (lf 3473755) (lf 7231952416195958210572) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 1135026961187028997) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 1144031965579558970) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 747680008159674390) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636831121423) (lf 116558836850718) (lf 936830091722489876) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 963882481047142430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108007568553951430) (lf 1080981572004216908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859795) (lf 124807320944672) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1187975) (lf 3211529) (lf 124806381633584) (lf 1187975)) (node (lf 3825541157) (lf 918836583665713157) (lf 846766893925957664) (lf 3825541157)) (node (lf 106115624304816) (lf 9298140892434703007788) (lf 106115624304816) (lf 106115624304816)) (node (lf 140202699514015) (lf 138001460781118) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 3288473613) (lf 3522869) (lf 108858295648326) (lf 3288473613)) (node (lf 12819243151) (lf 1035941170838618117) (lf 8191210153817619808312) (lf 12819243151)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1130517865209397262) (lf 16175145189) (lf 16175145189))) (node (node (lf 10268893333) (lf 3424615) (lf 7010438366023221690382) (lf 10268893333)) (node (lf 101717107957911) (lf 1135033558861054054) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843434573) (lf 8043699256020504772672) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 1130517865746268182) (lf 1974511) (lf 1974511))) (node (node (lf 105014031999119) (lf 864785695515344940) (lf 7010456384819777716246) (lf 105014031999119)) (node (lf 12953559227) (lf 1144031963700510750) (lf 12953559227) (lf 12953559227)) (node (lf 51133398278171) (lf 1135023668155351118) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800631) (lf 124809468690464) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 1022425978070679588) (lf 1138821)) (node (lf 2886000675) (lf 105557411659781) (lf 738672808166719510) (lf 2886000675)) (node (lf 12953575611) (lf 981879282806980652) (lf 12953575611) (lf 12953575611)) (node (lf 191321265094732) (lf 1144034166347645018) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 2885902347) (lf 3277077) (lf 882808887701962812) (lf 2885902347)) (node (lf 11611234467) (lf 116561118535744) (lf 999900278654697504) (lf 11611234467)) (node (lf 125908377182403) (lf 1135009369000722484) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 1130500272888872972) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161191059) (lf 3260741) (lf 7231763265011608305676) (lf 14161191059)) (node (lf 91882494649641645356941328) (lf 138552693194757) (lf 1044949469739286608) (lf 91882494649641645356941328)) (node (lf 51132727140365) (lf 8855473083357955145782) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1130500273425743892) (lf 1941707) (lf 1941707))) (node (node (lf 14698373275) (lf 3449251) (lf 846754799298019342) (lf 14698373275)) (node (lf 35737953558581) (lf 8855211861385427648542) (lf 35737953558581) (lf 35737953558581)) (node (lf 6107586627) (lf 1026938375670366272) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587536) (lf 1022421579353014298) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 106501) (lf 1139548161054572732) (lf 1022420480646676518) (lf 106501)) (node (lf 88255274414891845003001860) (lf 139646432870405) (lf 8191201127926667378710) (lf 88255274414891845003001860)) (node (lf 140200551833759) (lf 9371783753541599313964) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 1135039061855010928) (lf 1810637) (lf 1810637))) (node (node (lf 11610988683) (lf 3326241) (lf 1044959920737026108) (lf 11610988683)) (node (lf 90673421238059478307651596) (lf 1135012667535654917) (lf 8117360116132747804708) (lf 90673421238059478307651596)) (node (lf 12027736546106405347334) (lf 119860995244084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65428391796839) (lf 1022439170599796748) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1237015) (lf 3178833) (lf 846753699786391564) (lf 1237015)) (node (lf 132504104607889) (lf 131955757736048) (lf 132504104607889) (lf 132504104607889)) (node (lf 8117504253868195217548) (lf 8855355991966666555450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 990873288526495764) (lf 7584194605) (lf 7584194605))) (node (node (lf 120956615032972) (lf 112159246352389) (lf 8191201123528620867598) (lf 120956615032972)) (node (lf 94905178124558541550665770) (lf 954865386187603998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1098999269653364932) (lf 954876384391053388) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023669) (lf 91266109194272) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1630343) (lf 8523751489) (lf 1022420481317765168) (lf 1630343)) (node (lf 15503532199) (lf 1080963973643681797) (lf 882790193923620890) (lf 15503532199)) (node (lf 4362575905) (lf 9298086849239174463532) (lf 4362575905) (lf 4362575905)) (node (lf 14967038159) (lf 9372081023002843512934) (lf 14967038159) (lf 14967038159))) (node (node (lf 13892722831) (lf 3440941) (lf 1130512371275055172) (lf 13892722831)) (node (lf 6936768500368374268044) (lf 1035940071326973957) (lf 8191210143922015158310) (lf 6936768500368374268044)) (node (lf 5973286981) (lf 1144040757645852724) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 792711606386950158) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551422750854) (lf 3244381) (lf 846753701665669132) (lf 7896026205551422750854)) (node (lf 93091568025198314593337364) (lf 1035953265466703877) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609573945543) (lf 9371927876426256826426) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906480301) (lf 1130500273559961622) (lf 15906480301) (lf 15906480301))) (node (node (lf 34636696870935) (lf 1080950779503951877) (lf 8117360107336654782484) (lf 34636696870935)) (node (lf 1548349) (lf 954876381304045598) (lf 1548349) (lf 1548349)) (node (lf 1108007568553853078) (lf 9298140910026889052236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 138001863180320) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1187973) (lf 3326217) (lf 1130524464560963632) (lf 1187973)) (node (lf 7046897705) (lf 117660227526714) (lf 846767993437601824) (lf 7046897705)) (node (lf 97322144410151951708749891) (lf 9371972904725949218860) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14899970256) (lf 1130481581190922252) (lf 14899970256) (lf 14899970256))) (node (node (lf 5436219409) (lf 3211577) (lf 1044943972181237830) (lf 5436219409)) (node (lf 12819193999) (lf 14363033605) (lf 8191345264005464424508) (lf 12819193999)) (node (lf 6107521091) (lf 963882482657755190) (lf 6107521091) (lf 6107521091)) (node (lf 15638241449) (lf 990869989991612430) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269787) (lf 3228009) (lf 675618015336906766) (lf 1269787)) (node (lf 101717107859607) (lf 1144040758250029158) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396716465226540187664) (lf 9371864829330008408128) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114718415) (lf 999881587292880918) (lf 17114718415) (lf 17114718415))) (node (node (lf 855771350710796430) (lf 116559776358444) (lf 8117261029244364079126) (lf 855771350710796430)) (node (lf 12953559213) (lf 9371927861033094037534) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357895706) (lf 1144031966921736270) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023639) (lf 747687704741068836) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1138823) (lf 1007675) (lf 124805576327204) (lf 1138823)) (node (lf 12013838499) (lf 14228168756) (lf 6936768487716607623190) (lf 12013838499)) (node (lf 140200686117047) (lf 6863008545114027376684) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832853197) (lf 1135033564162654310) (lf 14832853197) (lf 14832853197))) (node (node (lf 13624254603) (lf 3211543) (lf 936852083230507068) (lf 13624254603)) (node (lf 1532075) (lf 117660630163520) (lf 1044938474622779424) (lf 1532075)) (node (lf 125908377247941) (lf 117660629598260) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 1022420478901846028) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 12013756563) (lf 3227975) (lf 7674512144379207122956) (lf 12013756563)) (node (lf 16174686381) (lf 139652204838917) (lf 16174686381) (lf 16174686381)) (node (lf 100344827885064449117683724) (lf 7527136375461634375738) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958091) (lf 855765299705135124) (lf 1958091) (lf 1958091))) (node (node (lf 8043618172539877081226) (lf 3391869) (lf 78071231414286) (lf 8043618172539877081226)) (node (lf 11511056563710617518104) (lf 864777994169122846) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14295916739) (lf 8412697187890150195264) (lf 14295916739) (lf 14295916739)) (node (lf 1085497268139327664) (lf 891797395259047962) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1155205) (lf 8523800639) (lf 1022424878693253158) (lf 1155205)) (node (lf 8412490009117514285188) (lf 864791188308672517) (lf 8560145016600784257046) (lf 8412490009117514285188)) (node (lf 35738356260897) (lf 963875884916801580) (lf 35738356260897) (lf 35738356260897)) (node (lf 16980353237) (lf 9298185953719744233562) (lf 16980353237) (lf 16980353237))) (node (node (lf 13758505101) (lf 3195173) (lf 1130512370872401982) (lf 13758505101)) (node (lf 103915728511147) (lf 1144019867529101376) (lf 8117414159328276348964) (lf 103915728511147)) (node (lf 127008023109831) (lf 139652204838964) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 1130484879860072462) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256632915856673923078) (lf 3178841) (lf 990868890009731084) (lf 10256632915856673923078)) (node (lf 3959857203) (lf 138552827502716) (lf 3959857203) (lf 3959857203)) (node (lf 1695823) (lf 981901279482298426) (lf 1695823) (lf 1695823)) (node (lf 8389501005) (lf 1044959918052671508) (lf 8389501005) (lf 8389501005))) (node (node (lf 1302559) (lf 126452897726469) (lf 990869989521817614) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 9371783745845017919518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003002017000365523092) (lf 981901280690257996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 124806381305888) (lf 2007219) (lf 2007219)))) (node (node (node (lf 204817) (lf 3227907) (lf 1130507971886301232) (lf 204817)) (node (lf 15503646887) (lf 1135007169977434117) (lf 1044919782924877850) (lf 15503646887)) (node (lf 4362477601) (lf 1080980470345105452) (lf 4362477601) (lf 4362477601)) (node (lf 14966972575) (lf 137998642208788) (lf 14966972575) (lf 14966972575))) (node (node (lf 13892837519) (lf 3211569) (lf 138001863344196) (lf 13892837519)) (node (lf 8707709974640019669132) (lf 1135019265209892940) (lf 8191183127821809025072) (lf 8707709974640019669132)) (node (lf 7047159881) (lf 7084387493895012302902) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 846754801915494414) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3825410071) (lf 3514795) (lf 891789697939456012) (lf 3825410071)) (node (lf 1499191) (lf 1135032458745249797) (lf 1499191) (lf 1499191)) (node (lf 122609573945487) (lf 9298194943326812946490) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523751535) (lf 1022420479572934678) (lf 8523751535) (lf 8523751535))) (node (node (lf 34636696838159) (lf 1134993976576671774) (lf 8560145015501272629268) (lf 34636696838159)) (node (lf 33539064504365) (lf 9371873817837565493278) (lf 33539064504365) (lf 33539064504365)) (node (lf 23086178328) (lf 9371972922318135263308) (lf 23086178328) (lf 23086178328)) (node (lf 2072821) (lf 124808529051680) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1253521) (lf 3260685) (lf 1044931877553332272) (lf 1253521)) (node (lf 15637749927) (lf 1080966172666970117) (lf 846773490995822624) (lf 15637749927)) (node (lf 13624729795) (lf 9372026947921477763116) (lf 13624729795) (lf 13624729795)) (node (lf 1802448) (lf 1022399588180606988) (lf 1802448) (lf 1802448))) (node (node (lf 11879456909) (lf 3326265) (lf 1130525566220091472) (lf 11879456909)) (node (lf 1071961176731369638) (lf 119860995244037) (lf 8191291221909447508030) (lf 1071961176731369638)) (node (lf 13758980235) (lf 1080980471016194102) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 675621314609987604) (lf 893027) (lf 893027))) (node (node (lf 10404224882845061103626) (lf 3359083) (lf 6493947546356924235790) (lf 10404224882845061103626)) (node (lf 105015642841239) (lf 1144046255673950320) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448521) (lf 8412643144694621651008) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913457) (lf 84669039378458) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 999903581552427150) (lf 1026915281966759980) (lf 792716001010778134) (lf 999903581552427150)) (node (lf 1564735) (lf 9371972897029367824414) (lf 1564735) (lf 1564735)) (node (lf 121510733373595) (lf 9298239990318203011150) (lf 121510733373595) (lf 121510733373595)) (node (lf 17114783927) (lf 1130500274499485732) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 90119) (lf 16443580601) (lf 1130506871569350692) (lf 90119)) (node (lf 1297071879269629976) (lf 1135001673023848492) (lf 936831191234117654) (lf 1297071879269629976)) (node (lf 69823350956087) (lf 9372026940224896368670) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 131955758366832) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1646761) (lf 3244303) (lf 101161714253880) (lf 1646761)) (node (lf 15637815465) (lf 1144016568994218042) (lf 990888681219162144) (lf 15637815465)) (node (lf 55530505150531) (lf 1135007169977434164) (lf 55530505150531) (lf 55530505150531)) (node (lf 1876195) (lf 137998104789004) (lf 1876195) (lf 1876195))) (node (node (lf 1543675923) (lf 3506491) (lf 1044957166320771166) (lf 1543675923)) (node (lf 1450033) (lf 125358553735268) (lf 8117459212916736180292) (lf 1450033)) (node (lf 14698504331) (lf 1144031965311123510) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 738671709393289236) (lf 811051) (lf 811051))) (node (node (lf 10671579275) (lf 3285391) (lf 7305604285601620901902) (lf 10671579275)) (node (lf 7010591510958326464662) (lf 1144052852273938439) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948557) (lf 981901279884951616) (lf 16174948557) (lf 16174948557)) (node (lf 111225344864161882050265136) (lf 792718203456716826) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1335435) (lf 2072701) (lf 1044925280483565604) (lf 1335435)) (node (lf 1351717) (lf 125351036878853) (lf 828744800714293270) (lf 1351717)) (node (lf 105015911309471) (lf 9371765739143089799212) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853205) (lf 1080983771698561114) (lf 14832853205) (lf 14832853205))) (node (node (lf 7453250302387237781643) (lf 3162395) (lf 138001326473276) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 1026926277083037760) (lf 990899676335603744) (lf 26941055131661)) (node (lf 8412670172896167501956) (lf 1144019866924613684) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307497435301) (lf 1022424876948422668) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1243006692703223812) (lf 3440973) (lf 7231799293808627335180) (lf 1243006692703223812)) (node (lf 16174686353) (lf 119861129830490) (lf 16174686353) (lf 16174686353)) (node (lf 112713566560397) (lf 8486367067296275890234) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 891794096724164628) (lf 2056363) (lf 2056363))) (node (node (lf 14832328845) (lf 3359103) (lf 6936768483318561112078) (lf 14832328845)) (node (lf 12416639129) (lf 6863008537417445982238) (lf 12416639129) (lf 12416639129)) (node (lf 14698569923) (lf 9298185939426093072448) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 1022438072027676698) (lf 974947) (lf 974947)))) (node (node (node (lf 122887) (lf 1148555360443678942) (lf 124805710544934) (lf 122887)) (node (lf 56628540153895) (lf 117659959091254) (lf 8191345243114743496726) (lf 56628540153895)) (node (lf 35738356162593) (lf 9371810775139363586092) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 9372081016405773746266) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 43432789794827) (lf 3162407) (lf 138001460691006) (lf 43432789794827)) (node (lf 97318390243469) (lf 116561923375111) (lf 8117450188125295378468) (lf 97318390243469)) (node (lf 8486466157489704943750) (lf 1080983764853276724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 78071969611790) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 100615985488019) (lf 3342681) (lf 8117315066942334484492) (lf 100615985488019)) (node (lf 12550824099) (lf 1026940568519524357) (lf 12550824099) (lf 12550824099)) (node (lf 52232104501263) (lf 1035945574522470458) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177933) (lf 137998775877654) (lf 16175177933) (lf 16175177933))) (node (node (lf 18144022421519) (lf 864777998799732766) (lf 675621313871790100) (lf 18144022421519)) (node (lf 105015911276699) (lf 9298023791147809767454) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976533143) (lf 1144030867275890764) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 124807186710560) (lf 2056419) (lf 2056419)))) (node (node (node (lf 598057) (lf 3514795) (lf 1022425978875985968) (lf 598057)) (node (lf 3825541159) (lf 864793387331960837) (lf 990876586591584282) (lf 3825541159)) (node (lf 869299194305118384) (lf 1135024765385277484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140202699579599) (lf 138000521257008) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473615) (lf 3391797) (lf 1044942872669610052) (lf 3288473615)) (node (lf 12819243175) (lf 117661569704014) (lf 990888681219489840) (lf 12819243175)) (node (lf 15638012101) (lf 7527136373262611120182) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 1130511268139532302) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3825475609) (lf 3539301) (lf 6493929531958414721038) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 1144039658738401380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8781650092566125297806) (lf 7600977398250670227520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194343) (lf 891795196235792406) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014032031887) (lf 837764097616855084) (lf 6493947550754970746902) (lf 105014032031887)) (node (lf 68723839311917) (lf 1144030864188882974) (lf 68723839311917) (lf 68723839311917)) (node (lf 52233044189267) (lf 981901280824475726) (lf 52233044189267) (lf 52233044189267)) (node (lf 16443547861) (lf 120952923586592) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 286739) (lf 135256306679992) (lf 882795693562429476) (lf 286739)) (node (lf 1335331) (lf 100064484048948) (lf 1044917583901622294) (lf 1335331)) (node (lf 69823216705567) (lf 864785690750517292) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956382669815962) (lf 1035947775290556506) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1812045835) (lf 3178773) (lf 855787289937690684) (lf 1812045835)) (node (lf 3959775267) (lf 927847085280706624) (lf 882806686598234144) (lf 3959775267)) (node (lf 11953940561512800755716) (lf 117660226895924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 1022408384273760268) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3359043) (lf 6493893502061884063756) (lf 10134659219)) (node (lf 11216124826914660876304) (lf 131955623329797) (lf 8560226107782356140102) (lf 11216124826914660876304)) (node (lf 51132458688525) (lf 8855464076158700388406) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022408384810631188) (lf 1958125) (lf 1958125))) (node (node (lf 14698111123) (lf 3359091) (lf 747675606019473422) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 954857689606094878) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16174948497) (lf 1135023667215827008) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856689) (lf 846761398985261082) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597603) (lf 114852565098911132447113276) (lf 1130500274633703462) (lf 1597603)) (node (lf 55528894341157) (lf 138546787024901) (lf 7674692293861860409366) (lf 55528894341157)) (node (lf 140200551866527) (lf 8043618180232095678508) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353237) (lf 1135032464785244260) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3244321) (lf 999902478013808700) (lf 81000834017446539126980612)) (node (lf 33538124849165) (lf 1035933476472012864) (lf 1044956066809085984) (lf 33538124849165)) (node (lf 12027628456416746422278) (lf 1135019264605519924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9003056068993060733092) (lf 1022431474018287628) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14295408787) (lf 3440975) (lf 747674506507845644) (lf 14295408787)) (node (lf 132504104607917) (lf 126458199326725) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323533) (lf 954875283671449658) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 81370504953876) (lf 7584194661) (lf 7584194661))) (node (node (lf 14832607381) (lf 3473791) (lf 6936804512115580141582) (lf 14832607381)) (node (lf 1531963) (lf 9297978755151535980574) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 9298239982621621616704) (lf 117112149942421) (lf 117112149942421)) (node (lf 811059) (lf 90166597550112) (lf 811059) (lf 811059)))) (node (node (node (lf 1171591) (lf 9408965512754617893054) (lf 828759095103651888) (lf 1171591)) (node (lf 10847144912192706764806) (lf 1026920779524898870) (lf 828746997589868570) (lf 10847144912192706764806)) (node (lf 4362575929) (lf 8855355984270085161004) (lf 4362575929) (lf 4362575929)) (node (lf 14967070927) (lf 9372026978707803340900) (lf 14967070927) (lf 14967070927))) (node (node (lf 9961593097067841052678) (lf 3309863) (lf 1044959920871243838) (lf 9961593097067841052678)) (node (lf 103915460010125) (lf 981896874993221637) (lf 8117360117232259432486) (lf 103915460010125)) (node (lf 5973286983) (lf 1135032458745249844) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 1022407284896333838) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7895918115861830975622) (lf 3490139) (lf 828739303156154380) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1135026961791287386) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300615) (lf 8412697184591615311930) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906676909) (lf 1022408384944848918) (lf 15906676909) (lf 15906676909))) (node (node (lf 52229017165839) (lf 117658348478494) (lf 81369766297620) (lf 52229017165839)) (node (lf 9224227824150619963546) (lf 8855355976573503766558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917328870719638) (lf 1135024767532761164) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1859763) (lf 138001460477984) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1253511) (lf 3227913) (lf 138000521166896) (lf 1253511)) (node (lf 7046766629) (lf 927843786745823290) (lf 891802890870751264) (lf 7046766629)) (node (lf 106115624272048) (lf 9371927868729675431980) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371950412022486253726) (lf 16845135960) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5435957261) (lf 3408183) (lf 124807858028614) (lf 5435957261)) (node (lf 16040583345) (lf 1080977167783411717) (lf 8191210156016643063868) (lf 16040583345)) (node (lf 5302231115) (lf 9298023804341949300790) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 78071970070542) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12416393367) (lf 3457383) (lf 7231799294908138962958) (lf 12416393367)) (node (lf 105015777091751) (lf 1135033558995271782) (lf 105015777091751) (lf 105015777091751)) (node (lf 44535523155985) (lf 8412634137495366893632) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 82470016581654) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606218043535) (lf 918828887084204037) (lf 7231817313704694988822) (lf 122606218043535)) (node (lf 139101174472891) (lf 8412697169198452523038) (lf 139101174472891) (lf 139101174472891)) (node (lf 52232909905947) (lf 1144030867410108494) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986798647) (lf 138003608223776) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204357) (lf 1024123) (lf 1130512369127571492) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 105562042269748) (lf 6936723451720333836310) (lf 87650737709102135901454371)) (node (lf 106115691405471) (lf 1080958476085526572) (lf 106115691405471) (lf 106115691405471)) (node (lf 191323345494106) (lf 1080989269122482276) (lf 191323345494106) (lf 191323345494106))) (node (node (lf 9597722763) (lf 3293461) (lf 1022424880169648188) (lf 9597722763)) (node (lf 12550774955) (lf 116561117970439) (lf 855787287454646304) (lf 12550774955)) (node (lf 117111747322053) (lf 1144016568389681204) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280612) (lf 828739303894351884) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403111059) (lf 3293509) (lf 639588118806249484) (lf 10403111059)) (node (lf 11879686313) (lf 138552693268604) (lf 1044956066809086040) (lf 11879686313)) (node (lf 51132458639373) (lf 9298239977124063477814) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 828743701940862996) (lf 1941675) (lf 1941675))) (node (node (lf 102815008776339) (lf 3187075) (lf 855761998686978062) (lf 102815008776339)) (node (lf 31339772813337) (lf 9297933719155262193694) (lf 31339772813337) (lf 31339772813337)) (node (lf 6107586579) (lf 1080981571198910528) (lf 6107586579) (lf 6107586579)) (node (lf 1085498367919587504) (lf 1130507970409906202) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 172037) (lf 1139548160517701820) (lf 1130506871703568422) (lf 172037)) (node (lf 125905692565667) (lf 139646903238708) (lf 8560136009401529499670) (lf 125905692565667)) (node (lf 17114325151) (lf 7527136367765052981292) (lf 17114325151) (lf 17114325151)) (node (lf 2072797) (lf 1144046261109768304) (lf 2072797) (lf 2072797))) (node (node (lf 13758472331) (lf 3359011) (lf 1130531062436134972) (lf 13758472331)) (node (lf 90673421238057828838834188) (lf 1135012668140126272) (lf 6936804524210208047140) (lf 90673421238057828838834188)) (node (lf 118211393167559) (lf 125358553464884) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029942616103) (lf 1044912086344032268) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 84022336846697872777953286) (lf 3244369) (lf 882782497342226444) (lf 84022336846697872777953286)) (node (lf 8855301943827363070096) (lf 138552827412485) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8707854109071898132620) (lf 9298077849736501100602) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501029) (lf 1022438071625023508) (lf 8389501029) (lf 8389501029))) (node (node (lf 120958896783508) (lf 119855827861509) (lf 8560136005003482988558) (lf 120958896783508)) (node (lf 94905178124558541550665754) (lf 8412553054010376405022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 990909030104334484) (lf 963883583645794380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056437) (lf 124805710135328) (lf 2056437) (lf 2056437)))) (node (node (node (lf 139271) (lf 8389533761) (lf 1130506872374657072) (lf 139271)) (node (lf 12282290339) (lf 1080963975053443126) (lf 936833390257373210) (lf 12282290339)) (node (lf 35737953509409) (lf 117661972660268) (lf 35737953509409) (lf 35737953509409)) (node (lf 17114587351) (lf 9372081028500401651824) (lf 17114587351) (lf 17114587351))) (node (node (lf 10671480971) (lf 3457325) (lf 1022431477776384068) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 1035940073541779532) (lf 6936804530807277813808) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 1135039055815114804) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022413881966198798) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1253401) (lf 3342685) (lf 8117423153333391573004) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 1035953267547095140) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405666967751) (lf 9298185936127558189114) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007367613317292) (lf 828744801452490774) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 52228882915351) (lf 1080950781048127518) (lf 7305766418486741418004) (lf 52228882915351)) (node (lf 35738222026805) (lf 963883580558786590) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798001593970114710) (lf 9371927886321861476428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 108858295500832) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1253509) (lf 3178765) (lf 999895880944042032) (lf 1253509)) (node (lf 11342766245) (lf 1026922978548154426) (lf 882796790993436704) (lf 11342766245)) (node (lf 13356277955) (lf 9298194935630231552044) (lf 13356277955) (lf 13356277955)) (node (lf 1818844) (lf 666609717308719116) (lf 1818844) (lf 1818844))) (node (node (lf 9731956877) (lf 3227961) (lf 1044959921408114758) (lf 9731956877)) (node (lf 12819161231) (lf 14363033733) (lf 8191237178713918963774) (lf 12819161231)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 1130524462279262222) (lf 16175145161) (lf 16175145161))) (node (node (lf 50031738740763) (lf 3260777) (lf 8117243010447808053262) (lf 50031738740763)) (node (lf 135802102669479) (lf 1135039055815114757) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396716465226405969936) (lf 954876383585747008) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2089199) (lf 1130525562327777302) (lf 2089199) (lf 2089199))) (node (node (lf 999886538786652302) (lf 117659287986220) (lf 8191048005539336503318) (lf 999886538786652302)) (node (lf 16980123837) (lf 8486529181489698734110) (lf 16980123837) (lf 16980123837)) (node (lf 104576584816600607743361050) (lf 8412697195586731589710) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023607) (lf 1022408385884373028) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 1204359) (lf 2072827) (lf 137999715860516) (lf 1204359)) (node (lf 11476983971) (lf 14361722885) (lf 7010555464011580047382) (lf 11476983971)) (node (lf 12953575583) (lf 954863188103839788) (lf 12953575583) (lf 12953575583)) (node (lf 16980353243) (lf 1144040763417411686) (lf 16980353243) (lf 16980353243))) (node (node (lf 10403045515) (lf 3227927) (lf 1022431477239513148) (lf 10403045515)) (node (lf 1400971) (lf 117660630179904) (lf 891817184522125344) (lf 1400971)) (node (lf 7822338331541218279556) (lf 981890277923356724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132901) (lf 855760901658624012) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14161240211) (lf 3260743) (lf 675616912067182604) (lf 14161240211)) (node (lf 12953460905) (lf 139652204896382) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939109294114947084) (lf 954868686601584698) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 1022421578950361108) (lf 1958059) (lf 1958059))) (node (node (lf 10403094669) (lf 3416479) (lf 990869989521358862) (lf 10403094669)) (node (lf 106115288719529) (lf 918821190502875166) (lf 106115288719529) (lf 106115288719529)) (node (lf 14295916691) (lf 8855419045659984740416) (lf 14295916691) (lf 14295916691)) (node (lf 958563) (lf 1022425977399590938) (lf 958563) (lf 958563)))) (node (node (node (lf 1220741) (lf 8523604031) (lf 891803992328814630) (lf 1220741)) (node (lf 1026913085091496068) (lf 864791192939266102) (lf 8117450180428713984022) (lf 1026913085091496068)) (node (lf 4362592317) (lf 8043645201829859950636) (lf 4362592317) (lf 4362592317)) (node (lf 16980353229) (lf 9371972930014716657754) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758734477) (lf 3227941) (lf 1022431477373730878) (lf 13758734477)) (node (lf 97318390292621) (lf 927853678659469317) (lf 7231979450987862016036) (lf 97318390292621)) (node (lf 7896134315035445444742) (lf 131955757547572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 675618016075104270) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 118207768879251) (lf 3211609) (lf 6936714439023520940044) (lf 118207768879251)) (node (lf 3959873587) (lf 139652339056645) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784583) (lf 1035944475010842682) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389500973) (lf 693636812631130134) (lf 8389500973) (lf 8389500973))) (node (node (lf 18144022454295) (lf 131950455947269) (lf 8191345238716696985614) (lf 18144022454295)) (node (lf 105016045559987) (lf 7600923336363444011038) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098999269653250196) (lf 1026937276964044876) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056439) (lf 138000520839200) (lf 2056439) (lf 2056439)))) (node (node (node (lf 335889) (lf 3260675) (lf 882802290632196144) (lf 335889)) (node (lf 8486322021408760414342) (lf 1135007170581987382) (lf 8117360110635189665818) (lf 8486322021408760414342)) (node (lf 106115691421881) (lf 1135023665873649708) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587295) (lf 137998776426518) (lf 17114587295) (lf 17114587295))) (node (node (lf 7600770206283894702214) (lf 3244337) (lf 990899676805562436) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 1144026463994478597) (lf 8560118009296671146032) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 954865387798216758) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 1022420479036063758) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5972893719) (lf 3375461) (lf 7010429358823966933006) (lf 5972893719)) (node (lf 34638441930791) (lf 1135032459349426276) (lf 34638441930791) (lf 34638441930791)) (node (lf 131405666967695) (lf 9371981919621785370682) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 1130506870629826582) (lf 7584211023) (lf 7584211023))) (node (node (lf 52228882882575) (lf 1144001175697211422) (lf 8117450179329202356244) (lf 52228882882575)) (node (lf 68723570860085) (lf 117661972545566) (lf 68723570860085) (lf 68723570860085)) (node (lf 189121973256216) (lf 9298239989218691383372) (lf 189121973256216) (lf 189121973256216)) (node (lf 2007269) (lf 138002668584992) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1384593) (lf 3293453) (lf 846777891659677752) (lf 1384593)) (node (lf 11879653541) (lf 1135009369605242938) (lf 855780690384781344) (lf 11879653541)) (node (lf 14161600707) (lf 9372080991117006307372) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 693631315072991244) (lf 827491) (lf 827491))) (node (node (lf 14026940557) (lf 3359035) (lf 124809334456408) (lf 14026940557)) (node (lf 1071953479747289230) (lf 119860995596378) (lf 999903577189843006) (lf 1071953479747289230)) (node (lf 13893198019) (lf 1135023666544738358) (lf 13893198019) (lf 13893198019)) (node (lf 893003) (lf 693635713119502356) (lf 893003) (lf 893003))) (node (node (lf 10404368998033136959498) (lf 3391851) (lf 6789095451536813932558) (lf 10404368998033136959498)) (node (lf 100617327796375) (lf 1144046255204073479) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178595529) (lf 8855365002464456196160) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210993) (lf 124804904779802) (lf 7584210993) (lf 7584210993))) (node (node (lf 8191210140077751713934) (lf 1026915282100977708) (lf 828744798566613014) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 8855473070163815612446) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066955) (lf 9372026966613175435342) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577781975) (lf 828752498033885220) (lf 16577781975) (lf 16577781975)))))))
set_option maxRecDepth 524288 in
private def p34406 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a9c193945f96ce02244298aa8a8bb178c438c06910e2250aa2dce0d0c26161c6df5449a89221baa28c4d902d2178ca26c577128251264c98936a8871efc3db8808a193013c1824f97932622fa5b3cb6516ce0222751c7c70f7e1c6c41287b70dda1e5c40586ab08ca0b141fd4ddb8f7e1edc4068f97034a208472888251aae51245af8ddb07ea117c23283a9048631cc751905d055640326edcf9703520694a2888211ca220946ab944916c22d7c6d394591f9e3a8c864845d20ba510ca268ddb0a2a4302a2cc8210e4e1c6c4128439074a0e9c1b783fb063a1e643cb82ff0dee03ec0444f97904a355c4118e3d28a22fec0bb88211ca251247cb945708be369c1fd831d1f1611747c054578f7e1edc40654518f7e1edca28880ca8ab0c9c044545196c22d7c38d944b0f321e5c14486f728a2514e2c78088a8a31c6ca2587970dca39243cc856b104239444128d57289205bca2885811bf551464108e510fd61d844118e3d102a1f243df864309e621044d7898d1262152425485d31c5d513e5b088231c7a208472887c90f6e16042c78dfb270e190c83d86710b723862a25c7bf0f6e512c33d86591c5d51363df87b728971e4c404544987fa10342018d111b4e0e8ca23c32508dd51163218df2a887161c33e54419b4e1cfc6204333866a0ccc044543f863a50f63b68300a877207c31e9324a8730ee4a1885f8a86f168423f84be8b7f0e441c4811702de053a2dbc5b70f7616faa1ac47f08ee16d299bc18907e24cdaa19c349068e13e29f0c8210eee4f82a18c909121a25429d8c82327614ebe40f93aea817502c424542f921a2422a16c98d12dd108e32f8422a76b1c349da8904a767207420693b2a857207419f840b076950a69a5899aa84f20741ff93b2a6b720742008177284a0edc385935aa84b1004994542387da06544a7542184ba0bfaa0fc0f901bd507639087cd0c19506e27b8532a833139c044541789f6166c311860ca7a3209498f83d126420d1c1a493d0914f265c4535415840a133ca09c8b1282321c4034531f904a1ca415082a3263d23de4c988f692ff25fc4cf892ca81f251447dc95b11f521a643488d2a81b1d1c3ca540b8f8a0f2aa04c76d0f31501e4c1870ca80b1da44235403864a50063b682fca79f20943e8834706924f3c307499d904a18243e883d290cb21944ce494f904a0a744a753ff853a1caa2b3c0dd0acd4ff62cc85d0a7f71ef43e885b8a7f3209414e842d0eee0f2c3e2884ea7eb1d549fa53f7852e0fc49fac0bf05b54fce4d48948a7e312f498d53ef8fca18f441a53ed87e6209499e53eb8ed64dea9f4c11702a94f9e3f285b88bab16742cf80308b9f17543e185cea7cb140c27f80308d831a0436053c589ee4f129f1c7fb108d4f862168848a7bf10cc42453dd84fa09dc35553db90d225f438653d98cb219ea9ebc82f0e1a266c4d4897c929f10541e7486790ce253a9eac0bf05b94f4e4cf894aa7a3141c9e7c505006113e627e84f900614f362b6851ea6934d244a553cb8daa1afa9e4d3b713594f1e345868d006124a64c68928a67b18cc99e53c58eaa4dea9e1c74d0e554f060c483d2a77f037414e842b06014ef614e8300a7771a1c3a7937aa7534ea44d353b987da0f2a9dbc99512d94cc6998870ca76b26344c153b3867e0ed29d8c7e50c4a20c29d7c62f0fca20c29d6c91b12e14eae4a493a99352266a9d3c77304bd4e960878132a74711041cd53a1873a01a447c8871930e21c29cfc47709814e76021809d0a4e03029cdc04104ee086411f539986e20eb2092c16102120494103939791224e564cc88ac8307168430441818306002c0c0539381d6080a9c8c11502261f4a9c7c05f00b6023c055538d829a200c0a7531b90024c6a9c5c4e10aae16429c4c7c50fa217329c3c03f02e202229b8c6c709c64dc29c2c21904754e0e10c823ca703015423e84f7097d4dfe343868b09414df69bd872b104606729bdc825052e1caa9b8c05326e14de6029827b01114dde3bb8438a6eb180c395537385261d5427d872aa6e3097c01784c2a6df01542718088a6db11941658336a6d7237445ec999117900660298018a6cf09dc9b353698dda32829b3c0530432097a9b2c05304f6006612f80190111246e4cb891aa6bb20843f8935ca6c7161404453618cbe19da9afc8170dfe17d41db89490f4621a44cd882e8dff205c47f890710d2219c4cd894f0be617d43d086ff105d4d763bb842110914d6e3d885f6a6b3207c31b83f70fba20d29abc3a9075602229aac3a3083211aa9a9c8190fda1044420535189d2022237ec6fd105e266c43488ff131e0ed438387b28dfb1bf438087b3076a26444ca8902a69f186c33b534d8b36186c99dc8230c9e4cea9a5c9a911fd4d2643289aaa63b4c7430753398cfe1f6c39d9338a68f052c2e85345903e1d4c1fc87dd10654d0e34386a8a683200c3e9533f904613ec306533d8ea220da1dec1770779198641185a10cc24cee28086069203267c4805339845e1a6a99bc297079d4cd6441899712694cce28085a10c1d4cc64cf897e88472084211884ca65f0cfc1dd532d86820d1c12f532b88ee137c3ef87e109454ca640d817707714c9e4d489a6a64b1f9441c532390ce26c2990c60d0fa20f4298fc60d263b169c2d48030a6371a243b9825d0da14c6603e8083066d) (ReplayFast.packedGroup 6 0x3d1c08380371fca415c7ea4d578f7e1edc40687930dca1be4369868f0b0e129c6ab902f01124e1c0ab816f074e3d548378d8b0cfe20543e487bf104a347c674840d19423612837c8211b21418e078820c9eab11748378f5520c63c54083907b8076415e6928127209324fc81bc999112140be393871b1501355e393871b0756355a803c4ef0a393ee660d8f2187be30d2692c4d50bc531de509886c955f22bc1064a81809e014c17f4a61820e04e2519c7bf0f6e28cc4064879a72a21e2519c71b14661e64a2186f916c21c9c55783fd14c22a041d3946901112a0653083fd10421c9c38d8825060203ec9ab8c771b6635941ff8d1a94c30ff441087cb0f7e2094028805317122a041c8840d14c12abe38d8a3316c21c9c55783ab1a4a355e6ab93569a4b1c6c7514ccf867a0cfc6434b7586ce26b4478c99511e12abea21871b14661e6437286f9061a2d846678d251e4201bc0b783a70b022abc12f802f0d1e090c3e487bf0982174c5ba4d258e3628cc7514ccfa8861c6c51987990dca1be4186868f16c21c9c6678f2101fe349416c4f218e4e1c6c0448d57a6f2355a76cc7db1d2b26544c887b29a4b08fc010945291cf267c4734ccf8d1e1f2439387b700de055c0b8816f074e2abc12f8219005e0b5c16c81a5017e06c425085bd1b1e20844128ccf05ee10e40de8d251fca3efc7658fd51f024dac023809309aa03242f188871bb7264c4a04da7915635f64cb88829a4b117483790631db213540728cd38bc608144a08cd1932622ba667d05d08ba3f3a557c8210f921efc393871b104a0bfc17e843903e603742e88ccf1b322abc7f74ccf9046208471c8b6fa88a38a2557c45d20f528cea2186e50df21b4c1868b610f7e1edc4068aaf16de0eac0b783a7063a209463b868f0486333c5194c7798ee34ac2068cee98ef100c2038ce2946720941fd8c771b5635745198cd2999f19fc40a87c90f7e2dd4650c7eb0ec2174c2e88641095221049e486bc96eb20941fd8d4b1b3233046338a3387ae28ca5b7c6f90f7e1f24193808926de01442e98b3c955f20844128d650d1e0c9418e8db318fe0f641fd824319b628ce11790069427266443c48bf87c20f7c4f1430d96c21f1c3df871b104a1edc1868ca1117e1bb43cb87950d52202c35582850202010c0449379004201543658cd11466284c5358aaf199e0f7c50c4a138e361f1c3df86cb00aa20844128a13199e214c5ba4a1387ca0f6c5094a338e361f1c3df86cb00aa20945b78a81157228cc6674cd1850a0cbc11d4a3387ae28ca667d0b7206e1aec84d48bf96c21c6ca2b88bf050a1be43cb4b618f7e1edc37b8808917f32846688b61199e0c9445f4b61a8ae328438d87990f2e1b945b088210e4e1c6ca2f83a30b1e00646928d57809e0bfa692c7c90f6e4d5c9c380430b762c1a668cca10e3633443cc8d2516c32d7c5b094529a4b10ec410945e99a3328466888211d2933466508b5f16c25152667cb5f16c20ccc6d34ca1a8861bb41868821102a1c6c4128ca10f321e546679457074e19ec33e86410c220c7469288531ab2334463a8d1307be0cf43ec828d0e7e0ffc1da9429105d34961d383ab0dca208440a882526d236a46928da528d651043ec83df0ec21fac6ed4ccf8f7e1edc40688251aae2084728871b061a32843cc83ab074e333c6d383d70806424ca2584389943020c04287bf104a1edc6508d5728ae0eac66788091b4e1e4c1eb8d7d289d32864128821194235643df87b7101220343c983ab19a236a41ef90571afb11747e44ca1904620944299457075632846ce8d250b0e16041ef8d6f1afa184c32190ad0ce242c2186c7bf0f6e0c344064ea38b1e1e626edc82f27522102186cea31bb6208438d944305121bdc372830d1e421c6c22f846507461e642c793649e43517c3cc88bf1d2b214c1938b66917f2084a30430d9d2a3a8c6ed88210f921efc393871b104a1dec03b806f02ae0eac0b783a707f60a9418e946d205e0c3412288bf271e3f3a45fc0f108ba0c54459c8e3041a256c459430d9d46510c14486e51d2a01bc0ab83ab074e20941fd831d205e51b4152817100ee1dec7909459037a0c3441188210e4e1c6c7dc82ff08ba07cc06e8d9d1b5241243218d7c861b097c9cd82f7041e0c3446f88e31326256c45f88b326d6516c22e820aa8b73c147d9803704654dae07380f11d950c36186830f08ba039c7654f218e4e1c6c17e8fcf1e42097c9cd80f1006e083c806830f26d608ca817c82507560fec1d3816f02e201bc03b8ea31bb620843e487bf0e4e1c6c3cc946d205e4174122938fa8b20bfc0f985d11c62214c6ca4e95a8861b9437b82891d46376c393871b104a017c03194650f32519c03b806f07560e9c1fd82a528da516c122826304ca3ff482e8fbf059e516474a81bd05fe08140f388ad1f16266443c938ea8b70a2437b86e528ce05c41ea902f04d6516c22e8fb327363ee2a2dc3ab0dca1b4c1c98821104a34946d48da526d21a043b087eb0fb20cf41a986bf20eb50b4475502f90461f2439387b7205e4e6c16c81b10b72516c83a546da8d611242258fbea8d720844128d251b52103467554679042517c22f9466a8d303ec18054679042517c2c783a326cb1c9c38d936505f9517ea338853154e163ca2f54678b1e2d9aa32c82508ca518e18e83faa8c3)) (q (ReplayFast.packedGroup 6 0x31de3dc87c1101130a6117900496c3098c8264b3998ee01a2354c6a90fc22c5a585c06918ee02ca57fc3a308260e2256ec3f105b928ce2c3879492db1db43cb49418ed2212249cc3a3083611ba49ac9a911fe0ed2497c7670d9522463f88808911b1dac2c08794902b1fd4404471b8eda0c943cb46a990121fd459c45738fee202a186c687061910fe4b68995125d0c363ef86ed0d5108ae115830d007e010c3e487b711190c36186822b007e010c41087c90f6e16ec4298b1e861b08ac01e804128860c34393843f0f260b642c3803f00861b944118821102a1f2441287b70e3615cc446c5bb162d15ce39c803f008619fc4118821102a1f2441287b70ae51efe4c689628e3700fc021867f15ba1cdc2b9c7d70ae510fe115871b0f320c9421f45738b7629cc4fa8ac5163e2c2c57f83e1051a1d84278861327ad10fe01f80430f921edc2dd8a9484572d843df871b0f6e28cc1158799185225041158b6128861c6c3cc830d146630a444688910d1e24e421f831d104a303c1fd8fc8887f3f7c4128573087e518c7e448838cba19ea2b9c1bd0df21dec7e79457110602240b78f4705da012476580e9019e4cd42b9488381c203f407c85731d0e3b2c49a808d008e265c44180ca9273223444887b70f7e2d84a2186f90e3608ac3cc830d146630a43478821104a24e47568fcf1cea2032756c43f1f922094a3149398f6e1efc5b0871b0f322084412893901f202241768fcf1d5a34b45e4840b19e20e9c4064ead8f7e20943db880d074e3ab45d98cdd88223372756c40f081a2ea249ccb611fbe1dec76580e90ae624d44cb8883019a02340498e871f02069c0d28feb105a3f22066c0470199226e3b086bc911b3ab444887b70f7e2d84a2186f90e3608ac3cc830d146630a4347880d064e02240b78157270e223449c8f2d1eda041c77080e51dda0bb486081c9040e012444d4ee182de3db402481571dc243040e4820b113722ac4cb889b027124e604481570ef603cc2b98939130e22c410645738aea15cc26c84cd09a6142c87890dd08ee1282770c16f02ae20844128e7505da06f418e820b07f6303c4558f5f1dc2265c0248883019d223641088250ef611542258327063a02240b783fb2142429c7af909301e613640248e7505da15d40de8ee11276033c485888c90df264c43780689def51240344ef392c226544d048919d5a2242773c16f01113ab6519822b18521c6c3cc8b610f7e1edc4a0c33526ae2032448cb610a7a510c3728a33045630a444884c10052131438d87990df21f243df894101f2507c04481430cb217424a0cb6128861be4519822b0e361e6461488910a7a1b94260802f0f6e1efc4108727104a25044068e75064e02241d3825f060939d621c8327074e02224a0cb61288628cc1158c29112214f437293d90989224629e830d288628cc1158c290e361e6437c86d316c2208c41087bf0f6e3ab4026880d128239d426685410a7e22447f28ecb1fde03e43378089270e06f40f781571e0a3d1c08385e102723b4649e8ebd932e226a448c7bf0f6e203473a853f0a8213343bd80f31d7a0cc407e80f911213af63df87b7101a013429e8823104202249c3815702de0e9c75e8ed11ee63bcc8808f330cde07cc863844b041622ac4cb889b14c13b46044815719a53af64118821104a06f433784391eee07248664e75809a14f44118821104a43ec7ef84cf02d239d4044938702de0e9c7968f6d0bc224f44cb889b14c206f40e481cb0cde10e48664e7582d2133c29e88231042038407c8eed0a8e3c5487e494196c2510c37c871b04561e641868a3318521efc3db8ead101a1b4c3e4877b0ba605bc04480e1066203f407c889121f63f7c26781690bc225044c988af045628cc6148fdf041a081422a844b037a4284a2c90c091231f5c39b868f0cfe205426685411de63b2c73a8169006a17844a0893f1326266449b88910aee142c28a85131dee1a547738961094e12844ca85b1005e268475e823d105e04ac1a78ed09d5b08ac875830d288628cc614871b0f321f5c39b86f90da61a3c33f8b61102a1f243df87b70ef6203487884d91fb603cc0b48f550ba617840b78941127e02244c98999066203f449b88911d5a15dc01a85130a16145434a90d521e6258425384a1132a16c401789a11e5208f4417812b069e405a7aad0f104563f6c0b490eb01e6136429e8823104219ec78ac66f037a334a6c5cd6910a6371a614c71b0f3220843e487bf00a20154614945708ca174c6abcb451917214c54f4c29904220941928c2919162a1c4298a6a99170f6c1f0831d13d930a63e4805100aa1efc2e98725009e1c6c2b290a11dc2426c2a08ae684570c3451994430dca1be43698b610e4e1c6c3bd87930b1e355c54087bf0f6e20343eb87370d1e19fc40a87c90e4e02249ab938702ae05bc1d385bb0b72121430885290d2a12844b0802f08ee265412f823f134220bc1ea82d70455303e1888c2907be303a188c3e107d2322a115c7c90f7e174c41087270e36209417f82fd087206f40f3822b1f7e3c547fe8f8b08aa00dc1a781248457114c1158fb3055230f2115c0f1041622bc4588993130e250447083130622019c11585e3203d33461028cd1113d355e3c986f91aae1c9c38d8a810f7e1edc406868f01124e1c0ab816f1b16161c2534d8b9e0a) (ReplayFast.packedGroup 6 0x1514575401980ea01e403b871b0dca01ec00c806b064a1db43cc8a3f0da64d744e1830305fa0a2c394896312fa17b450789e7276517b63eb867f0e7e205c117833d126a1a5c4e3840d12c226a4529899511fe263c3f589a107761ecc41781750bda164c308860d149525f63eb867f0e7e205c5328a3716e60cec3f7822f0d2e271c4b089a9132a23fc4c789a1265e1ecc41781750bda164c308860d16a5258e3eb867f0e7e1db440b8a1114f22a1451d89c5045e1fac3b0833b01ba1a5c4e38a6f12c626a44c6896912fa269c475889b0d7e1c341a9854506be21024e1c7d70e7e1c6c37286d3064a1db43cc935d102e0ff420f89c5051a24d44e18a0f2856279e47f89a9133628a24e2c7d70cfe1cfc5088a79150a271451d822f0ec2160434b8a6f12be19244d489a726a5279600d89e3864a29a249ac28d045e0cf449a89c6932308ac03c806b00360c9438d86e5147e1b4c9ae8ee10c0a205c4f18a0313ce282c3ec8681067a1fac3b08a6913ca10344fe89a31342266c4c68995135225bc4c889a711361ecc42084a90b2619044fb8a218fea17324fec043061a27f439b8817105e28844fa4a69874610642374a3f864a1db414e841505fa4cb49dc4a2980860c3451487d70e6e205c4178a1d1443184451048bf807a01041ea8a3f117e28441f489e6947f0cbc16f4a3182c64e82510c03f008616da434c86911fd285e3dd880c93b71a24547401b8036276c50b49eb8fe225024edc60510a6006c1158a370fe2501432b8a2080373b843b68605102e010c186803f007a1f645188aa713d61cdc1f4822f00360fec534833d051a271c4d488ff077605d40d949c78cfe257c469869705661b4c1838796803728c400d8abb12631fc49f0401b9462276c770822b146218144f58043061a2a9c117801b147e01dc03c83ad126200fc019801700d60104545814d138e10448e992bf2572484c1cb810720ae4b02545c07700f20eb414e822b27821ef4406493180ee01e411586051462010c1868aa71dc227ac117801b075a28fc03a801700d6010403d842b029a276c498868920023d2c00c83631fed276e3fa8a9c926328c421589c704561814021830d154e3b844f5822f0036005c03b806b029a01e41d68a3f07d21cdc33f87d900ea010403d89db155a00643b08a8b078224c49a989a71352257c667869695174adc90883632565006e14e876d00820d0421283cb07a606540d48aa3169e006c545872b1657184c811401b954600f400a801b0082010c5a785091516160430992c72596144c8a14a318c0a0f943ec8ee1102e010c186822b16820fec4298a310fe22d9439b8b5e94630f9451888531dc2010c1868f29280a3ccc7a3822f0cae2caa7a3c07700f20eb402092b708b649b2799c65713ed3ca67708043061a3ca45b24a319dc21db4021830d0fee4f7c5188f2987ca1f6440b873710a62d7e5428a0b16be0cf4117828d088a11241a982b316db23ac46bc98d11ad2d7e5428a0b067a08bc14683b511fe26a446988e5056611641a94b418c0a3b84021830d00ee01e4115829d16da0eb45a08f290f8a1fc45af4f298c0a010c18693e114624f843028ee110a601dc03c83ad1e512d062168f330fea214c5a04f339dc2010c1868a3110a63ca24edc76d0dca1b2c17389da9e5329945058a7f199f1b4c4084b6d853a1814770876d00860c3411587f727be0d042128b5f87960f4c0ca81a914622d7c429804114162d4c1178b4f15c2184c2259272969f00f40218b4e96bf214c01e80410086282c1179141257e4b0c28b8ae1169f161c29d417d914e05f255bd1ff2326074c9274a8f8dca1fcc4974a5f857a1caa518c85316c9281e3b585810f31276e37287670f2d24c632086470c922a8c547933315391aa64c689308c0b010c1868b5f0cfe1aa436986e516da1814391871913b628c43ed8ee1064a4d745038b850e7608bc3f587610d2e257c4d488ff12d23ca435f824505f9276e30286a90da6010c1868b5f04562adc7708a0713b6297c5188a7f845e2d3a4edca07156e1f0438c87230f9e01049ef8b85146208bc1f1900507f6109480583d3081206244ed46058d521b945b686d300860c345af867f0eda3b84503873b0c0a0c949ae8b850fd61d8451887db045e1a5c4af89631352263447f896911d61afc1228f2908da11bc17e83d507260e8c14e8353199e29fa794c419082a297c53f828d07ba4eca302c043061a2d7c7708a070d521b4c55b8f290c0a297c5a78a309e5b1f442dd4b4f8e7619fc3ed83e306760e5434b894986a61c264b1898d11d518167948ee10eda1aa43728b6d00860c345af8075002a01ac00d822b0c0a0c1c3cc870906820a7421283d30e560c042a980df0b0e066c2844709956e281c0208a7f07b20fec22e926c8c0b1fdc55b8a070e761b4c33f8f2d14621f6c1f1869712be25844d4899512922354159828b0e121c2c146872b14fe0d049f0842507a61f4c5c281750c0a06242c98b4f13b6191c2fc4f2d8fee1cec369867f0f7a1f5440386971462257c4b083e3135226544b488d505661c141468a7f27c210945c283890fd6091435f4f299dc2281c021830d16be08bc5184f158f8a2032782c03f00863a1a776c28d07b2509a770c03d00820c7414982d89d9725844ca88d49d5b1c7c3cc4e878c6216da73ac6550cf5))) (q (q (ReplayFast.packedGroup 6 0x13c42fa50a78b9e17342d2814ca14319342d08606a1370a1c849c7df0df53cce39b882e9e531dd44234ca18eea3ca2585c47709852bfe0b393a0951f4ebc67e499189fe2642530c819194128a601a8b0a942f2074a1c46fd902e1bf24fbc28d1e65279e3438a28938701bc4e145bf8c0a16fa4d4c823263926660209384932f03cca2849959042502a4c9c2712745263e4129320877b20741de498d8d022a3a4c5c80313ed261e3fa89e686230f9c18849858f86285a4b1c82312c526060248a6091371a0444d497b86822bfa4bcc7f50ba525de0b7939892eb1d549ea496981fa4db21dcc81d07711a5633f86948d7b1a0435e4233807208ca11ac039046908c601c8230891700ec245448d80761232057c035015d02c601a80b0815700d405540ad806a02b2059c035016504ee024813a8273012409c413d809204f209bc049026d04a601b81288193011c06440cb808e032a067c047019d092e025824a849b012c126424980960922128c04b04a104ae01b812a891f00ec247424f8096093a093c037024d12c602684b08967013425944af809a12ba25ac04d09691afe34086be8f6726a43d94475935211d2439c9a910e525864d4896890bf261c42f4915930e2452466c987119923064c388c090fb261c43e495d930e25da470c98711c122264c38888923f261c48f485d9326217248ec99312e9232e4c988ca913f264c44f48939326224a486c993123923b648688ec91b7243446d492b92ba24aa4adc98d280d085e4c6821692b326344c548e9932a23a24abc99512c1242e48589569233242c48c4953921625ea4a3c90b128d24ee485893a9247242c491491392b625e2471c95b11c5233e4ad88ce9187256c461485b9332216a487c99912a5231e4cc891290b3265c42c48b9932e256245bc997118d1ece4c787b28e1b2614386487593021c3223ac90f08e9085e45c821690e722dc10b406990ea01a2436c87300d121ae436806890c721ac034401390c6004a42fc85f00252186430801290bb2174009485b90b6004a484c909121a41ee4d98840a0df1d6c34093ca933f191c2078177076e1ec440c83b90e161eac3828841129726ac4cf894b0bf10ed640e83b4876f20741db43bb903a0eea417c817105d210640c88408beb206c2fa45f9903617e22f8c81b0be117ce40d85f28bef206c2fb46978cfe1a5a34cc67f0d311a6e33f869a94df01545374a7780aa29da532c04f14c927ae41089ea928320844a05057809e507a497c689125d01ae3a3806aa09b1d549fb4b4f8e8e2d3a115c81f045540be02a9436a047209499b501f852650fa80bc82128093ff641093e29fdf01449c64feb80a64e9a7f2c81f26493f7e40f93ee9fb71a1c9ee4fd5807e4e927e4c055273d3efe3bc93be9f6701449f44f8b903e4cf20c1c82303053e0613b93829eef09f49b8425f80a6097a261c0550985131e02a84c68983015426044bf80aa12fa262c0550989212e410884a90932084424484d90422132423c821108d213e410884e847b010411e460b9046182a304c8230c110f4e41283d28c1f208c30746079046181a306c8230c1920d640f8834844b1a3411244838d16120a368c6890da1053e028814e82a301440a8415580a205520a9c05102a5037e02780de818300f40604133807e04ca0a6c05102991aae34386aa8d5f1a1c35746cf8d121b3a366c6890d991b2e34486ca8d931a24364423b808208ea121c041048508fe020823e8483010412044a18086128224fc043093d129602184a48947010c25144a78086129a1e5c82507950f3641283cc879f20941e743d1904a0f42356c6870d591ac634386b09073207c41c4837903e20da419c81f106520c640f8830950b013c5424a3b902e28ea7b9c823282d00860208020861b1d0c1864ee18e923b827b6c82328393d56021937e9e8f010c9954f3387c23cca4bfc54d12fe1c32799c1770dfe4ca242cc85900253ca641087f10cb6211a719c0a10e55333e261868b08fe1f4a5b9c7d302422baa5afc5a30b4a00c2575c72315d52d060b2907a95d71c8405393c6955b2ab4945845924f92ab622d845d25ad2a9e01680250a112a8e2408509004a16aa54ec1bb036e02640604a8f8ec21afa545c8190eca152c4208933a64624ca542c0fb0aa6299253bc54f14df11f42604a698aa219ba532c0a101bd294e344825d151d293e3ef8a4b8dda202251fc73b045e0aca51dc81b1032391a4d3c9a700aa173a514c68d0e4608fc16c4a1188b64a1a507c45908ba4a52501c7eb1c6527f60f9867a93ef19649a34935874e24d24f3c3a7028a0e324f2c1450b9d271e3fa89c58fc220324e1c1431385269e3fa85cf134e17424e1c7f50b9e174427089a788fe13024c8c47d0a0a174c33748138fc216ea408c8110f6a204a4c1c16f101925f63de880892df1f842d687d292c71f842cd87d2926b0e94044402180e2008411f48ffa2be47642a091d6917f4a7c8cb8541254118160288053072117b68cc920503a649522a2d2592416074c8cf406b8ed615ec3cc401b8fc2202200cc22b00f201ac302801b0e361b9451f88bf045601e4035801b064a1db43cc871b0dca28fc369935d0c0a205c021830d13221cfc4f2801914ee293c5ab8b65051a10343f793b30d021d844828909131a24344b789831366226c38688410b02) (ReplayFast.packedGroup 6 0x12f43644db9845e1f6c34b4cf99b7233e49e0c61127c619547038d490c5a05dc9e053e38c2218c49f74cf9837a179467c8413068218449f1865507da18d41e6817527814f8e30883ed0c620f340ba93e28f571eac4204db992a250bc0de85e519f236e4a2d94051ac2395ca1cd45f133d501630886310c6a219c4d28951285e50146a081772872517e1ea9354a8b706f42f28cf925af0d0420992d69def0fac77b5449874611aa6dcd4491b72195c6cb4db986ba06f42f286371b7151661d19368a87320bca1c873d067a32b2a2ac3a3138d5146380882ea89f0a4c16d544b85261caaa24c1bd288b0a2ca21c7fd08661ddc424544181d602caa1fc17707754fbe9f793e2a87320bc380873d077634d2a1bc5990fa550ae1178352a83b10a41a087fd283a2122a13c7e1074620328e9c93123a5507e25485d2a7f30a749f089950f8a06a41e953e38bea13cc6f553cb867e102c9e54cf9a7be33e49fb53a5a7ca1caa9c2ccf91b720a2c5f883ed27f239142088cc7082a4f7497783e918d54dae18c847099f34f8c3188cf89f9f0cfc9c74cf999f23f3c145861108224e946a08cb902ee0f7c9c74cf98c620fb47e7883b1b72184431a8e0716222c4c3fa936b19f219ec9c2858326ae2034238909b1021474e3188e229f9f18c48e98e2299f34dac67c8fcea7931f6439f93c8a83b1c7ca0bc3d303520f2a8e9cdb923a5504e04b8030a8171fcc3684db99b72501e3188e06a80b1f6465c4db99b724fde3188e10a7d30c642364db99b724f7e3188e209b7319549ae828b27be4f8c30886310c6a36e49f48deb27aa26ac9e985f527df05dc6a053e99ac6378420581770e7a4d7c1ef8cd8a7bf4f7c9f1c63117c54f7e32a935d0c2218c431a83ed26d54f7618c841508d94dae6dc8deb0516388c9ea89ab27a64dac2fa53d7826a074c2e984a90a994f563b29352a74b0cfc9d253d182da05329e5c95110ce50bc4d883bd0e0a4d4a9e4c3e9105d476603d91d8a78317d42788dcc9b7313cc2788db8a77f0a341f0942aa77302fc3aa829306320b6a9d5d41304054e9e1ef8ba0a74b0cec64953a38e520b6a9cfc33f076d4e3e37f83b6932b1ddc14e8994a71b1f9c26f84a0a6db16e42db933d8fce1282995c70b0bf149562cc85b8a1e712442da50c787e24cf2168c2d10e5542f63a786b0a0bb0f0421c4ef7852e0f2a314c4fb0c5218322b8cef70ae1403627d90f29fd718bc33b4d198c4219da52bc7f314ad0a2e1458d189f9f1fcc25e880d0756429a68cccfd1a1f18c433b4cf98f761ed425e85cc8ff311ec24f476f8ff21dbc4234ced882a4b02670c755017e14da49bc90d126d32161f6894e85174db41454a578dc6295a5d6c6310cf9296e2cd85b494b306549e84a578ee61b224d3c21d04750a2e145864d1a0525fe0ca83ed27a120f623b84be85170a2c68146cf826206ea2e0c5990b690a2e4d387ff0516021404384b90dd2202436786c90f763fac2e9802b02990a2e14587e119f90a2e67c86571a32269c3ff8d090c82202440686e3190a17044d387730ffe20243718d0f0cfe20343b284f31036296c52a8a5914ae2eb4429873719da4d5c1d5921301c211b492a883d01a2338425486c705fa0c0c14580c312fd33863b987ff0d121b4412c939b16be4e347e790c7217a417480684cf02d209ac99240d1853e03441804c85934e1ffc40486e3101a195c68c876509e619045d68c850b83345c67084bb0b824e3c67e4ce1903e269c3ff8689271a166467e4c8590a633b420a8c8519c24cac0bb83df0f5217e4a18899ea73312842da539582e20eb29c7d101094218f42da538d8fa6174c08c8a8ea70b02143fa84b7214d4e0e245891900d14dfe3a587e310614dc62718808a6db195468144998e9a12649a1536b82ea253a4d3cd03134e295c67e91d98fea021c04280810b32006c9b784e70ba6476440953698fba20328ecc10f0299345608b8a8f82de05324d3cd03151e476452d8a570fea269c8a08d191a2a33b49ab93658b0619ea4d3c7f5134e05bc0a690a7005a13029a3c2890df54cf614b83d0951f47645d68a8f1a054cde14283aca66b1f74404533390da233c124532f8f6a1f0c31885b8a65b0c04181829b04bd2a3e32086550cae193467c8d19151e3422939c62f24e54b0614e83ca951f1fd468a8ced07562a3a68ac8531a2e1f74404828925821bea547cd15075232149968d170fba2a3c404874b0df54cb63f5876324aa296c52b9213265611b292ac3d512124952990d3210be924262078909133d4cae1fe8415108233844d583df1202267a992c86d11c60c4a319c5790c6619e2991c62d0cf94c869d5882ea63b18d433e52d7853a0fb41e552cb893a16d2849c7f501062044849880ca58f18b424e85990fce16d2960c74b151d4afe31b8834a5731d4441852b7813e037a959c71510614a861fb8836a53f1ddc94ac7f1108d49ce3f29198a4b30fdc7c551d9a3b2340a92ac3ed19c1484e191831f011147664e38cfc8c47188c2cd8606a3af1ddc7fe51d388421ddc426519987ee20d28afc74d0fce12749a151438e964eba8a0c7751ff944063a88639106143f63a8863f106143ee27885f0a1e7187430350f184fe090a875c2870df543763a587e321ab18dc41850c189e617c2194c32d0652022285bc02d029942c608b814ca15b)) (q (ReplayFast.packedGroup 6 0x51be3a4952ca2831f9441a452f8a5e51ba2a9c5530abf157c39546678cce4502abcc47b0949503e17282f10e55149607f8525013a030215cc05d00be0e74a078d2485630ac438082b88d431a849cd55778096134435d886d119e0932abac02f0056128c0428132aae7056c08681bf19a204daab8c1092093059409390490bb529962e1811b029d15862b08a64aadf098c1088234aadb0a2414086aa8ac7158c95b539781e24eaa9a8c205272e049a2d8c10126a114a627285290b62127aab5c093019155a63a987b92acf0fe44195565888e10f482a5563813e4f1aaa9c7232aa551ee028805328f555860288117278e061c0a64eeb81ca3baaaa9c2dd2aa60b6aaafcf0302ca3f8aaaec1592aa3041c09b4b61aaa22d848144231869e08c2798c16902c23cc2aadc895024d5566020803d05b9555e0759555811e02aaaa9c6870d1a51e2aa8c26f04d23fdaaa7c03b00724042757c0eb01e63abaaa6c793268d550e075808f2a85552e0848b40aa93256c48283ba90e321c46924ed19da204e2aa3cd7d01915516075808f037e550e055954190f20812a9fc8ab1d7a04daa9ec4cd10d554ee343868d2a3554e63498fd2aa6f056c09c5535809a01247b455338f821f34344868b0ba617442aa84c0aa631a1c3468283047d54be2ae947caa5b0cc43cc4f558d0e1a2c25191011ea954ae489886caa5303fc3cc55278a52549627284a0aa470cac1448796aa2700fca8955218d0e1a2403980710df5547e3e087b92a3b13a440453718f821ee49b8551b850208faa8cc7db0d260d4a828d0511f8611647de505188b611748285517863a1e5aa8ac2890759544e0888099278d544634386892a1f021404186faaa1b1f8c41c41938326063c018499390da23ec4c9550b8e1e1c5c180491f8bbe247c4a155098e9e4d0a48ac5db091a24544a145cb8b8a172c3e95507915e082aa82c27b04bd3f560b68fd4a2031f948805503847e4e6c14186caaa030d1c15083caa9ff1ac41419342a9fb1d5416e53cf8f221e2c39541ff80a2013c0ff461d833626a49e744fb89f6187430553cf83360a8c1e949a98fa24f3a151c72905420a8c4d454fba6ae022437c8810a9f30a0412154f7805608fa448c7f707151e763f088908f371e74387879a94671d1c51954f583ba46522fdc7d10bf6180498f83d2a9e705bc0a953cf8c1e141c9e754f18b421732a77c4bd0ffe1732557c86f155d18e631c8fe4a9db121434a5405904a5012a75c64d0305539e326900c861f09cc07680ab29ce0c3aa74c0ed061602aca73ca1311b9539618482b2a9c70d041e554e18ed23ff2a6fc92b12c953763288846a9b70a0c12154d989ce129aa6bc7c30b3a2024a6ac4e70941534e0bb93dea9a30a341da54cf893a0c32a0dc5792835533635185baa7031be400c80888ee3130c25f93810ee1532e0a88119823604643e9540b8ee60bf229dd40b0df514d629d87150a6953261a382a107a1531e013802f094203043f38237298b1d3c35554c38d76092c25a892311a1530645b8248a97f1a7429584a0a917522c43554bd8f1a1e2439554bb88aa0832247ca13118e02bc24782a50d1e090a452c9231149529ea5388ba8917122c48c8880a97304dc00782488c4713ec31154b78f6a1f0c2dc484d8eee10dc42654b58c7616e2a25c755289552ce268886ea9631ff442554af90021dcc12e86caa95b1c5439482d6a9571494297872a871f014c0b6810f0112094c0a64387871e1f141c354a982ca041c09d54a7916e092aa52c0f728dd224e0ed9467024e224c44354a38d46128a08ec11d0fa552860838126a93f087411f549d8d4208faa4dc37906da1f4aa4cc233292f230c43f54959f2e21ec05554938212049aa48c06100ce023412580af14262322a47c5550b8e12faa46c89d291740dc0935489a90e12820bfc5eb02fd521e26086e10b21521600580aca907019403382350256225e4618896a90322dc126547f94262212454c08d019905fe086817f0272227c454547d812e03dc06f547b8f9e1f041c6547984fe08faa3bc281047951d619d839506a551ce3fb8388a833010ca0c4f0b806e00e478554718d46129a64acca5188a0f746954c19992a0f6460c43e387c60f5c619546f812e0302a36c63519c151ae2d085d0a8d3043409b528381ce039494154678126032aa32c0f301d246422b8c2630ae1516e87790470d764412607c37102a51b7e43689130dbd2c2e26f8b0a8463084411842c7858e08f2606cf3d069e40a2188cc0f06220f6c1f28c0c8f4718843d15341904a0d049a053c186824f029c2c25f05fd1e8e3d193850c6e390a9c2c7a3126239149c2945190a6367aa24d03711394e163d1863707da06f47219385082651223b8c7710e55465e0e99196a88b23a41aa53f9885a4fe2a12c42d053a4f843e283d2a7bf0cf41eb83b68f4718dc3d153c1884a0a741e94ed19da2177a4cac42d1329474e3f8933499f30d042129416934b09741c847a3a7be33e430891d327822544433942f134a51144298d63284a1e8c0bb945aa84b0f6ca289424a88b474c67c8611037a195ca228fcf1a91518608b814ea3a733e442991d2a8bf0e5419d8366a82f0a74a0b4fcf880a05dc7e7545b87b610049c74fcf87b63f3aa02c3410fa533e63188d8d0c6e33e29f7c34108260f2a9f1c7710ffe) (q (ReplayFast.packedGroup 6 0x52260b19488ac3f057c09c423184c608c2aa2c15b2a89548e3a49522ac3b0584093561b8cba4d923d1c6410f454f2e32393caa7bb0fac9ee54278fee509a23ac68308e9085e342821690e71a1443955ef89c657baad5c2832b553d7e2748f5ea97f13a4a5f46c389c61b0aafac4e52be95276141949c8a5f03dc297558f88be563aabec4e72af9569e13e95a6aaa71c44aa9456383d2158ab0cc1710265523e270948e9153038c45442c784fe0b1a941c0e92505519607a9464981f05bc60753b987ea4ee29eac64927a926363f5898c930305644c0489b8fd6226a4bdc7f712f525a614289688c731d4431c483d89be20f253bc4e114ed08ae389822a9f93137c7e44f8180823e02b0bc77901ba0c12a71c28d081a0ed2214c42929c5585627c9433031a0f42b09c175218d584618e944eac1f0fe441b560d8fe2405ab05c4a1005203022eec27f047517662ec80650bb9582626c80f510c5581e4ae8942ac0b13842aa84c4ac070de43fa8150ac0316bc2d987d2abff1de4a3e55fd8ef257ee0f092b6895f247c29f84aeabf301240af886eabef084411955f38fbe1aaaaf7c6c7098157ae07d855d03d24adaa38c4e728e157a60848165024d579e13a95c582d621ba918c16b0bc548ae38f87290ad117f62fe922b09aa48c2a44c34d025521e643c820ca90f1dec2c8431588ba0c529c6c45d041948b60e0956a8bfb17f491684cf246148be22d820ca42f083445888e106154716387871f05ad3d7e295869d094d17f6af4922f08ee13242fe9217224a03fc29694888bfb17f42648477245e52fc3618f5f1eba153c14d872a912703fcae245fd899211dc91794bf0d8617f48f58055008601940308f5f1eba485c89280ff0a5a5604ad184a10062521c082812f0a7a15542ac91c5246a224c8b55217899248bc2fe91eb2bd648440308067011e4e3428580ad10f621dc4658d7d2bce3f2435986c7242e084412555e78a7a15542ac92352be645aa9c6c5fd23d6023c917806500c24e3429e85550ab248d48b581db019635f44558205240116c614385b0a71b11dc26484a1245e521c07d920122d60704af345fda45e11dc02a804309923d7c7ae85fd238a044491884dd246e1b0ca5f95ef2b4616bc9c680312be30294051872aa71b11dc26484a12b461f9c917923109ba48dca5f86c31ebe3d74013938d0fa6088c395854f107a142430185d0abdf132423b922f1eba3d7c91884dd246e52fc361811100aa010c29195f08bfb57a409185fd245e11dc02a804309923d7c7ae86c32bde52fcaf8c72b0146562614d8030a71b1324ac445fda45e11dc26485230a9e0294ad1883d0a1216642fe938cabdf132423b922f0d8657c489295eb2422010c7af8f5d005657dc28595ef0a4614ac39546c38d86155c26055ef80aa019403095ef112a21f4ae080b322d60aac172921cabef11dc2648f5f1eba568c25087e72b120472af8d22f2bd611dc02a804300ca01842648f5f1eba026407f852d0182568c250819f0e9e1f9c8e292010d56521c2ab85550ab2153c91a916b0e56073c14a9351020a00c2ab7c211294e55baaf5d5eb245f57c491755eb88ee57aca5195e8abd757ac26484772bea3d7c7ae95f90a9e12742bd95e9050657dc37d55f9abd613247e484772bea3d7c7ae8523093a57a4afbc2830d861cac10d823eabeb14ac35384a0abe7076c06540cd9afa0332af8c4d9246157bea49812723d604140518030abdb00bc11e55eb899211dcabe95e9a462137491b55e7811a01940309547aa8e0812294c4770a5157963b584f70e8e1caa9c6d4b70b7216dc9c685d2abc71cf427886130a3557863bb84371091577e863937b2bbb06440c693c6abb713bc28d50fd8fba43f2aecc7f5130a1732aebc68b0d121f343e085cd2bab138426047a597da37d43228e2a86071d149d742fb86061c7c17d470d8f4e1e94386550d8e96543277bc6e51021104e1a084131ded574e1a092c0aba31a2c34384a2ab9f0c94a1e55cd8f7a0e2aae5c7c30f762022a46c107291952860ac94a09fdf3fbc53287d2ab9305bc1b8814cab8f1d0c35555c58a5a0302a61c0df0a7a530aae1d52b0db5047608f811cab83023407180acab7f08441245541aa8202b2a97c1ef2a5d56f62708559097d56ee4a185e0ab73504445882048abf51f4542855eab6f157407d80deab6b1aec12755b3811e5682ad8c8ab040956be14982d685bf162c25042d585aa1c5c16f55ad900a1f4aad5c6a3047d04ee09d95a9914a12caa66c23f293a5332ad3c6c704bd569627384a28987138c261553faa7e080aad1c47709be127aad0c0ef0a2602b2acfc08f015956760ad81bf19a3334409c55518512022247dc59b0c19228e47d88a2a91b0564a469550ab3709ec1d65599811a038c06555978dda1d0c3cb43838232053a1bec37d07061f4aacac8ad04190da61b983690fa5551eaa388aa93c3166c30449df93c2277c04454b3809a52ca00bc017003e0222ac9c21d0695005600a801d0111564628b80acab1f01f403f83690759563602481bf2755562e23c84a0ab131fd43f984c2ab0f0a4c98c5585839654daac1c1612925560604d809d0e5555fe01b820d115a22bc81b886f0012049aabec6a30941528e27394a2933320b430c427784ee2662abdc1d30191522e01b948aaa5b00dc0b284d92915) (ReplayFast.packedGroup 6 0x182c3219348adc751f417f939b2dc64d9ab9ac5810cf55cce2c0971eae63191c9e585f4ae5f1954339572d864a5cae20f846eae530a4c3b6831d05f95c5e2c39716ae4f1db417f57258ada37b2b91c72905fd5c7e310971ea9df1664a77540d8ed65032b90c7450e354ace340824a8c171d9432188408c13182430587bb25655c7e3278678ae3b0a4c17f571b8e2a1c743cb57198ffe1dcc36557178e8e5ba215dc2bb05921caab8ac64d1a315c4e18c96248dcf0a0ca2946c98b0e1e6a25cc6e70ffe1d9c25c86c8ae230c94b12570f864a11c20c1c62103055c362548548ae17061c06b81fa816f02dc0c381b889fb02dc27e8536ac8f107cb23570982da0542a91d52310615c1e3b387ff0dc21b22b7fc01f2dfd5c163a48796a85350a41da570387c24efca14d429105d5b8e3b396e2ad5f05547d996aeae0323a41a956ff80de04cab7ec285270d5116a2289a0adf70fdc419420982f205ec10455238f76181a8e2c281238a548a104c85f1162081e103805d04115be63a1871aa81b15eca0656f782320552996c2fb04fa4cb2b71c7432dc50f3e14e83f303120f3ab7ac81d051a598627796609d973b2c51f56f3867a0d62b78c307072611bab77c0f1155d5bb61178db90e131c241ac56eb881e588ab74c325281120d61f98834906f1d4c41b56e78e520c02b72d34b12bd5b8e3708796adc30fd4197846cadbf0c9417d56dd81ba07f2b6dc74f27355b6638f82daadaf1d2416c56d584ae0e22b69c74905b50f361f683ccada31d84360499384e2264aa05c2930632502ab67c72f12b55b360db81bb01320672b65c7fd083a2502b10c62b2c4159fe1a1967ead9351f417f41838316060aaacc0e504094cc639485050a0e556401846638e8a20c20c1c66303051c1e4808707266120d631588350f761ef40ca862b07a21ca4306563982da58e290fc1350ba146a693f921f038e46a22d4cf6d0b5218329a4d34921815b1ea1885f88b17162c9bc56c585260fea9ffc76d27fd02be04680e3015d5b0e0c28120ac531db4b1456c189c6173ab5fc5d10b9e168c26056818d0213ccb4056bd90421ddc9ff537390421ddc9b956bb8f7220cab5cc195263d5976332842f033659721e2c3c50e55534e20094d2ab1306249e045a98b4e16a4ac4872aa54746e491c81c7254519ae27284a6886f1fec3bb866b086d5ade02180410d610f360c483cc886f10dc42756af8b5218a2b45c6210ca618243e187d12d5e10c40ff968b07115ad610c82d8ad675a3c12456b182460d52b3bc1490b4a0482b38c2732b7158de29b96710a7113ee39087d281a7062c31086530c121f4427d96af2c9e07e4b3b96331faa06d40db82cf2c6e034a383c7070f5e0ed2a35c7f528d5034e32996330c42062c01594eb09f6591c0fd81f901a6054433a80850b215abe01e803f03695ab63ef96448d3f1a7c3ab56ab89aa5172b54c42b079d5a9e3f986c8ad4b10acb2356a38e9a57cab50c8cb04995a7e1ca8354ad3b092cb4dc8cd11615a6602980550da15a5e39482d8ad2b13c428f569387e22962b48c0cb1b4f369c1025541811e03acaa0568f919e2182b46c3432c6d562614f9588abb715b4aed568b84ae58ca4d2c43113495a260698102a73f0ffc9cf56878316194c30456858d021d8c4ad56838c9a53c2b40c76327b559fe1a28030acfb17dcb3dc70b077159e612e8388acef194c0c581f903f63f54a5281b4aceb04440995673a8fa06e2b24d649033959be23d966eace31614251566f89ce127ab36c57909ee14dab35c02d033959a608e819caccf09643ff892eaccb13bc290566381fa0302b30c74112b54a6e8ca920103be4a6ab2fc1172b914ab623c8508a46b467c90581df255946d68da9235039e45aa8dac1cb038e46d24d4c635017e06ea151c2a313520f42b2ec3d30e3e1ca442787c30c1d596e37196598fe61b2a919c1bb01fa2a728d9d1b32532071c91955d3884a574ab2bc479093d295e0df92868d5f1f7c3718a570d561abc26f84770e9a127ab2ac055097600c2b29c71d0c1d502e12e940aaca30a1c19b49a590022692b27c051009e07f22d5c101066d120624085aa933b2674394860aac9b0bf482b83049fb73f6c12f564b84ae0beab24c0290b55591e32e80dd03f5591635894ff0475590e1a0842707a5159e3bc8566ac830a7421583d2ac7f1d243cc563d9a02102c5f3563b82de053a66fccdf08060ffc6804cdf9a8a101c66f5639821e053a8ebc65723ad58de14d8257044958d639b87d70d2d58ce32986212c62064c304860b0b52141c018425b84b60892b18c5a70a0a181a9b1c58926c558be3a4829705ad552640e954890d30f5c39794e510d2588ab16c7450ea63172b15c7f110915396117828d29c958a614987490e5553f627184bea8db15e427b946c94b3188452c53eb8e9214049f554e78b42539aa3cc75529fa51e416d532189e2184c9905627906e20d438787b51091514e2c69452ac4b107c2365623867a0f74a6854cd85125332abfc1612afd56360ad958ca7031bdc9c0499189022642530c68114c155de1349576a6a305849a84ccf80aa333aaf3c4dd2bcd5676086959cab6b09a4ada557b812655ea1c7c03f071d24263238908a127021484949e78e22279a092c0370249538e19f94e2ac431d14b07560382de580a918c4dd2461))))) (q (q (q (ReplayFast.packedGroup 6 0x100c34d84d704e628c2b3dd67b26bd5dc62bc86729e5313842c843cf88560f3a426c41b1e51212e32b884a8cdb19b4426460f867a1f64a1444fb904613ec30756cf8fd621023d7c6450be91e7e33f96ce8e1b1c3430546fd8f5a1e7c3d387af0df95a5639e86132d295db64d197498f7e36e2b92c3e129c559e639c87d7244b184c417521d8da21b2c23e94fca3630a0c11e42a1868e0a841e951afa3624a5c0e39228a34f48740e391a68e0746bc0e392248be74fcc99385f50be61c0c3d48840acd306246425653882e408ab27c09900615846207864910815646b29884eaab3215c6a0555189c61302aa3c7492c2154b631090a0a9730adc07682b2a96319642e65437ae4a3712982c56b0cf94c0e0d38532a5ff1db418e9756a5fb161c98e52f98fda21023d5c8190eca13bc4ad8905135e1eac1da52f782021642977c7bd0f6a59e20bec17d111d4bb63b494dca5c71d1c9ff52c5885e197c42544358cbe10d2931c7f5149d357e3b48d3f8fe2537253cca791a7d35763f88a4e8dbb54ac36e4d5b8fea203a6a3d5f12cd1349e08b8a7b813e067253ccd0f1a8e18c46af8d5d14f229ec42988511a4e356c3f0867d0b1a163c9ab94fb130a48ee09885b8a3b71f9c24e853529fe4d8a8ddc4e92aa1357e9d7870f23b64a548dd8d5ea3b746ec6a3cd5f0cae351a8ddc3031ab649cc42a8d268c0f166c30d8606886b10d4a5851598cbe5832866c6530ced432e1d187f710193ca60a083a10715334e2cd968699a31d14525c7dd21a91aae3f386aa93771f9c3fa8a4a928f1d0c27b849d0af618ec299489f84460d2a334c14b0cd2037421881fc90e31fec79497488d5b227c46594b8829f0234064403388ba112c22a845b08764b8c97692ef029e06f401980e101fa03e48ac91bb03f602340d091db02c2551a019c1bd00664bf407992ff0aff1364178c16919a50b96162827680670a140198969066e456415292ff01d606f40b49543040a498c45681a11426476c055808d23760784668923a80670a143c8879325fe00cc0b8816f05e2476a019d64f037a00cc2bf84e525ee0b948ed81a103f20eb47ea87f700350b960b48b412a96041c69292632476376cafd88af2ab246ea019d30509ba05a40448043008200cc01e92f70d5a4b148ac8693137609bc0758870829f10ec225845d25c61154977845b25da0a1497c90cd21965dc48ed8161029e021403e816f24764bfc024810716824bdc9819319286e52849a88899038e06fc4a391bb24c6178c95b82e50aa6136497e54378e8e1d0c3c7879109424c1497e802f2a5a08f413792c4a607112c22e92e308aa4bbc22d92ed029e05bcbb6923aa5f303ac97c82cb22b1053e225843b08b64bb422a92ef08ba053c97152f9a19a432c07080f301d6039419b92fd22b246ec17287910abd4b560a9814d0fea04620a7c2852ee20eb40a7915912d20b2c0d281b127820fec7a3c74512df1f74418414f86ba476c142814f03524c0c4b7923b25fe041c0b08b41291a528497b81c71132010c8dd8947009e03e42f184c9011125be07587f702c200dc86690cb06da0dd42df92d525fe176449f8a13206e5874005959125ee5dcc3f09436829f03ac05487f706ba476c93181b52ae648ec1b6837525aa058401b8285219a432c97f954b25ee25bcbb9814f005604643ef88071e8e08fc98292f9258a0844abb5773aee61eec7a385ccaee7010c97f804b00a2433486587d31012172c2d185b125f2528c97e84cd258a098ca2e5771a19a432c0b881a124c60eb41ae87f7035e06ac8ac80eb2ae648ec1b696391faa5804bb7c5990fc216d2178d23b02ae06f40fe82f105ca5dbc66890cd219603cc07592fd22b252aca524cd1820e3342bb7c107059645640758cd0aedb0a9416591592a8a498c0d48676aed70fc4b5456b986920f4a257c4cf095d263e4c7862b2d715aa614e81892d5150ce3a396410f9e50cc9ff5701a7920fa4117970113415a06b40899aaed3121409185bcaecf2ce4aab57578e8e5d5abb2c5b70b3a1282ba7c3df07b6329a8e2c32b238955be131956ead03206cb4053ff904a4ffaabdc0e72af553be32a94eead0f1884b43540b8832502ab68c7eb2da10f3620b83cca8d71934a35425b8686096a6dcc73b1b7151663fb9458aa370874a8d498f8c560fcc0ca83d10f7a5d3c4c754c384d2530a9b5c3f526d55d8e32c8d0eab5f0c64ad749498e7636e411789489fcb18f41fc87531fc95d860b0948aaa47194430f97611062548c3da871d29b95d86328870f0e2a53743e186069ffb195c7fe575f8cbe405a050c0a125594fa61fa93e888471ddc211575d8ca22132304c6370316194c30456278c6e0fdc2109626aeb70fd4b89560f8ea6583abacc2552e315d5e2c38798aeab195c3fd9376ae071cfcb8157538cbe2132ba8c3dd18fd4dde423937710955d36042974cad6f1d2cb5b574f8e2a20e2ba6c07d0b214a8631b92a0ae97062c0fb46e78e9258a41498ee1063a2a043cb87990dce52b2a70c65729c15d2633d87fb0b9e1384b5f574788ee1282a84c7e72a11545e3a4876d2a2d59863b29660a9db1b4ca7653a58ed64e924f0c62713c15d160af8ed0ae87251c46857418fce16e2b9fc2192b555cf61978749140d5cee38e8538ae732074146873512b519e62c0865d0cf15cde542901ea693) (ReplayFast.packedGroup 6 0x2a049c38813140e55443e087b9130625e47054b538d0e1a24274954c965720cc9c04abb9b725b94b114a878e221ee441981b1106108f6343868d04792836753851521ad282e7de82a91f8d0ece86a8a0b2f1a2aec55e8a0d2f160ecc38c8711074e5dfc1938ea2946f1c6438884650f312836505978b2c3a0ecc51b8a871b662d4c50690b4950f5e2cb0e83b30e462a1c5958b53216a4fbc51c4b2b950e282cbc5961d0d0e36a4623953b2f1d2a1e505978b07661c6439087cf0e222cac55e8abb2bbe2a1a595c7230e220cbc5a9953b05ad2a1e5058d2d157a5e2cb0e83b30e461c44a9d974f216a2cac7d681a5150d2caeb0e8ff32c3a28dc79e978b14160d745958bc916ca52347bd4b659416052c6cd4b2b838606fc86783711ef528de505978b2c3a0ecc3438a372a7640a45a98da9194e08bc5958c4696a71c6438884650f2d2caebc58a372a76282c1d987230e222af40d58a8796560b6251bca0b2f1658741d987230f9e1a1c85a953b205228dc0cf83d1169e2a1c6d9974f1a592d3e51c979519b528e651c8fb8950f1c8c388832f05ad28e61f483e1192d28deb0e978b2a7640a485a8a0b0e461c4475c82dd055e311c63f8c1b27de3c82506d53b181a336a505ca0d1712282cbc583b30e321c4451b97af01fa54a251bca0d2f16336ca9d8a0b087658741d987190e2228e46068a37216928e65068cdb1712282cb0e951303561c8c3e790b507a20f5c6b24a0d941a31da51bc797059606949e083fa941b2834ae98a0d141606949e04a0daf160a24505803d07260ecc34383a70dee2d3c18380fd126a2d9c18e8a39141a2a1c51b8b6c969f5e2c505803d07661c6439187110f3203fc540893495c33a7484b8513213d28de1ed83e71869282e505843b2f1658741d986870e2254ec1d283a7146e2b8415283fb2f5a0f9c85a90050dee5ebc5b3822f14712b861d9978b141654ec51b843b0e461c44bcd8ae096571c4400c979e95c35e2cb0e83b30e2228341fd8c7f2f5e0c4485a4a3788761c8c3888a37064e0b641fd8c7f0622415422e8fc6946f10ec15283fb2f5a0f9c8028e9d05560c9c82a4a0b87661f043e784252782181451b95dd1dc2282a51bc7c10f9e109430293c12f160ecc3438cf9032a57745a7953b146e2e145b28b5315c208bc59557af874e4e027a0ce851f7a0aac7d84ec59e823b140e38f7eaf5b1a1c6d98c7f19b635941ec979520095eaeaee83d0af5309b41388ffaaf4f06bc2da47af89e61ebabd2c52d09410b7e02186870d16139416f8934af4718b425057a1a82e0feabcfc7190e221e54a8f8101126954e6a9c8fb0af3b07b4575579b863a0b62bccd79518fe0f748025797821e025c9e356bb8e225aeabcace51045e31fa1d9d78d07654e8601c826d155d0ae60b584d505724e821d9c3b32f2e215cbc586890d0e31dc9a384e72f2a435471257958f9a1ee4bca50d58e221ee486a579798ee5e2c34387cd0d121ee49a384e71b225e5631885b4af27427c8528fc701e605a4a2e5791867a0f7c1a9578f994e08bc81457678d0e1a24b3bc08100fe1beaaa8c6890d165542855c1a1025e06ac57550918f821f3c17682e9071130a6343868d058a08f613f823c96fb0e0418043b3876633624b4c22f18f90ecebc58b7d0766358c5c087190e421f3c34387110d120e9463b86fb0102577cbc5953b0766358cbc68db10d0e393c63e8337045e3fec224842520150ecebc58cd90d0e393cbc68db12f1e0e4c614830716da31f4ab48e5712d2554ca9d828517022df43e687230f9e1a343458975016a378401890ab0c22069c7c89677035a04841d98977212159de3438e4f0e6e0cf43ed978d1b625e3c3e687cf2cee0d54091860f024210040a38c06a15742ac3098e45031e3db2b3bc6871c9e1cdc39087cd11ca23a49a589a1077620bcb3c81750c221834722496998525e34a9d83a712d12db619e87db051a08bc51f8b6d06a525a64b4961d8da631da5bfcfd31d4e3e6c07581612ecd25a666c8969050a0e4c6d88b8116fa1f343dc9677011213245bf84e71c4616d40d785ba96ff1a1c72787db067a0e4c6d8978f129231f4ab48e570e6e2dec5bf87210f9a1c4475c9029045a3fccb0e8f3d288a0d540d781a111d618343df8e450d2a184c24285391bc158760b080eb10de504443d88950156002cb0e56778d0e393c3ed833d2f1e252418d8c7c985330a41c9978d1b625e3c3438e4f2a7633643ed833d2cee31f41178ffb06a623949a59623088e3ec2b3bcb8116fa1c8c3e787110d1a1a2c16c81a5016a06ac01896771c6d30a6bc68c291b615e3e1ec83db2f1d30a63438e4f0e461c44a9d8cd905ae0f5c6148c7caf1f31f4ab48e56af1b0e8cbc55563822e558abc5c7c10f722032bc4c7c10f72202abc3cd9110ae388abc2c7170e3e1e5abc1c0eb02c2080abc0c4f109e6359ab2ec5992cb9590e0c49642a88b5114417577f8dee1be404452b98fba4ae2bbec7f32d315a9e37296a6801f04a40078234aef71fd4406577990a634a2b2ec7e1268156460cd965d0f8a1f44ac844f589ea17e228cc5190a1e256abbbc7f712c55dd654a8a9901115a460469690a71713849c585910a9e1caabb9c36304994f4608793d0a76726ac48089ad11d226bc46b87bf0e760a3419e83dd2c461f6c1178db927660acc1a994b906b2)) (q (ReplayFast.packedGroup 6 0x69c33b4b5381e242e4a9d901104d60c2a506d7b311112276444883f14263e6c44e8ea7141a03b485c9554913b435c444953b2022434c44e826b04de41845a990e8a1a7222407f803d21b63354bc984cf21d205bc869828926dd435e02597ab183640f244ec889113a2836bd99060913b3f4c0b08f9b006e03c44378887113a48b4772489d806e3f4c0b080f11f3600f444481230f9a1f3c346868b009e025c01881212a5e43940e2845d2755222601b8889207a012c44e8a0d20c209947e9816121ae1e14a9e886f11be117418950b98d0e1a3415282ab28ee4042506cfd3141a3b949998ea7011a20fc444903d113a012ca9e8a13006e0584bca901104c621bc4578205039a42e40de979b03823d94b2f8f9aa66728347728889207a2274025953d006e1a1c34682c72022098c99981a51f36024c7e98161038221bc44380c8a6671a3434382c72022222481e883f117a40dc84b834f04620a94a548099266552a639087112cc614cc0d393339f363f4c0849798941b20fc81b804f2a7640447e98161141a00f404b93c7020a2dfc84b8129869e04a25bfc7210e220b2c0d885332949283601b8889207a20fc45e889d2a764044131953d00963f4c0b0886f115e284c75394a9212e119499982a516fe510450681a921c14cce808826301f20a14176833721724ccc4f583b30822101c9c954a9855e08c244ed0d701e63f4a444d53d21ae222407a80e920c20ba477248899112306c1ba8f6502b20dbc85c97ab006e21bca0888df11425574bd890609113306c1b790b906ea3d94343868d29522284444889d20c20ba477281dd029e033c753853d0a820b1c86990112aa209bc874489d84d654ec808483f913a20fca54cc1b06ea0d747b294a921b520fe81e883f1eca0564aa7803700962274bd6886b020e436ca54961f06ca42e4bcd906101e23f4abd6d53d2f2713243e087cf0f8e1a243dc90db099e54ccbc9553daf6a435a41fc83f217254f4830828502de5eb423183acaa7b20fc85c816f2f5a40f402580370e321c8c344868b060e099417f81ed02a6053401297b72f72020406a80fb09823f4c86b90d302c254f2bdcc16f2f5a20fc85c87230e320c1c17f81ed029a009406f81532f6e40f4132804b006e1f0432a90db214e05942ac886b09b2435abdbc7c101c203d406f90d70aba156485357b589b2436abd8c0f508921e14189483f907e1c6439183fd05f920fe1fe87c10e3220fc42483b2907f0ff481e88c9115a1c8c3e786890d1620fc87297b508ca3f4c84b83cb02c2553cbdb8b53291e5ec487457b7a1ae03cca5d57b5850a05bcbd683acaf672d4c63b57b1a1a61aec127840d14f15eb681e97ad02ca436abd6d7ad2a9f017c131826520224184614954eaf5b0d74464953b2b7e4042bcdd79b038e3f4aaaec2850d121a3412f82e706ea0ba41ae90b91eca3b940ee955caf57012c024903d06ea3d92aa7d097115a52ec7e9533380964044aa7821126655e7e1c9978aaf370bb4772579982c204a2bcac23d054a02aabc9cccf21a55e3e13383630491432618290c906015e360c393c696fb1c643918b7d2a4d3b5e07280f11dad31e601f8c78ac3b0e8c60d554d80f65532760d61d037e070476057519ea6043c78956fb809e014c18256e5880a0ffc5de56518f721c44b7d50c98d121a3413c825e8333066402987190e4610ac86481998f9e0662b0ecf4503a63b22aefc03f0d1a1a2c04f81110061553634387110d1201e400c86faaa730cfc1469428aa535d9cb2855278d121a34a46c27d04bd441607290cfa052032285ad56b205335f44558202a00b28e46b2975119b50ece1d9978a96cf1c64391846516cd3ee632c93d09f5b021404383ac9a37346c7ec4f7b850a1c843e687110f7214dc2dc80fd270d3cf626884cf22093c861558a289d471a1c34595269a373edc35d8ff299ab135c26e90da98f342ac7ea4c1b8d121a34a82419983325902606c2850b5528dea9c8ff292d3114c22a8fbc8333065c0cc93c6876731dc1d98289146e54444b483ac970b378442b8de296575e1c71249698d120ecc346828904be1c643918b2b12d22d9e22f82fc969f3c4caa58f8892d32caca9886870d1228dc9a384e92a421c8c38887b910660b5c5b38b4f20aa427c80287851c9e25a466c4b4f8d0e2d3c51c90191ff61e1472b4b6780f62d9639187cf2f552cae51b95212ece0a24a8894192a62553c3438689268e13a426483b30d1a097c1c987230f9e1c443dc846308ca0f2c4198b2b1fee40d418c8b4e96571ee438888330f9e1c8c1e583b300962cac68d8c8919ca0f7c80282632f252cae343868916ca2cac7254b658f721c444198b650fb61f5c66d4b658cfa18443dc871110662d94595c24716552d963448e5519aa0cecb80831918f12cae3dc871110661f3c39183cb16561a1c66d8d6506325e62595c7cf0e460f2c595831914712cae0259792946f1c443dc8b6516a62e145b383ab066a28dc5954b858f821f3402880550ba62d125b3cb850d0e2d9418e83b316a61bdc33e8b670da636446308e1b1a0229fc65e4b8596ca1bdc1448327270d2d9e3e686870d165e8c4094b658e321c443cc858f0d120ecc346828904be1c8c3dc8a8105fa2d941d5845f16552d9614483b3075a1a1c34586f70e325d5c25087cd05121c443cc858f0e46) (q (ReplayFast.packedGroup 6 0x5a47aa888100a2034463c8e9d08a20aa490b40d1819a05a411e84e71f363a4c7aa868901f6061ca0c8eab051201342678e99016f115c5574021819a08f402187cd0f7219f42728b532ba216e4098812f0042014405b80d901a2038407880eb011239cc74982852121034611e80430cfa2d4c3e687b909ca57442dc8131025e008406c835d016e1a2c34680510062022c34384a10a16033434480d100c605a47518ef11d6654ec1ba8187015a4074823945b10f60844b5040d1847a010c33e8b530f9a1ee427295d10b7204c4097802101b202dc345868d00a200c404586870942142c0688151055a3bec7788e7309ba02b42f185da82a31a2c11e804300a21a1c27284a10a161f343dc95d10b722d4c06687c10e321c8c3e7868915d603ec0c380891e7a09840a8838f07120a1417e41518d0e06f40a8939b110256e40268f9f2a823aaa0a8c7c10f9e0e24a9d88811dd656e206cc68b0d1a01440189561029a054457580d903de575a068c051047a1394ae8812f02622d4c02180d12ac25e740a640d18f821ee41b8880e816f08f433e84e52ba21f343dc85b9025e1a2c346804300420144018808b0d0e1284285813116a603343888689018631e45759553016e558412080d110de3cf4b368fc890df220407280471162570443d887710de35f40b48ea32cbe43140e680c881a3014438c826116c202241c0810101a122c64408eb91d663a2c0b48f58804308f433e84e52ba21f343dc85b9025e04c4343868b09422d4c02187230d1a22c40618ecf0482008485594789d9f03340728689047a1394a998b0b1e7a3d04a9a8b5311023b3c75c8eb31d163d66137945c9d9f08f45a98881019a0394343868b09ca128428580430e321a24346808d2b8221ec43b886f1afa09845b0805304be00c404480c9020203440e397a906de3d62458c689047a19f42729533161657443e687b90b7204bc0988b53019a1a1c34688b1055a06847679553048122c6066823d16a61394ae887cd0f7216e4344953316163cf47b280430d0e22c4767802115d522c606680eb006a1a2411e84e52a662c2ca9a86870d1612842858b5300861a3402780fb00620224045826111613d967398eb31cfa0ab47408531837e14c27aac0f101d63a4a458cf4111613cf679e90ef09ba43da7a0c16902b63dc2458d41110d622c45098205015a39f40df8e809d9f2204a9a8efb1de23b3c73984dd02d209bc075945c9dd7013402590409da3021c03884fc9d4705a40b39088910300e401a8e8a8c2b03cc77544fd80861f3434387110d161ee4ae884a10b7213f409793c68a630434ba240cd819a08f42988ec88bc721f44a145318a6231dc5a98e85006a1a1c34584e50942142cae88ea31fd203ec02787cd0d121ee47cd8fbd01da178c7f185b9055a3dfcaaa887b1102242c30a85eb1fda15747e48fd9009a54c47d8826b1fa63f0c5bec289270d178e343868d054a46c47a0453198ee1a1c34584e70942142cad28f551fba013c3e087190e221a243dc8fe3101a13649a3877b0f3203e47bd93810a62055c74285e301de51320c3c5591f91033611e81870199177e20683b2830f1a2429e8fc91fb215047ee86870d161394250850b16a63a14ae0887b2ba23a8c3e687b90b72376c5a984e52ba23a8c0218fe3099e061c7a2815f0bbd061e097813111963a14071803501861a1c346805121564f1c5759553030e55841208f6506ba3ec47f98f9b16fa3ef47db826b2b7d06160c2978c819b08f476880cca1071c8c180488b919e222a7cdc6870d123e6a7e9c4cf2b890336343868b1fba13945a984a11d0a142c04680e3015a033443b4f9b8f2643aa60dc37518353d9626888cb008e1f343dc95e70b723f0ca9d8fb104de57e47a293d106ba0dd4ada8fb69da308f47688fe91e4b31dc343868b09ce5e8cad24ee58ef61bea768c61126093a9e4168fc696a71a1c34584e52f4928360288117141920fea3f80aa847b436c7e98169217208f47cd8ea716a620fc7b29793021a3b4241fc83f1e4a420c3e687b90b6a3f52753c83f1e4a420c3dc87cd0b6a3f4c75380eb1dca3f547b24ee5847a3e6cace8fd2847b436c7e98169107e3c9415681a1033e3b9484b8ea701ca08f404680ab142622b4a5d50d397962f943098be096a720fc792803f16a542e6841867c97a3375469b817717a12d4e5a981c11eca3b940289796a1073f4c841816921b5420e41f8f251fa606b475381a31f3606bc84b823d2aae284c45680eb29754186075959ca07b1f043e6901180a201542e94cd5809e504a5a9c83f1e4a06fc0e38f9b055a3b9247cc10f278d23360ae83632f1e0e7446688f8952b07bc2e942af82b60812156c04f2bbd08f615282af055a404411e9060941b1a34345803d2c9d20fe41f979f2105227604780ed015520fe01b90d7113a28348308fd302c203c441f843b16a633544578a9521d255341d183ab2c3a558481e97ad04ca2aba66ac43b20c52d4eb28883e952b283483082731fa603c40b090d7006e335443748b381e24e3241fca0d20c23f4c0788161107e1174459483f941a227441f8b5291130234055483f9fa62834830845d21aa058444e8889107e40dc09187cd0e461c443dc867121c216f40938a951b1e2a64082882d2bba4f1ca9d909701320b641fd4b539fa6418422e8b531d4e) (ReplayFast.packedGroup 6 0x5902094c4e10ab21642092c559030e5d6441e40cd836a06dc16980c080bb06fc0ad953e80af1074425403f80263d1401f80130042121439087230f9e1c443dc8057033e06b40d58f7f1fd220e47e383d1019a01747ee853301d214447648ea71a6e0ec41768fcc80bb004c01f80570d1a1a1c06682c7033e3dfc0d58fc70e221ee40d688391fd200842428315146e04947648ec1012601744168f7f1d821a1c3448bfb1c9207d41738d1a80bb004c02e838f0aaa05fc7f641258d1a1a1c1638021090a0c5451b87cf033e1c8c0d583d11f8e1c443dc81ad10721a2417483ff1a3629e466683df1c91033601f8057002606ac0d68fbd01ce3b24066953b2a625e22066cfc70e221ee441c8fe90042121439182d71f625294505941b28fa58944b4882d1889015e0098fe31e06041c02b403d807a1a343458cd480af01848244041820e412201fc7c10f9a1a24345803f0ba6174432a9371098100fe01f80130082015c7f180ed01c6004c02e806100423b247de8fd9062a0ba42398d1b123e12ca02bc03f01de004c7ee40418d121a2c2618c76807f3a14009c061004203ac0728181024a3abc739831505d23ae474783ff1d5611cc35d80131cfa00fc740810d037e12cc4529536807f00841ff8eab08e60ab4af58e791d6a072cad48980802703ac09281811d5e0c5475c80e51ce60ba474783ff1d561aec01f804f2ac6004a01fc0210d0e1a24020803f16ad004e09280eb0302039473982e91d1e3abc18a8eb907fe3aac35d87230f9e1a2474080131d3a0f4453c83b105da3a8201fc6931d15004e009803f019a0494075818101ca39cc1748e8f1d5e0c5475c83ff1d561aec01086870d1230a4745869300ae07b42308bf70402369202bce810d0e1a2475081c301ae2fda009c0eb024a3a040c080e51ce60ba47478eaf062a3ae41ff8eab0d76013c01087c10e321c8c3e786870d1206cc6148e8b0d26004c5ab82ed278e3a841e981c314f22fdc0f78147109e177c6864013824a03ac0c080e51ce60ba47478e8b0422008475783151d7239e408483ff1d561aec239805700c200ec0458013124612ca092c18101e6038401084850d0e1a3401e82c708a218545bf9019009e025c174909f208604a41188fa103ce03341768f2b217e0d3c21e81c3024908c63468687058e406401084850e421c44a898f2b04620a9498180c083cf03cc2288f6b0302008430a848516fe427c7d081bf047a3af445582ed03ce42fa11ec0f308a2060430a804f007a025c9e3810505d2410c02e813706ca08f2094c0f308a2008434681810d0e0b1c80c861505d2410c108804f007a025c9e38105090a2dfc02e88bb118222540948f6b09f608f2094d09f007a03340948f2a89f7017c1b294c088a3060418a8c7687ff15641c7c6890d16575218ac4e91f35079e21e8206830303c407987cd0f9e3b5c7aa9069009e025c01e93c7030204d40f39073034e06b409041e79eaa3b5c0278611007a025c9e38021090a1f343dc81e7025e16f20f3c0f11eaa3b5c079906903020e3c0f38314871f06f40e5947d0aba41e218ac181009e00f404b93c7020a081c4558ebd2a6d079e30880f11dae3d540799069030204d401084850f821f34388820103ce51f499d941b0aba15645f094a51796175c30995691c11079e3088135009e00f404b93c70e421f343e787110f720c5482d81e703e63e24090860d20f217ac0d5883920aa32d41f28e12862b559418a81ab1e250c5609a87cd0f9e048cb614181809e00f404b93c7004212143e087cd0f9e1ee4ba88f5302462834a978f8909f641e40e29583111e40dc45388ad040e0c542de90730bd62f840c0814703da33ec1ff905a862b06c44b4905485bf04240e0935085531334a08423d85da42fa0a8ceeb183654d206cc109291500860108f25047903461449418819b014447c40458fb65bb2010c0cd047a010c3e686870d121a2c3dc802109ce569425085b90262142ca9880d116a6067c05e8ed109fa1bec9b78051009e0114029877b1e82185406c90f9203a43bc7789047099a00e42a0857081b3265c7d0959d1ed5034601087cd0d1608f434395a52a621ee42dc812f0262139c25080cd0e421c4429b88811f363d5406882a920da3fec0b481512a4e0364131902c82a308f427387110d0e1a2c25087210a6e1a2416f8587268d03662738f9b20da010c344952701b240b4a99804b1616054483342df847a139c38886870d16128439085371f3603347aa95a5025e142c021868d28f600c404580ad142622b4828820c8553008411e84e70e221a1c34584a10e4214dc3e695a50f7216e4097813100860aa402880d92f16139c343868905be4d1a154c23d0086008427386870d1612843e687b92b4a16e409895310e221c8429b838f01a203347cd8f551102142c34495331e822c2c154901d055602cc43f88e3062a422422b830a862b1a1c34493470ef60c521c7cf9b0d0e1a2413097a904d6099437d90010b163fda154d53505520aac0a89014855354d451480b3099e284c7b488ad2a8a08341028f9f08a2071c15681a11dbd03460668021047a139c38886870d16128439085371f363d543e695a52a6222043dc85b902621a247598e931d1605a413580d12a6639f458580491d560546267945c81a308f42738f9b1d2654c4745826b019a)))) (q (q (ReplayFast.packedGroup 6 0x8acaf282bb057e0af489f457b96123c942bd8ad50e7a00d4795803b1e262d242788521124a4fcc59c8b69128e29e41ef8a2a93a700e401d87d70d35251e3a489bd0076008473c90c702ea06242fa89d30c8e2cbca708b708af72ce45b4857b09ee3cac01d89470c7633845aa8a01008628aa795cf131692184c56a946d1e4b28041f48a2a9e273c947898a009e4b2ce45b4803b00424fac3a48a7907b62aac1978b39140e2da2789c3d5137a0f8452c8a78967321446508b70830b03b41328b391139006600c8184833300640cc4f05803257725b2c01916c93bee00c977e9de300648ed4eeb803250ca4c7c019131d3b9e00c93a48c3b006430e42a380320a8a770c0192cfd16a600c85a89db30064b494ed780325952768c01924653b3e00c93629d970064b194a5980322962764c01928a53ae600c961492ff00644bf41938032064a2d8c0190b613ad600c94fa8bf700642fd4b5f80322d7a759c0192425279e00c89e6953b006454e4b7380322dca575c01915d50ca600c8328926b006449a4eaf80324c7a199c01906653aae00c93e489f3006427c45d580321752753c019278d3a8e00c93789d4300649b74031803200c2044c01901113a6600c93569d03057ca2e40a5814a142273ec7d71e6539e600c87cb06920d1c14b93a49ce71f343e187c90f765bda724c6552e690aa602682a88d5b0d94356487f82ce21fa41fc0eb107d346e073830a80bb043402e40758e7e01d2157c0eb055d34360268fd2919b099c466460f87be183a66ac167245d21c632b8870999b1f64b8040458e76011202bc7fb00ad0b1e14682c696db0f745b64c798fb25e42614c4072dc9306e38e921c962f1d94b0848a5962e55e2281c0fb1149036e28180da8ae310942b84bf784c656fa5bfc7f125892d86072922c90971fec42544f58b2a13d2217c42f2b21053e071814e946f166451b4b5782e220425a9c4d1298525263ed8948963f1c54998418b83165a2a58bc7bb29ad2c4639995da960f1a8457fc6c7199d2bde1ba8a8e855303cc154409b81fe598c292833701364f3a571c5130a2d02e600c849d0b3e175427c80b90a712b161c88389023658ea539c1c122ed29962cc8572948b1db4b7483250e2e2a024bcc7b50f76174a2d0c05500a216844bc4a3780aa01444bc456f89de15bc062854a94434d9c3f986e52a2e293c7c046ad84ca1ab250ec16715fe0e74002948111e528360b48204941705bc532949b029a054c2e4811893eb00648dd499781f2037c27b940e92db06fc09c42df81ca0b7a491c1072c3d0e6e0b1834d073523e613d817104420eb4642834a91c70a04a7b961891c3134c01d80f302ce21aa469c1cf040922c601a80e310c522962ac80de91472ddc3a98a0490fb1664510443f8d7a10fc2a44745803216c43c993188ae71f842dc451781d6567a09ec26706c60e74451813c86271fd400d42ad9c3608bc3ed873b0cfe0a94590881d067a0a341ee85171b720b1cb7689491102257c4b3816304e236449a588db077652e415b81092926522c44a84c911c221f4acf850b0912129c2b983f71c4a0ab43bf83128ae74aeca6d92f28a2f0f741468e1b045e1cec3698517114a36442b988eb11ae0acca7283071c461d144b645739b220cf470d87db06a651d41c98d010fba15ca28bce1b1c4a22c439d8b2101b24f2436983dd051a08bc47587bf11ae4ce415982b7060e1e0c28b8e230d92371a458ce250da608bc3ed9791114f0e4c40840d987ba0a3419e822f0fb61cec4d189a113361efc46b88e926964ce415994b92f220d641dd84d704e2058c06c48a58da6386c3ee88090fe6387c36a97211c4522063ed83dd051a0b1c4a48441157521fe22b81c1272521e63aa829901720b62437c16f0759213e3fb9394907f21e4aab40db853e036c05348398fba1b4c36a88090fe629e2419c29d05f91d9e9f9934b26b51d1e00c936319c11abe3b9965b04ee1aba345c7430dda57ca30ac01900a23b9a2f1c019246611b22efc70f1091175e36987868b7b07340ee91fc8a1f1f6ca1543b18e760ec2239c7dd257d0fbe3ee8832855b0fa439e895f12ce255c9ed88db13420adc28793c880f71d9cb53407987da4fba03bc7dd07aa4afa03ac40d07c254e2021d3c91de64ce200ccf05055a11cc40c807700ea01e403d8a4500862c1c33f83ef16223b844fa85bd162e006442987472eea2b141928a1d0b7e29cc206972515760a3448286d32cc21e6c2c08ae28b7f10541f6846c8b7b0fbc6688b1087df11cc03b807500f201ec4288855162e4d64bba42ad88e601dc03a807900f63c141568b1707de2c4442a94592ee90fbe78282ad19a22c5a156cf0508e601dc03a807900f621444298b1113c65dd2021c47300860ab41868b1710a22c421a7c41507de4b043de834e8b17100cb114571853a4f041a093f104ba2004b0b85be8a67546499c45118cfe3b62239cf0508e513f639e932083b7076c0e9920c89f746840eb91628987494c8cb920288e72c7c8eb8af688a31ddc69f443d8fba466220ec75505b10ffe04680e3107e053a1d8c67f27b6234c51f434f8c6e4662163cdb907ba3b2a156c7e32d6d08f6029804f0e521c7418242318e8a187c4b74201939e192457341e780aa01442e7412981f604a20cbc27d09c61b1c37d418189be5d1a0bfc1970692) (ReplayFast.packedGroup 6 0x1ac00280570a0218f4428805915dd18f6035800500ae14042bd863d10a22c3a31ec57b0c7a0c4c4288b328c7b15ec3798851166626fc32a89c726ca3a62280cae90e361d8428086c9149a2c143b589ad0c7a12a43f1865516511f8e43e8b288ed721449a98b5b13a21d2e2c088828e131fdc1d1880d0f7a204449c884d0b6219ea280c641137214045a3864716522744b0d867b0afa3a644e38b048a031404a968b2880af001403580570e111c6e3ec8a268c7b1d843f58039006e23a49db86bd0da620441c9863d144d1c2658287090d92293451387d906762ca43b087eb007200dc4e3831307261b4c1ab90750d791c26364803b004212a459487f5160a1f844e38599062621f41d585d30cb2053496a93d10056533478546c987461fdc4e28b0480af015c035458b841611a64a988b480af015c4288b3300b31bb4b7c40578fbe1fd44068a4f10120e4c1d186d310a21d843f588170d0200e401b8a55145a1f6419d835711d62394a1693270f661af49ea8593095252c44ea4005800a1ce4285868f00d600d401d80590fae274c4b28967125623b402b805b08d21f842c5934d0c36296c0c0863f15ca13bc982851c8c7f1fd4b41458b807200dc5928a49138e28941c9863c88d3001402c873913a62594495805b006a00ec234852109da2bd4a968afc88d3184457a8afd0fea428432694f114ee19ca02dc035007613c4309852080af015c02c87d70e72274c4b388ed12be258402d87f70746271458e87611022286c369858b0d7e29c4122897a80b71fdc1d189c50fd62c7402bc7f70746271402b8af480b34d6402c8a5d00b61f6c517405b8e7200ec01c869b12ce23b402d8b15138e2cda02dc039006e0e4c31e8a2e80b34d641d187f7138a2c52002c06b26b211a456d935d2e2e2e0c5bb87eb0e5e10f44af896712c223b4837805900b6297420c800480b74d745c1971716ee1b54397843d12be258444d896711da28bc2548039006e1f6c19d83570726576459b4059a6b25c5c5bb935d17061fac397843d12be2584837896711da4c9c3b0864110820ff40028a5d0822276432c8b36800b091421d800500b2016c01c803706ba0e8c1249473145e22dc19c87db11e60e741ab463d86760d5a31cc3ab075218ae767867c88d31cdc4e989571342257c993806b26ba18ac4da8adf0fd61d8431c8acf08d20f5473e86110c7a210486689cb081e25fc536463d8c8219da234d35d15be1d843f5873713a6257c993885115b20c94b8889cb08d219245658e49157d18e69ae8adf0ec21fac39b89d312be4c9c31c83d50c7a214456c463da6ba2b7c19297111396191c234d353108229041fe83a308d118e69ae8adf0e6e274c4ab89a112be4c9c73e861110a22b0c56c9427064a19dc2df8a410c8229b420688408c574d743158639277228241f48a348c731cdc4e9896711b600d401c93b914120ac415b8307051a16fc541462bae2e1cdc4e9896711b6257c9a588510c7218ac58793b9284e28142df8a5529c629f2315c62b2772281231cc03500720c1c18c8a05056218ae1f48a2c8b1700e401b83df2de510f601c803b0daa1a62035c06b16d618e45a4862b0b1610f4555458b945618f45b8863f137a18e45a4806b16d6263c53c862b07ae162c41b8a008c7b28ac31e806b16d618e45a4862b0c7e54345aa89bd131e29e401c803b006e0cf41eb835111d61efc99c871b14021cbcb108b688c7f26f431c8b4900d62dac4c78a790c5600e401d803707aa0fe45158a01067a162c5b8863d06a223ac3df93390c7d18f61ca944314a1162e19e8035007200dc2c589051206235c47482b108b20d4231ccb090c7218440358b6b228228ac31c861100d62dac31e87db0c7d18f61ea806b16d600e401b863d06b20cf41f98a788c7b18e4308806b16d623ac3df863d0c7f4dfc5aa463d80d62dac01d933907f2280231cc06b16d600e401d80370c7a29e4515833d0d922b5431f8b550fb62c247f2863914020f5438493388c7f01ac5b586c915aa18fca86874b093a2c223a5c035007600dc8ad81ab23bd1b26515806b16d600d401d84f10d92148449389570e362d543a593af16111c6e01c803b0fb61a6a364c06b16d61cb439c874116aa28043f195668c7b01ac5b5863d1fca2c2231ec06b16d60fcc5008a2b161201ac5b58035007618f4a1d86392a1a1cb456a8b5509e21484a6f9338857f3bcc4e9406b80d62da442b885115564d745b8406b857e1dac36482bf105a1c6c0358aed111a5c5c56a488d806a00ecb32471b8d921c6c493476b95560f9451542bf8d920afc446876b1556214c5b887691a7e2d2430992fd15a91dae01a80390ed6280415b828d14f25c5c56a861328462d22446c8d50e37255c38d476b80d62bb44de87490ed62d544e9896512565ba401a803b0ad6161c8038ad48ed70cbc34586ed04721e6c76483ab10211b2639b873f0e7a2d545008ad51aba1bb43648b71065e214c55542bf857e268c3df871b93a62d543a18d5d0dda2dc4429871b15550afe41787d9145501ae01a803b16722da40358ad50e7a0afc5a4861309e21484493895713a62d542bdc7430dda223215fd34d161101ae15f8a010e7e2c242bd8b3916d200d401c803b281a01ac3698307056223544ab8699299e2d5215fc4f70af62ce45b4876b0076008401a803900d6)) (q (ReplayFast.packedGroup 6 0x76e0e081da93e745f492681c723cd27c6ba488ea93df088412f49e9826a15140df81c72315276619e833f1911275631293b10e2a23ea4e9c9d3223a03cc88d49d381de03ac8e649d18d46536a4e5c05100a60e1a280c6550a012706029827d011126fe10e8240937b160c2be80888ad31c54387804f00aa15a2299c3dd0a6526ee60f840d185526e63fa93fc855b32f463082ad1a8926de0f081b2936b1c5c38796fa8a670cf455d96230da6241448188110f7e23a41c98532931f47dc0e3918c92d7339419d8c96919b0844466496785ea2a14395494791d60d62493c9471882249c5c9841f12cd249e4b5892719a231ca493c92718ea214c620896b037a27fc4938c5b0fc218c433e858d0b1e236c75a859b247525ae638892712d631d24bdc5050a0e00c24b3c92718ea259c638896b90a231cc4a393591881259e4a38c4118b627fc5d689618b1e163474c88110f2611ba4a3c92718ea214c42a8c7319a231c2493d29f0cae318a05bc271016d23b63e985b5090a0082473c07d0759220619e888091b718c435e86770cfa16042c6866f0ae33a644e3409f8ee60a74212825d278215c4b26809f0609236626a848c91ab30541f08c9086670ccc49c48b59b0e184c6b448019006200458548a3888e53a244dc2ab2aad128e273847b0945223647d860d022a04ca441c0eb00b91ab622386ad2a0d15de296849e8a271e1407a857689175684289848a90df0a34b9c89050771213634387df0fa5150e01b816101e2218a067c543019d20de0718da7029d202e3f687f5138e166418983930da60d9c09a8a608fdf105423547e38fe61b8c3ef880a8f631fcc374801a8ed71ec41db46c5883e11aa24dc7612d9d0d5eac080c08667213419942bf80965a3c5fb42b18d8a4d9a02dc02b0475015e3768794800b001402b82bf05622a4c158805b15122a6c3f086350b324b1c18989c70b6a0a2424b92fd0df5016e158803b0042016c5498927093628543ec83df14ce0d5c51e965d15350d5e4748039006e0cec1ab8393138e2a6a24dc05b1252268c309873d105e1f6450a405b8e7a016a158c49b10a60ac497e8adf29c22b2a24dc857093600e401b8b5b0e6e1f5c4e9896711da2c3c4298b7b0be20e4c51683e506b5126e158849b15864bf4587449b8c621dac56c89b5061a1a2c3768a4f0d7a204424d932f05024e1a3b5c6310fbe12748af874d299e53fc2db86f3137e04c404480bd1de117c63f0857b8fe22032158c8570e7a016c493895713a60ac41f28a2d1436289c3768313143d0ac639e805b124e255c4e98929134624949f984f10c2620bc3d088530be219042bd82b1253e1daa158c2b1161d15ee3f18af316c615ec5bd47e399421fc480b8aee8ed72cfc5b189bb16f51c6e27286c981fe164221bc4e50b210d46ba68674857f0afc3f08057000a18c421b934d14b63f2431f8351153510f614083ac86a34d3c328863f06a110de318843d0ae604c4550843710ae2d2a21bcaa1136e18c435e8efb0f3a10da35ec58f0cf910f62cc8b24857f015c00282be886f214c5a8435190a62cfa15fca9315fa215c4298b0f1abe2c72158c73d111a249c4ab89d3160a214c6ae8b1c80d71cdc15f8e7c80af0014035805705620d4421b934513e510de87e862f06064ebc9bf8753114627ec4f7843d12ca24ac21b89f119422154504435195263f944f442b1806a00e466882b115622a4c39a862f1fbe4dfc1ea8aa5087a259c46d82b7051a0fcc53342b180ee334435e8741006a00e486e82b1161e2d6c7ef835112ce236c15b828d07e629f21a8c03b267228b2158c03500720c2415888d511b2255c495843d086e2ba465083508d7b43f401a803915862b6403b862f06120ac49bf88d515a6255c21e4699880e4d221a8c85516c5015e0028057162a2cdc3f08ab5007600843fa86550b324ff41a88b770456006c4e3949b0df221ba1a8cca106a110f6397843c80af2ad459b80570fea006c58a4437806a00ec27787330ada147202bc06b15e21b4c02b8b5d086e276459b86bd14ba1a644d793d523ae2e0a34cc03900761a6235ec763007600e4a218b830fd610243248841135e1a663df8698886f015c5ae86d315e201ac38d895f264e258459b87f50cb210dc52e814b2d821b2221bcb370ec61fbc35e84a9086e18fc5c18b4d080e182a38dc6d3007200ec34cc6990e5e1ce45bb8adb162a161c99140578dda015c5bb46c98cb2052cb5f405780ae0d4642a8b8280af475c59b4005a6b2015c002935d17050016035935900ae00145ae8351166d18f632e961b0c7a19ea1a8c7610fbe27043fa8815149e203451786d30de61bd45bb839307460eac74c8a5d06a2276420886c9135a4f549a98af10c821402364c33b0fd623c41b38135162a166453043518676270401c803b006e1964b0d86770cf62bc43088ecf0b622b6c588892711d20d441ea962480af001402b86c926ba2d8c3ef8815167d1b26364871b26ba2d8a303c71d0c0d1c6e9ae8b1d26ba1b4c398806b0eb6509c53187ef0e361f8c35e8b3f0952271c31f92c70ed62d4456f88eb1252016a3f1c96b11ce1dac4e38b3e8ed700e401b8393146a1f641ab471b867628d2364d35d16c601645bd463d8afa3a62280c7df0fea202440686f30dea0e8c1d5850126ca3a82280c7f50b9e429cb0d861480af) (q (ReplayFast.packedGroup 6 0x3b062018bb89d7304cc54e43d998be0f646a14e8197760f5c5d14a5b8fc2296a73ec28d0f5539e677d88089c670a540184da78fc243ca6a3c0ff06ad252e279894b0c15349e99c976906b1346e3b4963e945f03fc51749bf95e60f1c08b89be99c3134426b930699bb1db49968796992b47a48bf81c7249d324664881c9038e46e2648d239039a45da019c03325490f0e117947486630d241e18ee6864f214c5f2432186420c9c044432b86560cc40444ab793e6116422e8ab6991350c43d74a0f941e4b7422d928898eb214c5e04c7390a6361a638c40f1a551a663f686988f4f1cdc49340d993460364ba447418eca1d0414696230f5650bc3d3907a98c71ef4bd04c5b85c60bbc3954b8ba46a2e2c92381c7237d300e3ae875b18052e9e6be814e95b7246c259498f931e461c0e391f0931f07040df917083bf076c0ef898f03962b6a09cc8ab115a3af45099485027125b6086896c87173b841c548d381ca234a562c7d1158929f60b08ba693b346d494d40178812005a4b5c0ed14f9076e0ba81da85931e3c16448f993b225aa067c0e9019d044e08988f892db056c4b648b1808e22c21cdc26d073531061328d1a982b07846934b558e322d5252ec16114b928061418a008aef13942bb476384c657da11dc281047519963fa9334885f199421746e78eda1b9a21fc763087d2ec63ec9444974f03acb4845a9904616a25c9c7291d7116f68d485bd22ce07248c84b8b8396073c8bb4b5b809a2d6a594d11f055647ea572c755161214e2541d6e70b5125ee07280f123590c6e3878a82847308e4594431786360c5c044434b81ca03ac8894223ab260d2c11182d691f725ec47d4a31806e28c2358c311192913ee0ad8ae488a708dc358444f88a6113a0ebc4fb03ad2af69158b24955b0f040da4a6d94da2af2227c44f15592e268d3927c96f70a0ca4f484392162262353ca050d4e1caa1bdc84306f52dde22a870296e71804b244b7187ea06ea5b5cba317160f845cd4b698f721f3c3e68b7296973b047624a6d81e229b2587c755052a0b62552c70f2e75130e2618aa4857f084415f444f88aa113c93d422184420d2c11182fe908b21143954aed88b62aba544c7772c5529ce22e88b5916a363a4f4c2ab2a8917b62f68aed038206fc8b7478593e61e144f48a7315111e163c289f280b72c3c141805a94e707040df878522e527a63c289e893e727cc53981c1037e459a539d19103a647f252bd22314ae497a4f4d2072336074c92b4545969627a453985448897112c22d92d896c707240e6916a83bb482c0ee919e96bb02640604b5b8092490a5aac72321912bc63e787cd15e1075e90792b103ae49725a8c10f2e112d361ed8c8c94e301245384b4b93d247d252fc2cd14bd2d26388872305b92d1e388872305b52ce638a93a285a31c3cb6c42c185820b4259bc28d2a912cce33f86811c952cbe6148ba708062ec200bc40f19b9005600b801503392ca63f394c4964b1ddc17f486f82ee21ba587c2412b262132584c7152d2d2c165c683df172d2bf60da82cb036d2bce0138af295eb0dac84187d294e3013453843c7805259aa1bdc3c70fa50886110837b069513ee27d81bf038a492a27dd1f9039649aa0ecc4fb03b12bce015819c8b3f167c2cd96cc95e3048475341d583aa4942577c2772a124e6a56cc04915b12bb68c281c723dd2b6e0e791609587012456d44c381e22b0a0ecc4c303b245ec0ee91e4954b2b0c07a8aa495d302ec04442af83960aba572c08d038e433a4dfd5f1006109064df82410d1a1f4a56fc19100612b6e026804b24312b66025804722c92b5645e82348d3f012434f427980a609e40444ad3808e45da567d59928ce44b234fc04722c50b26164869e959757843bb8d4689f7076427d81cd0392458255ecabd2322038c8984a5182b6294207bc04f01ee0222561d28328ca46aa55fcbb3081a2f2252ac4e514a92af607580e5221d2ad655a885110ae2af255acb8910aa2ae2558c9bd0cba00740ce4a5581fe2952260c4e708ee060437184c08e4b1c4c392853681ab0354081445388a62ab23abc7732d311a7634e875682b305840ac4aab853e38cc17f4aa581ce466a550c52d2af92a6e26693129527015426f8088951346240e391f295071c5c17e4a7d855602ca356c15b0d5929c6023917094db039c076910a94cf06d401280c094c70124740415982ca056490446ad83921ab2065d029019529760ad8169238d295600a889294a3071c41b4a4d83c63eca524c8511a5529063a787df268526064c09449294128f601d9382946b28d451e827304ca4b4a51eca35259a09a496f4a3584ce09d413892d0945f52ac0604a2d82ce4e82515c1c9038e455c1769118944f0cf41ee82c72de22522512d19524a2074c90044fba3da494c0e3918283b313ec0ec81c303aa458a27dc4c3038206fc8b641db83be076c0df81c522f1077e0ef81db09f5077e8bd91e503be496a245c08f011a45ea09ec15d027900465a0800b0022122a50fc70f0e2e0bfa50dc491006128560bb93f326964cac9944a0985261a1c3a7872a940b086c11d47218f7a1f442da45658e421c642b2400f82c60d340074a018d4657b4abe49ff8092071c22e939689471a8ca8d87d30b32128a4fdc1010f2613a42c844f984320bac02984e70d463e0415d84f92b15) (ReplayFast.packedGroup 6 0xb5c1ec41478cfa069c33e83ad028e0e8c231863527d252945aa414793ce130c3e783ad01fa1c8c1e8871107de1f34010848510261f041ec80b5028e0144027952115322d2c1d9975f1609051e14487cd00421214409871915e2051c4bb962b07650f6618883d90d61051e14487c10e221ee45788ea7130625dc9c093371e3e051c5828409081e29246c644c38042429478d954b1f210eb6a9882890e321c443cc95112ece3a840a8867d13ce134c39182d7075a10ecb0e8b4f1e06130c31a94a49e07274c010803b28222abc7814b4f969e00821d6c7190e221e64a88828913ce0eb439182d70cfa1f343e087c70f7218d4a528af51e812d3e2ba8b4f20d92bd61b78af49e831c6439182fe9e633d047fb4f0f804200ecadc94111e073f8c4a18d2496d3134c0108fe31fba2da478144d38042134c26a90f89d1f3c14038806f07592fde3e087cf1e0a0f0430249d39e62557a009c0210026274c7f18fdd16d30044742400d8096008401d886b10da284c467824917ee003480c95a11d152d9e0108e8f208e410c0088f0e93cf19f40d7867d036219ec862865f076618dc010848503521f3440987b90f8220344f384650e461f3c5b3911b08ca1f043e381f103e62da454cca9910a62c6a862c67d036218dc010848503521f3440987b90f8220344f3846510121c8c3e78b67218a446e1e99462a18b0a244bb82ed0f821f1c5a589cd16d12d9e31b87cd0042121440987c10f72202440682890f9e5444a949521266e431ca2183b316ce3c7c88d8d8d10a6100c6b04b678f821f1c4bb82ed16d1279e3dc87c1101a202438c87110f3219f4144867b0362279c88e961d16cd3c7e01090c51e3e552c7ca511d8c6218dc3e087b910122034a8887232a2a0fecb21941d0766446c6c687a310a6301288dc85510a2363a88cc1c70415443e3dc87c1101a2bec74c4ff79fc6057c7a245ed809601247a7457584d609947fb44cb899627cc2ba85ed04e224dc01d932499bb07c4b1c498faa1633722e4c5c916a1132e2f684d50996263c954493782ce24da87fc5d50b710dce1b98438a1ef208c9ba4845904a0f244224c958e86591249bc15d02d648222bacc950aea464c0e991fe8aeb07040df9168899b133425889370ae9075687b90ff03aa4802880d0cf2b02149a381c70325153cae8808f2aa21747ac0e39180a1ff07240e191eaa1ef4a5c91481bf24c143be26584d521dd2a6e26d84d915353cae3f2937f273129067ac8a411e564a42837c7b520dd24ee50293c30485144e49d85129e5303ec79450f388560a74a1e50e990a6384a620c52d2b4519ce2c0867291bf0994620824b1196237a872c7f5130a174a756c7171d5943862e981810b69436e10f96b48a4f149c95650d78fa2174a52ec5990ba50f1641283c482b329740ac50cf85860b4c39545a58b4a0d240904fa78f6a1eec2e84a95952a173279bc0211e6e3e9caa590fe9f7b052c0a183ac82b305647de815f2385432615582329eb305a47ac50bf8092011c8b54223a722088a85ccea10ba5272e2cd85b891cf01fc47342b7845e1cec15b419b8336272a02bc74300ad12663ef86f3093142ae42a8c6aa12f364c3218d7883ff10ac0ff44c7a86a131a6efcd7310aa377a833c85320cd424631697170fc2424433e85890b0a3a642378811130a0c7c96586faa1231fcc31686391389422677d879a83ff194c0ff508390aa34d283dc8551aa1175e408856b0bad41e642a8d869de70a6c77950759b1e21547105073957221545bc506f8f8616ea12ac2550dd65962833c8511b2d416e4298d6ca0ab214c68f4eeda76a3bb2828c8531ad141064298d6aa05b215c6bc50178c2219da80ac8551b31401e4298d84a003215c69642598ee609643684ffb90aa34aa7f9c7d919353fb642894509fd313bc39993cc81731d5405c4eeb8ed659f20ccc19908564b8c11e8eea9fcb1f6427e49cb833205fc21593ff0542141c282823d0061187626e945c83ff066c0ff861c86671fdc20d83a3101a20444e587bd0dee0cca7d0c7c11f413f663b6831d2c7d3f4e0fd897703ed284622c8a109f9b0cfc59b4fc3aa1650221c5c9cb07153ef652e8159239d3ece09883ac974f52845d3888e8bf717ec3064b73aeca4f9a08fc11f16e53e863dc87cf0f9a23b27cfc4772af908e60c0823915253a066cc8d2107be3272582cb051d020f6c1f28b9a8de31bc437780888ff313943fc4f9b89ca595a5b5ca850f22503a504ca0916d53e0604b8257006132462db84e526d92ece3fb880d0f7a0e325cec4e713812dee40395ac8e9f0b543a78b7a967307040df916a960b2e745e383df1765282658283dd07d22eea233c3250b7d0b464128415063233b423382d516720b44504951a83bb32440ee92a288a71d3c2294f7b930a0eac0994f719d3211c27b5c2bb21e13da626e84d126213d968c980e322653d660af816b23fd29060b3815b244d286e0ad82028a731f0c2da42958eaa2ce49fa853905320a5450d423f948208fa111c2230fa53d563bc8a089ea7166c2b94c1b8fe6306a79ecc3107d2324a799c4d12619032e07280ca96bb03fc5ae4f2b82ba482265bc7d70fb232da792c3a310213c4e14e84152b9d3c2e1f083e919191e9e39f87a69de7096417f43a1881e104467141038176040a1cfc3a1073e0222762c85517d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fa2dfccb910a232ea27fc5bf09fd12f673a8655097916fe3fa83ed129e33b42df818d0f7a1f442fd831f06462a3c40483ab217112f62c1857d097a3a64aec44ff8c420fb44a78ced0b7e06340c887bd0f8a1f442fd8347063e0c8c0188809075616c40688ea10cf6120c27f866e98e321546b44c5b8c82190c33d858117a9314e369856d0ebe1e1a344c9fb0d11306614e8a26977f214c5df4c0f85f2259a5fbca212e3907f62e78f2903f90e361c6817313812f2607d92b6978f05dc9af4ba78c8e2e163218bda801b003487b4845801a21125bdc00d297924ee006893a96d7003488043c5801a0f12111c00d04452da600690ce96cf00345bd437d801a0df25b2c00d16d52d560068d46969f00347b54331801a0cc24dfc00d137d2d2e0068c5a945f00345174383801a0e0a52fc00d14bd1a9e00686a696930034a6542c1801a0b02565c00d15952aae0068aaa92cf00344b344f9801a13e2251c00d09450d5e0068356932f00344cb409b801a026a15dc00d05752d1e006949a960f0034bbb4b05801a4e2a578c00d2cb91b9e00686e695d700347734ae3801a4f12570c00d27fd2b1600695f095630034b5e4aaf801a4dca54cc00d2c512a1e006960095070034ac04553801a154a531c00d281d0476006811c8abf00342af4369801a0da2524c00d1fdd289e00693ce8b9700342e54119801a046250ec00d28091dc6006877094170034a2549ff801a4d024b1c00d12c5279e006939093a700349bd499d801a4df2395c00d0e551f4e00687d292d31cfc39e8c5291471214af1481399d24f546bb47cf90a22f8a3e6c85117e11f1e6c887671a891f0642b8ca68f7321546d0479590ae368a3a3c75d0ec2394a344c4631021167638b871f0f29149e2ce868910a2149a391c95d2b751c6600686550fea271c1898a0b0e2313042e9437b801a20841bd46bfa7524f22358c40918e1091e12386be8d5b0e04b8e468d881210446774689980a2f14343c853180d17ee3de8f148bdb103c2048d1e8b3b30246038857179115d683a856590a621446c6452790aa2f1a193cbc1064e2f9a261c4c309a7377c42988511ae1130e5c28d7488ab215c6b4444b82b644621f7c04f1f010f8e2fd899c847308e4ad14115822a3dea09bc62d026d0b461f582d087b316746d343d188ba112a1d9c0f10d590eb63e18ac487230274293436b8ee63bca089c36b022509563b98254871f148c7cd4365aa162a0a18ac04b14390ae601d82b8857f193c55841f782b627fa0c2c035030907d613288a2834f138c58341518c6a1d1a0a3c4cf14c504de3a68ef0801f09b4007403f899e010201ec039057d008656d88628033071c09c82048027350c70c8a2718bd00460f88c0e801b1f043dc880d001a00f40b88010801b274c00687c10d0e1c4434487b91012547c18a8289268e281c2c7838f0c2a0544009803f2a62006421d961d1e060ecc1ec40198e4600343e087b910120c543888021003206eca9882d921aa00f41fd8bf71d1d008600687c10f722024a8f86870d124d1c18a87110b0e00f43918b5d034a54c416b40198f9a00842428813007a00343e086870e221a243dc86710c6e069c0d488092a3e0c541449347140e163caeb861515f63a643e087b910121a343438b4723623c1400c83ad256e3a7478d8f5d1dbe27645d3403d8f821ee4406800d007a05c43e087c70d0e1a243dc88092a3e0a249a3858f1d92185409b86711f425bfa09bc04f169640f40fb89ce824313bc21f403d8f821ee440689d30f9a00842428813001a00ec3e087cf0d0e1c44344868d0f7254ec01e81b50ce218dc404951f062a0a249a38a070b1e0e3caeb861502a2004c01f8121221e04dc02797af2a0a2d3c78196ab1fc61174836413795d63f4c5a589ce807b003407f953b0f9a008424288130f821c8c3e786870e221a243dc88092a3e0c5414493470c2a281c2c38121071e00f40a88b4b150e004c09b8671036207dc1e884c305ae282209bcb4b1e6e3db486981f507de2d3c1b79526802743bc010400d8f821ee4006880c802304443e3813303463e82006c011001a068c33e400d93ce15940dc86312d7600443e087b9101254ec0b884d30d121a347ea8133007e3cc4082800d2a0a54542f6843b00260f6410681471156118c75e8391026e07240df8f94826f04dc1f1826306ca402a1f1d61f208d0e467a582631e9d004e010803b10d62abc5098fdd1efe56cc742400d8e461f3c1e88b49074600341b7801303ab1ac418883e31831004e0ea8574801b0d7401f87230f9e0f445a487c1072200341ec801308aa1ac22bac021090a3f1c5708e9d2a823e42006c5ed007e008401d857516960bb40068fb7206a25a45574575804200ec01f9411114256e409b8f448acb00440d6867c88533ee45a843ef807e3cc45a58f0e87b33ec41318fb68767008401d820d155e22bc6ed8d25203a098c8234147804200ec1068aaf115a15d45098e9320d22b8c7c440139f2255cc7ae401198ee279c0a38b6909a6004c4e9867b0cfa06cc310953107b2115438883ef09a6008401d8b4907661ac4b0e8b6700962abc131901d20323c240088e8a87b3134c01090a5213e3a740088f1a87671c6439187cf0e2206245b283cb009e0154037903d2a4215943cc866f08c610a499b4147828e31da1d6c7230e22) (ReplayFast.packedGroup 6 0x363c0d48cbb093e37b42c08e751c11127e7098647080e1fb43b293d50d3226bc4d689ab0b261aa447893d31c12517c2fa87f527ad105e1f380330c6218dc6c78cff0c4206a43088cbb080e1fb4709874b1bda1a643058593135a382447886590fea487ca2f43e7806606a431086310c6a18dc3088e131b8a13c41f384670f9d0f9e1f381a883fb0624b5240758e920cbc50383f52e221db414995472dc60b5a019c1a90c6200cc3a5807503fa545c7ec86f90dca19c476489c31c150cd6ba78d2d07ca325a0fec635035200cc03a81030e9618c4a8b8fd90dee1be437286710b1e02244e1900682070cbcb7083f5058e11c43cd89fd0756040c77d407583fa06a4019874b0c6218d4308833500ea25a46498d4480eb07f420b86110c6201d219ac417066901d64298d1f187633a47f98074882f06a401983e7ae225cb420f832503620eac4b0968921110f367858c2b07be304219ac6210c6213fa0fec0332ed606a401981fd0c6e0cd4338858f03120f3219ac335035200cc0fe863127b2401a19ac1a9006607f40c486310c6a184419a43cd88565aa4b2081f918c61f144c18e78866b31846c88d01066a163424f8e1b2c8232f419c83c3872a333219ad3d91c1507f620b83ed079a25843e281fc806706a431086310c6a184419a803309fe0c9e19383f5058e3f62193c76d064a565c65b8be119f634f4b818c5880670cd40d4822b0c4218c431a86370c220f0c33d85810b3a10e435783e70c7a414427886c5087200cc19386891a3d0f9e2c083e70f4a498c15646afae6e2a6224fc30d0d161bb424f8811005e08ea2cec58d0b1e1db44b08325058e3a641fe959707ea3bdc156859d0d5d0f0e0d483350c6218d430886410ce20f0c30883e70d7e1b1666f85ed17811afe308905109e23f6482a868918e90f0e32083c3064a1e6c37286f90dee1b4cb74872d1d5a1db402b8fd904561abc1fe89bb1f8611bc17e8f0b196e529474c824513de20bc06a8b671346266c2c9942d27e626348608de88d5f1abc2788cb70d7e1a245d58075171d1afe53c8c2b191a1afc24d46af979634bc4fb8c488d1305dc4fb85f52796307a1e1cfd91a8a58f41e1441b97ce0f9c3228dee87cf35146c88d011f9e2f9a1e1cd4518c227dc5f343358352106c33d858d0b020cd431886350c221a241e186e52a2e0f9a1e1c689053a1db411586110d5e1b141e1874907e20c744b38bf72c5d0f0e80383c28d8b0a743b6822b282e1ef43e28347101252343c9878d15565932357c22b0fea5afc4a7816f1022576453b8b7a87870f0c6e346898e860c34b2b8ae08c7b191c3218bbe8b3b191c62d44ff98e6385220dc1a90ce21db402b8fd9066a18c431a861108360f9e6c583c310a62f0461d8813135621949e48c9a87871cf46808e1b18c236443eb83e7105e268447483c31979106e31886550797401c705433588ce06a2163c9610b02163c2c686891ee107f6236846b066a0eac77d88090f7a16741e541a989fe5d4c009c4ff0c4218dc0d481fd0026391c7218d530c7a1ee4310863708361fdc1d1880d1e4a24e49f48cc90fbe1b4c1838c6d058e38f231ec6210c6e391c6a98a3b0f7218dc3108d0b081a18d46ea87330c62332420f863d27d237e463684ef051a588c29989051c7a5a143578e40802718dc31881a9002615d4712401383fa06a431b84ff0c621b1420d83a31e4a1fdc9f4880d0da61f7c0098cba8d8b1b140fe81a909fe107c31886350c6e371467f8d43081a18f49f48ded1976317c321874187ba1d026a3c6310c6e3822362c1a90b7f18dc3188e2483fb06a431b86311c4213fcb348189035218dc31886351c4a10acb2090150cb24e240fd81290cf506a60fe81a90c424fda0fec1a910a216fa0d4c4ff0c6218d40d486c51c46351c833865903fa4f626a3ce070cb21c22362c8510d8919a642b8d6a83fb10c40a5866903f91b166a386310d89351e0d484ff0c621c2432c8e0a8353351c0d486310aca388a06ec0dd02ea0ff40fd4d4790a218dc31881a916551b1642b8d90835313fc36286312cd218d47118cfd1b863504206841f03524fa46f58c5d1972190c1f0874090e3214469c46c589fe59a443841a9883e1974b0d96472dba19ec0d4857d0d8a589418f861490e3107c9f487310c62184431e887110a2324e6f782ad18c232f4357828d27925a0470f463d8c7a591c0d486c490e321446a2476f90ae361a27fc4ff10e2510c31886350c6e1dbc704487189fe21c48eb8d47280d0f6e1ed83e51925351e318863528861dbc42b8d84929f429c27095d5216e5afa438d35d09fd1dbe65087f10cae1dbc33d88712e9a0534853802d2ba913fe31b862109fe253c3188e1295bf063456f494f89fe18843188e1110a213fc2dfc6310c42385227fc6310c6a18dc30884ff129e15d42df8dc50b7e351c2788d4317ca05dc32385f512a250bca1c4d4789e21f3e6a18cff17ca05dcb9845bf8b7e1f3a63bc3a326d51f3e4288dc28b7f1f3c39e84f10c8e21446a08177081e4d7c1ef85be929f18c431b8b2b129e13fc31887f7074620343ef8c76929f18dc3188e2509fe18dc318861116562f9c6a28d012c7a253c32086450cf6382c6f7857d0b06140474c8c77a6d60ab24a7c33f02ee4e3c1ef8cbc89ff253c27f86370c6215d24a7c4ff0c6218dc59544ff99f2)) (q (ReplayFast.packedGroup 6 0x1e241638961130a0fd41f683fd06ae262c4f182ad14c23874309859c85b704fc1e494e113c600ca09fc6f907921bdc37286d329c204fc06c82db0cf6163c2d042db8df20f2437b94e1027e18fc37280d90c2213fc09084f10e321b4c93186410b4201f47128e1d1122126c43289af0bea2f9465d8e190f7e05dc6dc8d4305b6317a448cbe50812363a432c86713621d2a2d0c0330fea022449a8145130a17ec0b98bb3112206bc1fe82e7089e36ac5308db2827f1be41e486f709fe18fc38c926329c24bf42d086770d7a19f404487930f1225a44328fd5027e06dc54e96cd2bd658bc9cd971c90cb1e243c686f90dee0224372822b10ca0d5c54e81b9270e04b456290e5033a29bc57048658f121e343c987f50456219414b89d32da626444dd486585261b941158b7b14ee2a9c432961921c925a63c4878d0dee1fd437c80890dca08ac4c183fb2d8a2dec53b898d132225a44ddca830a112636115814508721aba4c5cfd5137e06d24c1c7890f1a1e4c37b86f901121b9411583f106ae2b845428a7712d23f540a281b520ba4cb24b4c7f521ca26445be80a50369259e39e8cb7105d1d2e712849b1c3918fe32c874a8b431604b9744ff8dee1b94193c63f1c9229bca9641218e320f2437281210cfa036431b8e128243259c32a86410e320f2437b86e50da653842b5858f0ce23d1c19384ff21ca12a47078e151bce1fac09044ff9d3213fc709432792ce19643388f470b420f2437c8ec9028a1c64a7092fd1c2613fc19383ed058d259e1e486f912ce3e9c33d88db028a3b224b3c3c90fea08ac406867712ce168c1e486f90dca19ec46d85811d9257544f2474b87921be4372874b0cf6270c76449678fea1f4c2e8836d06211c6693192fd04561f842cc87190302181443e47198fc218c42e045a1a5fa08ac30885a10fc216642e086770c0b196438c45a18c223d1c709861107924bf433b86410cfa1b94002926329c22c047068e0f196a385427f8961058e0ff41fa83ed093631649d98d3c87931bdc37c92fd045601440278023003a01b403781e7146e168432a86590a122734302867116f63d1c58d8ac90792184c58143c98a8a07741e480148c0b4bf451b85a103ce19644e694e1164601443fa80550ba61f442c986550dca19f4308896715822b5c56887eb26920ff420886051485259e33e861129c228dc2d081e70c822c8c02887f500aa174c2c986e512ce0ff458190fb10ce26c424d8b0c92cf19f451b85a103ce19644e680510fea01542e987d100de01b402786f70df20764a0b8014929f2afc208840b1a5924e60e68447220924be3bc87731f91236e188867691ab1554aea4865ad9a180c0db4799a53a46dc0e3923684bf0c74149882115321fc4af089eb2c1a1da43cc89670aa22c9412f802f004e436c05f85088707260c1c147cf8f9e23541f483df185d1f3e6a98c6d07ba33223e4c3110ce915860f98560823304640aa476ba69605dc200876b142919a61eb881d051a0c241d844598dc224bc13b95c688930fcc23943e790aa334465641038206373c1f38cd11b990f9e0818dcf26b20f9c6e888551ad50f9e0818dcf07ce34c422c844887cf510c6549753179a11646b584010206373ca918dc902ee4f7c48388670fe232846db83e709e61ebc2fc8dbb0c22164c4e2879d0ae60a249ca445982064d646e7410380ea37449ae81030cd23732081cca900ea374422c8c4b020632846db410380ea37443f881031a620a3439f80751ba2205c4a092ed07fa3724b1184f3120a36ecb428dcb0dca1e7222cc0751ba2208454c80751ba22b343f88d5d1b7618c44e2879d0d7a1bdc5be958b0b6d040e03a89311ba101d622c904113c62b344288dcd10a635ac41d810300ea36dcb9988db1b7501d63e48d3110a237344298d6b020633d43f68bcd162e26ac4808075277e312a3e4d04110a2373456684150d32258433e47c79e265ba4199ca8515c1040eba98dd12082040cb348d3082075d4c6e8845906665d4c6e887c70cba36dc3b28641159a33d43f6840d108226ac48097250206312a3e3cacd0d3219da22cc8511b9911261f9842d13d637346b5847310ae373a124c7f50fc216643e9414f8492222c0a743d187a21164222844924f511661e8928d08b249fa16dc32b0e920a5c1f8962f05b60a0c57447b78ebe4f6a3d2c7b70f9216e214cc2991c651b1629585230e551afe8338e368d3318f40d446898fe24dda31ec0d914a60c4224fc58f0b1a24d4408441786421e6a1c4c7bd071103661889443082e0c4424f867b0b1e163449a88111df633e424f867b10221e4c4c285810c4218c406c8d911c2a37bc50786451c16262c5f340d98c4218c43088c730cf620443c989850b021fdc52780d90c8e190c62d898b1bc903661158a0f01b22a6453b89e51b09127e31086310c6a18443fb8a4f196e13fc24f8dc7197a364439e83e5105e382c4cd865917ce33e43e3449f8ce218c43088cf91fb203621e6c3e51699036665b83cd0f4e20bc4298d8919362a5c68f80d91875105e4f18311862206a401994e11a8d0f9e3228db6862306a401994e10c6218d4b068d5d0ce24d746dd8cb30c224fe439e8cb706223f644178c571a762be406c8e0486233f6418840338c6218dc0198e25006618dc31886211c26105c5f286110c6a37142788cff07ce) (q (ReplayFast.packedGroup 6 0x18dc92c9273117f583c75c48918eae22fc44848ff966a2a7c42b8b3c917f015402886570b9d22465448b3508422a7c42b8b3d0c6e19f211ec42d047a26d455847d587fa2a223abc7570faa27ac38c88438066355a3eac7d50eae4bf46af915900661da402b884290cb184c5e34843965a040c4e78b27085a3f64a2187d70c2629d44fc9703148d204e33f868116b11f563ab87d510a629143f2c033153d1f560198b448eaf33443a5c03316791c66029804f2dbd1bee02a80510f8a435a36bc04f00a25d2a367c7f30ead1926a5b92550b6e17343f381808c7f1fc49b4463d8c921914723462b81fe03022f0c4dd2ce113de27b87550e55177e6b08cd707ba31ea2a5c75f09de15b42a54335866a35941eb8db28b4b0cd466d45a18c4243322cec853066914e635087d286d30da440642db994a0b6c29c8851194e15368eb8c9c8a73335c1ed8ca289ff302c1f08c86842b0fd405f89a9026204bc10a8585175913ae0d4867489bf059c07880b6897310049ef44ada1fa18bc3f285c10b32207c30240db9506036a255caab01bd12962ef8830893f166487044938fc216e42db95cb01a2261211fc23f0475123e3da8538889b043cae4443f86c6106a21ac1710879106e0ad9468882f05a426e95b8879313a44e043278b32324215cc555107908de01795aa841f11dca47415186ae1d0cb05413d90865282059c327004e0a5c1f894c903120f243aa8151133a2b8c8268825132e25d410c8237043a083c13f80bf0a160a9431a841713523f5409981712aea02140ab85350b0e204437d90fd1836261c359813d057203ac0598a13115a08341028cd516ed0ae615c928f23263d9494884d51a4a0234247893e85730ae420d919d241249e4ae0836304ce5a8443d441b8bc2019c03084d5016649dc902887b06c65a8215cc945127e233c50980b3015e017c8c7977322c504f60ab813d057244dc88f913b225e44cc69297432f1d0ae656c82b9089a0d2c8a99155228a00ec26a826728b90ae68a691112246453c26a80e5038e0bc209ec157083604f489a911f225e44cc416836319fd04f656c8435027a444489182b9229510d6890910d228a0ae60e3882d17c904f6133813d086a071c1b191150572445a21ad129224e442401d80e52d5504f6103813d115a44944878998883744ac8a39151227a28ac09e44178c6a0fc414b8975209a09fc4d481310c5505461f8829712ea0c9c11b802f209a09fc05f87550e3a054431a86cf2c6d0c9e1f880bf052e0c9ca3c43c986920634863432787e22e4c9dd80bf0c6a2a940dc849315bd0b1e163832185b6328a163c2c7194a28644288ca70cbe10d446d42db80663272163c6370cee196464e42478c4e25fa10ac63b06520a5209fc58f28dd03660198e2a818b38546c88cbd07ca13f2019c7f5018a20543dd901106261994123867d0f361a641928d8f018a20443fa88150f764044a7082470cfa00cc1d3835d0f3604fc32c86990cca184406c864d1c920484189926325fa28ec32087bb20221f547098b1917ca38646f684f108121ce43b28321099212e410a8e1d0e96121425284df0fd626bc014802d12f24d243df86a920ae5864ae485970d2a15bc47f88bf0dae5d8210ac7650cfe2c6458a8641097213ac70e874b0952171c3f58a610dae26bc9a486a9285a256c2ca85970a9a5b4406382152d65091e09f80d90cb219343208e4902421fd406288150f7640444088393062615ac2c6858f1d3224d412382c710a6184c2788bc11aee204c64d8ce9135a26ac3f68411067623c49e98a8b06ce074c3d742c79d3231ca123c0c5027e193418986651c2604fc32c858f1c92031497e87f50cca0c4c40888150f76048432080d90ad619c4808858d126a0b1ca8b82471bd90b1e062813f0cb20c4c3328be4848f091ca0f816f1faa053468a8a66848f13c43b285490d5226bc9ea8cfe827f1fd406288150f76404433d849f11b503663fa80c5102a1eec80880d9027e01f42c7841681b31fd406288150f764044189866529c2163425c867d01b2389209fc6590c9a190472481210fea031440a87bb202220441c987d50f7a0c4c332926329c23a6449a8e251c2a364465e8d011c36184c1f2833b083613f46668175218e3182090c0c50626538497e8dc70fea031440a87bb20222044189866529c24bf472481212e361e6cbc2858d0b1e3a6449a831111b6428432c813f0ba62f2c49a8e992f0a1e6c189876d048e4e1c163966705b651f45e481b485b750f41e4832705b50f262a288b510a63712193c19108710b6e21c8ed7031a1692163c8d5005200bc06f9384848f09ec12a82ff11aa00a4281413f82de0534acd802501be5c9a090c325018a0c4c33292fd20a23712062c6e50dee0c9c09092fd018a04fc6688dd4827f0f2409092fd018a498c6e994e11bae1b4c31e867d1956416c97e82c707da25841fa8d3307fa2aec62640c599a2048431f871925fa2f2c37c83c90dee392409f81210e321b94369926325fa191c6e28db51b8236fc56387d70c7a1d9427987eb0e6e1af433e80890ad6055c21f84a9095612b416d8cf327aa10444d78a8b0f7e50b40628695048e28f216dc935028a439209fc1210e32538497e8dc68243334427f81210c7e1c641e486e50dee1b4c93194e10fea4bf4115813f05b61af433e8e990f1a) (ReplayFast.packedGroup 6 0x17323f2c5f509e211523e4c7330e5e374a3b7c9e7023a06ca204c4091d8119a63b28dea88ab048422a8dc70cd231c222acdbb08aa37143abc6570ff622fc4234455824219a422a47518d3219f2334c669024221449ac8dc48cd34d746e341219b8604846dd414b82962692233c42d0ea23844233876f1c25097e3a495170df21b9412f446788ce3344708446788ce38549ac907888cf43f49ac8d870fba0fcc69e8dbd194218dc6f3937f12de198c2778e0d0ea6384462c875f0cd232d2216d3590ead0fce2168d8707e64d64709885108ce38421f9c3f3132a3852216c9311c2a112487443f387e6384c1f68d8710a6385442b842d13d638423abce1326ba38544288e110ea300cc7014427884e408a3a5c4d909ba4c3a3a2c5b11389085624a8030802b005410a44eb802a13aa249c01509251c6600a87c88e13005446d4247802a091a059c015016512f600a84bc8533005414c41a9802a06a2188c0150621004e00a80128d33005434c4571802a15c237dc01521fd1bc600a90908dcf005437843e3802a0f8a36bc0152df91b3e00a8e78873f00541cf4295802a0a52198c01506610cae00a832a862f005418b4671802a23ea1b2c01506c918e600a89bc8bab00544b040d1802a03422e7c0150e1116c600a86388173005405c45a9802a1d122c3c01513e915a600a8b7c8a77005477d4137802a04da239c01515d50a8e00a82a287f3005477043f7802a2c7a1e0c0150b510ede00a8ed8866f00547674329802a3b2a15fc01514b108f600a8ec8840300544bf4193802a064a0f3c0150b61076e00a8eb481130054a0c4075802a2d7a038c0151d6501be00a832880db005449a4059802a3aba02ac0151d55014e00a85d480a300549c34031802a00c2027c0150111008e00a8e98803f24dc7ac9290803b15e43374015803a01bc59e806d139e005401183f900aa013c028801f03b6214459a85810b0e01ec573810316621d9439e84ef0d023c4c03889e314ea27e452383e11f99007e1fc8671003a01bc59e806d139e007c00a8023009e01440298a75081e01d40ba81770a8a2c9c428882d1056193c59a8ae70b0e01c43678059020627e44098e7c80a7007400a802310760fe4029804f2846105414e866f0ab60c1203ac01d1446007403689cf0046103c0378b3d003e0cf41ef83b710a250bc59a89b30eda126cbbe8b3080df0fdc00a406d802a0fdc00e801500462cf420f871910a22cd200fc015003a008c1fc8641003e01d42c08569166a4a844b4401f8c82005400e804f00a22c9c31086d70402273c2b48b8b254201b200ec05500a2173c0378015003e007432c864d0df60674039c3ed19d901be1fc865900e619c451b804f00a2076400a806f00aa007c02890e50266117c0db4073802a008c41d83f7121e00cc4eb40158046079c42980150e9601ca0f3c0231076005403988431571005631b8a4b0ea20052039d07303ce2144559401580e600541fc806f003e0074b0781330c5606d2100c0230c821b5c1004073847a01cc29d802310a61d2a11ec0730a76008c55c883b1085079e3ab802280e714ec01187570a7601ca038c293063a1db45404015802a01c43f280739566008c41d8ab480e3005411e861102ea008c1fc806f003e01c4039960f26fe11cc50c89ed15520afc53583dd0cfe1cec548833d0eca2cdc27790fd151901ce11e8611066d005611e8611002a0cdc03940758c862b9a039c01500aa014403985cf167901b601183f90af201b403a81e7164e4d3457d40758c26079c03a406d83ce2cf200ac023002a1964036801503d626d45254015847a184401183c1081200540ca864d0dce583c9bf8a75144627e42998b2c917f1c3c52546e780da008a039c853004501b64298b3c802b01bc036807100e61b9c00a475790aa214c5bc46e7847a1844239802310aa214c3ab447380de01b400f83f32c1e4fb47ef8eb8878322fc011423d804608f41e086e708e6194c45fc85510a6275c66889dc88e71b9c1e0802300de01b4038807308e60054429844913b911ce373823d0cb211cc01146e7878208f44e48659153d0f0601183c1047a193454f847390aa214c59a8cd10ead0f060de823d00de01b400f804f00a201c403980150dce07741e0847311fe3e2c7ef88be91ff008c41d83f9156a2acc2c08891806619ba239c02310aa214c2398757967a00cc5bc46e78ce20fe211ec6770c6e008c02a80510b9e08f219bc89107f108f66458b3c80471d5c11e944326ba008cba99755066e23fa011d7531abe1b9c1fc85870b02208400f801d004614240ce8c1900a6013c21682fa8dcf50941fc85870b024d7419b882100de00746af960d0ce225d40dc86e70c5525d600e80230a122a641fd433787ee334431b960f07f201b40388073066e25d487e859092eb0154029804f0cb62af23abc7571645224603680731e8e25bc87e85690b211d5e51b8b448a7718c402a8053004601c40398a4b0606450c795870f0a76572a1fcc757112225d41fc8ab500da01c431b960f066e2ad4029804f143e292a1fcc06d00a6013c038898316f211cc52583f90e1e1c5c19b82fe93072acc4298b8092eb25d43ab8bad162525d6448897507ee2eb44288b1a92eb2eb4591490f80de01b40388073121e277a4b4c8511679243e42889dc87ef01bc036801f07ee)))) (q (q (ReplayFast.packedGroup 6 0x12241ce40ef8d0619fc24640e98702423c1ba907f070a0dfc1ae8e6b0d0a19fc17580e920a6110407787d30d423f548018f1907360d3456a88f481df0e141bf8e6b0f7603bc25d80e920a60bac1c0908f06ea41fc851835d090e0134267811b213a03d41fb909508f6528c8018fd500723c641a689928237428c267804d090e3f1407883f7212a59bc23d94a30a1614b48018f211d3503be074905305d6428c34186810b8a426402684cf0966246c7ea8f190a863f12074c11b029205140f3909d088a17142d19099090203a40778edd07de3a6a222c2eb0702423c1ba907f070a0dfc1ae8e6b0d0a19fc22244bd873612262218fc482370bac1c0908f06ea41fc1c2837f06ba39ac342867f023611163e986a11faa400c78c834d046a22f447a84450735046e1c2837f1cd61eec08d8489090212ee84c84e315fd12be0798fc489133f1407282e91db9120685184cf009a0bac1ba907f090e39ac342867f07ee425427c90031faa00e478c886b069a2b521fbd0a3099e013424386830cfe00ec034891909190bae1ba907f06fe39ac244826d04e2046c801905304320bac24083f704ed12063dd90a3090e39ac34185c30b960514857909903ce12bc84e43f785760fdc24044b5837a070ca308f8e891339ac133827504da40cc859900306fe0e1429c44879f8a05a485144758d0a4aca213cc29129d104e3ae875f1c010fe642a8c4e86bf20c49bf8753124d0d4e2e08fc914b9035e3b9825d2636052c18284bb01ae0fe21a7c1a90cf90cd62078740848b0c7414996d684530cd42d24199a00235920bdc81b09e61eda0bcc44516d9042e2b5878680f333643e08cda80871a3c10b801325fa010c34782ad00264ee4bc3406b83120662021c01325fa32f4009804300d6340419d84491c4a31841f4807914fe25246c88393018b0fb43f740799c461b5470f87f30da6112459583ed12fa33b2035c44925fa0a7403c8b2a808702cc009c04300d635140858013084e2f9a009c45500d6351465e80430216104c1a080130da61f6c70580c50c8a37bc9f184bc818b17942248e252c260312085c04300d6351465e801308aa4f74680833b08923894309873909e21f6c6c883e5072a59e44d189a1125223a41a99519044e148459580a9052e1d2456e406b9b8e01ac4cd8cbd0d1e0d3a035c01300d61a4c65e82290d2200e402182a50d1e4fcc6e384f11642042c10b861307be09147f290fb134605e40bd859506bd042e5908cbd0026010c0358dc726961a4c114869100720cf415287db0d1e19fc40d810b0f6616542cb85ef0bce085c278833d07be09141dd89a305220d7e494885d0a36148443d80ef0155042e59084f127e61ea410b8613048a17dc4d1817902f624a428d852109b603bcaaa887b121a217423a853f0d7212d2035cdc709124fcc035828f05221c2c3808cbd067a1f6c3478b21163a085c30983df048a268c4d087bf11d21a6c1ac8353090e058c127810b021217da127c85f2ab501ae65e868f08aa01ac4cd834e80d701ac22a873909e22c7459085970b2a32f419e80130fb61a3c33f881b26964f6c10b861307be183c41783bb134205ec4748c7906b209d40b18127111e22dc42c88730d6e0d7c127406b997a0cf43ed867f1036122403587b2891332f4347899b1b8e0d3e10b82458c260f7c4b3406b9b8e1fa4009868f0cfe206c278873927b61ad40358217917e3892035c739103619fc27893db0eb232f49f9833d00261b4c3ed868f0c260f7c4b385f700d6268c4d0817902f61efc474869b06b20d4c5908e1f090e058c09386cb111e091410b885880871a3c1568c611b8e147c1a78cbd1c4a0fa465e822f1b8e147c1f6868f0c2601ac0218b2109121a6495e929921e253e497084df25d5147e00986d3197a1f6c63084491b22389411783e90c264f244d088e928ea3404a5784bd9c3e1b5470580331c45004e0098dc6812315f401140138f8e1cbc65e868f117e389430986f318c2004c70f875b1c1612f421d83f50d3219f433b856b0caa19646f7809117cd12f63bd8b2a8027382c34788bf1c4a184c3798c610e5e1dec595885707ea004c33e8677097a15ac32c8def17ce1d7c048c22d02ea1ebc4a6895901221e1a116c1b71faa2292048c75f0c261bcc278872f10361efc494879f2c6a147c048822d29d11f1e65e87db1c46115439c88db1c4a184c37987c71b220f9441789a30f7e58d411384550c2636441f2882f134624a47118c61063a0a4cb6b80a92d2a15ac7ec47c78c261bcc630874911f60f7c6a296530f8d23ee30986f318c20fd43a487390fb620bc4d187bf2c6a089cad748db8d1e22fe224934505591bcebb693c8823304649e894b684433eb445f4155a8864d748eb8155044235743798d1f2ab2350a379c50b04421ddca21935d0fe227143ce92950622196c6ae86f3117f239c2c8867c914b59cc2a24221a8860c448eb82210fc234ea110c50b28864d743f895e10eee34fc8eb92950cb6229441088490cfa20242bd89fb05124e5445f81b5023e047453d82210fa522fe27488210d9203fc3c6825f06ad22963f889c50f3a0a247d988478b7222942db41558fe2142c31b937f1a7627143ce867d051213a49ca8b72805b58e40aa81531ce616e42db802d010a4cf233ac6310ce9210e32c8708905b1ed4ae648138caa) (ReplayFast.packedGroup 6 0x40ca004c08f021a2162000c4870d0619fc00090952146135448a40018002427485184d90012003c04193d121463c64ab88f8e8013003c04193d11e3200dc00490530002427407a84871a2a3f1483f90a304e2136412689451286230c48982a92822052408d90990096400c85990330432569a041c00920a6000484e80f5090e06f404181e103c607947e28edd211e42bc2239029019d020e0de800920a6000484e80f5090e3e3c04190af03de07c47e28edd211e111c85a40838002190400787188003428c272800920a6003c2438fc501e2020c077800127a23c64082816f20fe09c422b814d0a5a02dc84c80b12afe400c26e8f9f216502de078804d099e02da0a6c4e5010603bc000800f27a20c440dd40218d061a042678020820b003c9e8804f216203fc0d940ef806e00d478c8e9b02da03fc0274001800242cc26e800920a609cc0de80831f8a03c4272814d213211dc0778143009e03ec76e8047082d03be24395bd1dba011cadc40019f8a0024829800f1cd603bc000903301a24264082814d04e209ac83f900302de0864a4e82b109462d22082c039020a08dc801414d809a03c424386830d020082082c039006a400c5508e9a81a311dc36194bf01a10006132800081df06f400490531f8a03c400784871cd6019c267909908ee1b0ca5f80d1206611d445b95b081a3569c363821f14ee1caa041c00920a63f1407884870d0a1a0403f808304c203440de810521660a241e4907f2066115c0774105837a0984078848709ba0004819827b20fe115c2c5811a800306f407884870d0a1a040008edd03da423c22380ef84965a6c105400180961a14340824b116e232c431888700020322068c261010601fc7e284e50012414c00786850d0642c40a693d11f1e00940828f1901de00dc83f80d11d4642cc81984dd0096069c2a18edd012621620d3c6850a062d4c84c40ef9e321a0433f81a721660a0c1e4900301de40ca0d3cf191f1e046c4b990372bd100260048fc4816309b40a4889729110026058805f20fe0024851405f850a08d2004c0b109ca069c004824d09ba017c859424d890e176a02fcf19016239ac342867f099e426402f9003069a520a02fc4770d861a8cabe8523169d002605884e5034e3c642438e6b128a24f46ed88c31226246c457811b2166079c3c9800900ce01842678149041a4264801843b08ee1b0cabe95870d89002678c80b10d061a0400484b300be03ac84c81491d3611dc5509002834f0404243816d0dae079c83f90b3214604ae26e8723023503e608d9607246102c6058907f1f8a427485184d901e6003c00484290e3100268518fc5090e3c6401b85db209224fc4a18ddb001240dc457941102560e6410640ef869a55ba074c11b15b625c2058c16f050a03a40688a93216642647e290a3050a1854264909d001e03cc07780b11e3103be84e80f30d061a040778e9b01f23b742a08781099903e6342809701f20ba45a9903281f3003c0f7871881df048c84e816f015203bc76e89b702de003c85881b281df003c2a08a7d037a07048588f8e81d305bc0078323266d02c69e88099837a0bc2007c487001e40cc04c816f06e2423c058909501d2098413482652166414c04480f901fa3f1476e8e9b039a20da074c0e91e3200dc05890950132003c819804b21460d7424386850d02093446780ef0502069c8298235213a1364257886c846b13940808614834f0264077828106ba1a14340800f2066093445b88ab01d23c6401b80b1212a0dc4847804b2146121cb04909d09ca18547e280ff01f6111c74d8edd039a5e0a077c35d0d0a1a040079033049a232445e80b1212a02640b790a30cfe400c3b182a501de136426e909d2166079c144905314aa0aac74d40ef86ba1a14340800f2066093433f809901d223444a988cf1e3200dc058909502de012c243886d01c2034436d90b281d302c484a809906f20db47358a871fa902c685184d5001e40cc1ae86850d0203bc48b88cf04a10266007903321460d74342868120fe099c12688c9118e02c404c9094816341fc007903304ce0d743428681049a232445e80e91e32052480190a311a2254c08d90b3206e284c24389d12b560a94017957d0a1602fc0938e9b001602c20a4c6850cfe0d3411a40e9a14641fc1ae86850d02003c8198267049a23444a9811b216622dc4558e6b02da03a484a8fd50b5e16cc1be908f1f8a121c2219063041a414c0708287011103a61ae86850d02003c819824d1192231c85180998d0619fc46c400fa14639ac34186810cfe0dd41bf838520fe03a40078a87212a135424689171222244c48d811b2166026435087d30b32069c25990988133428c1ba907f01d219fc341837f070a39ac0078a87212a135424689171226046c85988c7115a246401d816d0702423c243900304da3f14221809901c201a4101804d03a212d484c85c7215d026613e8ea10792426484e804d11c1003e0748381211e0dd483f838506fe428c1ae8f19001e23d44b98099212a046c859973f097a400a08dc6810cfe09d426e86da813303a42428e86801f3c6483f90a31cd61a0c33f9037117a231c007900304324e6c3f387d300a6026446c909481333c6485185ad2bd23e3c04c81ba81d30e04847837520fe428c1ae84870d0219fc07490b304ea137436d895311fa)) (q (ReplayFast.packedGroup 6 0x9c407695a31e4e013401a86850cfe133c0b5886b00d222f44a9811b1e7651c404b82331e0d001e0208e7700323c440038f008017012401040078a16001c50988ad1e5e05a4459400781da0e3c01a84e51cba510428b896b2b8202b41528eff1e0e3aec003800b01f6032479d80cb1e2e0a04a7c86a704ee18547868efd07660be478e40cbabd63ce407d816708ae137c10688ab1d7a134479385592bf6561477e40c985061a8caf694a2803301041c78e7700323c9c7978e770a56142c267813910f6243405b401988ee04042858f2f01963c5c0b580c91e72523c77e80191e01032679780cb1e2e14ac285838f01923c0209cce5d027103260b58e5d01d603244568a13027357045318eba81970404285805f1e02056477e80eb00323ce406481cb0271006607590611dfe158c00c8eba808301040658f270af218c4532883c83473c1c1728f0c8197010473b8f010a56148c065891b029b3cbc082c4cf016d032e28588ab10ee145cae08eff1d7657ac07d8f390c460abc77e95fd078a305203ec0351cba22c44318ebb01da298c78840419cee18c403e8f11019627ec0d88f3b1e4e013426880351e0203ac0828f1700be3cbc0ac8040820b059c13a8aec819739dc03e8f111cba14f47808d0f0aaa15442ae855b1e4e3aec52f808d020a10ec23284611e2e3c740b381cd019504162d48f3b020a243444388a88193234c1028ebb03a20bb478e407d8c6200d42728e5d01da053479d8273034601f40648f2708ee06c4afa85810ab2155c2a78b051d760b0410d804704763c5c797816b0c390596046816708ae073c06540c984e603242c8853d0f060592064c4d1009a1a0433f877b0db2254c4ae80691286055c11e82811e2e48c4797407d8c6205340d18f3b04e603b401a8e5d00fe01f407d85831e023aec023808d03623c9c26881a509be21ec4438f1701560a9411d89a7048600ac3f388a9019229442a381bd1dfa292479c41b188ee0c9c41e41a59e0252cc0b48f2e83473cec13980ed0d0a19fc78382ab04663e5c43d81a501f6068a0d2c6850cfe3c1c1198f9710f623144a988bb12363cec34081a51e4e134408286d90a7a069e3bd8436834b06043f395c70252068e4448eba82cb1a0433f84d1020a4eb436c414d8c62025c78086850cfe0534783826b046611740768161917a2374185414daafa11ec2b940cfa96e271204bc2a505562804783408b8d061a0426784b0801f00040078097011606ac06781b11e69033e07f852d034a06ac77f8e5d09ca18440a6870f0e2a0b4c29780cf1d761b2429e8f0103820394a338d7d11562834797414d835639740a681651e2105360d58f2f035639740d18ebb01fe14b40b181610299068e07f852d02c652942af8553086e334c3b68b6a82cb03fc296816309ca0b2c9ce8b55144e1de436441638e3e0b0c1ab4161835614b427280ff059e280479d94c7047603e478b414d81ce011c07f852d034a3bfc72e84e50d0a19fc783803904d6053411982a51126582c5aa80290d561b0c7808f2702d20704a0a414d9e0e00e429680ff117a053423b8f27099e3c040b4886a829b22ec48d88bd1e0e00e4a5b93fb1cba139434186812a4a0c9c3f386ab029a3c9c26784b110d614f40ab86e7086d053666786e11609025e045852d071e15dc0d287f90052224c165934507ea06ac0d88f111e023cd43068a72811706ac7914061824615ca007c001001e01840458097006e1a143418fd1034a3e640849583111e226481b8ebd1172242c456896d1ec60584871952f1dc6011c0a64161838a17ac103861710a6192a0a6c093049d025e0b08fd0811706940a6808b012e059401b86850d063bbc0b18fe082cb04247d14163808e0584127414d81fe14b40d2889305960b3c0b1814d1f45058e15286850d061a0433f815700c601940b081631f5e3f041198587117608e448d84b31fad053608482a5024e2254460814d2035054622b9062829b1a1433f823304d641aa030c6850cfe06c486f81a51fce3e940b08060801f00040b2800f029a06c486f414d8d0a19fc0d281b11f4a3f9c030c1092b062254460806111260a9416582cf20e240840a4c26b0465018601b86850d06022c04b824f008e3bd2007c0010292003c7e890d1034a3e64084957105be01847719351012e06f4281414982ca0102007c0010c221a04272852d034a003c1c7857718821fe42538455005218344498467268a184c70e8e090ffe5c1c40986c8801f14b427280010c22048c07f94b70f4a003c80b81490d92156c5b4889316aa582c01494bf0d4a20220a4c0ff000214b430887a5296e139406787890035033e5b4815081071664324400f8a5a139423c936d0b360e442a88676800300047ad80cf1e32260400780831f890416341868109a212c2067c0cf214503d608086d6819f003c24380cf1d363f1404180eb01e70814077c8af1bb61762067c0011eb6067c7c78fc52b3a01842984041899e247c05b400fa1463f1484e84d9001e3c6400080411eb5003e84e84d900023d6c06781bf038e07247c78edd211e068c17690a920a6067c74d80350a2a144c00740cfa13a03cc2bf40b78d061a0425940838002020c7ad40b18f061b62041c1bf038e072c7c78edd2bd642ba007c0011eb6012424381c703923b7484782ed20a603c4034826505ee) (q (ReplayFast.packedGroup 6 0x115c0ae9062812f025c04c88b711563a447dd80eb19a903be0d08f86812f026446488bd04ce1a1433f80ef1d623f8404b843b0b520a9416282332035025e04c88b71156057404b40ef813222dc47988c9117a0d8c133815d016301a407785a880d31e4c08086850cfe0a9416682bd058a08cc7448faf1cc600d4075800b202611dc58286c30d890196342867f1d4a00d4032908100d2417c0f3815702da3d8c7e880eb016240ec13383630132232445b88bd11e603bc2d482a5058a08cc80740ef88760e72058c1e702da3d8c86c81570f264204172900f04da002c86881970d8e1f7c85e85a92196424c7bb409984ce0262034c0691fa1026634286812ee501a60348065210202c445588ad116e284c04c40b182ce054204cc065210209c407686850d02226caaa900f054a09dc125903a80cb13a40d085691f32038407d8fd11dc607040328d7d16c1022e22f897680cb22ac50690d880bf216c4428b608033000400780070032017c82f806521b101a60d08f9880cb3f4487384dd04e63a94340867f02d206847cc80b121ce09cc076803512e225cc4a98009142601a47b1889b00963f548078aef2075017e000800f0032017c0328e911d6e09cc7418169011501960078eb080bf00040078019000e229c07c805f210e05b408781a11faa16cc2d78fe11cde440c8358fa3168e2a3c5a881bd04e61a0433f80ef00ca0264103843b087a406c36d889b142625ca04cce6f0d061a0445588ad1236284c2599557113643b41528099203503be13980eb1cde00d41029543115e0a9415594b3203643b404cc281134e172a02fc05f1faa16cc2d7809920fa3fc4076816901de046a04ccfd50b5e16cc08784dd024a399c7dd8b4701d60264547412589ba1a0433f82730db6581c2ec411b821e081483181bd088e11345478e6d168d017e827908d1f8203b402f408b89ba1a0433f87230db5017e045827309ba1a0433f845d00be1b6a07cc0f9006a046c0d08171024a053407681391ef23d0c79f84dd04e605a4aa195b9054a0aac0258f4904ee3d3209cc0ed006a01240af81391efa17847d5413982be012407680350d0a1a0c0478009021a22ac42d8a0d02723fc20a6cfbb1f0e3d440758a0d025700244554125824a3eec7c381bf1ea1049601a80ed024a075c26e8273025601240af886300123df40e58fa882573d0c79f81c51ee904960de84e50d0219fc0958f431e7e397c0e081c31d7e3d8407d855d08be0bd40278ea305f2049436686c5095611746d287430b2104ae07680350d0a1a0c024815f0256023c0df810d1fe2216c09cc4dd04e621aa095c15f09ca3df47d581c704e63b0c00580fb1f3a0494027411b806a413c8468f571eb23f04076827309ba012443195b90012072c0e38f8d211657ac76d40f9a0d63dbc7f080ed02b606847d180e9801206fcad840e38ff64ff204bc0eb041901f622b816701d61a1433f82ab046622f4aca405f88d20832026c1ed06fa4f42020d69d0419007e342868120d6406c77784570556237a00cc00700320104026801f1d2e03e4758401f80be007c0d784dd0cee05b4080868108520d7403e90d1210a3f5c272827508b603ac13c8315207d01f6080868109c2171c13c804f057209848408fd12076116c075831480bf007c86c90ed08ee14a4a478676803f00d400f90ed210a3d9c7eb84dd1eb20124075805e803f00d403e8fd11e863f847e0801f08ee012404b80e31d8e56f40c382e92e3101f6045807d01d243647b78e6f01161384056811b1ddd02b6075808d038e081445588ad1afa284cacc80ad0a7a142c97b40e981d600d4074812b1eae04a45288eda825339a408dc1290a56148c53140e9a1023d8c024809680fb01f404581bd01d204ac7378f6f16ca071c77740e9837a39a47ab8b65038e3b6a03ec0eb0116081403e88ab115e002448e8f6f02363d5a04bc4dd00bd01f60458205115e24740d08f8d02363e8a026c04100323adc8739103211a43d40b5807d1fe201340b68f79012e0814455800903423eaa04bc1cb037e071c8838fab2bd63be2004c049006a1a143418008809b440c7f8847702d613940808279209606847d5804d040a5504455850b1d7a10fc7bc948f1a1e568a026c1c5037e441c1078f78808300640208eb72206423401a816b009a025c03ec0eb1fe101361368267204e0b94825404180321a0c34084d10082013474b80e91d61013604584d1009a00d4075807d00be025c134826f20620b947ff4097809a008203ec0eb006a01f4045c16702d2421a03ec139210d017e13a952b023501067f084d10d061a040748fc08033040434281a10dae1194142939509ca138486c835d1d4a439c7cc90d1006a3f4407581692ae655dc7b183752075001e7918e77006a010400395a31e4e006478b807d1e76022c788805f1e5e3c0477e815901d6002c134826f0345022e01a80ed1e0209cc0268f2f02d2008203ecf2300323c5cad18f270cd60e3c72e86850cfe51c4783807d1e22025c1358233118624840a6407d851211943c989fb1eaa16aa00cd5a31e4e01341c780191e223cbc267816b02c23cec7af947113f63c1c29e826d0116246c03e4161899e1a0c34080e8827309d402686810cfe04e200cc0191e5d04e626895c28197115c13880ed0d0a19fc1558161046503260e4820a8033) (ReplayFast.packedGroup 6 0x441200fc00900423a5c7e0816d006a3b6c07d808905063ffc00f805e806b00d407686850d020234055887b1f2e232c0208fff2e7e011c81840418d0a19fc0a44035854a0aac4e88ffe804313a40d085690512038407d8035011600847c98e7f1d863e8c0468169127100867ea85af0b6606bc010806304d6099402084470386080c4558d7d16c23b34b9f8ed280830a24045804b20710086144808b1faa16bc2d9810f034205b4020837500422bda020c04d151e54540de83f513a201740208e8d003e3fd202ece71003e3b32026c68506ba2d1c72d8e591cca07040a7404b9faa043cb0181a102da044c1ba88ed2a2a117c73640418d0a1a04125888b2ad500d67ea85af0b66043cb0181a11cc22a1c5a3958f151e00865a8865903f5002627486850d060084024800900723f040d085691efa03ec741808f021a3b1c01a885d110e55ea01ccfc102e2079c7dd4009804213a4025800b001200e482780751ffd00e60d0817103ce3e1c7fc8041054a2742005ce9101ea3a5a004c039009213a4342868301d6002c0d081710ad2079c07d8f8713e6023c004810d10be22ac4508a1b083610ec1ae88e6801703ac01c815b09d2413c3c99087015a3b6c09490850016098c174903080971a1433f80f1009600e4135804d0556007c1198f9710f6017402fc1a11f19017627481a10ad203ec033404d809213a434286831d2e06842b48e7f01f60434738809300bd012e0258e591d2e3a2435195ab043a238c4028a86809703c40ad81a100960a9407489d11f05012e0d084e900823e347c1804b0ad21a8cad588c901f600bc5098ec329aa142c057404b8d0a1a047c1973f1f0a011e132824a8083002443b9556804313a47ab8e7b034205c42b48f3f03ce03ec7a18f511d7e070400f8f4913a20a941ff401f8d0a19fc13582ab2932226a001c0650006007c7a1816d03ce3eec0b686850cfe09c47418fe1024a05ac0108faf055608cca4b889c804313a4342868105061a8cad5973f13a2013c0178fb5054a03eca6a804b030a3b1c2859490803f059c00f8e7b02da079c7488457008201347468b9d01f639c40108d7d03422d8473f4041916e00864559062803f059c01a80eb003e011c020816d03ce0174815826700424194107907703423e1c0e280f280bb059c22b9063115622b445b8a13009a06847c2883f1136145c1528ff50a162802026c27108e9008602580208083059c7a6826700823d4422b826702ce1a14340969d20c5010607586850cfe0104152804d058a08cc7a4404d8d0a1a04a5340418d0a1a042d4843b0081011e00f80eb006a059c1c9973f009a011c02e8f510f26079c1738f61088608344578d0d016e3d9a02ed73f1e920134342867f055608cc7cb887b2aae068479f404781d600d40b386850cfe05b40f38b9d01f601740d08047055608cc7cb887b2aae019e4448ec2808f3b540238f8703822834adc88ab099e35f48328acf08ee14f4af7405d82da2e7407d81e72e7e3fe47668069011a398c075803502ce21fc49c88af201234341c080d12025013613680b11e9205b40f3401f803e09b4133807d2e7e406a00fc01f208a5cfc07586850cfe3dbc80d816d03ce2e7483580fb05563bbc119808d2929007e342868100ba16cc2d78f6f02da079c835845703423e8c047801f0506274404482a501f6237c777401fa0d639bc00f901b009a0aac0fa90c280bb3f547b7400380ca025c001805d01d6019c0d08f850256335203ec26d04e23fd48158075858a2742033c06500060174033815d2e7e0b9c05880750132072c0e380c908ae01f483140c99f0e41dcaf58ed481330574b9f82e7016201d4075820500fb22b445e81a10d0a19fc09c8f8680eb03ac074406983423e0a033d73f00060174075806703ce2e7405880fb00d2115c03a84fb1d9901d6342867f055608cc45e88ad01f101a682c844306c2220c0774067ae7e017400181350726019c03480b1013211dc36395ef030e235429e80c900fa399c2de8075029903267fc8ecd02ca4092058c26d04e23fe204cc0eb006a0574005906500fa404a034d06b0196406a033d73f0006017403390c308860d8444181a11f45019e075803502ba04d41c98069117622f448d8009115a019c00580991cda42ec03a8f928133057422180c880d31e4c075803502ba0e4c058891b0012019c0058069013216a417488f7087622bc05b844b1dd102de36390931615019e09a839300ce09b405b8e631f0601d480940b181d600d40ae88f3115602641369009088607249c9409982ba002c03485a908760e741ae83611cda034485d405d812e000c0ae83931f6a5cfc7d7826d1fc201747dd82e71f960d8404c88f3117602c204cce61026a246c0048f7d00ea04147eb407588ee1b0c06894bf158a20041c5405dae7e3ebc342867f055608cc45d80090249000e7418eb1012e3a34b9f8e8904da00e40ae805d1d220b9c74f844306c2000c07282e91ce1017672c815d01e2115c00580031d520d7406840038d061a0402e8ea9099e002c001813a80bb396409a84770d8e1b0c06894bf161629dc46a880100ba1cac2e88e7f0146087c03a409782ba026445b88ab012e04040a88e828203026446781010236049209cd0c91f0504960d08f7c823700d402486850d06023c08688608203026445b88ab01f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e020971b2b9615cc01b822b25fa056401d80492556482c0838b41254e02043a180068093010497e8049248a4c5c973926708ba09cc078958d00a202ba024c04125fa01ec8fa926924be117402484dd04e65bba03dc1092a9601ec92492e901e2567203dc4dd00f6488c52b974480f709cc0788051247e1174ac6403ba3c247448f191d52392472c26e845d04e603c4ac64029af0a0094055858f0b1a01b418895cb0ae600dc04c8028806f010497e8037007600148ef95a300f50266055858f0b1a01b4384803302de0044751940080530c44ae5857300820564014931724924abc8f191c125d2071c4bd845d041622ac75e892280530c44020802904e609bc13492b514424b3a014c041062202b40ac870901564bf4019877b005225ec02880992c0a1acc36e84dd015f135c98440ad80922b4a04cc31112f605645ad8ce128ba46f492281f725cd01463bd95a301022d6c3478f690dbd00a60ac92ab0d3e4a1c8cf84dd01ce5172012c04104564bf4019877b02e202ac2c7858d0b02161c11e806d0dae3a8cae5826105020c443848b512f0a276c3459605000a00a405781332cea020401280b700a219bc2a280c10ed202b45178098816f05c4055858f0b1a00a497e85872b9601b418880af00661c240ed8581016d030698b924926164abc8e092e909aa07da014d2fd0156163c2c6806d062205c411e82810d163a8c38485870dae5e14ae587e1005216d2028c6bd01be160433e4041807e2eb40288041007e18442c7858d0f261b5cae5857280a3010401f87e10c224bf433e86770b1e1634028884702e215a43678ea32f0a123c014c4a100521db4a0082ff03e656da04cca6d01320304065911f028e44ea065ca6d0182033424580ca819b47f40a39284819729b418782ab1652051c93840c1a27249bc940848b05560c3a04ccac30132105c8ae924125924b944f4926481331344adc815b02d2486c894921522ea488435d82ab0422117446f40518fc21d0c527956d00a252da020c03f0c22271440894b70df20104098823c80832eb401fc03f0dca2044308803f008219f402bc07b13b608ac019858d0b0212fc170847d144d010601f861125fa115402b861308ce01046af86e500f600cc3cd971b2f0a02642c7858100da12fc81796310c1a0304af5943d032a10e2020c0b11ded00fe3088f47007e010202bc6111e8e01060198e08807f4bf422a861308ce010401f86530e1100fe30892fd08aa184c23380cb019a16342c78041045600fcae587090ad217fc3008b7b036e01940da403f8066010406694f325fa115430984671abe184406880d7019602c46c2858d0b1e13141158057007e1be43c6878916ce27bc255870900fa5c8c306407d831e065444f800c807f5c6c057860d032a10e466f930125f648f401f91dc80af16342c7861125fa115430984670162357c7a3822b13f61e443c586d700ae1c24335807d0c1a2bf429281b480fb063c0ca8603001a2d2c66f83cd00fa0a641fd92f0819b184497e84550c26119c068803301961634262822b0ef61db407195970102033421d85d5219a4dac33b88110f1a036c6078b550c0629b40da8fd514e2132c5ef40e3a5fa27ec40840cd902200cc97e84550c26119c6af861101a2032c6c2858d00821db4acb8081098a08ac3c680db0e52141c4c28709001a5a1cadb80c9145e06d47ea8ab710a62f9a065c6110cf901063fb861125fa1154309846701a200cc52780ab0b1e1634335806d098a20442c6858f00da062c3b689e30fee3d1c11592fd13f61e3429d85fb0cee036c3948603150a010417f80cb025a033206dc78d0eda2dec03e83c10536064a06bc61125fa1154309846700661b4c6af881101620f2a068c64f0ce502c61d480b0819b095c1798b7b0a0e141401840cb871a1ab45aa8a9d155a0fea057c1710dae59d405740c98d5e0edc21c40c18eda18447a392fd0066194c45a867d0d7a163405b881113f614ec22783d103e210ac0f9817303560fec5fb8244816f1db47a3822b016e026c144828504f65e1417f81f32801026e9ca80c1036e06d406480cb01360feca5290f281972a6405a8508819306dc0da80650eda00a40179505019a18ac395831d2e52158417f40c1831207a40f5898f203e0fec76840b79e8e095403d86e5272a12fca8b8a9d005203041fd8189036902c61d5823d0cf9015e3458281061a08acacb8057071e289c15d8a04815f5c6c30640ad86565c12055c67d0cf60c444f180928133138437b879a812f196400440938622510c34c85bf0126195434c8d468127024c41d81a90c42224442986370c6219647044093835200cc3188d84811f1b44a7e86ca811b1d245038d1b0cdd022e42a962d12dd0206a6c866b0f3501f62d3848280eb020424940698aea2caa023c0bf008d019e3e5833080cb1c5c0b140638862035a02fcac501b50176267874a809b0ddc57a404ba7c22b2a023c63b0529010641183648073010c5fe40358072209c01a83e907be307201ccc2519c60f74643403589fe3202010cbbd07be302200fc1e7102100663de8f2c801f1ed41c4400b8cae038a004c1a90ced001e3b68a630f2d000e0078001000e0064274806500060024087816d03ce007c0058039209e399c0d085692c063e1c7ea80fb150e023c76a836d20d60704a8a81690876) (ReplayFast.packedGroup 6 0x404064807709e2004c9d787530e5a18bc40d867f0fb6032c07287f3091e1214224883914f21a543ad895f12ca255c9ed892b1312215428e8787054e30d2072c0cb0256004c9d78753020218bc87e90dd0fba211c0918fdf07aa04e422488551869032e08087db02564d640098303275e1d4c03b862f21fa43743ee884702461cb438b87151fbe0f54064833d026206ac0d080cb1fd61904072812d0f7e04ec1c994f906aa23943b5814700361b4c27495150b0e1a549a380fb090a096c05380530b69051e427807f0cba3b145f6413b938a2044a76848e825b23ac1aa8393072a27143fb8855184d039619e87db045e03944a3412b80260c0c09580cb1c6d04ae00990dd060604ac0658e2c82570404009862f21fa43743ee884702464ebc3a98fdf07aa0c0c095812d02721fd42248d48827308bc3ed89c500360e4c36989f106b504b62248c308257040400993af0ea60c0c201853301963192080c0130606032c65f88551985022e2d48c0d102101de00990fd0196040a009d0fd0192437403b8013011604ac0808cd110aa3762095d0fd07cd0406224808b019243f403b90dd002643f49a28cd10206199436983f91102420a045d0dd21fa032403b801326b232646b7934519a211240818c371a3a025c299840f001501de9ac80c910364374278808b0252112464d8d891a3e01dc9a28cd118763634146875d020104a60218da881bb05dc06e408b819204a486e8827042e112403b93590bda43f4095817701ba184401f8855011632e42998e16825743744138217089233440964129889204ac01986370252025c5da41298cca1b4c01990dd104e04a410b412d90aa3502095d0dd104e085c66888551c0d04a642a808b1972220470b40dd8c8e267ca1887e481934d149ac86371e8e032406e90dd089204ac094812d17ea332c6378d5501f23912094cbef02523312096c637025611249a28f470192437442a8c6b025a3542095c449268a18dc7a380c901ba43746d18d9d193e002c6918c3f1b3e5bac48290fd01ca35b2064c23101ba04ac064883521ba04e49a2813b26b2187c0a386410c9e1934081814910aa347c6bb8c3b066a002a043c10f087101fe043807f0b2105260818641029210244b78d411c2e14ccb1641498016310c69483351afd051e30f867682774d6409d861f12de1c548508c9c8277187c7a3896f0e2a428442a8cbe8273187c95c412ba68a20d486e80c90559037630480dd079e35549ac8da321ba38fc9a28c6f199633447228869061205e206ec3cf025603749ac82c681bb04ac3048637268a437409d833d02724d646ce8c3f1af60a341ee86790cba367c3198d6d01ca24141da80dd077504ee9ac8d2282734d643b2812b0c1218dc9a2881921ba367461f828d07ba3d1c87e8d9f1ada13bc080412b8256334486e8609268a42ac096c40310aa38ec2998cc682573344304907a825304a46a7812b061204b2095c12b025b334471d412b880243f46e987c90252588c42a89051c7e256465091d318a637da094d345124d04964f18310823f047c31e8df9174e380208fcbf3170a302208ec11d023e1e54723411f90a21ee208ece451fda390a08dc19910a23fea089c0932d960c42087c7f706d1043614684f31032588c383942f13561c32083c5b7037614b438d4105851a21bc3d68a16820319fc39a83b110ea1e0c4ab8db881f3100443440f580a65d0409787e70062014c24a85b481e3060ca35803301e103ce037966281e3188432694e70cc253ac1a890b081df06dc0da81ab01da16da075d3d101d503b61c88b6881d7020c01640e981d24d9c1cf86ef273503a6370939a81cf1dec27540e591ae1efc33f828d07ba4ce46dc8a3f056e1df4286973881c70f74000973880bf1de402f40df81be344c9ae80df1a261dec67588571a221f7465090fd0af60c4411040df90aa33ac42893591a21036e188867c81af19f4049867a81a3160433740a58aa2029204dd50f0fe62712031c06302964c6c14d829f068a3b5a005c00b178a2f0431886bd000e02bc04d81310a75033600385f080172f0c5e087e1019a1dec293857b0626212c005828912ed033e2cc925513fe4f42066cbc31782032e2568d0e8193166c3128fdf27ce06844ea40c1800e271205bc641253d02be0038810815b08dcabe409b819e2f0204cc3432da902063ee866326fe59da03ecdf3205a37c203dcd632ef2358202bc2fb2bfe0bf2028c61308a9012642b8851194d00ee3098466806f05c4b3a40298c2610b2009c0131bb900962138b2f1751001e055858f0b1a01b418892fd004a001c37c87890f1a1b947a38709004616041158029036a2d5401d8581006600dc12f866e806f08ac6af80c8805302ac2c7858d00da0c4497e8025000e201c37688470f121e3440287090b0208ac0198ac5023a00a401b819d023e01f45b34037832a19bc4a0884515460dea014c0ab25fa163c2c6806d0622001c37c86e50b023d1c3848023045600ea003c0ab0b1e1634036870906223d1c0118581004a08ac97e8007050a015c01480370077194c04d403781561e4418892fd0f1600cc7a387090b1e545c54e83fb032a0f144988a6880530094055858f0b1a01b418880070f161e4411592fd15fa2d540da40078156163c2c6806d0e120c440128033005257ac00381ef29e5)) (q (ReplayFast.packedGroup 6 0x64c19d823701ee26b4478880b040d03de1788203003207d43f582f5000e07ba00cc7f3003220243f0820680df0ff414e811a8033064c3f982f104061b4c37286e90dc607bc0ae872f0fb6006496b821f0fda03dc17a89af0f7e36e434b8165044e01bc4e2820680df0fac1d5802300de0b5407f834e81ef064c00c92d7043e0cec371815d0dd21bac36983fd0ee606b41c983ab00e24ef407b82d108da05941ea8948835b031400cc6e302ba064c0fb80190746432c0d681650a660ff497741ada81600660c981f7067a1b8c0ae87db0dca07bc39786e90da61fcc17882031032087c3f6840d0a66059417a89af135a1efc47485110d2e1a542c98227090a081c3f089c507260eac0378019055216ec1ea96b080331f842da87d3003206bc0d6874f04450bd63ae884105e7190438442f18eee3ff411b42eb8a7a475c13994270fea1f8440a81a91a1e170492a842905d3130452e42e1938e16643fa8813096e19544dc803305c219ea172c655006626e42cc87f5102612dcb9782e18af206a42c1806d01d508c611b885117d9033611880cd17ba21445ec803317ad03361708bd9019a2f52170c23110ae4d7400542df944a2ce48854257a7821094ae981a103220eb412b86fa85b729943f085c10b32139c2b486770cfa162430242d38cb65dc203cc2d312620f9421d885300f200cc66142d782aa05f2169c2d310ae0f6a169c43b0b3a03341e642cf95e203260648a64859b197400442cba78209f2164d70d26350b1e2e7870881731f9c24e8453017216d209fc3f5065e11c4074c749065e281c149876d2a2e5c4cad79547027e03a4b6442c380e211ba160c13303690aee2378811101a13a484d411b9a2a5ae4547405d9536046c02e931485731e74a8a89c4856f03ec607855d0a5610da0bec2b71a7205f44288d350066040a15bc1030cae0adcb068d34856f05f415b935d10e10ade42b8d1c81b3036400942b186765a7a068c0330156034433b42af8cfa13a400d42a98e261c9c16b411d8066025a009c0130239047e009811e854f004c261407d802601f214fc013082500d6009803480f3004c03c4229802608a214ac01305b50a1600985de8503004c3e7427d80261a3213dc0130d6109e6009874684ef004c2ba4069802601a213ac013074109ce009852684e3004c269426f80263a02135c0131411075600981d484d3004c164426780261a72132c0132009098e0098bd084c3004ca1b425f8026280a12dc01316dd09460098b86849f004c728424d80262e0a125c013188909160098d728487004c677423b8026342a11cc0131a0908de0098bea846b004c59d4233802637ca118c01317b508960098cb0843f004c5d7421d8026352a10dc01317e508660098d52842f004c714421180263902107c01319ad082e0098e24840f004c5f24205802636aa101c013181107de0098bba83eb004c60041f3802634aa0f8c0131b0107be0098c0483db004c71c41eb802636620f4c0131ac9078e0098e5483c3004c71a41d78026345a0e8c0131c99073e0098dfc839b004c6d941cb802638020e4c0131bc507160098e568387004c6d741c1802631fa0dfc0131ac106ce0098df88363004c72341ab8026390a0d2c0131b41068e0098e528333004c1fd41978026336a0c9c0131745063e0098cc08317004c6644187802632920c2c01319ed060e0098cae82fb004c69b4179802631420b7c01318d905ae0098c6682d3004c62a416580262e5a0b1c013186505860098c7a82bf004c71e415d80262fea0adc0131bf505660098e2e82af004c67f4151802638820a7c0131b1d05360098e088297004c65d41498026317a0a3c0131a8504ae0098dec8137004c1fd859b0c4e272c0d081ab02e204ac306809b266e2c2209cc43d2b360892096c05905420f8c1e985050a0e0d240184021802600845d2412b904610d44f3809b2c31046e26d84dd1e6501ee009811b00f500fe009803f00d1049e01b81ba821f47642b8410d8f9a2fd2084d5eb0cf904061d190cb083220b2077c013184a03bc613810110a2308a080c033184103be8eb8c2081cb04240be812681bf09fca4f40cb8eea13da012cb9517722e8419e94d0802f109c012801719ca100467840c9938e0c4c1448fb2814f1e94077409b8c4e2c1c1a283430ce1021e0438aba811f033c24f4087845e1cec3ed828d07ba0cf448289030f7e235c4749339147e52e4287835909ae09c45184081845e255c4748d26802718dc4b7870f00261f743f884a51e8e1d5c65090fd21ba589c40f80d70c7e474c2748221268e043c1b7808f08fe1b4203bc2c7001501363b2810c8027437440f93590fba43f4009862f1fbe0c0c9d788470e1e1c5438b87531fd619f4045807701360684224812f03560204a7c804d00361fdc2e4884f00fe19742ae800b06e60762026c4e9100a54542c3934701f6096c053803100a650d402686d08103004c31790fd21ba1f7442393590cfa0c0c2248fdf034201dc7f5881f138a20444c287f30fee172427480810b2219742ae800b010e076204dc17101362d5a03bc0c900ee13c4009862f21fa43743ee8847275e1d4c39687170e1e0c0c9ac881b011604ac065835f10aa11240988d5901be271400d84e92a2a161c9a380fb2841037e14687f30fee392c59980df0eb63bb2065c12b0ad6) (q (ReplayFast.packedGroup 6 0xd46849443002500d601a81591a06018c35f87fd02c3194430394dc82b300d467e81512886388a0a8c56500c500d601a828b027f208c0074035806a334c67e41378af21d42038d06700c5003e1d187f70832003c12e8070825300dc085c471001a11aa072c0971c6d034e4298062818309cc05ed1d717d1027e20f80d2812b0fb404a40998132127431685b68133126424e87e70c5a123c406915f0ad205c405e813680c70394031942702a1018e0e181e123ae071403181a30fd609e410780990356025c0f7809f037e0f5c484409f83c20394578815080c707848eb80e501820ff403183a325de432a031c1c503c2070c2018063013d030604c81ab01ca07849f881cf09e6475c0e287650182042c3d4809703de0d3c2b581290952152449693d30bf205dc04fc09f037d04a698d80e4821703940f093f1039e02640d591d7038a182c4d786a909e61d94060834f0ad60b22072c1e123ae07140eb80e50386101c3f687f5018202640d580e300120d3c0e786590ad61d94279860b03de2a2c4d789ad0d5223c42a484a901de517c10740e583ae07848eb81c50fda1fd406080990356083c19d80090caa19640e781ef01b61d9427993d5082215ac4d789ad15161efc35488f10a9212a4072839306ce03be09a81d30ba6164c4a540e583c2083c3fa8811101a4dac36987df02c236e40e840c1813206ac0f080c1039e190c8eb81c4818302640d580c1038a191c0f7809703c1030633381e081335c540f0407185760d3a01ac7f708320e8c04c8328804b0eac00692c100e219f43de87c52a3900862c68bac803f42b4081400d883e007c230800d03760c940d4400d803e0c94230800d035206e2006c035004a008423082ed13b20304040827f08c60c6420a82ef05c6177457988230c06003449d82691021030623180250042118401a82ed0e0609b485f801f087603041a58167041a28b445785fd11ee071c1ce836305ce4692060c463004a0084230803505da1c0c900846108760b9c4669274810349b48d181c7242100d69e88fd528aa58e200fc2ed004a0c94010846108c610541a781a9003e00d40b9819f05bd00d6230816d036e045cb66971508322932012c31908c600944e28bad265e04c400f4025810200941928415050a1d74010846301820a0431082ef05c610641a78677006a007c4c286410c9e4d4cba689af267e2564006872d064a118c18385d7069d03060408025082a0084060814a81c7195400440c1864a0a14060841900690306323875d064a118c1fe830706764d4c4d789ab069e2564480856b10221b4c3c387010e6a0ef40b140a18fc6056204ac201032a1e8c1514081884210541324025864a10840128415147100964288025182e0f8420a8f3c804b0fa41ef841518610086037841508c20084000842108c60ff41838019102e1a6418c808110a22e545dc8ba1004a1cfc14687d9067a2414481942f2852235c4d982b5147e2fe43f18bff0ec21fac24d851912b63a5432085e9179e164c8068bf08103205c0008b99174a2ef4603873f0fb20cf414696232852241446b8959056a28fc15980a917fa089c3f18c030a32038c5e984ed2d461d34369810b0a6d0086210802104d60cbc00c8851274e2ee2035d3c12ba6068467c87e115e2095c2dc40678252036202ac311031210acbb5806b2c821ef43e2817f05421f44033876d109259a402a816480cf196409f81fb2e16529401882c1286a2a5202ac1fd00aa02840ff96a92ed601ac0c4964108560a8403387d10f8a0ce43de9669075e020406083f281031e9c0de808110a6210c6ca4081810202544298076812b0f544299781012a359c61c86130de633346bc86d30726356a04ac77b012a030409040958eca1f5c33f88170c2613f4b3c89a31342256c474809501ca00cc61e40e58fae08bc6668359072e0392040c7d707aa03bc4298ce7190659e46748081134101560c4842b0542190402a80a103fe59a44298033212d0206318808080ab0a740bf882508e63efc02a87910acd02860ff96a92ed601ac0c4964108560a84033966916fe0ce406c80330206366c6618c691a0e38c430983c280cf1f143de842b0eda0a7464a84590e863f6c0cd8ae100ce0284182416583d607b411c840703122094bb59641085605ac3de87c50fa2063c527824102b20104188822f2585003e3fb800f070e5dec1c1415d8f861ed4bd3906e827f050c0fc411b82d630b41ef8c1281ff08740b583dd031d03de037827281eb079468a40738c6202d407a406f80e60104019806f0016001c02b8699046d01ce0578793015501be05780072e1e0fb44f180db000e511c1fe813f2e1e0f5400c86ed0f4e049497e804100664d7436985810cee0334320806f00e60a345c840738dfa183c5d287ab173d01be5cd8bb70de62e3202bca112526117496d4019846e046c07b83fd00320bc410183a3043e10340fb829d00ae01cca014057874603dc1788203043e10340fb806f046e0ff400c805700e754141f6950080af01cc14e83ab0fea1ef43e883471012174c271934700e20c6c02b883305a224bcb5640f781fe3c9410f80f7102103fe07f86f709d20d3a07fc01901fe087c4f192d70746432c79281f703261f7c0ae90eb0a6605941fa847081ff03fc11b811b938e081a07fc35d01ef0bc4101801903ea) (ReplayFast.packedGroup 6 0x2945328599138e4f4405e85d2840f08c403740cd803201bc4288bed00de1f7c00c800b0d32214428087f5019a20342d8820717cd085600c806f10a2002ca13821517ea0e8c3fb80390fbe203210ac06f0042002a107c56b1145002e005801910ae01ba106c47714b903de37d8053025e08542da401981ee006400540f785e210ec07b413f8e7a4892010c77b027d003e3bd800e803b008400e42078ef60baa02ac055003901be037801c81a3034400e40e981d20072071c77b01c501fe3bd807e80271dec00941078ef6041a004c77b00110496092801c8083010400e40b181620072101c77b054d0806b93801c800f001c00e41ffa88e0072055c0ab003902be057801c83fb0ccc00e41fbae7a00720fcc9e30039025e3bd8096811b023400e41f78ef60d3a0fac77b044100ce019801c83df1decba641e59fb20072034c77b00d107865bd801c83b74bfc00e41d7ae0a00720e9c77b25ed07463bd86c8839f1dec13341c58ef659da0e1c77b2a1d06fe35e801c835f357c00e41ad944200720d5c77b181906a6bab801c83475cb400e419ba5fa00720c9d4e1003906268e2801c82ff2a6400e416d946600720b2c23d0039058eb06801c82c3289c00e415983b600720a8c22b0039050e376801c82731e3c00e412d8f1a0072086c7890039034e3b4801c813f1d2400e407d8df2007203dc31d003901c62c0801c806b163c00ec01d26ba007401a91d71c0d018e0bb812c806b0074a218063003a475c6cb8079006a328403e84f300e206f414585f10f3a0a2403d89310c623ecc6a4857302ee4e7c2c996c6803b059400e89c702c100760388165021a034c308803500c6007430981430bca00b2045c7e101820c4c2e084e700d900b60de80d70cee16142bc85890cde01b4060401d80c600d408680d30c26050c0b2801d013e056200ec063006a043406986130286059400a8139003a20a4308802d00e20a340a8833d287e24143df808b02750436031810d02b20f7c0a8410d82a2018c03c816307d24f7409c40e3821a086a052c03301c501d630180a480b3021403a401d803a01620b3c03303510156ac480548197208406540658e4e01920b2c01d1c45058e00e8db082c3007471b4159803a358a0a8c01d19b1050e00e8de08273007463e4113822606a2096c6ff07721c04b3d4121837a08b208cc1bd1149039639e88648097208402540d3803a38dc00e802d1c4601c401a80630b3233643ec882f1336034c6d887e1138e1fd43b380c1143a358a069c063005a007466c87d9105e266c9f98071006a002432a8dff0f5e05d40bb8c851ac501ee03880350c8a37c2016c01d00c61cf439b8058803b00b400e8071006a191c03183a325ae01ec6a0840f02ee042c65c83d507ea0cf49c78c5d1c0e20ac02680e31bd501ee0169427003900b600e8071107606f4034806b00c6214c00e883b00d2328c3ec87f70fc220341d383a500e200d4323807b02ee0f7c27e8271066e2eb200ec071037a0a2c3f6803500c6007465c802d1a820f7c703890901c619a2016c063005a007465c869907da042c1d583a901a631741f480e502420cdc98e40e580c632e43ec8071006a191c0de861309fa4bd470381750caa08b2069d3dd005b054400ec02d003903063188599037a1fd43f08a6502624f444dc85d30caa02f4a8a8814817b18c43f085c101161304189402d8c6216644e387f50fc20c4c53285c1051219dc2148fb30caa174c04584c0803b034c6cb863100e206f400e802d107600d42f280630e122eb433785830afa1574011810b138a4cbc0d085450c26040a00ec071037a20ec01a85e501b60074384409f87da042c045c6310b6101c60388097011501c60388df1059a022e03880cd17c60b845f4407180e2022c13980bd011701c4045827701c9022e03880090cbe5d8c0b3407180e2027c04597632eb63192045d75b18b901c6045807101ca0304318809726c238da072cbe32ea6388a038c08b00e2022c07281510cb214f43f0887d1372046431886750b8201fc2608fbd1ab5046632c887d0a7a1f8431685c11f9226e40a1867504aa0cda072c08b00c6214c005408b8116027e5f18be905d618b43fa87448117022c01a80630e7e025470396691a920f84a138d03197e103402640958cb20b1a045c42301c901667118de10132393a01ac035013e058c0b08095126201a201ac161037a027c0b1882302b200d41ae87e10c3604647a98a5b02ca05b409682bf00b227841df83f1025e04c43388139037a2eb404582b7156e365a0b6c163032a027a0b2c16302c2025404f416182c6027c0b081650016091c5f14165813e0594b348d8c82c310ec0b1809f02c210bc0b2806882c3058c03181610d0d027e04f845102c505863f8816117c5027e04f815917d205b40b18159006a018c7038d491c6e186c9a68f53067e37c409193d5135a26ac4748901277e31941fa8cbf02161f641ef839306a905b60ac81678d7e018a0b2ccd302c5027e0b18cd3013e058c0318d8d10a65d74711409f82c6334c04f41639c4e05668eb815908ce1f843fa8e450b3200d41ae80631fda0c4c4e38699012e1d1407182db0f4a058c2e0415982b200d20b1d3d10e2105661ae80f0806b00d40ac864d0011056601a815923ae004a0acc1631a1100d601a8d0902b2058ea13846682b3)))) (q (q (ReplayFast.packedGroup 6 0x1144037c01b10a2366a018c851003707ac04f801b0116092c39a80b7039a1d74018971500de06940f9818703aa242402687eb03e24fc4102406f80622bc40a74031829e18c4064401b87fa022c3fa80b7039a0474005827b04fa03340568825068206340c8941725820a740d0800901ae042403782fb0036592c1808af704a6170c2e3814500621c74408884d066e536424140ad859609ea045c08b013f0474005408b81165c540d2408b8bca1fd405b814f0fc218c42e08815101a139c04586770176195416d802d175a1c4c39380ad03a60b62047c6310fc206f43fa8af10166033c04780c10fc6027a066c27b15e209f205bd1d703d5027e9fe865506a5018618c80e68097509c087401f803e012c14f875b03c601840f64097975a18c401181a7091e0aba044c65d001101ce04b81ec8097007c025811d03d9014634286831f4a08247f3404b803e027c105801f00a201e405b93f103c61a042cc8803102612dc0f486310096002cb8a81b109e2509c3f082e5039a08a42e0880f080221bc0c08f9f0dea0704b4680890c7201cc18b80d4816f18c400597150396047c05b80c7890a5dba05bd715036216642b681e9032e0cf4318817709e209341288733284e15cc0e68229024610049ef876b00a6241448388e5124a1aa443381df0ade152c2fc84f5018e22243d087ad0b2e21ec1ac95490426217204fc01f00a2002c3fa809f041618c42cc80c10fc215cc2da8d5b27a20ba204fc7f50caa082c03dc63101d64ff2030d4ef041501460f6801fa3ae114410b80b708a2475cba9805100f22a241fe800b02aa510c03d842103d6007c4a8942f27be063a00fc07909e2007c2fc8611029a164c3d0818f07ae1dac4728061056101ee02c8421048501e603c809f00f60722065c041105d027e04f810280db18c4057806d01a1027e065809f0876080c01940cb8022215c04fc09f001601e4ba98d75012a040a04fc09f0196115408180c1138d032ea138454813f01e46ba807ba3ae040a03cc079013d013e03d83f1104a05fca5695d3052e013c0d68200811f1f843fa808e80f3214403c40c5824a02c49b540b980e2036a03cc103006600240198079030a20ec32c82030746515c00740a792aa0a3c148885c80f30d7403c8102814713cc2a48a8b095203ba03cc03310aa06141228079013e1d740c182f325f226ac480802502fa588c0bc83f526d65c4c00581030182115204fc033020501e603c840d02f902760669134813700340ec408d90421ddc5054025882a0092042c02908a901e61fe802587da11b496b831107da0094062407587520eac19b81f680df06ac2d4881080db188403e8f5314b606fc098808880cb193cb8f800900e10166008885700b1009e3f8879d0be207d4144802680b3510c8eb823880a705dc0824011aea624c40084051801605dc0aa826280234d740b1811300b201bc0da81b701a62084008816d00ea03f40298065013a058406b401182c6044c02c806f036e0f5432d81b528fa2a24320800b07fa064c0d780d3104201e40d4808516d203b427685b700da0044028805703d6115423380e51a3d01462db846700a20532036c11300d902160b1811300b201bc0cc81b680f306d457e813901fa066c1ab406f80b2058c089800b03262a2466e806d00de4d740b18a890326016432d8113035e2084a3e82ed017a06e4046819880df4d7402c8a8902c6196c08980d300de51f417681b900eb075c0cc406f82c62a240c98cdd00b2044c005806d8082151202cc0af02c620840d781130cfa066c1e3807503c2028c02c817f0c55017603c83df052901665448163104206bc089867d03360f1c03a81e10146067408881bb084205fc0cc4053836a2bf4b31401b83ba2a240ec803f00b21e94a5b801b1ea6271416d8a89037a014c337858300d9014e54481bd002e06541f8866f0b521de49de404f813e07f40f2404b900616640428131028a16dc106936c8093186c33e4047836e045cb66402f801651f40cf81d8804f1ddc55780150fc218ec3aa802f0be100160238027057a001405980150fc218ec3aa801b00920a1c0658a890be2026c177802fa886012c9ca80a6804f0014027801b0dd61ec405c863b017e1d54149877305b2540ca4f802f004e0dac12c80530e4a140c08e95bc80a709243b8404f8fc218ec05f804f15ca1074587887909220a64029812f2969013e00280b90c7602fc00d8283038a070c037808909d214d2002c005060e1fcc3fb8015017218ec05f8755265e0f642478131025e125c14c82d9087a01bc4084005808e18ec05f932f07b2123c098812f092e0a6400283170839001631d932f091e125c3fa87f716a204c43f087f328da131c00a80b9017e0a949cd82c5087a2b0c520800505062042002c0050a16013c772833701c228d402e8a2928ba4522023c015008e0126024818710aa065a023c63b07b21fc441080b30fc202e405f875503721dbc023829905ba51e406f802712c65d4c0ce40b98c7602e20efc4f10a39038e8d78b6301c5071e00593d1033e077a078c0f11c15039ea2782d52db6287a071d4f52401033689281c7222502f60968c0e80df0a0c7724019aea6002e005935d003100e62e0820f01cd006600c806f10a2085401c80e301e22fb201cc21500de0064428800b0d32033401c82070fea) (ReplayFast.packedGroup 6 0xf5463b840f06ba214400d816a80633c9400040098072002c42885e500020c44004804d005a036c2c1857d004600c40854009800a214401c800b00c2029409540058a7a00e42f28005010e0022002c0010072002c030800500e600f408583d500fe05dc644899e80ff21440a3403d80e6001401c800b00c200040fb885107560ea419b803d07aa03740a3403d80020eac0fb83a9066e01e40398039001621441d18275000a01840b3853d0c8e04840ba80370be606ec492803c80e7009400040058002009401c800b00c2000427988510c8e1d740a3814b081e0cf4029814918ee4dac002815707264d4c3f68b7480a70f7402940618fea0004a1380c11389013604386768073214401c804980020e8cb958811020207dc0a081e6807300040128089012a5d6c11c818f046608740b58039081a1cd4026402d8fda08e2015c005002e00ac032802d02622eb41fa936b0092012e04b832d017603ec073404983120592016c02b1a320194002882307ea18440db8603005a041c0bf402d80560124002402b80560014016812f033e29ec017c3f500c100b6308800507ea00b2015c00500560fd430881b90176012a015c3f50c2206dc0dc802b28fa021c0e3402b800a0fd430881b9036e04c400b81fb016a02ec9b581f7001215f4adb855b01e63a8cb8e400587ea184403981b9017600140fd936b012207da002c07307ea18440dc80bb036e31dc09a975b0016005ca3e81c7000a021c02087f5022a00bc2e984e1290d001603983f50c2206dc63b81b92eb6001400680bb002e4dac0b880e90266223433e802b295a01fc0d38587047d01ce1fa971300e6208cb8a8d190c0605fc051c14d10a2011a039c00b002e01e4014814d18ee051c039840f08ce191c0ab870900821fd43f6865501720984420812b1266028a05fc2192e2a087200bc0bf07ea184400a89a9025206e2008c011002d01b6008806c8193004407840c78022047a05cc011053d010e0088042816f004447c40b380220ab2056c01104c9029e008963c81430044534409f8022093a04dc0111a9902660088df4811f0044661408d80222d0a045c011167d021e008866e81070044683407b8022332a03bc0111c5501ce008820a80df00440f6406b802206c2034c01118d1019e0088e3080c7004471f405d802232f202cc01118c101560088d44809f00446f740478022382a01ec0a91fd1009e3ae8851004d004601e8010807f4f44023403da6ba000201cc0ff02360fa41f08c8e806300041f683d50eba242410e402f8002026c3c24027a5f208e200dc75d000210ec484899f04be08d40c78087014100660fc80b88027000402a8001009d00160dc81b727a200ba000c00110aa000400c801b10ae007c00080050332004c02c835d0fe25d5431a8027057204c4016c59f0ae5009e000885702990016009800100b20d7442b80052eaa0872002c013000201641ae86890c82009c00297550299009e04684ed155e004c0058001004e1e843ed802d02ee5b1ca69402d88ce02640af40278002004c02c808d09da2abc285835d001600b4477890129a6009a016c00107ae004c02c800b080a0d74013817729a61dac48388e510ce0ac42fc85f50f52186409e945e804f5d5410b401b8002215c00c801300160004128824d032e07a400f881d0a16082c00d8f7301b2534c0bb8905120e219c04c824f0cfe1cbc07c81c128da0a7c0e5811f09e61ebc27a85f912b618642cb80a68037082c00c801f0002004c00581e9032e08a40ba84b9120a240c3df88e90132093c3ed872f0fc218d419e8013001604ec1c983550246272c01640198002215c4988013041601ac498820b0c6203240f6401784b607b2009d7530026000442a80728027215c000c01b10a2000400b809e8003005c0008012802f0004228803c8003000400b80311a5a475c69040178036214449880170166311c31a80190036329c01393c9059e00fa013c931002e00644d187bf194e02cc6238635104a17940138da900ce4ce412484850e41009e9638d90803324c4037400180720064041805d00720ebc3af84f3004e0a940cc80012e7224140318a8900ee0ff443740638faa588a013c06300722a2421991d7002e18ec00c80271879018e01c91d71b0901761d7805d003500e600d8851002e18d42f28069015a002c6cd802d138d006600b80190af218d400d88512e5e366a00cc63505a5005e00d8079002e24c403d803900ba0064336854d001605dc30987d9027e266c9f9934b0faa3baa00cc0171262006c01c805d00f601e400c8613010619143ea80628107475c6bc407b8116005c01ed1d71b2500e600b893105ad005e00d885100f2022c06c8d91007a311c01c801b0c26329c9e4899b26960fa43ec89a3285a268447493f3002e020c6cd87f515e2195403d40838036184c65393c91b36268c4948d83162218c406340398036184c6238ca72792268c4948d9b0fc218c432c8038807b00c46cd8031011603646c8808f003634b402e80790c26329c3ec8731105e268ca1689a111d2266c9f9934b2ec6005e696833d00f213c40058177287e1ebc6cd85f71dd61c141488d830b32195431894ef0f5216542cb80170816020c6d68803024617341ac84a9007a1b02047c0311b225dac005808f1b3502b608e8d9a813f5c546cd408bae2a)) (q (ReplayFast.packedGroup 5 0x5400180010d320094002800b009a07dc2be85830046515c007800c802b000c0008025000a1684010800b001b026c04780830fb25c0a001c0010d32003401280050036009c2d0802103ee000cb5785850b6220444c286d30c5206840b9833705861bd41fe809b011e2aec03340038002009c2d081f700160084032801b0d3200340128009000a02b40f78153019201e40008025000a296c7a9848509ca069c09181a10006074c07d81d913e60ff43bf809b01325bd44828014804f006c0008699001a00940048005015a009c026867703ee04dc2be87790142160c03c80230076184c4e2881128ae1f84a13807b265e057436981cf0e5602dc091804500be0a6c07b8062804f001401380790c2601da013c001083e1bc4051401b800a0024034400d801a000403a810a802b588c047400d802a006c0058001004a002400280ad0d3219dc0fb810b26aa0eac1d494f30c720134411802701c60b7c006860116ba2e240dd809d0f0600dc3cc87e1100a016c04082ab00d1009e33b8109294a2a1444681b4803700540008025001200140568731083e1a642d096250092042c191831f016e02241c983ab03ee0cdc03c85e3012e00ec0918bb1011d005600a8017802e000200ac001004a002400280ad0d320254b8a810b26aa029401f800b0cee07dc1d583a9066e021400d81208013000463b80150012002a00dc10923650056bad80008013002434c8015000a011c00083f502160ea41d580a50e1207dc0908337006e03d45b880bb03a2161c2708979102900560048014802f018404a800a802b000400b8079000a0324014400980020fd45d6801502160eac1d4863900950016000801b075e00c4005840f000a208cb8a8d1900ca19040fb885100720cf40048027005a26bc4d689ab12521aa447889012dd600f41c983ab07520cdc03c816b046608e42a58367018600ac7f480a9005d00f6018800b003600e400297151a32190420788511046002401389ab12025bac000936b02d500e642880052e2a063a002c851003600c4005840f000200143ae818b00720294063803d26a6126c11d8211074631dc3f1816f0a66057a01ec005000200e405281b303ee00c4005806102ce006c0c5833d081e0ebc4d789ad135624a447889012dd605bc1fa8c7726d600fc11d839307560ea43f68367066e00ac03c8fe9023202a40934039800a085a018c001012a16840028851042d006e4288001004a001405f4009801e0002002c00110a201cc0048005284e051a002c0390016103c0008009074600144288c7700621b4c00d80a52ef608940b487df1576056a00dc0390016000400483a30216) (q (ReplayFast.packedGroup 4 0x66c0388007015e002c00a800d13f6024c50780330021002e00080710336010400380af13f6015a004c0010642001600080af000200140038033033605440fc807d024a07fc062810b00120434096816516aa003c05e800b02e629340da400b800201b4005812500823f540d08544801f00040d14009800202aa002c001000a00240078007006601040cd80150022004c02b8093141d0056000819b0082001c3108057002727ec055400f80120014006c001000e01040cd869900ae27ec33e40098002050c000800d00121b4c0018041187a1bcc6ca400d80020032004c0010012003601981ea8013004c3ec800913461efc00080070066050c34c8d951b0a1cdc09d400980021f6400480790e7a032c000803304dd002600081da800b0014000807101ad00160008018800700cc000c005000601bc00b8003000a5c540358043000600140378003000a01cc00f86350002027c3ef87f50b622032001c003001a005c2338005001200040128003002e029404a800b00b21a6433b864100ba013c02a80b30ebe13cc3ef80532196029a006d71500070024002806900020094002809b00020094002800d009202dc04481bd002a000c34c8009015a1cc421d828d001e20bc4cd934b077605d4045808d00ee0264028817a801f00143ec808e801b) (ReplayFast.packedGroup 1 0x3000a32cc0008007003a18c40588bad138a00d40ac8131265d001e000800901ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34406 : (runProg 6 (evenMask 217) (s34406,get4 s34406 0) p34406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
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
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h42 h43 h64 h78 h80 h87 h90 h108 h112 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34406 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3040 121),Z6358,(R u1 Z4 1)⟩,⟨Z766,Z4169,(R Z7192 u80 80),Z766⟩,⟨Z1556,Z5049,Z1556,Z1556⟩,⟨Z2334,Z5752,Z2334,Z2334⟩⟩,⟨⟨(R u68 Z170 68),Z3380,Z6501,(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),Z4416,(R Z7427 u80 80),(R u68 Z1010 68)⟩,⟨(R u65 Z1703 65),(R Z5313 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5966,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3591,(R Z6680 u108 108),(R u68 Z379 68)⟩,⟨(R u87 Z1179 87),(R Z4559 u42 42),(R Z7789 u108 108),(R u87 Z1179 87)⟩,⟨(R u117 Z1911 117),(R Z5472 u42 42),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2725 53),(R Z6109 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3805,Z6922,(R Z622 u14 14)⟩,⟨Z1384,Z4720,Z1384,Z1384⟩,⟨(R u112 Z2064 112),Z5606,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u64 Z2876 64),(R Z6236 u80 80),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 (R u117 Z3142 117) 121),Z6385,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4278 u43 43) u90 90),(R Z7233 u108 108),(R u65 Z851 65)⟩,⟨(R u87 Z1588 87),(R Z5093 u43 43),(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z5784 u42 42),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3427,Z6548,(R u65 Z214 65)⟩,⟨(R u117 Z1067 117),Z4437,(R Z7455 u80 80),(R u117 Z1067 117)⟩,⟨Z1761,(R Z5346 u90 90),Z1761,Z1761⟩,⟨Z2601,Z5994,Z2601,Z2601⟩⟩,⟨⟨Z436,Z3649,Z6751,Z436⟩,⟨(R u87 Z1215 87),(R Z4587 u42 42),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1949,(R Z5512 u43 43),Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z6136,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3876,(R Z6943 u80 80),(R u78 Z684 78)⟩,⟨Z1426,(R Z4948 u90 90),Z1426,Z1426⟩,⟨(R u121 Z2121 121),Z5630,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z6270,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3237,Z6422,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z915 u90 90),Z4321,(R Z7273 u108 108),(R Z915 u90 90)⟩,⟨Z1611,Z5121,Z1611,Z1611⟩,⟨Z2401,Z5830,Z2401,Z2401⟩⟩,⟨⟨Z277,Z3493,Z6580,Z277⟩,⟨Z1107,Z4472,(R Z7534 u108 108),Z1107⟩,⟨Z1814,(R (R Z5388 u43 43) u90 90),Z1814,Z1814⟩,⟨Z2639,Z6034,Z2639,Z2639⟩⟩,⟨⟨Z525,Z3727,Z6797,Z525⟩,⟨(R u121 Z1274 121),(R Z4618 u43 43),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1984,(R Z5547 u42 42),Z1984,Z1984⟩,⟨(R u53 Z2763 53),Z6170,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z707,Z3966,Z7032,Z707⟩,⟨Z1476,(R Z4981 u42 42),Z1476,Z1476⟩,⟨Z2226,(R Z5667 u42 42),Z2226,Z2226⟩,⟨(R u121 Z2936 121),(R Z6305 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3325,Z6462,(R u4 Z154 4)⟩,⟨Z970,Z4364,Z7353,Z970⟩,⟨Z1634,(R Z5156 u42 42),Z1634,Z1634⟩,⟨Z2438,(R Z5894 u80 80),Z2438,Z2438⟩⟩,⟨⟨Z334,Z3548,Z6614,Z334⟩,⟨(R u87 Z1156 87),Z4510,Z7648,(R u87 Z1156 87)⟩,⟨(R u68 Z1851 68),Z5427,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6064,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z557 4),Z3778,Z6901,(R u4 Z557 4)⟩,⟨Z1347,Z4688,Z1347,Z1347⟩,⟨Z2018,Z5582,Z2018,Z2018⟩,⟨(R u53 Z2817 53),Z6197,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z742,Z4120,(R Z7163 u108 108),Z742⟩,⟨Z1509,(R Z5013 u42 42),Z1509,Z1509⟩,⟨(R (R (R Z2267 u43 43) u48 48) u60 60),Z5704,(R (R (R Z2267 u43 43) u48 48) u60 60),(R (R (R Z2267 u43 43) u48 48) u60 60)⟩,⟨(R u124 (R u121 Z2975 121) 124),(R (R Z6329 u80 80) u108 108),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6365,(R u1 Z9 1)⟩,⟨(R (R Z782 u14 14) u48 48),Z4185,(R (R Z7197 u80 80) u108 108),(R (R Z782 u14 14) u48 48)⟩,⟨Z1563,Z5056,Z1563,Z1563⟩,⟨Z2344,(R (R Z5759 u42 42) u43 43),Z2344,Z2344⟩⟩,⟨⟨(R u68 Z174 68),Z3386,(R Z6514 u108 108),(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),Z4421,(R Z7431 u80 80),(R u68 Z1016 68)⟩,⟨Z1724,(R Z5326 u90 90),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3596,Z6714,(R u1 Z392 1)⟩,⟨Z1197,(R Z4569 u42 42),(R Z7808 u108 108),Z1197⟩,⟨Z1919,Z5484,Z1919,Z1919⟩,⟨(R u53 Z2734 53),Z6114,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3828,Z6926,(R u78 Z628 78)⟩,⟨Z1389,Z4732,Z1389,Z1389⟩,⟨(R u112 Z2071 112),(R Z5611 u42 42),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,Z6246,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3170 64),Z6394,(R u65 Z30 65)⟩,⟨Z873,(R Z4290 u90 90),Z7248,Z873⟩,⟨Z1592,Z5102,Z1592,Z1592⟩,⟨(R u78 Z2383 78),(R Z5794 u43 43),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z228,Z3445,Z6553,Z228⟩,⟨Z1087,Z4448,(R (R Z7469 u80 80) u108 108),Z1087⟩,⟨Z1765,(R (R Z5354 u43 43) u90 90),Z1765,Z1765⟩,⟨Z2607,Z6001,Z2607,Z2607⟩⟩,⟨⟨(R Z464 u42 42),Z3675,(R Z6759 u108 108),(R Z464 u42 42)⟩,⟨Z1219,(R Z4597 u43 43),Z1219,Z1219⟩,⟨Z1961,Z5517,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z6144,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3881,Z6973,(R u78 Z688 78)⟩,⟨(R u124 Z1438 124),Z4953,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u121 Z2128 121),Z5642,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z6281,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3259 u128 128),Z6440,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z938 u23 23),Z4337,Z7288,(R Z938 u23 23)⟩,⟨(R u64 Z1615 64),(R Z5128 u42 42),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2421,Z5855,Z2421,Z2421⟩⟩,⟨⟨(R Z302 u23 23),Z3500,Z6588,(R Z302 u23 23)⟩,⟨Z1115,(R Z4476 u42 42),(R Z7547 u108 108),Z1115⟩,⟨Z1818,(R Z5395 u90 90),Z1818,Z1818⟩,⟨Z2660,(R Z6042 u80 80),Z2660,Z2660⟩⟩,⟨⟨Z535,Z3733,(R Z6824 u108 108),Z535⟩,⟨(R u121 Z1280 121),Z4629,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1998,(R Z5555 u43 43),Z1998,Z1998⟩,⟨(R u117 Z2783 117),Z6177,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z711,Z4072,Z7049,Z711⟩,⟨Z1487,Z4990,Z1487,Z1487⟩,⟨Z2234,(R Z5672 u43 43),Z2234,Z2234⟩,⟨(R u121 Z2940 121),(R Z6312 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3341,Z6470,(R u4 Z158 4)⟩,⟨(R u4 Z980 4),Z4370,Z7393,(R u4 Z980 4)⟩,⟨(R Z1654 u128 128),(R Z5164 u43 43),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2445,Z5910,Z2445,Z2445⟩⟩,⟨⟨(R u4 Z341 4),Z3566,Z6622,(R u4 Z341 4)⟩,⟨(R u87 Z1161 87),Z4529,Z7683,(R u87 Z1161 87)⟩,⟨(R u68 Z1863 68),(R Z5433 u42 42),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2700 124),Z6073,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3784,Z6906,(R u4 Z564 4)⟩,⟨Z1368,Z4693,Z1368,Z1368⟩,⟨Z2029,(R Z5588 u42 42),Z2029,Z2029⟩,⟨(R u117 Z2834 117),Z6206,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z746,Z4137,Z7177,Z746⟩,⟨Z1518,(R Z5025 u43 43),Z1518,Z1518⟩,⟨Z2297,(R Z5712 u42 42),Z2297,Z2297⟩,⟨Z2999,(R Z6334 u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6370,(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4258 u90 90),Z7205,(R u1 Z814 1)⟩,⟨Z1572,(R (R Z5078 u42 42) u90 90),Z1572,Z1572⟩,⟨Z2348,(R Z5764 u42 42),Z2348,Z2348⟩⟩,⟨⟨(R u1 Z181 1),Z3413,Z6534,(R u1 Z181 1)⟩,⟨(R u53 Z1043 53),Z4428,(R (R Z7439 u80 80) u108 108),(R u53 Z1043 53)⟩,⟨Z1743,(R Z5332 u90 90),Z1743,Z1743⟩,⟨Z2573,Z5981,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z418 65),Z3632,Z6720,(R u65 Z418 65)⟩,⟨(R Z1206 u23 23),(R Z4574 u42 42),(R Z7823 u108 108),(R Z1206 u23 23)⟩,⟨Z1935,Z5497,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6121,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3837,(R Z6934 u80 80),(R u78 Z633 78)⟩,⟨Z1393,(R Z4912 u43 43),Z1393,Z1393⟩,⟨Z2079,(R Z5616 u42 42),Z2079,Z2079⟩,⟨Z2901,Z6254,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3205 u128 128),Z6405,(R u65 Z34 65)⟩,⟨Z885,(R Z4306 u90 90),(R Z7252 u108 108),Z885⟩,⟨(R u87 Z1596 87),Z5111,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z5806 u43 43),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R Z253 u14 14),Z3472,Z6560,(R Z253 u14 14)⟩,⟨Z1097,Z4453,(R Z7486 u80 80),Z1097⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨Z2611,(R Z6009 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u78 Z479 78),Z3684,(R Z6781 u80 80),(R u78 Z479 78)⟩,⟨Z1224,(R Z4604 u43 43),Z1224,Z1224⟩,⟨Z1968,(R Z5523 u43 43),Z1968,Z1968⟩,⟨(R u53 Z2755 53),(R Z6150 u108 108),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3885,Z6992,(R u78 Z698 78)⟩,⟨Z1450,Z4965,Z1450,Z1450⟩,⟨Z2180,Z5649,Z2180,Z2180⟩,⟨(R u57 Z2928 57),(R Z6294 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u64 Z3266 64),Z6450,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z943 u23 23),Z4349,(R Z7297 u80 80),(R Z943 u23 23)⟩,⟨Z1620,Z5136,Z1620,Z1620⟩,⟨(R u112 Z2430 112),Z5862,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u87 Z310 87),Z3506,Z6601,(R u87 Z310 87)⟩,⟨Z1120,Z4484,Z7576,Z1120⟩,⟨(R u4 Z1828 4),(R Z5407 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z6048,Z2665,Z2665⟩⟩,⟨⟨Z543,Z3741,Z6835,Z543⟩,⟨Z1309,Z4645,Z1309,Z1309⟩,⟨Z2005,Z5562,Z2005,Z2005⟩,⟨(R u117 Z2787 117),Z6185,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z715,Z4097,(R Z7078 u80 80),Z715⟩,⟨Z1498,Z5000,Z1498,Z1498⟩,⟨(R Z2238 u108 108),(R Z5679 u43 43),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6317 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3355,Z6477,(R u68 Z162 68)⟩,⟨(R u4 Z987 4),(R Z4381 u42 42),(R (R Z7406 u80 80) u108 108),(R u4 Z987 4)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5179,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u112 Z2482 112),Z5953,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3575,(R Z6636 u108 108),(R u4 Z351 4)⟩,⟨(R u87 Z1165 87),Z4545,Z7739,(R u87 Z1165 87)⟩,⟨(R u53 Z1879 53),Z5442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2705,(R Z6082 u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z586 68),Z3793,Z6910,(R u68 Z586 68)⟩,⟨Z1373,Z4705,Z1373,Z1373⟩,⟨Z2053,Z5594,Z2053,Z2053⟩,⟨(R u117 Z2844 117),(R Z6214 u108 108),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z750,Z4145,Z7181,Z750⟩,⟨(R u78 Z1534 78),Z5032,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2316,(R Z5721 u43 43),Z2316,Z2316⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6341 u80 80),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u53 Z3116 53) 57),Z6378,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4264 u90 90),Z7220,(R u65 Z840 65)⟩,⟨(R u87 Z1584 87),(R Z5086 u90 90),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z5777 u42 42),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3420,Z6541,(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z4432 u42 42),(R Z7449 u80 80),(R u117 Z1059 117)⟩,⟨Z1750,(R Z5340 u90 90),Z1750,Z1750⟩,⟨Z2583,Z5986,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z427 65),Z3641,Z6727,(R u65 Z427 65)⟩,⟨(R u87 Z1210 87),(R Z4583 u42 42),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1944,Z5505,Z1944,Z1944⟩,⟨(R u117 Z2742 117),Z6129,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z639,Z3868,(R Z6938 u80 80),Z639⟩,⟨Z1405,Z4920,Z1405,Z1405⟩,⟨(R u121 Z2112 121),(R Z5623 u43 43),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2909 u128 128),Z6261,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3209,Z6413,(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,(R Z4312 u90 90),Z7261,Z903⟩,⟨Z1602,Z5116,Z1602,Z1602⟩,⟨Z2391,(R Z5816 u43 43),Z2391,Z2391⟩⟩,⟨⟨Z264,Z3483,Z6570,Z264⟩,⟨Z1102,Z4464,Z7513,Z1102⟩,⟨Z1799,(R (R Z5378 u42 42) u90 90),Z1799,Z1799⟩,⟨Z2621,Z6022,Z2621,Z2621⟩⟩,⟨⟨(R Z515 u43 43),Z3692,(R Z6786 u80 80),(R Z515 u43 43)⟩,⟨Z1235,(R Z4614 u43 43),Z1235,Z1235⟩,⟨Z1975,Z5531,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z6157,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3950,Z7005,(R (R u78 Z702 78) u80 80)⟩,⟨Z1471,Z4975,Z1471,Z1471⟩,⟨(R Z2185 u108 108),Z5659,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z2932 121),(R Z6300 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3317,Z6457,(R u4 Z149 4)⟩,⟨(R u87 Z956 87),Z4355,(R Z7303 u80 80),(R u87 Z956 87)⟩,⟨(R u64 Z1624 64),(R Z5149 u42 42),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u112 Z2434 112),Z5874,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z322,Z3533,(R Z6609 u108 108),Z322⟩,⟨Z1125,Z4497,Z7634,Z1125⟩,⟨(R u4 Z1836 4),(R Z5414 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6056,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z548 4),Z3750,Z6853,(R u4 Z548 4)⟩,⟨Z1313,Z4676,Z1313,Z1313⟩,⟨Z2010,Z5576,Z2010,Z2010⟩,⟨Z2806,Z6190,Z2806,Z2806⟩⟩,⟨⟨Z719,Z4113,Z7139,Z719⟩,⟨Z1502,Z5008,Z1502,Z1502⟩,⟨(R (R (R (R Z2263 u42 42) u43 43) u48 48) u60 60),Z5694,(R (R (R (R Z2263 u42 42) u43 43) u48 48) u60 60),(R (R (R (R Z2263 u42 42) u43 43) u48 48) u60 60)⟩,⟨(R u57 Z2953 57),(R Z6322 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3373,Z6482,(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),Z4402,(R (R Z7418 u80 80) u108 108),(R u68 Z1002 68)⟩,⟨(R u65 Z1692 65),Z5186,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5958,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z3585,(R Z6654 u108 108),(R u68 Z366 68)⟩,⟨(R u87 Z1175 87),(R (R Z4555 u42 42) u43 43),Z7779,(R u87 Z1175 87)⟩,⟨(R u117 Z1903 117),Z5460,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2710 124),Z6093,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z618,Z3799,Z6914,Z618⟩,⟨Z1377,Z4716,Z1377,Z1377⟩,⟨(R u112 Z2058 112),(R Z5599 u43 43),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6225,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4156 u43 43),Z7186,(R Z754 u80 80)⟩,⟨(R u78 Z1546 78),Z5043,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2321,Z5730,Z2321,Z2321⟩,⟨(R u121 Z3036 121),Z6353,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z3041 121),Z6361,(R u1 Z5 1)⟩,⟨(R Z779 u14 14),Z4170,(R Z7193 u80 80),(R Z779 u14 14)⟩,⟨Z1557,Z5050,Z1557,Z1557⟩,⟨Z2336,(R (R Z5753 u42 42) u43 43),Z2336,Z2336⟩⟩,⟨⟨(R u68 Z171 68),Z3382,Z6502,(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),Z4417,(R Z7428 u80 80),(R u68 Z1012 68)⟩,⟨Z1706,(R Z5314 u90 90),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5969 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z384 u80 80),Z3593,(R Z6681 u108 108),(R Z384 u80 80)⟩,⟨(R u87 Z1180 87),(R Z4560 u42 42),Z7791,(R u87 Z1180 87)⟩,⟨(R u117 Z1913 117),(R Z5477 u43 43),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2728 53),(R Z6110 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z623 u14 14),Z3806,Z6923,(R Z623 u14 14)⟩,⟨Z1386,Z4729,Z1386,Z1386⟩,⟨(R u112 Z2065 112),Z5607,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u64 Z2877 64),Z6237,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3148 117) 121),Z6386,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z4280 u43 43) u90 90),Z7234,(R u65 Z854 65)⟩,⟨Z1589,Z5098,Z1589,Z1589⟩,⟨Z2379,(R Z5785 u42 42),Z2379,Z2379⟩⟩,⟨⟨(R u65 Z218 65),Z3428,(R Z6549 u108 108),(R u65 Z218 65)⟩,⟨(R u117 Z1069 117),Z4438,(R Z7457 u80 80),(R u117 Z1069 117)⟩,⟨Z1762,(R Z5348 u90 90),Z1762,Z1762⟩,⟨Z2602,Z5996,Z2602,Z2602⟩⟩,⟨⟨Z440,Z3651,Z6753,Z440⟩,⟨(R u87 Z1216 87),(R Z4588 u42 42),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1951,Z5513,Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6137,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3877,Z6949,(R u78 Z685 78)⟩,⟨(R u124 Z1427 124),(R Z4950 u90 90),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u121 Z2123 121),Z5631,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R Z6273 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3256,Z6426,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z916 u90 90),Z4324,Z7274,(R Z916 u90 90)⟩,⟨Z1612,Z5123,Z1612,Z1612⟩,⟨Z2415,Z5833,Z2415,Z2415⟩⟩,⟨⟨Z281,Z3495,(R Z6581 u108 108),Z281⟩,⟨Z1110,(R Z4473 u42 42),Z7535,Z1110⟩,⟨Z1815,(R (R Z5389 u43 43) u90 90),Z1815,Z1815⟩,⟨Z2645,Z6037,Z2645,Z2645⟩⟩,⟨⟨Z526,Z3729,Z6802,Z526⟩,⟨(R u121 Z1276 121),(R Z4619 u43 43),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1986,(R Z5549 u42 42),Z1986,Z1986⟩,⟨(R u117 Z2780 117),(R Z6173 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z708,(R Z4058 u90 90),(R Z7038 u80 80),Z708⟩,⟨Z1478,(R Z4982 u43 43),Z1478,Z1478⟩,⟨Z2228,(R Z5668 u42 42),Z2228,Z2228⟩,⟨(R u121 Z2937 121),(R Z6306 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3327,Z6464,(R u4 Z155 4)⟩,⟨(R u4 Z973 4),Z4365,Z7367,(R u4 Z973 4)⟩,⟨Z1637,(R Z5159 u43 43),Z1637,Z1637⟩,⟨Z2440,Z5898,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z335 4),Z3550,Z6617,(R u4 Z335 4)⟩,⟨(R u87 Z1157 87),(R Z4514 u42 42),Z7657,(R u87 Z1157 87)⟩,⟨(R u68 Z1854 68),Z5429,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2694 124),Z6069,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3780,(R Z6902 u80 80),(R u4 Z560 4)⟩,⟨Z1349,Z4689,Z1349,Z1349⟩,⟨Z2021,Z5583,Z2021,Z2021⟩,⟨(R u53 Z2818 53),Z6201,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z743,(R Z4126 u90 90),Z7168,Z743⟩,⟨Z1511,(R Z5017 u42 42),Z1511,Z1511⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),Z5707,(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,⟨(R u121 Z2977 121),(R (R Z6330 u80 80) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3100 124) u128 128),Z6366,(R u1 Z12 1)⟩,⟨(R Z783 u48 48),Z4186,(R Z7198 u80 80),(R Z783 u48 48)⟩,⟨Z1565,(R Z5073 u90 90),Z1565,Z1565⟩,⟨Z2345,(R (R Z5760 u42 42) u43 43),Z2345,Z2345⟩⟩,⟨⟨Z175,Z3388,Z6521,Z175⟩,⟨Z1023,Z4422,(R Z7434 u80 80),Z1023⟩,⟨(R Z1734 u42 42),(R Z5327 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3613,(R Z6716 u80 80),(R u1 Z396 1)⟩,⟨(R Z1203 u23 23),(R Z4570 u42 42),Z7813,(R Z1203 u23 23)⟩,⟨Z1924,Z5486,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6116,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3829,Z6928,(R u78 Z629 78)⟩,⟨Z1390,(R Z4905 u90 90),Z1390,Z1390⟩,⟨Z2072,(R Z5612 u42 42),Z2072,Z2072⟩,⟨Z2895,Z6248,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3172 64),Z6401,(R u65 Z31 65)⟩,⟨Z877,(R Z4293 u90 90),Z7249,Z877⟩,⟨(R u87 Z1593 87),(R Z5105 u42 42),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u78 Z2384 78),(R Z5795 u43 43),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R Z249 u14 14),Z3469,Z6554,(R Z249 u14 14)⟩,⟨Z1088,Z4449,(R (R Z7479 u80 80) u108 108),Z1088⟩,⟨Z1771,(R Z5355 u90 90),Z1771,Z1771⟩,⟨Z2608,Z6002,Z2608,Z2608⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3677,Z6760,(R (R Z466 u14 14) u42 42)⟩,⟨Z1221,(R Z4598 u43 43),Z1221,Z1221⟩,⟨Z1962,Z5519,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z6146,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3882,Z6976,(R u78 Z695 78)⟩,⟨(R u124 Z1439 124),(R Z4956 u42 42),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2131,Z5645,Z2131,Z2131⟩,⟨(R u57 Z2922 57),Z6285,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3260 u128 128),Z6441,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z940 u23 23),Z4338,Z7290,(R Z940 u23 23)⟩,⟨(R u64 Z1616 64),(R Z5129 u43 43),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2424 u43 43) u48 48),Z5856,(R (R Z2424 u43 43) u48 48),(R (R Z2424 u43 43) u48 48)⟩⟩,⟨⟨Z303,Z3501,Z6590,Z303⟩,⟨Z1116,(R Z4477 u43 43),Z7553,Z1116⟩,⟨(R u4 Z1822 4),(R Z5396 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z6044 u80 80),Z2661,Z2661⟩⟩,⟨⟨Z538,Z3735,Z6829,Z538⟩,⟨(R Z1282 u90 90),Z4633,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2001,(R Z5557 u43 43),Z2001,Z2001⟩,⟨(R u117 Z2784 117),Z6178,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z712,Z4073,Z7064,Z712⟩,⟨Z1495,(R Z4992 u42 42),Z1495,Z1495⟩,⟨Z2235,(R Z5675 u43 43),Z2235,Z2235⟩,⟨(R u121 Z2941 121),(R Z6313 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3351,(R Z6473 u108 108),(R u68 Z159 68)⟩,⟨(R u4 Z982 4),Z4372,Z7395,(R u4 Z982 4)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5168,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2446,Z5914,Z2446,Z2446⟩⟩,⟨⟨(R u4 Z345 4),Z3568,Z6632,(R u4 Z345 4)⟩,⟨(R u87 Z1162 87),Z4530,Z7693,(R u87 Z1162 87)⟩,⟨(R Z1865 u108 108),Z5437,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2701 124),Z6078,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3786,Z6907,(R u4 Z566 4)⟩,⟨Z1369,Z4701,Z1369,Z1369⟩,⟨Z2030,(R Z5589 u43 43),Z2030,Z2030⟩,⟨(R u117 Z2835 117),Z6210,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z747,Z4138,Z7178,Z747⟩,⟨Z1528,(R Z5027 u43 43),Z1528,Z1528⟩,⟨Z2299,(R Z5713 u42 42),Z2299,Z2299⟩,⟨(R u57 Z3010 57),(R Z6336 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6373,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4260 u90 90),Z7206,(R u1 Z817 1)⟩,⟨Z1580,(R (R Z5079 u43 43) u90 90),Z1580,Z1580⟩,⟨Z2356,(R Z5766 u42 42),Z2356,Z2356⟩⟩,⟨⟨(R u1 Z186 1),Z3415,Z6536,(R u1 Z186 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4429 u42 42),(R Z7440 u80 80),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1744,(R Z5336 u90 90),Z1744,Z1744⟩,⟨Z2576,Z5982,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3633,Z6721,(R u65 Z421 65)⟩,⟨(R Z1207 u23 23),(R Z4576 u42 42),(R Z7825 u108 108),(R Z1207 u23 23)⟩,⟨Z1937,Z5498,Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6122,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3854,(R Z6935 u80 80),(R u78 Z634 78)⟩,⟨Z1394,Z4915,Z1394,Z1394⟩,⟨Z2083,(R Z5617 u43 43),Z2083,Z2083⟩,⟨Z2904,Z6257,Z2904,Z2904⟩⟩⟩,⟨⟨⟨Z35,(R Z3206 u128 128),Z6409,Z35⟩,⟨Z887,(R Z4308 u90 90),Z7253,Z887⟩,⟨(R u87 Z1597 87),Z5113,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u112 Z2388 112),(R Z5809 u43 43),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z254 u14 14),Z3473,Z6561,(R Z254 u14 14)⟩,⟨Z1098,Z4456,Z7491,Z1098⟩,⟨(R Z1789 u43 43),(R (R (R Z5373 u42 42) u43 43) u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,(R Z6010 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R Z490 u90 90),Z3686,(R Z6782 u80 80),(R Z490 u90 90)⟩,⟨Z1226,(R Z4605 u43 43),Z1226,Z1226⟩,⟨Z1971,Z5524,Z1971,Z1971⟩,⟨(R u53 Z2756 53),(R Z6152 u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3886,Z6997,(R (R u78 Z699 78) u80 80)⟩,⟨Z1461,Z4966,Z1461,Z1461⟩,⟨Z2182,Z5652,Z2182,Z2182⟩,⟨(R u57 Z2929 57),(R Z6296 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 Z3268 64),Z6453,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z948 87),Z4350,(R Z7298 u80 80),(R u87 Z948 87)⟩,⟨(R u64 Z1621 64),Z5137,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 Z2431 112),Z5864,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u87 Z315 87),Z3527,Z6602,(R u87 Z315 87)⟩,⟨Z1122,Z4489,Z7586,Z1122⟩,⟨(R u4 Z1831 4),(R Z5410 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z6049,Z2666,Z2666⟩⟩,⟨⟨Z544,Z3743,Z6840,Z544⟩,⟨Z1310,Z4646,Z1310,Z1310⟩,⟨Z2007,Z5564,Z2007,Z2007⟩,⟨(R u117 Z2788 117),Z6186,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z716,Z4101,Z7086,Z716⟩,⟨Z1499,Z5001,Z1499,Z1499⟩,⟨(R Z2239 u108 108),Z5681,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z2945 121),(R Z6318 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3357,Z6478,(R u68 Z163 68)⟩,⟨(R u4 Z989 4),(R Z4382 u42 42),(R Z7407 u80 80),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),Z5181,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z5954,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3581,Z6640,(R u4 Z352 4)⟩,⟨(R u87 Z1166 87),Z4549,Z7746,(R u87 Z1166 87)⟩,⟨(R u53 Z1885 53),(R Z5444 u42 42),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2706 124),(R Z6084 u108 108),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z3794,Z6911,(R (R Z595 u80 80) u108 108)⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨(R Z2054 u48 48),Z5596,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6216 u108 108),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z751,(R Z4149 u42 42),Z7182,Z751⟩,⟨(R u78 Z1536 78),Z5034,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2318,(R Z5723 u43 43),Z2318,Z2318⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6342 u80 80),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u53 Z3122 53) 57),(R Z6381 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4273 u42 42) u90 90),(R Z7222 u108 108),(R u65 Z843 65)⟩,⟨Z1585,(R Z5087 u90 90),Z1585,Z1585⟩,⟨(R u112 Z2375 112),(R Z5778 u42 42),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3422,Z6544,(R u65 Z207 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4433 u43 43),(R Z7450 u80 80),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1752,(R (R Z5342 u42 42) u90 90),Z1752,Z1752⟩,⟨Z2585,Z5989,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z428 65),Z3642,(R Z6733 u80 80),(R u65 Z428 65)⟩,⟨(R u87 Z1211 87),(R Z4584 u42 42),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1945,Z5508,Z1945,Z1945⟩,⟨(R u117 Z2743 117),Z6130,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z641,Z3873,(R Z6940 u80 80),Z641⟩,⟨Z1415,(R Z4938 u90 90),Z1415,Z1415⟩,⟨(R u121 Z2115 121),(R Z5624 u43 43),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2910 u128 128),Z6262,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3211,Z6417,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z911 u90 90),Z4314,Z7262,(R Z911 u90 90)⟩,⟨Z1606,(R Z5117 u42 42),Z1606,Z1606⟩,⟨(R u78 Z2392 78),Z5824,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u78 Z268 78),Z3488,Z6573,(R u78 Z268 78)⟩,⟨Z1103,Z4466,Z7523,Z1103⟩,⟨Z1805,(R (R Z5380 u42 42) u90 90),Z1805,Z1805⟩,⟨Z2623,Z6029,Z2623,Z2623⟩⟩,⟨⟨(R Z517 u43 43),Z3696,(R (R Z6788 u80 80) u108 108),(R Z517 u43 43)⟩,⟨(R u57 Z1239 57),(R Z4615 u43 43),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1976,(R (R Z5542 u42 42) u43 43),Z1976,Z1976⟩,⟨(R u53 Z2760 53),Z6161,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3951,Z7006,(R (R u78 Z704 78) u80 80)⟩,⟨Z1472,Z4977,Z1472,Z1472⟩,⟨(R Z2186 u108 108),(R (R Z5663 u42 42) u43 43),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z2933 121),(R Z6301 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3319,Z6458,(R u4 Z150 4)⟩,⟨Z958,Z4356,(R Z7304 u80 80),Z958⟩,⟨(R u64 Z1625 64),(R Z5151 u42 42),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 Z2435 112),Z5878,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u87 Z323 87),Z3534,(R Z6610 u108 108),(R u87 Z323 87)⟩,⟨Z1126,Z4505,Z7639,Z1126⟩,⟨(R u4 Z1837 4),(R Z5417 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u60 60),Z6057,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z551 4),Z3756,Z6859,(R u4 Z551 4)⟩,⟨Z1314,Z4677,Z1314,Z1314⟩,⟨Z2011,Z5577,Z2011,Z2011⟩,⟨(R u53 Z2807 53),Z6193,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z720,Z4114,Z7142,Z720⟩,⟨Z1504,Z5010,Z1504,Z1504⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z5696,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨(R u57 Z2955 57),(R Z6324 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3375,Z6484,(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),Z4404,(R Z7423 u80 80),(R u68 Z1004 68)⟩,⟨(R u65 Z1694 65),Z5188,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),Z5961,(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3586,(R Z6656 u108 108),(R u68 Z367 68)⟩,⟨(R u87 Z1176 87),(R (R Z4556 u42 42) u43 43),Z7780,(R u87 Z1176 87)⟩,⟨(R u117 Z1905 117),(R Z5465 u42 42),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2715,Z6094,Z2715,Z2715⟩⟩,⟨⟨Z619,Z3800,(R Z6917 u80 80),Z619⟩,⟨Z1378,Z4717,Z1378,Z1378⟩,⟨Z2059,Z5600,Z2059,Z2059⟩,⟨Z2859,Z6226,Z2859,Z2859⟩⟩,⟨⟨(R Z755 u80 80),Z4165,(R Z7188 u80 80),(R Z755 u80 80)⟩,⟨(R Z1548 u90 90),Z5045,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2322,Z5741,Z2322,Z2322⟩,⟨(R u121 Z3037 121),Z6354,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3087 124),Z6362,(R u1 Z6 1)⟩,⟨(R (R Z780 u14 14) u48 48),Z4173,(R Z7194 u80 80),(R (R Z780 u14 14) u48 48)⟩,⟨Z1559,Z5052,Z1559,Z1559⟩,⟨Z2339,(R (R Z5755 u42 42) u43 43),Z2339,Z2339⟩⟩,⟨⟨(R u68 Z172 68),Z3384,Z6505,(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),Z4418,(R (R Z7429 u80 80) u108 108),(R u68 Z1013 68)⟩,⟨Z1712,(R Z5323 u90 90),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5970 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z387,Z3594,(R Z6682 u108 108),Z387⟩,⟨(R u87 Z1181 87),(R Z4565 u42 42),Z7794,(R u87 Z1181 87)⟩,⟨(R u117 Z1914 117),(R Z5479 u43 43),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R Z6112 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z626 78),Z3809,Z6924,(R u78 Z626 78)⟩,⟨Z1387,Z4730,Z1387,Z1387⟩,⟨(R u112 Z2067 112),(R (R Z5608 u42 42) u43 43),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 Z2879 64),Z6241,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3149 117) 121),Z6389,(R u65 Z28 65)⟩,⟨Z859,(R Z4281 u90 90),Z7238,Z859⟩,⟨(R u87 Z1590 87),Z5100,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2380,(R Z5788 u42 42),Z2380,Z2380⟩⟩,⟨⟨(R u65 Z219 65),Z3430,(R Z6550 u108 108),(R u65 Z219 65)⟩,⟨Z1076,Z4445,(R Z7458 u80 80),Z1076⟩,⟨Z1763,(R Z5350 u90 90),Z1763,Z1763⟩,⟨Z2603,Z5997,Z2603,Z2603⟩⟩,⟨⟨(R Z461 u14 14),Z3671,Z6754,(R Z461 u14 14)⟩,⟨(R u87 Z1217 87),(R Z4589 u43 43),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1954,Z5515,Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z6138,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3878,Z6961,(R u78 Z686 78)⟩,⟨(R u124 Z1429 124),(R Z4951 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u121 Z2125 121),Z5638,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2919 57),Z6277,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨Z88,Z3257,(R Z6429 u108 108),Z88⟩,⟨Z917,(R Z4330 u42 42),(R Z7283 u108 108),Z917⟩,⟨(R u64 Z1613 64),Z5125,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2416,Z5834,Z2416,Z2416⟩⟩,⟨⟨Z290,Z3496,(R Z6582 u108 108),Z290⟩,⟨Z1113,(R Z4474 u42 42),Z7536,Z1113⟩,⟨Z1816,(R Z5391 u90 90),Z1816,Z1816⟩,⟨Z2648,Z6038,Z2648,Z2648⟩⟩,⟨⟨Z529,Z3730,Z6808,Z529⟩,⟨(R u121 Z1277 121),(R Z4620 u43 43),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1988,(R Z5550 u42 42),Z1988,Z1988⟩,⟨(R u117 Z2781 117),(R Z6174 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z709,Z4066,Z7043,Z709⟩,⟨Z1481,Z4987,Z1481,Z1481⟩,⟨Z2230,(R Z5670 u42 42),Z2230,Z2230⟩,⟨(R u121 Z2938 121),(R Z6309 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3331,Z6465,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z4366,(R Z7378 u108 108),(R u4 Z976 4)⟩,⟨Z1643,(R Z5161 u43 43),Z1643,Z1643⟩,⟨Z2443,Z5902,Z2443,Z2443⟩⟩,⟨⟨(R u4 Z339 4),Z3563,Z6618,(R u4 Z339 4)⟩,⟨(R u87 Z1158 87),(R Z4517 u43 43),(R Z7668 u108 108),(R u87 Z1158 87)⟩,⟨(R u68 Z1857 68),Z5430,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2697 124),Z6070,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3782,Z6904,(R u4 Z561 4)⟩,⟨Z1358,Z4690,Z1358,Z1358⟩,⟨Z2026,Z5586,Z2026,Z2026⟩,⟨(R u53 Z2820 53),Z6202,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z744,Z4130,(R Z7173 u80 80),Z744⟩,⟨Z1513,(R Z5019 u42 42),Z1513,Z1513⟩,⟨Z2295,(R (R Z5708 u42 42) u43 43),Z2295,Z2295⟩,⟨(R u121 Z2978 121),(R (R Z6332 u80 80) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6368,(R u1 Z13 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4188,(R Z7199 u80 80),(R (R Z784 u14 14) u48 48)⟩,⟨Z1566,(R Z5074 u90 90),Z1566,Z1566⟩,⟨Z2346,(R Z5762 u42 42),Z2346,Z2346⟩⟩,⟨⟨(R u1 Z176 1),Z3390,Z6525,(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),Z4424,(R Z7435 u80 80),(R u53 Z1032 53)⟩,⟨(R Z1736 u42 42),(R (R Z5330 u42 42) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5977,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3620,Z6718,(R u1 Z398 1)⟩,⟨(R Z1204 u23 23),(R Z4572 u42 42),(R Z7818 u108 108),(R Z1204 u23 23)⟩,⟨Z1931,Z5494,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6117,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3830,Z6929,(R u78 Z631 78)⟩,⟨Z1391,Z4907,Z1391,Z1391⟩,⟨(R u112 Z2073 112),(R Z5613 u42 42),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2897,Z6249,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3174 64),Z6402,(R u65 Z32 65)⟩,⟨Z879,(R Z4297 u90 90),Z7250,Z879⟩,⟨(R u87 Z1594 87),(R Z5106 u43 43),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 Z2385 112),(R Z5803 u43 43),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3470,Z6556,(R Z250 u14 14)⟩,⟨Z1090,Z4450,(R Z7483 u80 80),Z1090⟩,⟨Z1777,(R Z5359 u90 90),Z1777,Z1777⟩,⟨Z2609,Z6004,Z2609,Z2609⟩⟩,⟨⟨(R u78 Z467 78),Z3682,Z6767,(R u78 Z467 78)⟩,⟨Z1222,(R Z4600 u43 43),Z1222,Z1222⟩,⟨Z1963,Z5520,Z1963,Z1963⟩,⟨Z2753,Z6148,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z696 78),Z3883,Z6978,(R u78 Z696 78)⟩,⟨(R Z1441 u90 90),Z4962,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2167,Z5646,Z2167,Z2167⟩,⟨(R u57 Z2926 57),Z6286,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3261 u128 128),Z6442,(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,Z4345,(R Z7295 u80 80),Z941⟩,⟨Z1618,Z5130,Z1618,Z1618⟩,⟨(R u112 Z2428 112),Z5858,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z304 u23 23),Z3503,Z6592,(R Z304 u23 23)⟩,⟨Z1117,(R Z4480 u43 43),Z7567,Z1117⟩,⟨(R u4 Z1825 4),(R Z5403 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6045,Z2662,Z2662⟩⟩,⟨⟨Z540,Z3738,Z6831,Z540⟩,⟨Z1302,Z4641,Z1302,Z1302⟩,⟨Z2003,(R Z5558 u43 43),Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z6181,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z713,(R Z4084 u42 42),(R Z7076 u80 80),Z713⟩,⟨Z1496,(R Z4993 u43 43),Z1496,Z1496⟩,⟨(R Z2236 u108 108),(R Z5676 u43 43),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z2942 121),(R Z6314 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3352,(R Z6474 u108 108),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),Z4373,(R Z7401 u80 80),(R u4 Z984 4)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5170,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2447,Z5918,Z2447,Z2447⟩⟩,⟨⟨(R u4 Z346 4),Z3570,(R Z6633 u108 108),(R u4 Z346 4)⟩,⟨(R u87 Z1163 87),Z4533,Z7702,(R u87 Z1163 87)⟩,⟨Z1871,Z5439,Z1871,Z1871⟩,⟨(R u124 Z2703 124),Z6080,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3787,Z6908,(R u68 Z574 68)⟩,⟨Z1370,Z4702,Z1370,Z1370⟩,⟨Z2033,Z5590,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6212,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z748,Z4140,Z7179,Z748⟩,⟨(R u78 Z1529 78),(R Z5028 u43 43),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2302,(R Z5715 u42 42),Z2302,Z2302⟩,⟨(R u57 Z3012 57),(R Z6338 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,Z6374,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4261 u90 90),(R Z7210 u108 108),(R u1 Z823 1)⟩,⟨(R u87 Z1581 87),(R Z5080 u90 90),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z5767 u42 42),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3417,Z6537,(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),(R Z4430 u42 42),(R Z7441 u80 80),(R u117 Z1056 117)⟩,⟨Z1746,(R Z5338 u90 90),Z1746,Z1746⟩,⟨Z2581,Z5984,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z422 65),Z3637,Z6723,(R u65 Z422 65)⟩,⟨Z1208,(R Z4581 u42 42),(R Z7835 u108 108),Z1208⟩,⟨Z1939,Z5499,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6124,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3861,(R Z6936 u80 80),(R u78 Z635 78)⟩,⟨Z1395,Z4917,Z1395,Z1395⟩,⟨(R u57 Z2100 57),(R Z5619 u43 43),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2906 u128 128),Z6258,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3207 u128 128),Z6410,(R u4 (R u1 Z36 1) 4)⟩,⟨Z888,(R Z4309 u90 90),Z7254,Z888⟩,⟨Z1598,Z5114,Z1598,Z1598⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z5812 u43 43),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3475,Z6562,(R u78 Z262 78)⟩,⟨Z1100,Z4461,Z7508,Z1100⟩,⟨(R Z1790 u43 43),(R (R Z5374 u42 42) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2618,Z6018,Z2618,Z2618⟩⟩,⟨⟨Z493,Z3689,(R Z6783 u80 80),Z493⟩,⟨Z1228,(R Z4608 u43 43),Z1228,Z1228⟩,⟨Z1972,Z5528,Z1972,Z1972⟩,⟨(R u53 Z2757 53),Z6153,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3926,Z6998,(R (R u78 Z700 78) u80 80)⟩,⟨Z1469,(R Z4969 u42 42),Z1469,Z1469⟩,⟨(R Z2183 u108 108),(R Z5653 u42 42),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2930 121),(R Z6297 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3273 64),Z6454,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z950 87),Z4353,(R Z7299 u80 80),(R u87 Z950 87)⟩,⟨(R u64 Z1622 64),Z5146,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 Z2432 112),Z5868,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u87 Z317 87),Z3530,Z6604,(R u87 Z317 87)⟩,⟨Z1123,Z4493,Z7602,Z1123⟩,⟨(R u4 Z1833 4),(R Z5411 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z6053,Z2667,Z2667⟩⟩,⟨⟨Z545,Z3745,(R Z6843 u108 108),Z545⟩,⟨Z1311,Z4673,Z1311,Z1311⟩,⟨Z2008,Z5565,Z2008,Z2008⟩,⟨(R u117 Z2789 117),Z6188,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z717,Z4105,Z7114,Z717⟩,⟨Z1500,(R Z5002 u42 42),Z1500,Z1500⟩,⟨(R Z2240 u108 108),Z5685,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2946,(R Z6320 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3359,Z6480,(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R Z4388 u43 43),(R Z7413 u80 80),(R u4 Z990 4)⟩,⟨Z1680,Z5182,Z1680,Z1680⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),Z5956,(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3582,Z6645,(R u4 Z353 4)⟩,⟨(R u87 Z1169 87),(R (R Z4553 u42 42) u43 43),Z7763,(R u87 Z1169 87)⟩,⟨(R u53 Z1888 53),(R Z5445 u43 43),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2707 124),Z6085,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z599,Z3795,(R Z6912 u108 108),Z599⟩,⟨Z1375,Z4708,Z1375,Z1375⟩,⟨(R Z2055 u48 48),Z5597,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2846 117),Z6221,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4150 u42 42),Z7184,(R Z752 u80 80)⟩,⟨(R u78 Z1540 78),Z5035,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2319,(R Z5724 u43 43),Z2319,Z2319⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6349,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 (R u53 Z3123 53) 57),(R Z6382 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R Z4274 u42 42) u90 90),Z7228,(R u65 Z845 65)⟩,⟨Z1586,Z5088,Z1586,Z1586⟩,⟨(R u112 Z2376 112),(R Z5781 u42 42),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3424,Z6545,(R u65 Z208 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4434 u43 43),(R Z7451 u80 80),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1755,(R (R Z5343 u43 43) u90 90),Z1755,Z1755⟩,⟨Z2598,Z5990,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z430 65),Z3645,Z6742,(R u65 Z430 65)⟩,⟨(R u87 Z1212 87),(R Z4585 u42 42),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1947,Z5509,Z1947,Z1947⟩,⟨(R u117 Z2744 117),Z6133,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z651,Z3874,(R (R Z6941 u80 80) u108 108),Z651⟩,⟨(R Z1419 u60 60),(R Z4939 u90 90),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2117 121),Z5626,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2911 u128 128),Z6265,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3218 64),Z6418,(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,Z4317,Z7263,Z913⟩,⟨Z1609,(R Z5118 u43 43),Z1609,Z1609⟩,⟨(R u78 Z2393 78),Z5826,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u78 Z269 78),Z3489,Z6576,(R u78 Z269 78)⟩,⟨Z1104,Z4468,Z7527,Z1104⟩,⟨Z1808,(R (R Z5381 u42 42) u90 90),Z1808,Z1808⟩,⟨Z2634,Z6032,Z2634,Z2634⟩⟩,⟨⟨(R Z518 u43 43),Z3725,(R Z6789 u80 80),(R Z518 u43 43)⟩,⟨(R u57 Z1242 57),(R Z4616 u43 43),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1977,(R Z5543 u42 42),Z1977,Z1977⟩,⟨(R u53 Z2761 53),Z6162,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z705,Z3954,(R Z7027 u108 108),Z705⟩,⟨Z1473,Z4978,Z1473,Z1473⟩,⟨Z2187,(R Z5664 u42 42),Z2187,Z2187⟩,⟨(R u121 Z2934 121),(R Z6302 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3321,Z6460,(R u4 Z152 4)⟩,⟨(R u87 Z961 87),Z4361,(R Z7305 u80 80),(R u87 Z961 87)⟩,⟨(R u64 Z1626 64),(R Z5153 u42 42),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u112 Z2436 112),Z5882,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3546,(R Z6612 u108 108),(R u87 Z327 87)⟩,⟨Z1127,Z4506,Z7640,Z1127⟩,⟨(R u4 Z1838 4),Z5418,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),Z6061,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z554 4),Z3763,(R Z6864 u108 108),(R u4 Z554 4)⟩,⟨Z1341,Z4685,Z1341,Z1341⟩,⟨Z2012,Z5579,Z2012,Z2012⟩,⟨(R u53 Z2808 53),Z6194,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z722,Z4116,Z7143,Z722⟩,⟨Z1505,Z5011,Z1505,Z1505⟩,⟨(R (R (R (R Z2265 u42 42) u43 43) u48 48) u60 60),Z5697,(R (R (R (R Z2265 u42 42) u43 43) u48 48) u60 60),(R (R (R (R Z2265 u42 42) u43 43) u48 48) u60 60)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6326 u80 80),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3376,Z6485,(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),Z4405,(R Z7424 u80 80),(R u68 Z1006 68)⟩,⟨(R u65 Z1698 65),Z5189,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z5962,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3587,Z6664,(R u68 Z372 68)⟩,⟨(R u87 Z1177 87),(R Z4557 u42 42),Z7784,(R u87 Z1177 87)⟩,⟨(R u117 Z1907 117),(R Z5469 u42 42),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6101,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3801,Z6920,(R Z620 u14 14)⟩,⟨Z1379,Z4718,Z1379,Z1379⟩,⟨(R u112 Z2061 112),Z5602,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2866,(R Z6233 u80 80),Z2866,Z2866⟩⟩,⟨⟨(R Z756 u80 80),Z4166,(R Z7190 u80 80),(R Z756 u80 80)⟩,⟨Z1553,Z5046,Z1553,Z1553⟩,⟨Z2330,Z5748,Z2330,Z2330⟩,⟨(R u121 Z3038 121),Z6356,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3093 124),Z6364,(R u1 Z8 1)⟩,⟨(R (R Z781 u14 14) u48 48),Z4182,(R Z7196 u80 80),(R (R Z781 u14 14) u48 48)⟩,⟨Z1560,Z5053,Z1560,Z1560⟩,⟨Z2342,(R (R Z5757 u42 42) u43 43),Z2342,Z2342⟩⟩,⟨⟨(R u68 Z173 68),Z3385,(R Z6513 u108 108),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),Z4420,(R Z7430 u80 80),(R u68 Z1015 68)⟩,⟨Z1718,(R Z5325 u90 90),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5972 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3595,Z6701,(R u1 Z389 1)⟩,⟨Z1182,(R Z4566 u42 42),Z7799,Z1182⟩,⟨(R u117 Z1917 117),(R Z5480 u43 43),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6113,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z627 78),Z3823,Z6925,(R u78 Z627 78)⟩,⟨Z1388,Z4731,Z1388,Z1388⟩,⟨(R u112 Z2070 112),(R Z5609 u42 42),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2882,Z6245,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3158,Z6393,(R u65 Z29 65)⟩,⟨Z864,(R Z4289 u90 90),(R Z7243 u108 108),Z864⟩,⟨Z1591,Z5101,Z1591,Z1591⟩,⟨(R u78 Z2381 78),(R Z5792 u43 43),(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z225,Z3441,(R Z6552 u108 108),Z225⟩,⟨Z1079,Z4446,(R Z7464 u80 80),Z1079⟩,⟨Z1764,(R Z5351 u90 90),Z1764,Z1764⟩,⟨Z2605,Z5998,Z2605,Z2605⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3674,Z6756,(R (R Z462 u14 14) u42 42)⟩,⟨(R u87 Z1218 87),(R Z4592 u43 43),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1957,Z5516,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6141,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3880,Z6972,(R u78 Z687 78)⟩,⟨(R u124 Z1430 124),Z4952,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 Z2126 121),Z5641,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z6278,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3258 u128 128),(R Z6430 u108 108),(R u4 (R u1 Z89 1) 4)⟩,⟨Z926,(R Z4336 u43 43),Z7287,Z926⟩,⟨Z1614,Z5126,Z1614,Z1614⟩,⟨Z2417,Z5837,Z2417,Z2417⟩⟩,⟨⟨Z296,Z3498,(R Z6584 u108 108),Z296⟩,⟨Z1114,(R Z4475 u42 42),Z7542,Z1114⟩,⟨Z1817,(R Z5393 u90 90),Z1817,Z1817⟩,⟨Z2649,(R Z6041 u80 80),Z2649,Z2649⟩⟩,⟨⟨Z531,Z3732,Z6814,Z531⟩,⟨(R u121 Z1279 121),Z4625,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1995,(R Z5554 u43 43),Z1995,Z1995⟩,⟨(R u117 Z2782 117),(R Z6176 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z710,Z4070,(R Z7048 u108 108),Z710⟩,⟨Z1485,Z4989,Z1485,Z1485⟩,⟨Z2233,(R Z5671 u42 42),Z2233,Z2233⟩,⟨(R u121 Z2939 121),(R Z6310 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3337,Z6466,(R u4 Z157 4)⟩,⟨(R u4 Z978 4),Z4369,(R Z7388 u108 108),(R u4 Z978 4)⟩,⟨(R Z1653 u80 80),(R Z5163 u43 43),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2444,Z5906,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z340 4),Z3564,Z6621,(R u4 Z340 4)⟩,⟨(R u87 Z1160 87),(R Z4520 u43 43),(R Z7678 u108 108),(R u87 Z1160 87)⟩,⟨(R u68 Z1860 68),Z5431,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6072,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z563 4),Z3783,Z6905,(R u4 Z563 4)⟩,⟨Z1364,Z4692,Z1364,Z1364⟩,⟨Z2027,Z5587,Z2027,Z2027⟩,⟨(R u117 Z2833 117),Z6205,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z745,Z4134,Z7176,Z745⟩,⟨Z1515,(R Z5020 u42 42),Z1515,Z1515⟩,⟨Z2296,(R Z5709 u42 42),Z2296,Z2296⟩,⟨(R u121 Z2980 121),(R Z6333 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R Z3102 u108 108) 124),Z6369,(R u1 Z15 1)⟩,⟨Z811,(R Z4254 u90 90),(R Z7200 u80 80),Z811⟩,⟨Z1569,(R Z5075 u90 90),Z1569,Z1569⟩,⟨Z2347,(R Z5763 u42 42),Z2347,Z2347⟩⟩,⟨⟨(R u1 Z180 1),Z3412,Z6533,(R u1 Z180 1)⟩,⟨(R u53 Z1041 53),Z4426,(R Z7436 u80 80),(R u53 Z1041 53)⟩,⟨(R Z1738 u42 42),(R (R Z5331 u43 43) u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2560,Z5978,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z415 65),Z3621,Z6719,(R u65 Z415 65)⟩,⟨(R Z1205 u23 23),(R Z4573 u42 42),Z7821,(R Z1205 u23 23)⟩,⟨Z1933,Z5495,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6118,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3833,(R Z6933 u80 80),(R u78 Z632 78)⟩,⟨Z1392,(R Z4911 u42 42),Z1392,Z1392⟩,⟨(R u112 Z2076 112),(R Z5615 u42 42),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2898,Z6253,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3183,Z6404,(R u65 Z33 65)⟩,⟨Z882,(R Z4305 u90 90),Z7251,Z882⟩,⟨Z1595,Z5107,Z1595,Z1595⟩,⟨(R u112 Z2386 112),(R Z5805 u43 43),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z251,Z3471,Z6557,Z251⟩,⟨Z1093,Z4452,(R Z7484 u80 80),Z1093⟩,⟨(R Z1787 u43 43),(R Z5361 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2610,Z6006,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z473 78),Z3683,(R Z6780 u80 80),(R u78 Z473 78)⟩,⟨Z1223,(R Z4601 u43 43),Z1223,Z1223⟩,⟨Z1966,(R Z5522 u42 42),Z1966,Z1966⟩,⟨(R u53 Z2754 53),(R Z6149 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3884,Z6982,(R u78 Z697 78)⟩,⟨Z1447,Z4964,Z1447,Z1447⟩,⟨Z2171,Z5648,Z2171,Z2171⟩,⟨(R u57 Z2927 57),(R Z6293 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3263,Z6449,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z942 u23 23),Z4346,(R Z7296 u80 80),(R Z942 u23 23)⟩,⟨(R u64 Z1619 64),Z5134,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u112 Z2429 112),Z5859,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z306 u23 23),Z3505,Z6594,(R Z306 u23 23)⟩,⟨Z1119,Z4481,Z7574,Z1119⟩,⟨(R u4 Z1827 4),(R Z5406 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,Z6046,Z2663,Z2663⟩⟩,⟨⟨Z541,Z3739,(R Z6834 u108 108),Z541⟩,⟨Z1305,Z4642,Z1305,Z1305⟩,⟨Z2004,Z5560,Z2004,Z2004⟩,⟨(R u117 Z2786 117),Z6182,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z714,(R Z4088 u43 43),(R (R Z7077 u80 80) u108 108),Z714⟩,⟨Z1497,Z4998,Z1497,Z1497⟩,⟨(R Z2237 u108 108),(R Z5678 u43 43),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z2943 121),(R Z6316 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3353,(R Z6476 u108 108),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),Z4378,(R Z7404 u80 80),(R u4 Z986 4)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5171,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2453,(R Z5934 u108 108),Z2453,Z2453⟩⟩,⟨⟨(R u4 Z347 4),Z3574,(R Z6634 u108 108),(R u4 Z347 4)⟩,⟨(R u87 Z1164 87),Z4537,Z7738,(R u87 Z1164 87)⟩,⟨(R u53 Z1874 53),Z5441,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2704,(R Z6081 u108 108),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z580 68),Z3789,Z6909,(R u68 Z580 68)⟩,⟨Z1372,Z4704,Z1372,Z1372⟩,⟨Z2034,Z5592,Z2034,Z2034⟩,⟨(R u117 Z2843 117),(R Z6213 u108 108),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z749,Z4141,Z7180,Z749⟩,⟨Z1530,Z5030,Z1530,Z1530⟩,⟨Z2308,(R Z5716 u42 42),Z2308,Z2308⟩,⟨(R u57 Z3014 57),(R Z6340 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u53 Z3110 53) 57),Z6376,(R u65 Z21 65)⟩,⟨Z833,(R Z4262 u90 90),Z7217,Z833⟩,⟨Z1582,(R Z5084 u90 90),Z1582,Z1582⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z5775 u42 42),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u65 Z202 65),Z3418,Z6538,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z4431 u42 42),(R Z7444 u80 80),(R u117 Z1058 117)⟩,⟨Z1749,(R Z5339 u90 90),Z1749,Z1749⟩,⟨Z2582,Z5985,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z424 65),Z3639,(R Z6726 u108 108),(R u65 Z424 65)⟩,⟨(R u87 Z1209 87),(R Z4582 u42 42),(R Z7844 u108 108),(R u87 Z1209 87)⟩,⟨Z1942,Z5504,Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z6125,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z637,Z3866,(R Z6937 u80 80),Z637⟩,⟨Z1397,Z4919,Z1397,Z1397⟩,⟨(R u57 Z2102 57),(R Z5621 u43 43),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2907 u128 128),Z6260,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3208 u128 128),Z6412,(R u4 (R u1 Z37 1) 4)⟩,⟨Z897,(R Z4310 u90 90),Z7255,Z897⟩,⟨(R u87 Z1599 87),Z5115,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z5813 u43 43),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3477,Z6564,(R u78 Z263 78)⟩,⟨Z1101,Z4462,Z7512,Z1101⟩,⟨Z1796,(R (R Z5376 u42 42) u90 90),Z1796,Z1796⟩,⟨Z2620,Z6021,Z2620,Z2620⟩⟩,⟨⟨Z514,Z3691,(R Z6785 u80 80),Z514⟩,⟨Z1234,(R Z4613 u43 43),Z1234,Z1234⟩,⟨Z1974,Z5530,Z1974,Z1974⟩,⟨(R u53 Z2758 53),Z6154,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3942,Z6999,(R (R u78 Z701 78) u80 80)⟩,⟨Z1470,Z4973,Z1470,Z1470⟩,⟨(R Z2184 u108 108),(R Z5654 u43 43),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u121 Z2931 121),(R Z6298 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R u64 Z3279 64),Z6456,(R u4 Z144 4)⟩,⟨(R u87 Z954 87),Z4354,(R Z7301 u80 80),(R u87 Z954 87)⟩,⟨Z1623,(R (R Z5148 u42 42) u43 43),Z1623,Z1623⟩,⟨(R u112 Z2433 112),Z5871,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3531,Z6606,(R u87 Z321 87)⟩,⟨Z1124,Z4496,Z7633,Z1124⟩,⟨(R u4 Z1834 4),(R Z5413 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6054,Z2670,Z2670⟩⟩,⟨⟨Z546,Z3749,Z6852,Z546⟩,⟨Z1312,Z4674,Z1312,Z1312⟩,⟨Z2009,Z5575,Z2009,Z2009⟩,⟨Z2805,Z6189,Z2805,Z2805⟩⟩,⟨⟨Z718,Z4108,Z7138,Z718⟩,⟨Z1501,(R Z5003 u43 43),Z1501,Z1501⟩,⟨Z2241,Z5686,Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R Z6321 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3372,Z6481,(R u68 Z165 68)⟩,⟨(R u68 Z999 68),Z4398,(R Z7415 u80 80),(R u68 Z999 68)⟩,⟨(R u65 Z1689 65),Z5185,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z5957,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3583,Z6646,(R u68 Z361 68)⟩,⟨(R u87 Z1172 87),(R (R Z4554 u42 42) u43 43),Z7773,(R u87 Z1172 87)⟩,⟨(R u117 Z1900 117),Z5452,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2709 124),Z6088,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z615,Z3797,Z6913,Z615⟩,⟨Z1376,Z4713,Z1376,Z1376⟩,⟨(R Z2056 u48 48),(R Z5598 u42 42),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6224,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z753 u80 80),(R Z4154 u43 43),Z7185,(R Z753 u80 80)⟩,⟨(R u78 Z1542 78),Z5042,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2320,Z5726,Z2320,Z2320⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6350,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u117 Z3136 117) 121),(R Z6384 u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4277 u43 43) u90 90),Z7229,(R u65 Z849 65)⟩,⟨(R u87 Z1587 87),(R Z5092 u42 42),(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u112 Z2377 112),(R Z5782 u42 42),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3425,Z6546,(R u65 Z212 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4436 u43 43),(R Z7454 u80 80),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1760,(R Z5344 u90 90),Z1760,Z1760⟩,⟨Z2599,Z5993,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z431 65),Z3647,(R Z6749 u80 80),(R u65 Z431 65)⟩,⟨(R u87 Z1213 87),(R Z4586 u42 42),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1948,(R Z5511 u42 42),Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z6134,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3875,(R Z6942 u80 80),(R u78 Z683 78)⟩,⟨Z1425,(R Z4940 u90 90),Z1425,Z1425⟩,⟨(R u121 Z2119 121),Z5628,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2916 57),Z6266,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3221 64),Z6421,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z914 u90 90),Z4318,Z7268,(R Z914 u90 90)⟩,⟨(R u64 Z1610 64),Z5119,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u78 Z2394 78),Z5827,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3491,Z6578,(R u78 Z274 78)⟩,⟨Z1105,Z4469,Z7531,Z1105⟩,⟨Z1813,(R (R Z5386 u43 43) u90 90),Z1813,Z1813⟩,⟨Z2635,Z6033,Z2635,Z2635⟩⟩,⟨⟨Z523,Z3726,Z6796,Z523⟩,⟨(R u57 Z1248 57),(R Z4617 u43 43),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1982,(R Z5546 u42 42),Z1982,Z1982⟩,⟨(R u53 Z2762 53),Z6169,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z706,Z3958,Z7031,Z706⟩,⟨Z1474,Z4980,Z1474,Z1474⟩,⟨(R Z2188 u108 108),(R Z5666 u42 42),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z2935 121),(R Z6304 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3323,Z6461,(R u4 Z153 4)⟩,⟨Z967,Z4362,Z7339,Z967⟩,⟨Z1633,(R Z5155 u42 42),Z1633,Z1633⟩,⟨(R u112 Z2437 112),Z5886,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z329,Z3547,Z6613,Z329⟩,⟨Z1128,Z4509,Z7641,Z1128⟩,⟨(R u68 Z1848 68),(R Z5421 u42 42),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u60 60),Z6062,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z555 4),Z3775,Z6892,(R u4 Z555 4)⟩,⟨Z1346,Z4686,Z1346,Z1346⟩,⟨Z2013,Z5580,Z2013,Z2013⟩,⟨(R u53 Z2809 53),Z6196,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z723,Z4118,Z7148,Z723⟩,⟨Z1507,(R (R Z5012 u42 42) u43 43),Z1507,Z1507⟩,⟨(R (R (R Z2266 u42 42) u43 43) u60 60),Z5703,(R (R (R Z2266 u42 42) u43 43) u60 60),(R (R (R Z2266 u42 42) u43 43) u60 60)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6328 u80 80),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3378,Z6493,(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),Z4414,(R Z7425 u80 80),(R u68 Z1008 68)⟩,⟨(R u65 Z1700 65),Z5192,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5965,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3589,(R Z6674 u108 108),(R u68 Z373 68)⟩,⟨(R u87 Z1178 87),(R Z4558 u42 42),(R Z7788 u108 108),(R u87 Z1178 87)⟩,⟨(R u117 Z1909 117),(R Z5471 u42 42),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2724 53),Z6105,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3803,Z6921,(R Z621 u14 14)⟩,⟨Z1381,Z4719,Z1381,Z1381⟩,⟨Z2062,Z5604,Z2062,Z2062⟩,⟨(R u64 Z2868 64),(R Z6234 u80 80),(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z757,Z4168,(R Z7191 u80 80),Z757⟩,⟨Z1554,Z5047,Z1554,Z1554⟩,⟨Z2332,Z5749,Z2332,Z2332⟩,⟨(R u121 Z3039 121),Z6357,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34406 ok34406)
