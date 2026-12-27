import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s31796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8925954076) (lf 999881586956959766) (lf 90117)) (node (lf 127554691580068) (lf 1035947767908483100) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098999269854691524) (lf 138546921832502) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007267) (lf 124805710217254) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793767374980) (lf 138547525812270) (lf 972868784883023904) (lf 7379454317793767374980)) (node (lf 1098977826827436180) (lf 8265060173910305767468) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 8855473095452583051340) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544902529118) (lf 1044959921408114758) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013756563) (lf 1135019265344110668) (lf 8191237165519779430438) (lf 12013756563)) (node (lf 127008023044291) (lf 117655797940270) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074085041039229124) (lf 1035953267077333092) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 7231862344203410636812) (lf 3457327) (lf 3457327))) (node (node (lf 1826967) (lf 94566456066076) (lf 1826967) (lf 1826967)) (node (lf 14027415695) (lf 8486529193584326639668) (lf 14027415695) (lf 14027415695)) (node (lf 1958059) (lf 137998775877654) (lf 1958059) (lf 1958059)) (node (lf 3277151) (lf 8560226076996030562318) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 131948911755269) (lf 999920073622405142) (lf 1335431)) (node (lf 59926403915789) (lf 1080990361923141660) (lf 59926403915789) (lf 59926403915789)) (node (lf 122610110882003) (lf 117656200593466) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 124807857881136) (lf 8121131109) (lf 8121131109))) (node (node (lf 42334217805837) (lf 123154228576310) (lf 14764408864) (lf 42334217805837)) (node (lf 11511308765289616048152) (lf 1008900882584829996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576312652513886294) (lf 8486511197877514797142) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3227913) (lf 1044959923018727518) (lf 3227913) (lf 3227913))) (node (node (lf 14429659287) (lf 119854821228549) (lf 120960238354480) (lf 14429659287)) (node (lf 14564270279) (lf 1135032458745249838) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394278) (lf 1022398488668962828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 120955674787852) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 918833285130780700) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 119852807700534) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 124804904779802) (lf 8389500973) (lf 8389500973)) (node (lf 3309929) (lf 81367887249428) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1613957) (lf 94567060127788) (lf 936833390257504282) (lf 1613957)) (node (lf 11142328842320922066958) (lf 94566456082476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9076798001593970114710) (lf 125352379449402) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 16846127160) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961448974183116652550) (lf 117656804573242) (lf 972891874627551264) (lf 9961448974183116652550)) (node (lf 68723570745373) (lf 981883680853491758) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 1008926171754922074) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 14563877013) (lf 125353252077668) (lf 1044942872669356092) (lf 14563877013)) (node (lf 1663171) (lf 98964100005940) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 137998239006734) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 6124994650483552600078) (lf 3342661) (lf 3342661))) (node (node (lf 125906229502117) (lf 131948911968284) (lf 125906229502117) (lf 125906229502117)) (node (lf 16174948553) (lf 981902372551442486) (lf 16174948553) (lf 16174948553)) (node (lf 8523735143) (lf 124805710135328) (lf 8523735143) (lf 8523735143)) (node (lf 3506547) (lf 81367887446036) (lf 3506547) (lf 3506547)))) (node (node (node (lf 598057) (lf 8925954094) (lf 7969930273233320935450) (lf 598057)) (node (lf 98968060313746) (lf 1080958476085542956) (lf 98968060313746) (lf 98968060313746)) (node (lf 1008925627905540248) (lf 9298122895628379537484) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1007675) (lf 127558583386172) (lf 1007675) (lf 1007675))) (node (node (lf 14026940559) (lf 138546787074055) (lf 936838887815741476) (lf 14026940559)) (node (lf 11953940559313576148996) (lf 117653516009518) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811043) (lf 8486529217773582450784) (lf 811043) (lf 811043)) (node (lf 3326241) (lf 7674539165976971395084) (lf 3326241) (lf 3326241))) (node (node (lf 15944730714125) (lf 9060728952) (lf 999920076843630662) (lf 15944730714125)) (node (lf 121510062301381) (lf 8043744285419708792884) (lf 121510062301381) (lf 121510062301381)) (node (lf 892971) (lf 738671709393289236) (lf 892971) (lf 892971)) (node (lf 3424599) (lf 1044913185855111182) (lf 3424599) (lf 3424599))) (node (node (lf 126455112851590) (lf 1008918473160097820) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698602707) (lf 123153356161078) (lf 14698602707) (lf 14698602707)) (node (lf 16175177937) (lf 124809065988128) (lf 16175177937) (lf 16175177937)) (node (lf 3539325) (lf 7674539171474529533974) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 112159112134684) (lf 882787994900594710) (lf 548871)) (node (lf 3959808043) (lf 119855223881756) (lf 3959808043) (lf 3959808043)) (node (lf 1098999269451923604) (lf 1026932871938015290) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023651) (lf 1022424878693253158) (lf 2023651) (lf 2023651))) (node (node (lf 1812062219) (lf 1026919680013271092) (lf 3758489632) (lf 1812062219)) (node (lf 31339772698647) (lf 8043744281021662281772) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 1080976068808933452) (lf 14832853197) (lf 14832853197)) (node (lf 16913400032) (lf 138003474939984) (lf 16913400032) (lf 16913400032))) (node (node (lf 83417800140907063963435012) (lf 1008923973335646294) (lf 4026990640) (lf 83417800140907063963435012)) (node (lf 4899528773) (lf 1026940568519524398) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1135032458879664228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260721) (lf 76969840869388) (lf 3260721) (lf 3260721))) (node (node (lf 53328528777233) (lf 112155286683676) (lf 53328528777233) (lf 53328528777233)) (node (lf 16040845521) (lf 8855473082258443518004) (lf 16040845521) (lf 16040845521)) (node (lf 2056363) (lf 124804636573718) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 675621311724306452) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 8053293063) (lf 84666422132762) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 131949449314332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881943) (lf 1080983764853276730) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 15235514416) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000834017453136398098436) (lf 131950321729590) (lf 108856349261856) (lf 81000834017453136398098436)) (node (lf 11585104750433446215706) (lf 1026915281496997932) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101321435) (lf 1026938371241181270) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 639588116927201292) (lf 3195149) (lf 3195149))) (node (node (lf 1677910037) (lf 1135026961187028997) (lf 999917870841004080) (lf 1677910037)) (node (lf 15638012101) (lf 126452293746734) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243941) (lf 124803965386764) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178813) (lf 8560172032700990390284) (lf 3178813) (lf 3178813))) (node (node (lf 1351717) (lf 1035926877187244060) (lf 1351717) (lf 1351717)) (node (lf 62128917192777) (lf 131948912001078) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 124804905009178) (lf 16175177933) (lf 16175177933)) (node (lf 3539307) (lf 120956211429396) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 1026915281966759980) (lf 84666422329370) (lf 319495)) (node (lf 62125695688721) (lf 8264952087519248678956) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526426882073) (lf 126451891093562) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 124807723647036) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 125353251864634) (lf 120960775290912) (lf 1187857)) (node (lf 5570601027) (lf 98964099989550) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212121) (lf 9298185953719744233562) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 8191020978444014092300) (lf 3162391) (lf 3162391))) (node (node (lf 50029725442067) (lf 126451891093511) (lf 999913472794427452) (lf 50029725442067)) (node (lf 14698504331) (lf 963869282075623476) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404841) (lf 1022424877082640398) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 8191029986742780477454) (lf 3342663) (lf 3342663))) (node (node (lf 8412526040113556504708) (lf 112155286781980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 132505178579145) (lf 117655797940278) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974511) (lf 16844718112) (lf 1974511) (lf 1974511)) (node (lf 3408249) (lf 972858889278554132) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384583) (lf 119855693643822) (lf 999920073890840602) (lf 1384583)) (node (lf 33538930286613) (lf 918828887084318764) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844703002698) (lf 8855419052257054507084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 1022435875822960708) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 8456192007) (lf 990906278237306916) (lf 1543675923)) (node (lf 15369543875) (lf 126450682773550) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 1026943868799320160) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 8559982881516640485388) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477269) (lf 810742494416699420) (lf 999920078051590232) (lf 33537319477269)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 81370504724500) (lf 811083) (lf 811083)) (node (lf 3227993) (lf 78069352497166) (lf 3227993) (lf 3227993))) (node (node (lf 3288670247) (lf 112158239719452) (lf 3288670247) (lf 3288670247)) (node (lf 14698569875) (lf 125352379449398) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 124809468690464) (lf 958563) (lf 958563)) (node (lf 3441023) (lf 82467130441750) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 123151744991237) (lf 120956345876502) (lf 286739)) (node (lf 11611234443) (lf 123153356161052) (lf 11611234443) (lf 11611234443)) (node (lf 48934106587159) (lf 1135019264605519930) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 124809335062566) (lf 2056403) (lf 2056403))) (node (node (lf 11476770955) (lf 98964972961844) (lf 118753161773088) (lf 11476770955)) (node (lf 31339772813353) (lf 9298122878036193493036) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1135019264740130892) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 1130531063778312272) (lf 3260675) (lf 3260675))) (node (node (lf 12147925139) (lf 1080981567239487574) (lf 114354578489392) (lf 12147925139)) (node (lf 5436416069) (lf 119855223881774) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1135033558257041510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 999876089398820876) (lf 3522869) (lf 3522869))) (node (node (lf 1297089471455658000) (lf 125351036829724) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14966907023) (lf 1080962874669400116) (lf 14966907023) (lf 14966907023)) (node (lf 7584194661) (lf 1022431474689376278) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 693635710502256660) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 138547525812252) (lf 999883785980084250) (lf 1089541)) (node (lf 129753983303844) (lf 8456699932) (lf 129753983303844) (lf 129753983303844)) (node (lf 118211661586583) (lf 1026943867054456890) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007269) (lf 127558583386160) (lf 2007269) (lf 2007269))) (node (node (lf 112711552868493) (lf 138547391594550) (lf 122052099407904) (lf 112711552868493)) (node (lf 33539064504349) (lf 1080958476622889004) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070935) (lf 1135024762164019286) (lf 14967070935) (lf 14967070935)) (node (lf 3162383) (lf 8559928838321111941132) (lf 3162383) (lf 3162383))) (node (node (lf 2214797333) (lf 1080987064797626464) (lf 118753161871416) (lf 2214797333)) (node (lf 1663051) (lf 138546787581998) (lf 1663051) (lf 1663051)) (node (lf 62129454243913) (lf 137998105018380) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309885) (lf 999920072951316492) (lf 3309885) (lf 3309885))) (node (node (lf 88255274414891845003001860) (lf 98964502642716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12396716465226405969936) (lf 963882476215304246) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 1022431474957811738) (lf 15906676909) (lf 15906676909)) (node (lf 3441009) (lf 7231862348601457147924) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1368199) (lf 94566053412871) (lf 936833390257602586) (lf 1368199)) (node (lf 11216124826914660876304) (lf 810742499382820908) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691900403601495359512) (lf 1135039055815114810) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 124808529051708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5435957263) (lf 131948912001029) (lf 1044957166320730144) (lf 5435957263)) (node (lf 13624713411) (lf 117653515976750) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 9298194960918998990938) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 6124994649384040972300) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707979) (lf 131950321844336) (lf 122060555403324) (lf 50031738707979)) (node (lf 44535388872717) (lf 1035926877187293236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 124809334865934) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457357) (lf 78068547059726) (lf 3457357) (lf 3457357))) (node (node (lf 56628540153895) (lf 125351036928028) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839151171) (lf 1035947767908483126) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510992464) (lf 15234203680) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384581) (lf 131950321729582) (lf 90163980304416) (lf 1384581)) (node (lf 93091568025198314593337364) (lf 1026915279751823404) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 8412724216084984234060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347516) (lf 1130525565414785092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5570256915) (lf 981896874993221639) (lf 936839987327270950) (lf 5570256915)) (node (lf 1630279) (lf 8456192046) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1080987063925211232) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 76969840738316) (lf 3227943) (lf 3227943))) (node (node (lf 10478020867438799962124) (lf 963864884028997660) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8707854109071898132676) (lf 8855419039062914973748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 1022425976996937748) (lf 1958125) (lf 1958125)) (node (lf 3359067) (lf 936826793187835918) (lf 3359067) (lf 3359067))) (node (node (lf 3825541157) (lf 1008923970718318620) (lf 3825541157) (lf 3825541157)) (node (lf 14832787605) (lf 126451891093558) (lf 14832787605) (lf 14832787605)) (node (lf 974931) (lf 124805576065060) (lf 974931) (lf 974931)) (node (lf 9060139013) (lf 972859988789952534) (lf 9060139013) (lf 9060139013))))) (node (node (node (node (lf 1204357) (lf 125351036682247) (lf 8191246163922941165590) (lf 1204357)) (node (lf 33538393350181) (lf 1080989262411497500) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834326425623) (lf 1035945568885194810) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 6644269104) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 117656670355510) (lf 4026990624) (lf 13624369291)) (node (lf 66524279136281) (lf 981879284820557868) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332690034775) (lf 981902374564741206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 1044959922616074328) (lf 3547567) (lf 3547567))) (node (node (lf 10256632912558071889926) (lf 117656804851798) (lf 127550328635440) (lf 10256632912558071889926)) (node (lf 7047094345) (lf 123153356161070) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 131949852033136) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 999876089398886412) (lf 3277113) (lf 3277113))) (node (node (lf 87650737709102135901454371) (lf 138546786975772) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1071971074081079438) (lf 98964503199796) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8389501029) (lf 138003474464790) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 738671705165398036) (lf 3408231) (lf 3408231)))) (node (node (node (lf 565253) (lf 9060728860) (lf 7674593216869081333786) (lf 565253)) (node (lf 129753983254668) (lf 981879282806931500) (lf 129753983254668) (lf 129753983254668)) (node (lf 8191327264458147414166) (lf 1135030259721961530) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 124808529051704) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891447050372) (lf 112155286781957) (lf 972885277557686304) (lf 918828891447050372)) (node (lf 68723570860061) (lf 94566456688684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 8486511200076538052698) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 5972959257) (lf 125352379449349) (lf 120960775290936) (lf 5972959257)) (node (lf 1679563) (lf 981883680853508148) (lf 1679563) (lf 1679563)) (node (lf 62129454227497) (lf 124809334849548) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178821) (lf 7969660050658608447502) (lf 3178821) (lf 3178821))) (node (node (lf 125906229436579) (lf 119852807667740) (lf 125906229436579) (lf 125906229436579)) (node (lf 15101206733) (lf 1080976068271767606) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 138003474497562) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 990883187419037716) (lf 3359091) (lf 3359091)))) (node (node (node (lf 204807) (lf 94566926499884) (lf 1044919782925107226) (lf 204807)) (node (lf 3959873587) (lf 981879282806997036) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 138546921832506) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543862660726840) (lf 15235514428) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3288604689) (lf 8053538821) (lf 1044925280483147812) (lf 3288604689)) (node (lf 55530505150531) (lf 8053506094) (lf 55530505150531) (lf 55530505150531)) (node (lf 1013431976714764496) (lf 1080983765792981082) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178785) (lf 693631310576697356) (lf 3178785) (lf 3178785))) (node (node (lf 119857170497674) (lf 138547391594616) (lf 7969930296323065118788) (lf 119857170497674)) (node (lf 12249124496039062568972) (lf 98964502691892) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1080992018976014504) (lf 1022401787740766228) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260753) (lf 936826793187606542) (lf 3260753) (lf 3260753))) (node (node (lf 88859811084653856798556166) (lf 138546787074076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761491) (lf 119855223881782) (lf 1761491) (lf 1761491)) (node (lf 16175194345) (lf 124807857881120) (lf 16175194345) (lf 16175194345)) (node (lf 3416479) (lf 999920073488187412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 8926461998) (lf 91263223513120) (lf 1646737)) (node (lf 134702322458773) (lf 1135001672419328044) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733373595) (lf 1008918475173527628) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529118) (lf 1022435875957178438) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 1080976068271767559) (lf 936839987327369254) (lf 14161191059)) (node (lf 14430052551) (lf 112158642372654) (lf 14430052551) (lf 14430052551)) (node (lf 134705812644037) (lf 123153759010912) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440941) (lf 120955674558476) (lf 3440941) (lf 3440941))) (node (node (lf 14966546583) (lf 1035922479140667420) (lf 14966546583) (lf 14966546583)) (node (lf 8707854107422429315212) (lf 8855446060660679245876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 124809334915092) (lf 1941675) (lf 1941675)) (node (lf 3490139) (lf 8191237152325639897102) (lf 3490139) (lf 3490139))) (node (node (lf 7046897705) (lf 1135024762163740700) (lf 7046897705) (lf 7046897705)) (node (lf 16443449541) (lf 1135039055815114806) (lf 16443449541) (lf 16443449541)) (node (lf 679987) (lf 1022431475628900388) (lf 679987) (lf 679987)) (node (lf 3624108037) (lf 738672806287671318) (lf 3624108037) (lf 3624108037)))))) (node (node (node (node (node (lf 90119) (lf 3892543495) (lf 82467399073814) (lf 90119)) (node (lf 1400875) (lf 1080983764853276700) (lf 1400875) (lf 1400875)) (node (lf 990910679371776148) (lf 963882476215304250) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007251) (lf 124805710282790) (lf 2007251) (lf 2007251))) (node (node (lf 1138699) (lf 8926511150) (lf 120957419438112) (lf 1138699)) (node (lf 1098977826827436180) (lf 8855355984270085161004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 1035940072535146572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072817) (lf 1022435876628267088) (lf 2072817) (lf 2072817))) (node (node (lf 14161240211) (lf 112158642372613) (lf 8191291208715307974694) (lf 14161240211)) (node (lf 15503909063) (lf 1135024762163740718) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229092) (lf 1080989262948466788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 7674584201973245181964) (lf 3522863) (lf 3522863))) (node (node (lf 1826959) (lf 98959536537628) (lf 1826959) (lf 1826959)) (node (lf 14966988999) (lf 8855464075059188760628) (lf 14966988999) (lf 14966988999)) (node (lf 1859787) (lf 1022408384944848918) (lf 1859787) (lf 1859787)) (node (lf 3318163) (lf 990910674807488526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 131950321729564) (lf 8560289131788860375062) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 126451891093532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441748167) (lf 1008926169741606970) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131061) (lf 124808529051696) (lf 8121131061) (lf 8121131061))) (node (node (lf 80999653353768227677749252) (lf 125353251864630) (lf 122052099375136) (lf 80999653353768227677749252)) (node (lf 33539064422427) (lf 9298167914032467279916) (lf 33539064422427) (lf 33539064422427)) (node (lf 1576329145255452758) (lf 8855446079352376918102) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3260681) (lf 639588115048153100) (lf 3260681) (lf 3260681))) (node (node (lf 14429642899) (lf 119855693889626) (lf 999913472794427440) (lf 14429642899)) (node (lf 15638012103) (lf 125352782102574) (lf 15638012103) (lf 15638012103)) (node (lf 8781695141208057757862) (lf 1022401787203895308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 999876089398919180) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 981883680853491740) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 123151745237046) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 1022407285701640218) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 882786895388737556) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1105927) (lf 94566925942828) (lf 972862187813339162) (lf 1105927)) (node (lf 26941189365777) (lf 810742494819418156) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777753) (lf 1135032458745249850) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 138003608223800) (lf 8523800663) (lf 8523800663))) (node (node (lf 1215997189231337478) (lf 119855827861562) (lf 120960238354464) (lf 1215997189231337478)) (node (lf 11658900734476825231388) (lf 1008905279020367918) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1585320401457315920) (lf 8486529214475047567450) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 7674512144379207122956) (lf 3277077) (lf 3277077))) (node (node (lf 118757524684948) (lf 125352782102535) (lf 1044943972181000252) (lf 118757524684948)) (node (lf 1794251) (lf 1135006070465806388) (lf 1794251) (lf 1794251)) (node (lf 108807751488355205353373736) (lf 124804099604494) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162439) (lf 675618013457858574) (lf 3162439) (lf 3162439))) (node (node (lf 6641602578041397330052) (lf 8053506076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16175079633) (lf 1008923970718318646) (lf 16175079633) (lf 16175079633)) (node (lf 7449927727) (lf 137999849668640) (lf 7449927727) (lf 7449927727)) (node (lf 3539315) (lf 972858889278521364) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760605869320014184452) (lf 117656670355502) (lf 990906277566218266) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 94566053494828) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 963882478899740748) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 1022425980218163268) (lf 2072827) (lf 2072827))) (node (node (lf 14026940557) (lf 138547525812282) (lf 120957285400612) (lf 14026940557)) (node (lf 11953940561512599404548) (lf 119852807700526) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876195) (lf 8855464099248444571744) (lf 1876195) (lf 1876195)) (node (lf 3424547) (lf 7969687071156861091852) (lf 3424547) (lf 3424547))) (node (node (lf 33537051025429) (lf 138547391611004) (lf 990910679236673616) (lf 33537051025429)) (node (lf 130306155323589) (lf 8265105214304626065460) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 1022407285298987028) (lf 909411) (lf 909411)) (node (lf 3490135) (lf 738668408241160206) (lf 3490135) (lf 3490135))) (node (node (lf 126455045701766) (lf 1026932871938015260) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430134467) (lf 1135030259721961526) (lf 14430134467) (lf 14430134467)) (node (lf 16175145169) (lf 138003205521440) (lf 16175145169) (lf 16175145169)) (node (lf 3359103) (lf 7969687076654419230742) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 112155286536199) (lf 891795194289553430) (lf 155659)) (node (lf 3959775267) (lf 1026943867054456860) (lf 3959775267) (lf 3959775267)) (node (lf 1098999269854576788) (lf 1035940071326974010) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023635) (lf 1022425978204897318) (lf 2023635) (lf 2023635))) (node (node (lf 5033287691) (lf 1080962874132037637) (lf 4026925088) (lf 5033287691)) (node (lf 11437512781245968695334) (lf 8265105209906579554348) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980353243) (lf 1080976069211586636) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 1022439175163199568) (lf 3162371) (lf 3162371))) (node (node (lf 10182728842672787832836) (lf 1026938371710943318) (lf 127550328602672) (lf 10182728842672787832836)) (node (lf 5436416071) (lf 1080983764853276718) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1080990362460094566) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 936825693676109836) (lf 3309873) (lf 3309873))) (node (node (lf 1297054836503805968) (lf 117653515911196) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14966988943) (lf 1035926878395613236) (lf 14966988943) (lf 14966988943)) (node (lf 1663147) (lf 137998776107030) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 675621311992741908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 9060679708) (lf 936833390257373210) (lf 1597587)) (node (lf 95119232770189) (lf 1135039055815114780) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 119854821228602) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 16846127152) (lf 16980549861) (lf 16980549861))) (node (node (lf 95117487743115) (lf 131948911968263) (lf 114354578489376) (lf 95117487743115)) (node (lf 94905178115550791936065562) (lf 8855473077860397006892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321431) (lf 8855473100950141190230) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 7674485122781442850828) (lf 3244301) (lf 3244301))) (node (node (lf 2214797335) (lf 119855223881733) (lf 122060555403312) (lf 2214797335)) (node (lf 14564335817) (lf 131949449314350) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755045) (lf 124803965452300) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195197) (lf 990906276626694156) (lf 3195197) (lf 3195197))) (node (node (lf 55528894341157) (lf 1080962874132037660) (lf 55528894341157) (lf 55528894341157)) (node (lf 62128917192721) (lf 8053538870) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 137999044542490) (lf 16175177901) (lf 16175177901)) (node (lf 3285391) (lf 999880487445200916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 1026915279751708679) (lf 936833390257569818) (lf 581639)) (node (lf 11215841098488869093392) (lf 8855247897879028072492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 1135033558256894010) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 124807857881148) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973581) (lf 125353386082362) (lf 1044953867785797664) (lf 1140973581)) (node (lf 5033746499) (lf 1135006070465789998) (lf 5033746499) (lf 5033746499)) (node (lf 15101321437) (lf 1026940570264436826) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442059) (lf 126452293746693) (lf 1044949469739221052) (lf 50029725442059)) (node (lf 1679437) (lf 981883680853540916) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1022425976594284558) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 7674539167076483022862) (lf 3375437) (lf 3375437))) (node (node (lf 8412526040113757855876) (lf 117653516009500) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8855446076609772716176) (lf 1135024762163740726) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1958119) (lf 15234170912) (lf 1958119) (lf 1958119)) (node (lf 3424633) (lf 120956211658772) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646727) (lf 119852807602183) (lf 1044956070164627482) (lf 1646727)) (node (lf 31339638464533) (lf 963864884029112364) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002650) (lf 981896877006602316) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 1130522266879852612) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812111379) (lf 9060728890) (lf 999920074561929252) (lf 1812111379)) (node (lf 13758963909) (lf 131948912001070) (lf 13758963909) (lf 13758963909)) (node (lf 1876069) (lf 8855473106447699329120) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 747674506507845644) (lf 3309861) (lf 3309861))) (node (node (lf 33537319477261) (lf 94561624227868) (lf 33537319477261) (lf 33537319477261)) (node (lf 130306155323533) (lf 963869284760207412) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 124804502355988) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 936826793187737614) (lf 3277145) (lf 3277145))) (node (node (lf 3825541159) (lf 1135019264605519900) (lf 3825541159) (lf 3825541159)) (node (lf 14832836819) (lf 1135032458745249846) (lf 14832836819) (lf 14832836819)) (node (lf 958547) (lf 138003608223776) (lf 958547) (lf 958547)) (node (lf 3473791) (lf 82467398877206) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 123151744991239) (lf 999881586957058070) (lf 548883)) (node (lf 94569476931722) (lf 1135030259721961500) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 112158642372666) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 138003474595878) (lf 2056371) (lf 2056371))) (node (node (lf 13624254603) (lf 98964973010996) (lf 14764343328) (lf 13624254603)) (node (lf 31339772813337) (lf 963864886713696300) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353229) (lf 8265123247394833252438) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 124809335472216) (lf 3293443) (lf 3293443))) (node (node (lf 12147957909) (lf 1080981565829988359) (lf 118753161871408) (lf 12147957909)) (node (lf 5973286981) (lf 1026943867054456878) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 126452293894246) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424567) (lf 76969840934924) (lf 3424567) (lf 3424567))) (node (node (lf 1297089471455625232) (lf 126450682675228) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16040648847) (lf 9298239976024551850036) (lf 16040648847) (lf 16040648847)) (node (lf 8389533805) (lf 1130517865746268182) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 7674539170375017906196) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106501) (lf 8455946245) (lf 1044919782924877850) (lf 106501)) (node (lf 1062944631225090188) (lf 138546921832476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122609976533143) (lf 1035951066443415610) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 15234203704) (lf 16443547829) (lf 16443547829))) (node (node (lf 774698310208405636) (lf 138547525812278) (lf 127550328635424) (lf 774698310208405636)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070935) (lf 117656200872022) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 3825410069) (lf 1135030259721961479) (lf 14764441656) (lf 3825410069)) (node (lf 5167996995) (lf 8456699950) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755017) (lf 1022424876948422668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 1044956069225103372) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608580) (lf 3892756508) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12396716473473078755344) (lf 981896874993221686) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16980484301) (lf 1130517866014703642) (lf 16980484301) (lf 16980484301)) (node (lf 3457393) (lf 990882087907393556) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1630343) (lf 94567060668460) (lf 972862187813437466) (lf 1630343)) (node (lf 1466419) (lf 94561892745260) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 131949851967546) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 138002668585020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731789) (lf 131950321729594) (lf 90163711967268) (lf 2214731789)) (node (lf 14161600707) (lf 119852807667758) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 1035947769519194202) (lf 15101305049) (lf 15101305049)) (node (lf 3326231) (lf 675616913946230796) (lf 3326231) (lf 3326231))) (node (node (lf 10404368996933625331722) (lf 131949851967495) (lf 127558113624124) (lf 10404368996933625331722)) (node (lf 12249124497688531386436) (lf 1080962874132086836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8855486620552901755048) (lf 138003474399246) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 78069083930638) (lf 3490125) (lf 3490125))) (node (node (lf 30239724199971) (lf 126450682773532) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107586627) (lf 1080983764853276726) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992432) (lf 16844816416) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3219847) (lf 7969930269934786052116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646725) (lf 131948911902727) (lf 882795691481792544) (lf 1646725)) (node (lf 93091568007182266614972436) (lf 1035922479140782124) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610379350171) (lf 8855446073854818779212) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980549853) (lf 1044959921273897028) (lf 16980549853) (lf 16980549853))) (node (node (lf 10134659219) (lf 1026932874152804428) (lf 1044926379994775590) (lf 10134659219)) (node (lf 12027664485213765386246) (lf 963882476215304238) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076771388835266596) (lf 9298240000213807661152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 882782497342226444) (lf 3309863) (lf 3309863))) (node (node (lf 10478020865789331144716) (lf 981879282806915100) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8117504253868195217548) (lf 981883682867068980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941731) (lf 1022431474555158548) (lf 1941731) (lf 1941731)) (node (lf 3391835) (lf 972855590743670798) (lf 3391835) (lf 3391835))) (node (node (lf 7046766629) (lf 1026938369496236060) (lf 7046766629) (lf 7046766629)) (node (lf 14832836805) (lf 1135033558256894006) (lf 14832836805) (lf 14832836805)) (node (lf 974899) (lf 124805576097828) (lf 974899) (lf 974899)) (node (lf 119855693643783) (lf 120956345647126) (lf 119855693643783) (lf 119855693643783))))) (node (node (node (node (lf 1335429) (lf 125353386082332) (lf 8191291199919214952470) (lf 1335429)) (node (lf 26941055082509) (lf 125352379449372) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 1080981565829988410) (lf 52232641372183) (lf 52232641372183)) (node (lf 9224480056518695862450) (lf 15234203696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7453250302387237781643) (lf 119852807667717) (lf 107756703383584) (lf 7453250302387237781643)) (node (lf 66524279119913) (lf 9298140892434703007788) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825498701915) (lf 9298140915524447191126) (lf 69825498701915) (lf 69825498701915)) (node (lf 3383707) (lf 124809469722718) (lf 3383707) (lf 3383707))) (node (node (lf 10256777027746147745798) (lf 117656804900950) (lf 936856480001851440) (lf 10256777027746147745798)) (node (lf 7047159881) (lf 1135030259721961518) (lf 7047159881) (lf 7047159881)) (node (lf 131407143297191) (lf 1135039055949430896) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309881) (lf 882782497342455820) (lf 3309881) (lf 3309881))) (node (node (lf 11208532131) (lf 8456093724) (lf 11208532131) (lf 11208532131)) (node (lf 1071978771065159822) (lf 1135006070600597556) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693645) (lf 1022439171270885398) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 747678904554356756) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1155205) (lf 94566925844524) (lf 7969741122048971030554) (lf 1155205)) (node (lf 26941189349391) (lf 1008900880973807660) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798002144061571222) (lf 123153758814266) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 138002668585016) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891648401540) (lf 112159112134714) (lf 1044942872669356064) (lf 918828891648401540)) (node (lf 33538661785629) (lf 1135001672554086444) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690018385) (lf 8855446081551400173658) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 666609713886167052) (lf 3326223) (lf 3326223))) (node (node (lf 5973155865) (lf 125353252028516) (lf 122060555403320) (lf 5973155865)) (node (lf 13758980291) (lf 1008905279020384308) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1044959917515800588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 990873291411587086) (lf 3195205) (lf 3195205))) (node (node (lf 99517413531813) (lf 123151745204252) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948557) (lf 112158239719478) (lf 16174948557) (lf 16174948557)) (node (lf 7584211047) (lf 1130525562596212762) (lf 7584211047) (lf 7584211047)) (node (lf 3391859) (lf 81367887380500) (lf 3391859) (lf 3391859)))) (node (node (node (lf 204817) (lf 94567060717612) (lf 7674728324857902694426) (lf 204817)) (node (lf 3691405347) (lf 1008900880973873196) (lf 3691405347) (lf 3691405347)) (node (lf 14564384921) (lf 8043744298613848326220) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 16846127164) (lf 1024123) (lf 1024123))) (node (node (lf 5436088337) (lf 9060679738) (lf 90163980468260) (lf 5436088337)) (node (lf 55530505183301) (lf 138546787041326) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 1135026961187274842) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 693631311650439180) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 8456699909) (lf 8560226106682844512324) (lf 18143888236565)) (node (lf 12249124497688531337228) (lf 7896125296833490157620) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909421) (lf 81370504495124) (lf 909421) (lf 909421)) (node (lf 3293521) (lf 972855590743441422) (lf 3293521) (lf 3293521))) (node (node (lf 88859811120682653817520134) (lf 8456192028) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1794259) (lf 1026943867054456886) (lf 1794259) (lf 1794259)) (node (lf 16175194321) (lf 124808529051680) (lf 16175194321) (lf 16175194321)) (node (lf 3441021) (lf 8560289130689348747284) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384601) (lf 138546786975749) (lf 91263491948576) (lf 1384601)) (node (lf 99517749035156) (lf 94566456180780) (lf 99517749035156) (lf 99517749035156)) (node (lf 9224371956933029675210) (lf 8486529206778466173004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884832141422) (lf 124809335324742) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403111059) (lf 112158239719429) (lf 972868784883204134) (lf 10403111059)) (node (lf 127008023060679) (lf 981902372551442478) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 1135030259856408672) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 999876089398689804) (lf 3457325) (lf 3457325))) (node (node (lf 1269903) (lf 1080958476085461020) (lf 1269903) (lf 1269903)) (node (lf 8707854109071898083468) (lf 1008905280631341108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958115) (lf 1130525562193559572) (lf 1958115) (lf 1958115)) (node (lf 3539291) (lf 990900779202691086) (lf 3539291) (lf 3539291))) (node (node (lf 11342766245) (lf 117656200593436) (lf 11342766245) (lf 11342766245)) (node (lf 14564237461) (lf 131949851967542) (lf 14564237461) (lf 14564237461)) (node (lf 111830139851395718072385586) (lf 1022435873675477028) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3624108039) (lf 8191093041535610290198) (lf 3624108039) (lf 3624108039)))))) (node (node (node (node (node (lf 155655) (lf 9060171804) (lf 972859988790149142) (lf 155655)) (node (lf 3154485291) (lf 119854821228572) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269854691476) (lf 981896874993221690) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007219) (lf 124805710315558) (lf 2007219) (lf 2007219))) (node (node (lf 1006739467) (lf 9060728878) (lf 999890383049900064) (lf 1006739467)) (node (lf 134152566636692) (lf 918828890037256236) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305051) (lf 9298194953222417596492) (lf 15101305051) (lf 15101305051)) (node (lf 2072801) (lf 1130522267685158992) (lf 2072801) (lf 2072801))) (node (node (lf 7748434236364146507923) (lf 112158642372615) (lf 8560226090190170095654) (lf 7748434236364146507923)) (node (lf 8486466154191170060422) (lf 117656200593454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8707908163813707907236) (lf 1080989263351119972) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211569) (lf 747674507984289804) (lf 3211569) (lf 3211569))) (node (node (lf 122056126677134) (lf 3624255516) (lf 122056126677134) (lf 122056126677134)) (node (lf 16040730823) (lf 1026919679140855860) (lf 16040730823) (lf 16040730823)) (node (lf 1859755) (lf 124804636475414) (lf 1859755) (lf 1859755)) (node (lf 3375457) (lf 999920073085534222) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 131948911755271) (lf 84665616826394) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 1135033558256893980) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122610110881991) (lf 1026940568519524410) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 138002668585008) (lf 8389566565) (lf 8389566565))) (node (node (lf 81000833945388945089052676) (lf 126450682740741) (lf 127550328602656) (lf 81000833945388945089052676)) (node (lf 11585104750433446281258) (lf 1008900882987483180) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025195735) (lf 9298167937122211463254) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293449) (lf 6051171644292049518604) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 119854821228551) (lf 1044949469739221040) (lf 963853893275631750)) (node (lf 14027399365) (lf 1080990361923141678) (lf 14027399365) (lf 14027399365)) (node (lf 9076870067985174806694) (lf 124803965255692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 1044912086343712780) (lf 3506491) (lf 3506491))) (node (node (lf 12013887651) (lf 1008905279020367900) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 125351036928054) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 124804904910874) (lf 16175177957) (lf 16175177957)) (node (lf 3391851) (lf 936830091722489876) (lf 3391851) (lf 3391851)))) (node (node (node (lf 122887) (lf 94567060160556) (lf 120956614213658) (lf 122887)) (node (lf 62125695688749) (lf 7896017206044386557996) (lf 62125695688749) (lf 62125695688749)) (node (lf 53332287348809) (lf 125352782102586) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800631) (lf 127558583386168) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187983) (lf 123151745236999) (lf 999913472794427424) (lf 1187983)) (node (lf 1597507) (lf 1035926877187244078) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 8855464095949909688410) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 7969660049559096819724) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 125353386295396) (lf 972891874627551292) (lf 1269787)) (node (lf 1663115) (lf 98964502659124) (lf 1663115) (lf 1663115)) (node (lf 132506789404901) (lf 124804099702798) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211591) (lf 7305586271203111387150) (lf 3211591) (lf 3211591))) (node (node (lf 8412490009117514285188) (lf 138546787041308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15101206673) (lf 1026938369496236086) (lf 15101206673) (lf 15101206673)) (node (lf 8523735087) (lf 6644170784) (lf 8523735087) (lf 8523735087)) (node (lf 3252619) (lf 882786895388966932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187975) (lf 117656804573230) (lf 990910675612794906) (lf 1187975)) (node (lf 33538930286643) (lf 1135001672419295276) (lf 33538930286643) (lf 33538930286643)) (node (lf 52232909905947) (lf 8265123241897275113548) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056411) (lf 1022431477776384068) (lf 2056411) (lf 2056411))) (node (node (lf 114358941237388) (lf 8456192005) (lf 7674728330355460833316) (lf 114358941237388)) (node (lf 13758931139) (lf 123151745237038) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1026943868396666976) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 990876589812301836) (lf 3195173) (lf 3195173))) (node (node (lf 33537051025421) (lf 138547525828732) (lf 8560262142076933308496) (lf 33537051025421)) (node (lf 114912724033677) (lf 8855401024664405458996) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 124804502257684) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 747675607495917582) (lf 3178841) (lf 3178841))) (node (node (lf 1384489) (lf 1035940071326973980) (lf 1384489) (lf 1384489)) (node (lf 14430134419) (lf 123153758814262) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587536) (lf 15235514400) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3383707) (lf 990876590483390486) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 117653515763717) (lf 936831191234347030) (lf 286731)) (node (lf 3959775243) (lf 1035951066443415580) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 1080976068271767610) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 9597722763) (lf 1080962875541815348) (lf 107756703318048) (lf 9597722763)) (node (lf 11437512781245968695318) (lf 8855401020266358947884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766861) (lf 1135019264605880396) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 1130525566220091472) (lf 3195139) (lf 3195139))) (node (node (lf 10182836929063844724740) (lf 1026938371845161046) (lf 107756703416368) (lf 10182836929063844724740)) (node (lf 5973286983) (lf 119854821228590) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 9298240003512342544486) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326257) (lf 972854491231944716) (lf 3326257) (lf 3326257))) (node (node (lf 10625756950164750401552) (lf 119852807602204) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 16040730767) (lf 9298194940028278063156) (lf 16040730767) (lf 16040730767)) (node (lf 9224444023323630321834) (lf 1022424877619511318) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 7231799298206673846292) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 138546786828293) (lf 972862187813208090) (lf 1597603)) (node (lf 130303739076749) (lf 131949851967516) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 1135026961187029050) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 124809468690480) (lf 2072821) (lf 2072821))) (node (node (lf 112709673787531) (lf 131950455947318) (lf 118753161871392) (lf 112709673787531)) (node (lf 11585104749883086422042) (lf 1035922480349102124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321431) (lf 1080981566367072342) (lf 15101321431) (lf 15101321431)) (node (lf 3260685) (lf 7969633027961332547596) (lf 3260685) (lf 3260685))) (node (node (lf 3825410071) (lf 119855693938778) (lf 127558113624112) (lf 3825410071)) (node (lf 15638077641) (lf 1135039055815114798) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 76972458213388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244349) (lf 990910674673270796) (lf 3244349) (lf 3244349))) (node (node (lf 88253503491431971867082756) (lf 98964099989532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12396716473473078755400) (lf 138546787074102) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16980484325) (lf 1022424877887946778) (lf 16980484325) (lf 16980484325)) (node (lf 3375473) (lf 1044916484389994516) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171591) (lf 1080958476085460999) (lf 972862187813404698) (lf 1171591)) (node (lf 91882494582086001678942224) (lf 810742498980167724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769369) (lf 126452293746746) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577773782) (lf 138001997414460) (lf 16577773782) (lf 16577773782))) (node (node (lf 2214731791) (lf 126450682773509) (lf 122060555403296) (lf 2214731791)) (node (lf 97322144410151951708749891) (lf 98964502642734) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025179345) (lf 8855473103149164445786) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227927) (lf 5682272791614206427148) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 126452763705446) (lf 120960775290940) (lf 50031738724379)) (node (lf 44535388921925) (lf 1008905279020417076) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 1022431474152505358) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 7969687072256372719630) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 119852807700508) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1008926169741606966) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 16844783648) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 999880487445430292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187973) (lf 123151745138695) (lf 90163174998048) (lf 1187973)) (node (lf 33538661720085) (lf 981879282807029804) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844702937114) (lf 9298140910026889052236) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436586065756220) (lf 124809335308356) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812127763) (lf 963882479369502796) (lf 91263223595046) (lf 1812127763)) (node (lf 15369609413) (lf 8053538862) (lf 15369609413) (lf 15369609413)) (node (lf 57731139018789) (lf 1035951067651424352) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326245) (lf 76969035431948) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 94561892663324) (lf 33537050976269) (lf 33537050976269)) (node (lf 121509793800333) (lf 8265123228703135580212) (lf 121509793800333) (lf 121509793800333)) (node (lf 614443) (lf 137998641889300) (lf 614443) (lf 614443)) (node (lf 3293529) (lf 972855590743572494) (lf 3293529) (lf 3293529))) (node (node (lf 7046766631) (lf 112158642372636) (lf 7046766631) (lf 7046766631)) (node (lf 14564352197) (lf 125352782102582) (lf 14564352197) (lf 14564352197)) (node (lf 958515) (lf 127558583386144) (lf 958515) (lf 958515)) (node (lf 3506559) (lf 882787994900365334) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351036682245) (lf 1044917583901851670) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 123153758814236) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 981902372551442490) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 1044959919260631078) (lf 1859795) (lf 1859795))) (node (node (lf 10403045515) (lf 8925954102) (lf 122052099309600) (lf 10403045515)) (node (lf 66524279136309) (lf 8265123224305089069100) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520908) (lf 8412697199984778100822) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3416479) (lf 1022439175700070488) (lf 3416479) (lf 3416479))) (node (node (lf 810731505810817156) (lf 117655797940229) (lf 14764441648) (lf 810731505810817156)) (node (lf 7047028805) (lf 1035951066443415598) (lf 7047028805) (lf 7047028805)) (node (lf 135805324288199) (lf 1135033558391292006) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522871) (lf 882782497342423052) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164750401552) (lf 131948911902748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1071978771065159878) (lf 1080962875072053300) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194637) (lf 1022435872735952918) (lf 7584194637) (lf 7584194637)) (node (lf 3506533) (lf 990876590349172756) (lf 3506533) (lf 3506533)))) (node (node (node (lf 172037) (lf 8926511132) (lf 7674584209669826576410) (lf 172037)) (node (lf 129753983303820) (lf 94561624244268) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116066455) (lf 1080987063388209210) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007221) (lf 124807723647032) (lf 2007221) (lf 2007221))) (node (node (lf 918813498284261508) (lf 8926511158) (lf 891820483057057824) (lf 918813498284261508)) (node (lf 33539064438813) (lf 1080958477025542188) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 1135024762298269782) (lf 1827035) (lf 1827035)) (node (lf 3244303) (lf 666609712812425228) (lf 3244303) (lf 3244303))) (node (node (lf 5972893717) (lf 1080989263820882020) (lf 122052099407928) (lf 5972893717)) (node (lf 6107537483) (lf 138546921832494) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642341) (lf 1022431474018287628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 666610812324053006) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499043) (lf 112155286749212) (lf 99517413499043) (lf 99517413499043)) (node (lf 12396716473473078722576) (lf 1008918473160097846) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16980484269) (lf 1022435873004388378) (lf 16980484269) (lf 16980484269)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023)))) (node (node (node (lf 57349) (lf 1135001673023848492) (lf 120956614311962) (lf 57349)) (node (lf 3691421747) (lf 918828887084285996) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 138546787582010) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164280) (lf 124809065988156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3288473613) (lf 131948912001031) (lf 90163980402724) (lf 3288473613)) (node (lf 8338874188302428700867) (lf 123151745204270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305041) (lf 1080983765390327898) (lf 15101305041) (lf 15101305041)) (node (lf 3244315) (lf 7969669056758351577100) (lf 3244315) (lf 3244315))) (node (node (lf 14698111123) (lf 131950456062064) (lf 1044957166320730172) (lf 14698111123)) (node (lf 12248998395249496195084) (lf 98964100038708) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1049465172316979368) (lf 1044959917650018318) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211601) (lf 78069352366094) (lf 3211601) (lf 3211601))) (node (node (lf 56628540203047) (lf 131948912001052) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107586579) (lf 119854821228598) (lf 6107586579) (lf 6107586579)) (node (lf 13577312605488510795824) (lf 124807723647008) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3375485) (lf 8191291198819703324692) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1253521) (lf 131950455947310) (lf 120957285204000) (lf 1253521)) (node (lf 93091568025196665124454420) (lf 1080958476085575724) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733439179) (lf 1008918474770874444) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980484317) (lf 1022431477910601798) (lf 16980484317) (lf 16980484317))) (node (node (lf 10403094675) (lf 1035940073407561804) (lf 91263492096038) (lf 10403094675)) (node (lf 12027736542807803314182) (lf 981896874993221678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307766132933) (lf 1080987064327864416) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 936825693675978764) (lf 3375405) (lf 3375405))) (node (node (lf 10403111055) (lf 1008900880973791260) (lf 10403111055) (lf 10403111055)) (node (lf 8707800064226900869260) (lf 9298140896832749518900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056429) (lf 1130517865612050452) (lf 2056429) (lf 2056429)) (node (lf 3440987) (lf 120955809005582) (lf 3440987) (lf 3440987))) (node (node (lf 3825606697) (lf 1080981565829988380) (lf 3825606697) (lf 3825606697)) (node (lf 16443482329) (lf 126452293746742) (lf 16443482329) (lf 16443482329)) (node (lf 811091) (lf 1022424878559035428) (lf 811091) (lf 811091)) (node (lf 9060073500) (lf 999881586956828694) (lf 9060073500) (lf 9060073500))))) (node (node (node (node (lf 1138823) (lf 126450682527751) (lf 990910675344359446) (lf 1138823)) (node (lf 33538393350157) (lf 1135032458745249820) (lf 33538393350157) (lf 33538393350157)) (node (lf 103367511432038939215151174) (lf 117655797940282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 16844816432) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 119855693643830) (lf 114354578456608) (lf 1155085)) (node (lf 11511025036863824265240) (lf 981879285223211052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701911) (lf 981902374967394390) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 138003609256030) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546404981246148614) (lf 1026940570734198874) (lf 999906875724562480) (lf 84023517546404981246148614)) (node (lf 13490512069) (lf 123153758814254) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 138546921832568) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 936825693676208140) (lf 3359035) (lf 3359035))) (node (node (lf 11476967587) (lf 98959670804508) (lf 11476967587) (lf 11476967587)) (node (lf 1071978771065127054) (lf 112155286782006) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 81367081943060) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1220741) (lf 810742499852582956) (lf 990883187821690906) (lf 1220741)) (node (lf 26941189316623) (lf 94566053429292) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 1035953265466703930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 124809065988152) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 112155286781959) (lf 120959567183904) (lf 1171471)) (node (lf 68723570810925) (lf 98959939239982) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018337) (lf 1008926171352268890) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 666609714423037964) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 125352379449351) (lf 936856480001851452) (lf 10268893333)) (node (lf 14698520779) (lf 1026919677798301748) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738601) (lf 1022401787338113038) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 5682272792713718054926) (lf 3227973) (lf 3227973))) (node (node (lf 125905692598437) (lf 125351036895260) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027432081) (lf 1135019264605519926) (lf 14027432081) (lf 14027432081)) (node (lf 8523751535) (lf 1044959918455324698) (lf 8523751535) (lf 8523751535)) (node (lf 3424627) (lf 120956211560468) (lf 3424627) (lf 3424627)))) (node (node (node (lf 598033) (lf 8925921326) (lf 7969876230037792391194) (lf 598033)) (node (lf 12148170915) (lf 1026915279751790636) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509721) (lf 8265105227498765598796) (lf 123709622509721) (lf 123709622509721)) (node (lf 1040507) (lf 124809468690492) (lf 1040507) (lf 1040507))) (node (node (lf 5436219409) (lf 138546787074053) (lf 120957285367844) (lf 5436219409)) (node (lf 11953832472922519257092) (lf 8456159278) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 119855224127578) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 693631312187310092) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 8926511224) (lf 8560262135479863541828) (lf 18143888236557)) (node (lf 114912724082829) (lf 8043699249423435006004) (lf 114912724082829) (lf 114912724082829)) (node (lf 893027) (lf 124804502126612) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 120955808776206) (lf 3342673) (lf 3342673))) (node (node (lf 92370185240710) (lf 963882476215304220) (lf 92370185240710) (lf 92370185240710)) (node (lf 1728707) (lf 1035951066443415606) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 138002668584992) (lf 16175177961) (lf 16175177961)) (node (lf 3473789) (lf 693636808134836246) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646745) (lf 138547391594542) (lf 882796790993436704) (lf 1646745)) (node (lf 134152566751396) (lf 7896125292435443646508) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029675162) (lf 1026932873280389196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884832141406) (lf 1022439174492110918) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12013723795) (lf 112159112495180) (lf 120957419618342) (lf 12013723795)) (node (lf 14430036163) (lf 1008923970718318638) (lf 14430036163) (lf 14430036163)) (node (lf 128108474179749) (lf 8855473108646722584676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 1044912086343483404) (lf 3506477) (lf 3506477))) (node (node (lf 1826971) (lf 94566053412892) (lf 1826971) (lf 1826971)) (node (lf 14027415751) (lf 9298167918430513791028) (lf 14027415751) (lf 14027415751)) (node (lf 2056431) (lf 1044959918052671508) (lf 2056431) (lf 2056431)) (node (lf 3162463) (lf 990906276760911886) (lf 3162463) (lf 3162463))) (node (node (lf 15637749927) (lf 1008926169741606940) (lf 15637749927) (lf 15637749927)) (node (lf 14832672917) (lf 138546787582006) (lf 14832672917) (lf 14832672917)) (node (lf 2023669) (lf 124809335046180) (lf 2023669) (lf 2023669)) (node (lf 9060139036) (lf 8191102048734865047574) (lf 9060139036) (lf 9060139036)))))) (node (node (node (node (node (lf 286727) (lf 112155286536197) (lf 120956345843734) (lf 286727)) (node (lf 3959791659) (lf 1135026961187029020) (lf 3959791659) (lf 3959791659)) (node (lf 1098997070428668052) (lf 1008918473160097850) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056439) (lf 137999849848870) (lf 2056439) (lf 2056439))) (node (node (lf 1812045835) (lf 1008905279020367879) (lf 1044926379994693664) (lf 1812045835)) (node (lf 31339772796951) (lf 918828890439909420) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709890977997) (lf 1035940072937799756) (lf 123709890977997) (lf 123709890977997)) (node (lf 1974497) (lf 124809335406672) (lf 1974497) (lf 1974497))) (node (node (lf 1220629) (lf 981902375437156438) (lf 999920074696146982) (lf 1220629)) (node (lf 1646665) (lf 1008926169741606958) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 125352782266468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244337) (lf 7969741114352389636108) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 3892690972) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382927) (lf 1026919679543509044) (lf 14027382927) (lf 14027382927)) (node (lf 2056395) (lf 124804636540950) (lf 2056395) (lf 2056395)) (node (lf 3408225) (lf 675621310113693716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 8926461980) (lf 84666153697306) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 126452293746716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804653084887) (lf 1035947767908483130) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566517) (lf 124809065988144) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017446539126980612) (lf 126452763508790) (lf 107756703416352) (lf 81000834017446539126980612)) (node (lf 11585104750433446281242) (lf 1026915281094344748) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101321435) (lf 1008923972731666518) (lf 15101321435) (lf 15101321435)) (node (lf 3326217) (lf 639588116121894924) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 119855828107354) (lf 120960775290928) (lf 1253401)) (node (lf 14564270277) (lf 1135033558256893998) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 1022407284762116108) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 7969876222341210996748) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 1026919677798285340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62127843418129) (lf 126450682773558) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 124804904976410) (lf 16980517101) (lf 16980517101)) (node (lf 3457387) (lf 972858889278324756) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 918828887084204039) (lf 999883785980215322) (lf 188423)) (node (lf 62125695688745) (lf 8043591158634331406380) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769431) (lf 1080990361923141690) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 107758783856700) (lf 7986798647) (lf 7986798647))) (node (node (lf 1171595) (lf 123154362794042) (lf 1044949469739221024) (lf 1171595)) (node (lf 4765294659) (lf 1080962874132037678) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1026940569861783642) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326229) (lf 990873291277369356) (lf 3326229) (lf 3326229))) (node (node (lf 32437539397651) (lf 126451891093509) (lf 120960238354492) (lf 32437539397651)) (node (lf 14698504387) (lf 918833285130829876) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404873) (lf 137998239236110) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260743) (lf 990874390923231246) (lf 3260743) (lf 3260743))) (node (node (lf 8412526037914533249156) (lf 8456159260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16174948497) (lf 1080981565829988406) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 15234105376) (lf 16175194343) (lf 16175194343)) (node (lf 3375481) (lf 936830091722719252) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253511) (lf 119852807602181) (lf 8191327230915257237530) (lf 1253511)) (node (lf 33538930286629) (lf 94566456148012) (lf 33538930286629) (lf 33538930286629)) (node (lf 50033349713947) (lf 8412697194487219961932) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 1130517868833275972) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 8926511162) (lf 7969876235535350530084) (lf 1204243)) (node (lf 125907840311491) (lf 125351036928046) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 9298185957018279116896) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 8191048000041778364428) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 94561087356956) (lf 999920077514719312) (lf 18143888187405)) (node (lf 130306960662733) (lf 963869284357554228) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 124804502323220) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 7969741115451901263886) (lf 3211609) (lf 3211609))) (node (node (lf 2751782949) (lf 1080976068271767580) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 1080989262411497526) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 16846127136) (lf 974965) (lf 974965)) (node (lf 3408255) (lf 747680004065984534) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 117656804573212) (lf 972859988790181910) (lf 548875)) (node (lf 11611234467) (lf 1080987063388209180) (lf 11611234467) (lf 11611234467)) (node (lf 48934106587207) (lf 112158239719482) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056419) (lf 1022435873809694758) (lf 2056419) (lf 2056419))) (node (node (lf 10403029131) (lf 1080962874132037639) (lf 114354578391072) (lf 10403029131)) (node (lf 11437512780695877238806) (lf 963864886311043116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 112158642733132) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 1044959922079203408) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931263069331460) (lf 1035945571099918422) (lf 108856349261872) (lf 10182836931263069331460)) (node (lf 7047028807) (lf 1135026961187029038) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1080990362862747750) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 120955674689548) (lf 3424565) (lf 3424565))) (node (node (lf 1297089471455658008) (lf 123151745138716) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 13624729743) (lf 1035926878798266420) (lf 13624729743) (lf 13624729743)) (node (lf 1941613) (lf 1022425977131155478) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 693635708623208468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 138546786828295) (lf 120956614082586) (lf 7158066364012550996100)) (node (lf 95119165653132) (lf 138546787581980) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415255) (lf 119855223881786) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 138003608223792) (lf 16980549813) (lf 16980549813))) (node (node (lf 112711552835723) (lf 8926462006) (lf 14764441632) (lf 112711552835723)) (node (lf 33539064504365) (lf 1035922480751755308) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 1080981566769725526) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 990869992742436876) (lf 3293453) (lf 3293453))) (node (node (lf 5972893719) (lf 119855828156506) (lf 114354578489400) (lf 5972893719)) (node (lf 15638143177) (lf 131949851967534) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642343) (lf 124803965485068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277117) (lf 8191327223218675843084) (lf 3277117) (lf 3277117))) (node (node (lf 88255274378863047984037892) (lf 1135006070465789980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396644407632368042000) (lf 8456192054) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906676941) (lf 1022425977399590938) (lf 15906676941) (lf 15906676941)) (node (lf 3408241) (lf 738671706776043540) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 94566926450732) (lf 120956614279194) (lf 1237127)) (node (lf 11216124826914795094032) (lf 9297969755648862617644) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438467608) (lf 131949449314362) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528306077753) (lf 114355853721660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3288473615) (lf 126450682773511) (lf 127558113624096) (lf 3288473615)) (node (lf 13356277955) (lf 3892756526) (lf 13356277955) (lf 13356277955)) (node (lf 15101321433) (lf 1035947769116541018) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 675616912067182604) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 126452293746695) (lf 999917870841004092) (lf 50031738707987)) (node (lf 42336231399437) (lf 1026919677798334516) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1022435872199081998) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440973) (lf 990876589946519566) (lf 3440973) (lf 3440973))) (node (node (lf 56628003282983) (lf 123151745237020) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107619411) (lf 1026940568519524406) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 6644269088) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473785) (lf 1044916484390223892) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1253509) (lf 125353251864622) (lf 90163711868960) (lf 1253509)) (node (lf 93091568025198314593337380) (lf 1008900880973905964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 981896877409255500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 1022439174357893188) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5570224147) (lf 981896877879017548) (lf 91263492030502) (lf 5570224147)) (node (lf 8412634141899923931268) (lf 138546787074094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1035951068054077536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 76969572302860) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799962132) (lf 918828887084204060) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 130306960629901) (lf 8412697181293080428596) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 1022424877485293588) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342681) (lf 120955808907278) (lf 3342681) (lf 3342681))) (node (node (lf 3288670245) (lf 981902372551442460) (lf 3288670245) (lf 3288670245)) (node (lf 14832787653) (lf 1080990361923141686) (lf 14832787653) (lf 14832787653)) (node (lf 974947) (lf 124805575999524) (lf 974947) (lf 974947)) (node (lf 3539327) (lf 891795194289324054) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 125353251864604) (lf 8191237156723686408214) (lf 1138821)) (node (lf 26941055131661) (lf 1035953265466703900) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 1008923970718318650) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 15234170928) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 9060171830) (lf 127550328537120) (lf 11476885643)) (node (lf 66524279136297) (lf 8855419034664868462636) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1130525566756962392) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 117656670634070) (lf 122052099407920) (lf 1237015)) (node (lf 5973352521) (lf 1080987063388209198) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288167) (lf 1135039055815180400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227961) (lf 972854491232010252) (lf 3227961) (lf 3227961))) (node (node (lf 2617548835) (lf 8053440540) (lf 2617548835) (lf 2617548835)) (node (lf 999913480043151502) (lf 1135006070466347060) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7584194605) (lf 124809334931478) (lf 7584194605) (lf 7584194605)) (node (lf 3359079) (lf 8559982885914686996500) (lf 3359079) (lf 3359079)))) (node (node (node (lf 303109) (lf 8455946247) (lf 7969732114849716273178) (lf 303109)) (node (lf 1062944631225090188) (lf 94561892679724) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571270) (lf 123153356161082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 124807857881144) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 9060728886) (lf 936856480001851424) (lf 7527046280383705464964)) (node (lf 68723570860077) (lf 1135001672419835948) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 8412724223781565628506) (lf 1827031) (lf 1827031)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 3825475609) (lf 1080989262411497479) (lf 999913472794427448) (lf 3825475609)) (node (lf 6107521091) (lf 963869282075590708) (lf 6107521091) (lf 6107521091)) (node (lf 62129454227529) (lf 1022435872064864268) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424579) (lf 666610814203101198) (lf 3424579) (lf 3424579))) (node (node (lf 125905692565667) (lf 117653515976732) (lf 125905692565667) (lf 125905692565667)) (node (lf 101553901350691461164236816) (lf 1026932871938015286) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906480301) (lf 124809334964250) (lf 15906480301) (lf 15906480301)) (node (lf 3539313) (lf 747678906030800916) (lf 3539313) (lf 3539313)))) (node (node (node (lf 139271) (lf 1135001673158066220) (lf 999883785980313626) (lf 139271)) (node (lf 3959857203) (lf 963864884029079596) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 8456699962) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466033208) (lf 138003205521468) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5435957261) (lf 131950455947322) (lf 936838887815643172) (lf 5435957261)) (node (lf 1613893) (lf 125351036895278) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 9298239996915272777818) (lf 15101272273) (lf 15101272273)) (node (lf 3490077) (lf 8191029985643268849676) (lf 3490077) (lf 3490077))) (node (node (lf 14698111115) (lf 138546787581957) (lf 7674737355146901635140) (lf 14698111115)) (node (lf 12249124497688531386380) (lf 1135006070465839156) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992019110232232) (lf 1022399588717477908) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3244369) (lf 882783596853854222) (lf 3244369) (lf 3244369))) (node (node (lf 88858040197222780681601030) (lf 8053538844) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12470404365078690807826) (lf 1135026961187029046) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577312604388730732592) (lf 138001863180320) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3391869) (lf 8191327227616722354196) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1384593) (lf 8053440517) (lf 91262686642208) (lf 1384593)) (node (lf 99517816152213) (lf 94566053527596) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733439131) (lf 9298167931624653324364) (lf 121510733439131) (lf 121510733439131)) (node (lf 1139548161054703836) (lf 1130517868967493702) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12013707411) (lf 1080976069681348684) (lf 1044926379994841126) (lf 12013707411)) (node (lf 98531217821732469624815622) (lf 1135019264605519918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1135030259722158176) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 972854491231813644) (lf 3391789) (lf 3391789))) (node (node (lf 1269911) (lf 1026915279751708700) (lf 1269911) (lf 1269911)) (node (lf 8707854109071898132620) (lf 981883683269722164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941707) (lf 1022435872601735188) (lf 1941707) (lf 1941707)) (node (lf 3473755) (lf 999877188910546958) (lf 3473755) (lf 3473755))) (node (node (lf 7046832169) (lf 117655797940252) (lf 7046832169) (lf 7046832169)) (node (lf 14832836757) (lf 131949449314358) (lf 14832836757) (lf 14832836757)) (node (lf 811059) (lf 1022425978070679588) (lf 811059) (lf 811059)) (node (lf 98959536390151) (lf 1044917583901622294) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 1204359) (lf 126452897726492) (lf 8560262110191096102934) (lf 1204359)) (node (lf 33538124849165) (lf 125352782102556) (lf 33538124849165) (lf 33538124849165)) (node (lf 103367511432038939215151126) (lf 1135024762163740730) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389599349) (lf 124807723647024) (lf 8389599349) (lf 8389599349))) (node (node (lf 42333143965709) (lf 119855827861558) (lf 118753161838624) (lf 42333143965709)) (node (lf 11511308765289750265880) (lf 8855446056262632734764) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 8412724221582542372950) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211529) (lf 127558584336488) (lf 3211529) (lf 3211529))) (node (node (lf 10268893331) (lf 1080983766262743130) (lf 972891874627551280) (lf 10268893331)) (node (lf 14027399367) (lf 125352379449390) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394310) (lf 1022395190134030348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 972854491232043020) (lf 3391803) (lf 3391803))) (node (node (lf 12013838499) (lf 98959939239964) (lf 12013838499) (lf 12013838499)) (node (lf 1071978770662473870) (lf 117653516009526) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389501005) (lf 1044959918186889238) (lf 8389501005) (lf 8389501005)) (node (lf 3539303) (lf 81367618813972) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1351813) (lf 94566925910060) (lf 84666422263834) (lf 1351813)) (node (lf 11142328842871013457958) (lf 1135001672419229740) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 9076798002144061472918) (lf 1080989262411497530) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 15235514424) (lf 8121147447) (lf 8121147447))) (node (node (lf 1215980696489771014) (lf 112159246352442) (lf 1044943972181000224) (lf 1215980696489771014)) (node (lf 68723570810909) (lf 963869282075574318) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689952801) (lf 9298167939321234718810) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 666609714691473420) (lf 3195157) (lf 3195157))) (node (node (lf 14563877015) (lf 125352782102533) (lf 972885277557686332) (lf 14563877015)) (node (lf 13758980235) (lf 1035926877187260468) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 124804099473422) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 675618011578810382) (lf 3260741) (lf 3260741))) (node (node (lf 125906229469349) (lf 126450682740764) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101206729) (lf 112158642372662) (lf 15101206729) (lf 15101206729)) (node (lf 7584210991) (lf 124805575901216) (lf 7584210991) (lf 7584210991)) (node (lf 3473779) (lf 999880487445331988) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598041) (lf 3892690949) (lf 990900780007997466) (lf 598041)) (node (lf 12148170899) (lf 1035922479140749356) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 963882478497087564) (lf 15101272217) (lf 15101272217)) (node (lf 1007707) (lf 138003608223804) (lf 1007707) (lf 1007707))) (node (node (lf 9731956877) (lf 138547391594554) (lf 1044925280483213348) (lf 9731956877)) (node (lf 97926681079912863791333380) (lf 112155286781998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 1135026961321525338) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 693631312455745548) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477275) (lf 8456699911) (lf 8560262136579375169606) (lf 33537319477275)) (node (lf 121509793849485) (lf 918833288486420532) (lf 121509793849485) (lf 121509793849485)) (node (lf 893003) (lf 137998641659924) (lf 893003) (lf 893003)) (node (lf 3162451) (lf 999877188910317582) (lf 3162451) (lf 3162451))) (node (node (lf 1035920284480454790) (lf 981896874993221660) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1728659) (lf 1080987063388209206) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 118753900298272) (lf 132507057856721) (lf 132507057856721)) (node (lf 3506557) (lf 693636810013884438) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646761) (lf 138546786975751) (lf 936839987327189024) (lf 1646761)) (node (lf 134152566751380) (lf 8043699245025388494892) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 1026932873683042380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1720444884832075870) (lf 1130525565549002822) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14161207443) (lf 1135019265209892940) (lf 999890383050080294) (lf 14161207443)) (node (lf 15503777987) (lf 1080981565829988398) (lf 15503777987) (lf 15503777987)) (node (lf 130307497435301) (lf 1035953266674679908) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 738667308729532428) (lf 3522861) (lf 3522861))) (node (node (lf 1237135) (lf 1135001672419213340) (lf 1237135) (lf 1237135)) (node (lf 14966989003) (lf 1008905281033994292) (lf 14966989003) (lf 14966989003)) (node (lf 1958091) (lf 124804636344342) (lf 1958091) (lf 1958091)) (node (lf 3244383) (lf 8191291195521168441358) (lf 3244383) (lf 3244383))) (node (node (lf 15637749925) (lf 1026940568519524380) (lf 15637749925) (lf 15637749925)) (node (lf 16443482261) (lf 8456699958) (lf 16443482261) (lf 16443482261)) (node (lf 2056437) (lf 1044959919126413348) (lf 2056437) (lf 2056437)) (node (lf 3892543493) (lf 82467399008278) (lf 3892543493) (lf 3892543493)))))))
set_option maxRecDepth 524288 in
private def p31796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x186a926c66104120a923dec7cd079a1ef2922c1ab1be502a6031924501511e4e2e385208d631ed43c940bf808a1f4435880bea497011405f52498b82143a1dac3b503261d643d586de8d431f1435080628dc31d740c687330dc1491e1da9229a452018a917c25917c93936031922f0359381e3c887cd0fb5351e3b286c98fa21b223ddc7d90f7617ea432c611009e181c029843d00a2013472b8d471c0e387472688651b1548d60c692350d99219611e841710c91d9e3b386bf8fa61afa922c6a90d3d490e36e81948d731c2c3c186b8a48303a408d523f99f632fc24f8ca48e271f34389523d8c5248ee3e687bd8f7a17ea3b4c7c50ed148e636c92378fa21ac291ac7c50db91a0632085c107360e6424b82f10d0247cc28752338f3a1c8a354c7d30d5148c624d8c94a45f1b9434f522d88aa1a8e03186a30ed548a691486a0a4571da4914c7c50ead489e35a86e78f8a1b9a912c941128a0202205c0e10101100e201860308150b4e16982cf0801488e39387350ef54886330867ca3d3081c10581ac8ec31f343b0455187b615423d1c56f0ba247a43d151d98b7a127c3219176990319840a68c808fc71cd4393479d8f6a1e7233dc66123b117ce3f1871d0cba19ec2f982a4a43f46c43ea521d879e1264234521b8c82170433c4789887e1e2290cc3bb0731485e19c8370a42b0cf41ed84890901484e36f92118d46018a38bc7c50e2d483e0ff85568edb1db438dc7830e35107e1e7841ea3e3115c8f8469b8d361bd2906c5bd0ee1481e3b98678a3b716f433c47a78f4e15ba3ebc5ab0686481a34ac6950fad1dce32f87e30fce1a6c34a87d50ee6476c2af866ea3cf197c19a859f23cd47f617683708ee3197c21f87710f1147c61ec843aa3a3110c20247718ee219e434d85e723a147163f287708f13197c236846b0aca47c233fc65d0cfd19f6322867c887f196c3f187e70d361a543ea8773087d1a5e34b87888cd3018c8e282a0887f11b4235855f0bd619a21efc5a123fa19e21eec3dd07be00ba21cc43f0c1610e2905c5c524131974322867aa40f17242c65205868a0d0401752038cba19a438192018cba19042e0867a8a27137428951ff89ca172c181864b0a4947f6381866ea3f707f40fd8502a2ef45dc33c51f98d361e8c2b747798d2e1de28fbc7d90ee547d61a48347005d0cee19f833b005d46ae8d58772a3e71e6c3f451f18be219e28f7c4e709d200ba8f6c3e10966120a3a8c7b50ea147ae8b887aca3d31f943d651e78fce1a543b987e30d361f5433485eb08d147962de91e38cba19ea8f0c4e30c5616b428151df848a1752381d1cb0fc51a6634c87028f371f343cd51dd840a091411f47a58f4a15ba8edc65f08d217ac33651d984b20a928ebc20904b20ab28eac59323a7196c33446798cba19e28e8c7d50cd1473e3f187e50e9547363b891cb8fca1f52380c7b50e01472632e820904821a048e3c7010f6a1faa14fc29f00c6471638c86a38f561a8a142c03f03f6066c0e3427b84f6181414251c38d7e1f4c36d51c187c211f28dfc0d30315109e07c80f70c35108621084270c35432e8df90cb063243028dfc31b062e431a8d2c519064646928dec19b038946ee31a827ea17f138c27382eea17737641858ddaa16b42d485f8309217542d61878315216946e601d822d06d602da8d2c051234946de07a8114a36b07d414e51a583be00b418251978bc60f2a8bdc053064602028b7c0b3016a16dc11840b3807602ca372c7d30dc934360fd8d0b80a2066c0ef4ccd81c6423a3a1c7d10e8519c634d87d50ce132ae32d871d0e4a1a6c34b87d50ef211ac23685eb0abe19c2640c2ab0bf211ba5f7cbef0ce21f5434d871d0f720a942b585fa97df15742b085fb054a1ef43e68720894f0f6c2428665094e465a38fcd0b199a2884687865d17de19148bd8cab093a19f43f187e70d361a543ea871f188e096464091a51a1a45bc5928aab04120ad4152517b9a1e342c66684b317de19946238b250b8a08248d7814522f546ce0aa8157005d46c63f2871ca35f197412c8645055a463433d51ada336130a8d5c6950fcd33f633284b507b633f28d4c665096a11fa8d2c65d0faa32043168d0ca2df16d4332848b0ced320615c866f0cda45bc2c785990b3e18743138c81155545ae8b58482a30f0bf40174d0b9442342c0a68c469a17343c510849b0cba311c8d282b9056a343455586630c5a16d433b8d0b0c72469c3f386950ee6461a8d3c65d0cf9469624d919f1649468e32e871f0e4a1a5434b87e70ef219e42b2846ca313168c8c451a18b6a08d28cfc65d0b8a082433f918d0551460e26d86290b3a460a280c4e30a014676332917aa30f11b419a9186a33745c43c242e785ce00ba8ccc66507c212c48cbc34308f5465633283e1096233f61a1848299032e2467e8c81232707048c8c4e305da14228c7c6270b420af4335518d8fce462e3ec871ea31302841145187892632028c2c2570549460e0d584f2a3030ca42ab517f8cba1dc43b9869b0d2a1f543f386690ab619e28bec65d0cfa1f9c34a8773066a168c8bc85f508d145ee1a183e1090545e632e85c5040a19ec8bbc56f0fce1e963ec87a4a2eb187c2cf866aa2e7096415551718fca1f8a8b7c5a10cde0b04510516d8c5a19da8b5c3e707d200ba2a8c48b08f5153e2a7807f0aa1) (ReplayFast.packedGroup 6 0x4a5e3139296a5ef191431f8d18a2ff189c8bf8788a5eb07042814a838b422a0a979d1f324ad4bc63258520887f10fc8d352ef8a4e1482976c3d70d21464e3189192a5d70afc313866ca5d31a943ea5213a426062a973c6a10d694b9630f9268a5c7138434552e18b1608d296fc259054d32ae65582a697274b7c5c982b118a14b7e15f82b916a54b762938502a5b701e417752d98686154296bc405080618c417752d587b21012969d1cd08d94b4603a83caa59f07042d88508a59b157c8e952cb84ae0aaa964c20705514b1e18c81f9258b48a41d852c38ef21fb48d352c18c72187c95552bf8b3218948e952bd812202ca95dc1b50461121e19e8486a5731f7c36b8170a56f0c0c1ca52b5a5661312955d17f08d2157c2b292aaa5671e1c3c2869522e2474c2ad8678a56345c423485650cf14abe0128260a55b1de423552ab8cf24aa63f392a78d2a474a266c33d0b5e0bb493f84cd06e14a962218652a5471c0c335524989120f6c93f924905da0cbc230814108114a86335921f054d4a7e0fe8558a53b0f64200529b83fa077294cd1f708d14a5e15f866aa52b0b743998062a527188427752918eb21f1a947c5270ca51b8e3bc86e2a4f316b493c528d8d2a1f22945c6210a561952944c77d0ee94a1e385869ea5074a0c23652498b5e4922127c69f0e16093a942c1c104f94a0e8e6866aa503168433547c183f207ac3e0527f87b6122417684008d1b1a34359527d8d921a4293dc6310a0149e63158500a4ef123c17683d908ae18c420051fd87720ce42d7848f23f949d62d791fca4e70cd43d05271891249be1ed847aa4d3167c8e9524f8b5e18c4924c2ed0a01491e8e6866ca3bb08248ee52418c3e48762cf91cb23d347348e951dd857219ac8ecd21f0551472e1e791c9866a11a2243c48708f5461634f870b04a145ce2cf9202a2df0f8423d516b888e194a640c20905590e5e2bf839697df0b3c18247e58f4a1e62340c65d0d011f660259246815300cc05447d38cba47621efc65b07bd1f4632d8bee8f9b0cd464047cb8cca45aa3e2c03b22dd1f0e2e291c88f83137493447bf82d2493a3dcc66123091ed602392408f67137492447ab8b5608e23d4c65d23951e9e01b91e88f43197c90e47978b7e477233ec65d0cf90aa633082a889df136c2774109806a0422287c4dd0a1d06be01b81ae836300dc0d841ad806e06b2171c03905c50b7e01c82de85bb00e416e42e180720b82053c033014d028e01980a2814b00cc052411d808e047208dc047023504660238118821b00d408640c1808a0302061c0450185076602481d883b701240ed41d78092075a087c035021d06ce01b81b2821700d4085478f8cc245ca17ac04b05e90bde02582f685e7012c179451189ba144237bc7d90ded1d363ec874c8f171f643c746a58fca1a923acc7e50f2d00563d580148e7f1eac39f46e98f561ba2356c7ab0d591c263d587088d6f1eac35b47478f561d6239ec7ab0e8d1a3e3e2868e8e6b1f1439e46f18f8a1bc2366c7c50d991b063e286c08e2b1cd438a47118e6a1c4237fc7350dfd1d8e3c587628ea71e2c3a946d78f161b5a3c8c7b50f4d1e0e3da87b2859b1f3416641998f9a06623bec7cd0f951c3e3e6870e8e831f343c847338e661d023b7c7330edd1d76399875c8e931ccc3a4475f8f061e82398c7830e611c2e3c1870a8de71e0c37946eb8f061baa346c7d30d191cee3e9873a8e571f4c39543d78fa20f5a345c7d10d151cde3e8877c8ddf1f4437745fb8f8617ea371c7c10bf51a9e3df85fa8d4b1ee42fd456f8f5215ba1ebc75f07ad0b3639b82cc83331b8c0cc40638d4e018a34fc6a500c51a7634f80628d231a7403140158d220052349c69300291a3e34780148d1b1a3400a47278e4e1cd43f78678854b198415242ad8cc20ab2153c661054d0aae33082aa8cdf196c33751758cb645d2236c65f08d911c632f847088d3197c234446b8cbe11aa237c65f08dd13c626d84f089e7136c279479389ca1e4a92fc3bb24bd45b6331916ca3f7138c8fd51ed8cca47b28e0c665238146f60fd91bca34b07f48d251b7807a46da8dcc0e32371077602881dc83bf01440ef41e380a2078a182c0530609078602881e0838b00fc0e2447f8cca11fa23ec66508f9120e332848288f7199423d44818cca12022a8c6650aa102e601d80b8816b00ec05a41a789d2069a16ac4e705a9045601e81148a4b13942924125809e049205bc03b016d02ee01d80ba8a07138c281450789c6141a291c4e50a45148627285208a3f139428f41c3807e070a0e5c03f0395071e01f81c6839300fc0e442ef80820bba8c7c65b231d141627185048a13138c28446778cc619da90ac6652429497601f925ca17f010485f468b8d160052923c30b248d0f961f183e5005d49b62c28583013647ba935d0ef22120a247ff52698b821442933c053087149962e285c1164d498e1ec8406a4c30d14063809aa4bf172419c839aa4bb01a401081c68ce3196c338525ba2e21e3292bc4dd0b86191c92b52598c4a082438e525783aa144238ec5c50be7196c2f9429f82660a7a34dc69b0e39495631285990cd7196c33546fb8f6a1bea336c65b0cd946161049184a3970f3c24f846a8be719ac8e585f2a4a7127c33c5251a49e3bc40b09028a49f056c0b38ede8ce319c438e44238846)) (q (ReplayFast.packedGroup 6 0x2886a2c8a21290714bc29a8a16a90314a45c84b898a562e22a3fc4ed170950f609e943ca77b4ef436c4ceb89c61394506852b14153386a3f8ce10a6a33aaa3fc52b0a5e338aa3ec023016951ee4d4852b134d51e62768dd4a8ef04ac08d54758096011c6c7547381b24612a38c0b500460452a37c6090c2a10f41c1843a9443138c2728a210a562862a36c081015647baa35c0c5073551a674384c11d25519e27184e903fe071aa32c14d28c712641e7846aa8c3139427384250609093611e824ca8bf1aa4051545d86c2516e19282eea89300f4a24545989c61394a2bca1b145214a45115455864a038c1b283caa8a734e40b38d78a743038c9d0543b8d4250eaa28d2870495513e18f839ea89b055c0aa91eea897372c6df826b1ab939f673e8e95082e366aa24c0f5011e47baa23c62b0ced51162de863923c54bd631992f4a887127c24d8c16a883305424e8c228d471a8c22741a383460982a1bc285286e50fe2d88500a87b03cc08a443586860e6a218c431086a186aa1dc6dd032550e6079813d024950de0cd81c2a6bf0f3c9af54358a4a4a6c28f54338a1207fc28054318b6e08daa17c141236d4f7631093dca85b0ce41dd92b6a8570cf423d542989ca192c98c5427880e0db4202531987b24c62a12c643079e4aaaa11d2a30cf147368e6846ea843474c946d28d0ca5507e3ac87d4a83b1f743c185d0a8370bb42d793eca8330c0c3258436a4a7190c92952438d42490aa0bc3a10a4e1742a0ac5350ca5504e245916ca8230b5c277540f8fd21df4329540da2e2486aa05c7e30fde478a8c8c6312321470625291c09327171c4c95409894a121aa03c6ab0145501606a824b0146500e3548704a7b74f6c3295401892645b2213c25f084e0a0a9ffd1e30ace0a929fec4ef06a61e563a98794a7f707fc0e553f986520bba9fbc2d706a54fd63bc87df0cdd4fce2de8595074a17429f8c20705494fbe293924ea79316f431c85352792478a9f6c3b9242d464e2db9192a7d71fac35884f1035209f29f4c59327ca0ae48e9861f15d94f9e306827ca7cb164c33753d1a7a21faa9f1c4a5086d4f860e085b104611e2e3c587aea6cb4d943f453dfa7b619529eec53509dd4f6e3c587c8a62f1ac498b53d9a2e2478a3dbc3fd04f51bfe37f87b6a7af08e411a81b5042200ba9eac2b90cdd4f4e29484eea7a31e0c2e953cfa4b613c29e6c627056619aa9e5c2ed08114bd62d892f4a79347ac2e853c78e3e33aa38ad25703aa1e7c38a828ea78b0f2c070839ea78703340c5474981fe03f430d40138026002c92582f30d771d2435d437b81d204321b9c37b0aee0dca1b7c36f06be16329e0c0db0dc20eba9cec309058e042c9ce82dca77f16c428153bd8d9204629ddc03301ae1a429dcc4f506c60bba9dbc51508560c129dac0d30066011c074869d27671afc9d753b18af2162c1bb53af82ce042a9d6c0eb02b6042a9d5c6330a114ea63a486d2873b0b1c16e4397872e0e7280cc04b008e4062126c69f0e1609329d3c557274b01ec23053a380ea11829d0c3690795075e08c801103ad49c619e92708c1717f43058404a73f15c42bf8376a73b1ccc363539b8d921ed29ccc30f0d414e5e2bb858b04614e562da862f8c5e19da1aec35d06d616329c9c1f1006e011c096921087db0fb41fc861aa71f04a4074810b271e492a9c8c4d707951a9e3ce86a6a71f1b0435a538d8202186a9c5c0e902154e2608593330f694e1e1e2846084f307fc014842704f24e1627d81c6a70707ec0ee538189fa1562357c05f00ba01840d686eb0d8a1abc9bfc10926fb002c051532980be0174006801126514dee03b83c70aa54de628a8554a653028c994810aa6ef03ac0b0810a8f031adc3c05375811e02d236ac0b70b621634115850282a703b40a9811b0d9a1b529b9c5ef0bee4dc68f1936fa31a0a929b6c09126d7038c05a5369868612d4241518787ca4d2c21b8123230d4cc69029330887f126c21f536782564d4407686b50d9a046a0edc1970362076c275850b0aa94d963be8654a6c7127c960536189362bea9afc63d088e126420e5145a29e451425f90aca6bb18d41ee8406a6b7127424f8cb6a6b3156c8f153578c7e18f45e553558d4a1f1a9a9c0cf019a423a9a8c08924950ece06d80d11ea10eb61d6805d07651d7e18b8e8e8a871a7c3af8542a69f18ec30f86550f9e1f243ce86950a1e156c335534da126449c2609120a6970f9421d51f38c8248048f987b2a693183430c843a97df0c745f75347841e16329a2c77d0fd14d0e0cb81aca68335f41368dfea46332a49188c9ea67f1894901533d8c8a4c128cdc67f2336131a99dc2c12673168433753378e064baa99ac7030cdd4cce35f86caa663172c2c6532f81be02ea996c5c50cf14cae30f866ca6531ab43615327866a0d62990d21126414c965bc8ce303562a7a991c639234d4c863b58450a63f167c337531d8be21594234531b83520b5c28453198c6a186a98bc1a909e14c562e5864b0606147a989c32f0ab14c460d5862909e14c3e2b682ac8e631cc4349530d8c7648ea985c2b9056626aa984c6330c352a0e2cf8a82a60f48142c652858c664a12982d1d30e06469a655c2b9029a32aa981c64b0c354c0619c92b78b964ada97fc6330a014bf62b48468a5f7023401752f98b42474a592c5c51649) (ReplayFast.packedGroup 6 0x39c08e93bb8d9e1cf41794739805213f428bc517038d09e6094804700c2008c1968329222244349dd87391e11018688481f9223207c486a81eb21de07940148e1b1c3a0184a84827880c3018428bc25f237501860148fbb221207e488c81f121aa07ac87781e5038e4e140ef910903e243540fc911909fa4434275801f003200a401183dd03d643bc0308e1b1c3a146428b910f0c360b1c08082e1207e1ccc36393ad2115542e27e8554aa13145c0ef550786da4452a82c51903bd540e26084bd22220e0c88b5501858e0bcaa78c16129e153fe1918304a9fb0cbca7dc29108c153e60e1943f038d53de1b680b4a77b4ef40c554f582b6422aa79c1df21dd53c604380a4a9df0c2c1795235825648d408d54eda22a53ae1f9910c970b04a4a598b84a9d34444a73c3871ed1537604280cb2495117e36d819485235374845845708be12e488a83f709a20fcc7dd9111221a036c18882911ffe539481f815b01d6470aa72c0fb02490a460748047006a422ca72810d03261b6436e86c90d422e141489108a9cb1afc36d8192a9c30234a7054e386220d440b393c0a9c3037c05a54df870e443c163841b05e55376845845708be04c40958fbb1ffe03cc09254db87b611f29ccc04b2731536600c801f0101535e0cf8260802f005c00e8080a9ab011c90942d185a20bbaa69c04b058e4a528cbc32d09aa465aa68c06104364ca40d786e70dd21aac36180a30016042aa67c5cb0a414eb609893aca99b040c1ed8158a9970244049858ca99300d40ca86db0dba1afc350800502151db622a876d0541531e27e82ee8e5b00d439654c5806a04d418b872c871b037c059438187020e342c6539186564e42a61c309058e0bcc16e873b0e89530630f866aa97f12d423d54bd871e0e4c2c64739860e01e439c839d069602d2a5dc417023552e6075826b02114e0619493808d3f1a7c38dc71b053952de0858767089d52d60f38197036152ce999810aa8770364a1d51c3831a470c08554b180720c4c9084eb3811203023dfc7bf1d66057c75f54a7a94e05ac0af8d22a95f105c6cf54ad9b62057ca4e54ab9d3212f475054a5812a47ba9b3c0cd26cd36c66da84c11b61525e730815f1b7951fe6b58df11c6609b46b3547b819a3532a36c5cf1bb5320e0948b8581d204625c1c52919052e0627184e517022e142978b82a737525c73983111d1d207609c81311aed1cb690886c302151cae2da8585042a199ca3d949b0e5a4e6ca558231103a529409b946d28fe38c46de80d9295a367ca5782c30e561b6c0c554af84c609a4a1e8d7ca95b04dc27280ed03161b6436481190512343470a546da8fe398240ec5b50b0a08c46ac881d037616d42c290bf2802044c088949328d9207627184e90b6a071c03b807b1039529e6d4815d1a5d4e6e2c285b5046a16d4a5380770c024e6c33b54a78b6a180433b94a7003a007c03294ab26ea12340ac54ab8b6a52a62c28234a94f16d469e539b89264dd268fd39b0d2119a60b58d3b1a6634dc68f831b03f219a2a40ce3302d634aa85fc03f007608da396c5b500d601fc69e872c8cd300e43288045019a19a269ec5850c2e138c2748601046a08c4a2494808e5b0c1c03f8079293651ec2da86010cee161427184e9042a1cb46ac872f026e08d411890bf038e098ca53815f1b7a36946d681f901b200e424980b5011a34f41fb8045236a36d2a53c137060e01e4039806b1cc2386c72481f901b200e4a5380b523de0da40798e511b12173c0239184a94f07e4183808d1a8a0fdc0228e55236b484432887190541207608a8023280202d2397ce3302be369a396c585060e01fca4d947b0b6a180433b84e309ca13a410a8667046242fc0e38263294a04dc3418a211cc239cc718803903ea0364161872d0e5e1c5c3508709054246d40238803103a092c31d82590e295296722947f8d0628826d7ce4b02be36baa3dc4e30b6a180433b947f07ee185c13f858509d208d41189467038e01dca0093750c2e180413f8dcb1ba237b46d08d5d02c609a4a3d547f8b6a180433b90bf28fd528e24982eea90309fc0e350bf8b0a185c27184e90c0208d4118836d07fa42fc13f807f038d51fe27284e30b6a1804341854f1bda37546e58de10ca251fc01f81f9062600e409d86152802101ca408dc70b0a08d4a4994a2a903138ca1e82852901528e1318111054247bc38c808d1a7e01140679210a903370427284e30a9e37b46e58d7f05122fa45f8852917ed2e2ea408b8a9ad7528c6b582671ac5528e134826b1be551fe6e88dcb0c2e138c3008dbf04fa099ca3f54a1a30a012c6ec549f89aa4e82a4ece5109823952a4dc4e509c61a0c2a7549986d202d2a3dc4e309ca51ec4d6549786320c547324e4d832e39326acd49702d2057c6ac54979ad6056c6d4549581a6036c69a4ceb99d628429bfc6a10d3a1aac35f937e9a43348469781671ad534860b48d20a927007403280b4a92328846de548f8af6160c1ca548d9d1e130474c4d2182d63482126c5cf04995186a308e3103d23852a30c1f703da380274ac32128c137a67458de11bd212ec6ed4e8b9d2a3a0c25e8e8a9d2b130425f8e949ae735dc2608d72a91737540ad8daca913376c0ad8db0a90f1e4439182aaa90b173c71453c98b224f22510c4e309ca2882a2cc12f082a351e08d8d47089d))) (q (q (ReplayFast.packedGroup 6 0x1cfc8888f6908260e2c88b474f8472047c7dd80e70e9e470c085474f801a44640ed91130636047c363876f2212422c328950308a908e611c8fff001a44640ed91130636047c7dd80e72712011c03080e7082a105c88b910f05b61cb239fc10b0ece114228bc50b0a1a53ca11ccfff008e00340ed9113023e3eec11c910f082e145c845473986ca02d2377cf090da753dc88a4517a232444c18d803500c2008c0ad816707a240fc784911522224c2426086a284733ffc11c8047001a44640ed91130636047c7dd803500c2008c36792110192145c88883871ed2032c784950d0169145e06d908a85b70e0c1c8911101a23da211ccfff023e039c01482da83b7047c00691191f7600d403080e70052422c11c911101b60c640ed91c31ffe011c34886c905b71ce408c41db801a446411c91110632422c06d81db221e0c8408f8fbb006a018416d8fff01f604fc81f94d9018a13e67b4804507034b9c9a842db81b6018407380470e5908e60ed910f070e047c006911921163da4066804500463eec1e88061222a08e418a94ea847300d490941db823e003488c8fbb006a018416d9111065608e47ff80fb027e40fca6c80c901c24e640ed8f688473008c7dd908b05b644441e8811f01ce00a470d8e1d0472034ca8480cd1e1204647b486cb22121afc084826304d643548dc81c304560e0211cd08b05b644440118fbb04720f460b38f09222a0e76071949885b7012c030800d22320c3c08f8fbb006a422c06d92110d860b6c7ff80fb275a40fa16dc04b001a44641878fbb006a047c030908b01b61a4436487b50836445c11c815b04f305f481f4239809601840069119061e047c7dd80352426422a110c6b52495076e35a9350823f08e47dd400d9f7608e4006851704f2047c86a8fbb006a0184073801f00320884889832f03b60204a7d80c901be038c2068f69222252cc3da8fff01f610b481f910f01120c2c973924a83b70cbc03080e7005204fc884826b02121af436186ef0dd20774877926b03b50886006851704f23eec03080e702161b0c39f82210696541c886831329620e74a74910e84433eec13c8517001a51f403080e70192038ca629110801b3eec13c85171e12003416d9113026a0f44073810b0d8601840158221298a52c4888910d09f21b4a1e8c06101ce0c1c19695130e590b6e07383f9221a0b6c7ff812902161af4364812900c25454845910f06124ed216dc32f0a2e0184073801f003204fc04080c904721cb4184910f059b10b4a7d400d9f76003411cc13322110036784800d0443034c845400d9e1209e40738fbb02161b0c35686bd0d92145c08f90d5006a0184011801f003200a40158e191c3638743968307001a08e4a628313061a444488783dd05b61d2430d8fff020240fca82808721de028c0cb8221002a0ccc1a9874f059a0f4408d42db9c3638743068515060a10c41c38fff1ed202149c742399f7609e428b80e700c21cb408586bd0d92444ca7683070056386c70e8309221e4edc3a4908b234a3ffa0d8c34b060e13ac16d82ef2219003628b80e700c21cb4183810b0d861ba4356802b1c363874052800d001e021c042903f1ed203ec08181011ffe186c11c9113276e443c9ce830b221a4444884826b036213ac369c55907760bba11cc0e700c2042ca62823922220a461c3910e84f33eec01a806101ce008c13c91c31ffe04a4845815b02ce40fc78491150206040414891130da6443c9849387062e0c4c888910d06c24daa9c3c129008e00d403092110dbe540c0c953098192036c9ba836922211b4e023830d082e52ec36786d324221dbc0c4844e8523422c0948047006a0184073802307e64434984910f06124e1c05a80750192484414886cf08c21034a3b538786120d2c1b494d301b64442984ce1b1c3a00ac9db83f50c3508e61869510845f08bc2bc823884f309e47ff91c381f653d481f4279865e444c194910d0646443c163832d22220c1c20b82790e8653ba08fc11f2115145e014930885c3012c396411f85c23ffc00f80190a2e470c888832d023e0202984c04b0092443ca8290eea3870b847ff80fb207e3eec06d91c3222604fc1979386a387036c0ad813101ce470a28bcfbb05c23ffc07d903f02b604c428b80e700f201d4064930922224e1c88991c38982470a9d9c391222d4e1e7dd82e11ffe03ec81f815b0262145c03080e705221cb4230804b085a443a984c0c901f640fc0ad813100c2039c0708f69008a1cb228bc2e11ffe386c70e83070a2e443c9bc910d06260c448899111027e10b49c394d885c33eec70d8e1d05c2443c9bc910d2a2e0c4488894e702520c4c88980e700560c4488883232116545436786b70d964edc02e80230052386c70e93b31e1246e41be838526a2163481f822b020604040e193090389545e170910f1f7604a4023803500c2545436794e92421545684591a581ce045ca3b8119081a469493554e9a116036c06694e8a6bb008c00f801900524d729bcc3230046007c00c802909fa0f740e3825f0c6a4de430d551381ae4442a88c4170d7a1d0c17942e18a2e0b84a84c11700521ce60ee926a8a2f0c2439c910c85c33eec0948047006a018439c910d058e542420d91172a1e018c399851709d60b8228bc0290a2d543e84580db019a44441c58f68aa1b0da488a5509858e) (ReplayFast.packedGroup 6 0x403a27fc25d005d0fb6167805300820c1c6c58d8909fe1dac80683170632403c80a94c709fa07fc9db83ed07e6067c9bc939f2762071419d85b70b191dae3b5836186c240423b5c2cf060e531c3b3c7670dab0fcc80844ff859e0c1c6c58d890ed64034071836505de531c31884ff070a0df4a6586d48ed70b3c0298041060e362c6c483170632403c80a94c709fa07fc9db937907da067c0e280af005d1d9e807831b2029066e0cd93828e9f059c7c5901107ee403c18983fd20111cfe2e483390b521632377c59f066a0d4a374c25d04be4812356c079274513e626e85bb23f1114e2d6944687f31fbc33f40ff81fe0dc21c0c7dd0d6213ca16dc59127a50b3604780b284f3164c9e6409b815e084404d41b1841246ba07fc5b701660dca07ec5c70a3d02de0748b8480c304a49c54019a4221dac229400d801a01fc03d80fd081a1d9c00c830d016e443a00cc0fd04f200647ff80f31f76018407381b1221e012c209911701fe543c39641b184f200647ff80f31f7600d407d903f00c253a427c94e9001a09e400c8fff01e63eec03080e7070e0e448889117097603fc085872d0d8e01243b790ef08aa07f48848651223103fe00c8fff01e6470c7dd40fd84f200647ff80f31f7600d4006807f00c2039c1c0910f016e03f488c81fd03fe0fe487790d52212444c024826b021a1b0c36392110ede0b6c22791170976444488a85e3293e3c241c380cb1ed103f607f910d036203f48898381221e02dc13c80191ffe03cc7dd80e70e7e194488441db8b4a140a0d8c0191ffe03cc7dd80fb207e003403b802302c21bba07fc0191ffe048c07e80191ffe03cc16b85270702443c07f800d00fe00ac0d8874f0bfa101a0d8c0fd222600647ff80f31f7600340fd910921aa09ec328826b16cd03f61c083f9221d02de00c8fff001a01ec03f80b722320c6c1669112816f00ac00c8fff01fe03f40ed911100ba09e40798fbb01f640fc006807700c2039c01181fd03fe43bc86a910904d60fe4889810d0d861ab43749343296a08540d894f106263c248868365016d0fe600c8fff001a01ec03f82cc870300647ff800d00f601fc70d8e1d07020c341849113221a0fe4a7d842f0e910e0602583809a3f08540e4438184f200647ff80f31f7603ec81f806101ce422c0ad91150e5a422c00680770046036c0698381222109e600c8fff01e63eec006807b00fe04d4889812329f50066006807b00fe00642068279025e1d9a13cc019001a01fc206807b04f21d9ea7d91128e9f533c18246d382064e32148c085052109e600c8415222e09e400c8415222e105c887800d0706444418b83911ed20b6c023811700c2039c9a886b50d9a1a8408c803721aa07ec93540198032422a228c65108a10f462d791908703526478442918196029207cc22b0b1900660238061005604ac00c903f0206040407a8fbb006a03e488880db03b6347a07cc019207e03d47dd80e728ee04ac01183d101ce52ca00cc0e728ee1b2c36786bf0e7a4d9c7b4801922220a4402e838101f2443228bc35d01690e061c594df222d0a4600c9111008e04ac07394770d9e4d9c7b486cb0d7e018407c910d00724844184829081f344541fe93ad1f750066023812b01ce51dc367801900c2036c91a84c122264454a7580f780720c449084019801a01dc03080230056056c0ae8fbb1e12445407b80f90da602d488683690072444406d81db24210036845800d01ea40fc1c091130282145c00c8f6901e63ffc9b3840d29f50e0684580191ed2033400680f31ffe04ac07a903f008e018488a83fd221a00e418983808a2f422c00c8f69019a145c888800d01e63ffc095804700c2039c18f832b064a443c889910d297652c436740198a2e444407080191e125434a704019801a145c888801922261d3c88680f31ffe422c09580f5207e011c03080e701a605743b3818d29621b3ca5d9503221d006600f801902820cac04047678e9e443401c800d01e63ffc845812b008e018436e86df0d4252c418391130282536228bc517007244343a7c00d07fa445228bc02b001a03dc07c81db2116036c0798fff025603d481f804700c21a4491b851726a23da228bc00d01e63ffc845812b008e00ac07b80f903b6036c03086910a2e443c07a903f0e9e3c2400f801901be1d9c8898141064202023b3c0e700c200340798fff211600ac07b80f903b604ac02380db0d22145c88786c9023610549d94517801a03cc7ff80e7211604ac07a903f0d9248dc3a187672232018401580f701f2076c3a78f0901b6007c00c80292976145c889814126a23da406f8081064e443416382f48ecf00ac00680f701f2076c84580db01e63ffc095804700c2039c8d286910d921d9c08d910f081a52ec889814129f946960068029007200dc88690d509fa04440e3476781ce00340798fff211604ac01486c90232541493541db860e0c64185911903b6443a3a7c15d0066036c11cc12b29a9076e70d8e1d06220c5c886911307f2047e9db861a801b1d3c11c80fb207e003488c81db22260c6c08f8fbb00c2422c0ad876722221304a644e198096490a3b3cfbb047203ec81f908b02b61d3c006911903b6444c18d811f00c2039c396804b008a539c887474f8e9e443c11c800d2232076c889831b023e3eec07391c32212422c32880db019a)) (q (ReplayFast.packedGroup 6 0x4c52aaed23b23ee4bf2aadc5c9077617922fdc65d0bf5556624f92c30f51555e2e291e2aaab45c4a225553877654c4a7755518b7a164c95153d9a7b21f529b9c7212aa117ee9b985fb24761f8caa8c7e927fd4dce2b59372a1df43bc3dc54ef8b520eeca77554f8776553619c8374aa97167c63852dd835218ac96e5549a4fa046a76cc16d1db1551ea3e9434aa8b0e841cb550daa1a046aaa1c62b2a8316b4284553f808200fc28453f78a4e4fdaa9ecef121560d44853553b8ca242caa9cc63f175d54de3a88352a61b137498655358a4e1792a99c109002a1b0a388c7110fc154c61c68398aa5f532c05c552da3ea54ae2c1861aaa530ee426c54eda9da0aaa8fac25d23e9549e27f861aaa4b0e8426c42df89da0b7aa91c05100a61492a69c5bb29a5548619a8356aa3f070450c479783aa1e5a288c5bb0a5e18ec288551d874e034c2ea856506ad546e01c803306b5546661e92f516a1545e297863b0ca95456535931514e5544e570931515d1543e1a1950eaa230d241a384ff005e06d413e47ad89f21eb2a87c4a908fd543600a86ceaa17171c1f5550981423c82a83c46f0ada0aa281fc00d02b6059c81f8f092a0b023c0ac4fc5a14e059c7e246ff8dfe1752a81c0db246953f6935878b8f1617422b4c46f0ad248ea977c7010f0608fc2e981cd25dd1a4e3758692834f09740d354fb84061e42a7ac6610eea1dec91d87e30ad60ab20d3c20f034d53ce2bb858b046d18ce19c8632a9e300fc01d822ea9df0ce41bb54ed8bee1e42a75c5770bc953a63258792a9cf02842d18226a9bf3f2c7908167215d53560b690aea523075494854d38a5e174a319c3b907350b9e31982e6a9a31e0c2ea54c9835209ca765c16902d63b2aa63c33508dd5316a6580b4a97f05a40b58ebca97718fc4e354b98b2214d4935878b0ba552de2b8857f06e152ce2df85d285cf16bc28082e70a055266a4c908aa7ef4fdc28054a9a04a059477654999e12057481f54878a4e06a4281547d80a60c0401747598eb21eb2a23c52f1a01510e191940aa883155c281540ba866155c2805409a7f601fc19481c30a054a4631d85bb0a5e14449488654a803165c11342e783720b9a9fdc5092866070a2b7c3350ade1e443f187770f994a6692983cf093e4a643f353f1811e02e298bc5350c421644a2287eb262e08c29f3c5fd27cd4aee10792baa7bb1ac43c184f10432174a9e9c0c5072d4f462b391e2a787166431284f0a3eb186412f91f509054ee617f839487d311f423f83e9069200ba1f3c3e7068e11ea969c33525a64afa0d3c1b5034d4ede29a9365a6ca51129dac661290d4ece2de8591288a14d49e853b18a56495a9d7c6290a6a4e1a9d3c3e128114a0e19a9282a74719742e282090f221c8c3bb82ad0bf211ba9cfc20f04614e3e05082bb1dfd4e369c3938ba68a5112951d2a323c54e2612b82af27e14e1e14a863f0ca94e1609894c88edb04ec3b6533189ca4cc28c3c4b7230d1a0626e8680a21f164c887471b83e21c6a9c1c30929a534f62b98d3ca233191488c44fb863613ea91ac0ed24694e06a219440a6fb04ac9da5379826e4f0a9bbc32f274d1c563238714a6e7158c9b944cd891e1332924c63124914dae12c93f0a41316f4904436186360d8270ec1331c394d9e09994b8a6bb03449a8535381a2492a9a1c12f29754ca609893aea51718ec945419989c20662092c13f02493f7e0ff8fde8e6b07fc39a433f83fe4e1204dc33f01354c26088935ca5ff07fc9c052e783fa5412967c343297d49fe0f39342a4d716449ee52238ae652a28ebc0d126a50ece06e83b28f8319043e04a838b262a0a8e1c63124fd1ed609487b48f6719043d951bd8cc2475a1c6c08d071946e631992cea34b16cca005191807e46f288cd40b0cf5443e954920889ff097c27f510d82ce3f02884c135296d43be3f187e10cd940560a6846ca017488c155500988da46ac33c50038ab615849b84125885e04927ffc31701ba1a427fcc0e30175141e31885069fbf0ca4a854d8b808e04bc350476783864bfc0e2474f83da13b40cb81ae8e7315dc1cd473589fa071a27dc1f908ab04ec35043eb8b5617921b0c13b0ca2115208fc0390e6a1a8400482dc80bf0d848048313201e017c3b38f8a80bf1d3c02f805d023e1b6c0c58fea823f1ce4769874f00be017435486bf023e042c10a937c823f0d848048315202a3f7c0ff874f0626403c184900b00be0c1c6c58d890d7e043c13193fb0386404427d802d033e0fac08f4fdf9fbe3fe2357d3290d5d3f7e7ff87391da61d3c10d93290d5e09ac8014e1d84d6043a39cc36120120c4480687391c3a3f7a3a7c7391fbe0d848048311201a3fac3a78ed31c3b40443b5c0e306d24dd239cc36120121ce47c58313201e1d9e1fb90108e731ce435e923706c24024184900b0622403402e83871c3a02247a147399fd6056c075805f02151b562b8858104610d861b0900b061a1b521b0c767060e0b3c3b593b9070a362c6c483611da6038ca6587389c3b0e1c9258f4286c30d847ef80870ed6017c02e83871e86492c35a86c126ee38721b0c3611c3b38747c54f698132025c2c64e1d87fa40421f6c63103b50d863b583611c3a3b4c1f68ff9059e017c02e830705de13ac7ff94d102ce3faa70ec76b011e2e1607187388ed7403418b86d58daa) (ReplayFast.packedGroup 6 0x27842de94450fd6165419a88110fce462c3ce863f04b21984104958b26e246f43d28a0d02a2053c2f484df09c250d49c692bb27b11eee122898e8f4f20843f794450fce462c3f4877d0fd61ac42de863f04b219840a690092b1e06c48d782a70ac215ac15888f10c424edc29a93c926e61eec14c829709e20c5c1e787a7089e1dbc37648f1829a0a9c1588685162628ec6348ac290431fbca2287ed0d2e1fac3c185bd0d0a4694ae6882113fa277c2ca83a50ba2149c2978a01262a27bc24e95d290431fbca2287eb0d624694ae6882114fe2c5c9e4926b074a00e447882c894ff20843f794450fce462cac787eb0f061d4431691a52b9a16b496e8c6714fe31a45ae4c678b7a09642ca83a50ba2149c28082d706b60d4c2b6911902ca0ab258bc8210fde51143f686970fd61e0c2de91a52b9a319c2ca83a50ba2149c2978cc3192a130c2238b16992b127458bd31519292a5e3f3918b2b1e1fa43be87130e1e18fc12c82950c460ac4af1827105160a349b895d504dd20863f794450fce462cac787eb0d6216f434291a52b9a198454a8c650b6a16544108cb709b64f24a0a926a9043573434292dd18d22db23f7c6850d06469431f82590cc21fbc54b88251042283c4f3849b066a48843f487e70e261df48fb846d24e647240a8814f0bd617d41e98b1712f626542e282090f4a074c14a89ab18d2166c50c4c69abc2114a0e9c63f05160a3432b81d3025e543258bca0f093645f44ca4a978fde1a14341863f04b2053480481b1162d1fbe3168683234a57346348a030fde33142d6845325ba2dc498d8a972bc307043db91b8a637081cac782b50b46028488c87230aca1d4437d835923134c6c8c447efab9a1a0c8d28c6914061a1465d863f04b2198426d86210b360eac54b87ef0fd61fa43f6879d24761a5c1e695e12bce13142218447192e12dc585941927624f1aaf3c63f2b9a1fbc3f5879d0b6a1cac26d86630cc2127464b8b0b0b8a08249d887910e3e0cc42e59347a68e50d2af0c7ef0fce462c501825916164dc40af91bc8fdf555c58543ab8b36081cac782b50142578488c87230fc615943a887ef06ae12ec91043a98c7e131426183ab07525794145828d0cb207b411c55e585320a5c90942c9a88a1fac35887e90c7e096433084db0c424ecc9db93c924d648ec06e8299052e0ea41649294a013053424d91a320114f769ee936aa9f749ac9b982d708861002a0ac34d29f64c5a9b9c62128294b762d6863f04b20a5431182b126e61c3c3be826f25ba4e1aaf1c63f04b20a5431182b10cae1df49b955e18c4218fc103958f056a028488c87230e4215943a886fb0efa0d648c484ed0ca54da60a29368abbf53840c25009855a159c2b69008abbb096415691bd040e28faaedc1130101576616b8408abaf18842cd84f0ab5b2a6cad68a3e9497575c52582b112f5575e15782b51355575622381af0da31b443da41af832e06baae9c4470985574618d86a0ab9f1f8c3f787250ef20f3c24f86790aca11c2ae5c63f0c3e56ca945c49b23911bce1ec94188dd70f6cae541d9828a543a0d7c6f30dd6076494581aeab9b0f6cae651d18cae041c8e855cd89164b3aae5c343090157261d293c8a9eb53d423755c7829a531a2b4c14d0ad1570e1818440ab6b081cae1557d96ea2a6cabe8cd6ab670964801866b2b6656d2ae2cf132132057482455c38b7a4462ae0c2b1159556fe10385bd048a446415a8998a7a34f4415646a78ba617447ff86528a3f1374353925685f7151c32585c705f6147aadeca9b2b1e281aaddca4f056225fa9c4d58f271226ba0d8c5c50361096e270825b0d49549632985d108865492acdc3e10cca192c981959b086d56e629787b2ab6f081412294e68d37082415a80a1048a0a9434d9400ab6b400c95155b38faa159c8d8867aab630824ac455af843a05ac4ba530389ca4c0aad6c14d237956ae0e091b906da08baab9c5270a5e55caad4c2b529cd569e3f38695257d568e80195a2ab4b05f40bd925eab474a8c2b39588ab43096415655618c965582ac4c67105494f6616188870e611576ac4855d0ac64f648e954fd8a6a53f29eec53527b94ba626d92e9257d567e17e82d4ab3b010401d8378a5230a54948557daafa5112acdc25d23ea0c048d9530387c24c0aac7c2b526d5120612c847b0902125c0a2958f234d56661039118ab2f0754390871305154bf63418c3483231f6c3ea923b238a4bf20c7c18f00b60642acac7270559564e2979233a37a48cc92b52a7a54e1f22ac8c5bd221d4f6e29a93db24d5563e8c682acab1b159c156558b83aa1442ac4c65b0f7648ec3f387db26b1561e297850ea35718e48ed47a98f5246ac92955859ed20562aaec65f0cf21fa4aae87e6ab070c0c21c54ed856a081c2cb94ecab0309147184a4985620ad452453718b8a08249b8557fa4761dd4234557d8fce55ee8c59388802b005436f55798b0208d2abbc5a50a014d669ac91d2aaeb16ac11a5573a62a2832289c5c10a251c7615b82070b421c728ecd1d90cd955c610482aaaadf0ae433650ef856643baa20c5910f2150260e19409288155b630084e3232209f2ab5c0b5045d55a605c93f101261202ab3c497260954b625983e10cca10ec0bb952d23d955960ad8fc8aac705148ca54358606192c2e59434aac30c0ca1a555f8a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c3f680f10f3a1c4c34a869703a24afc40a89ff02a2126ca1283d313e6074c4109257142e171cab0447d931a1f4c4c8446585660ae498589a309360ea491085990fd6269c3ce924f0a4e15144d49257130509c6ae582b90c3e18fc12c82710b3e119493493050aba1f5424b83cd22e246c48f195570ace0ab40a2847d131910460d784b905921a22138c2710da218fc1ed854103824f849cb84108a83572c15c87f504e20f6c31f89e309b616642a089888feb09c41ed86d1141a572c15c861f0c7e16dc19e92712326120424b82030ac2082491090bf0fd61ac44ca8231046a06a40dd80b113221fd427883c90a56264a138c6d1141a572c15c861f035e18fc13889e713be126c1d492210b321fac4f1879d25ea149c2a28989087f495c4f24271941a572c15c861f035e18fc2db9193100e09c44ff84db0b322634aab87eb0d621e7422693b1066228042e383bb0bca0dc42939410879318d427884f30a4e0b5c1f584090792576a138d4f1232616dc31a8a0d2b960ae43d3861f035e18fc12c843f02a2053c24d94250752488495592b30f4a16643f587e9079a0f4c40c881510361e74389899103a60a6414b88210ca6495c221844b142e1014200887b0a920444172827101624f5a43dd12d28e6433a410c651098a130c06d83192bc9201e5018a190fa716641d446d1ab960acc15c861f035e18fc12c89a10da2268c19e87bd8aba0f34240847b0ac2559a368d5cb05660ae430f863f09360ea495587a50b320f3436889a68f4b1f243e3869522e24d62398c3a109851b46318924f05da149c95284008d4f478c0a2958c8d2717249834541aaae1ef43f54411840612021d4c49b260906be16488210b9a06bc34442eb825e351a0ecc0370d2652d20e8c049008e0a3a0d7c821141a076410a81af104251143f582c90c7e09640e8882f105a0bac0a8814f075226bc2088a1d232627ac4cc8595066a4dc422682c309be13843984411a88a1fa43be87eb0d6218fc12c866109b618849d993b7279249ac9b9923b01ba0a6414b8313079e1a8a1d4c14f02a220b441794450fd21df4389870f0c7e096414a8623275e4e1c1468657143a149c29f86310b62493c28189eb0352165419a827304de442403082a30fa61af426f92e285d70b240d8899884e318d4200840505d6576a0e8c2c9029a0964a2287e7231606c4156856d041608342b091f70fd21df43f587830f3a16f423787a9079a17ac1ea83d30c7e21fc43d8b030d16115c4088b270a22545c29781d105321a9a0ecc821141a06bc41094450fd616f4164866103b225fc10385970f4a46bc50e8151029e09c43c8833523fa27aa138c2c9105a20bc41084df09c2263a0ecc463288a1f9c8c582c92b1e56b20d7c821141a0b2413881d9104206bc164863f04b210440a28541161e51143f581450a8218d43c187510b7a1984104937102ca0ea4664919325ea07048dc8c6d0a4e0b5c2ca85d106b20e84198822f0daa12bc2fdd4e107350ea6a2287eb0d621fa42de84db0b224f2493583a90f22123c1a68c6c8a830f6c24284a908f9104616481b1094e2c3a0ecc82105920764138c4a7140d0766a2287e723160b24ac784a7153506bea2287e723160b249c481d9100e188ca2287e90e26096431f829505160a343be93af0e1e4e1c32b85270a82110c0d78a07143a0f6c24286310b6210142818107299106be3f4877d0cae1c3c158937104de17ec13881af08221b42403c2c9100d0766a2287e723164e242e695bb2afa4b7c24281d8941b187cac8498f8d161b640c795bf1b89208641095cb0572263c507898f1042572c15c87a70c3e18fc4bd930b132a09645068a030fde279c8c98a1909b6166453f4a0d83620514aab87eb04120f6c24292150902279c2bb83310b1631a4a8f8230931f2084506868704b218fc30f87ef2b960acc15c87a712ea26944f091931416136c2cc898f14ff0964330955703621fac53f87e8992b4c3c2384a0d90421a1cae582b90c3e18fc4fe898f2aae06c43f381450d2a485493489e090430b244108a0d19e531a626d859b0899283616484a719ae28ac0a681b116591bce22b84ad0de5208616488210d0e284c164814d14192c5e31f82590cc24dc4aab81b1056a1fac3f48a1d09b618842ce8a7fa476119c226482185921a1c65f83db104128360d88b1a904332fc58d880ba6d206c2266c4cd24e1201e2538b748fdf167c232d30524d2157423287d522e246c49e847bd8412113419884808f4f0adcae543a98efa0ea23d2c621288a1f9c8c587eb0b7a165c9ee444d8cc2171410487908753136c31087bd29f50b268d287ef0b7a51143f587ed0d621d443c1869710421e9c3d2849b075211349e4926b074a00e440582c8875320843d2849b0f4e1fbca2287ed0d2e1fa43be87130fd61e0c3ce87510b7a18b48d282590b5a1eec40588070752110c223898913ba562c1ec89e5102312dca0c47bb8b2a0cd41d293f70ba111364f18819102a165419a83a50ba217541ab84c3098e150429f80d5089a484a3d2c7a710421fbca2287e90efa16f434291a50c7e204c40889e1066a1e94505862127664edc9e4937305320a5c06e83a325321a8a3d2c821234a1a143d389e1066a1fbc2ca94450fd61e0c2de86670b5a4a644f895730ba61eec3d2898e91e3188c9c347a592ea) (ReplayFast.packedGroup 6 0x16b4293924f18160e944f38c328f7718b42da8ae924161fac3a887830d0a46946198c0b2b921eec61e4b178d0a30ca57bc685188e31346258a7f15ee443c5d34af798962a5e30f8c4894ff2ba42e28c4c947f009401481588de34d1492941e783ce39320ebc6cd0de2075a512c61b0da611dc0ac4a19890a136250bc42b072d280619c83bb06e11f963f2925693ff008c03a81148dc7197c93983cf0dc5279e248916c93cb149c4d1d3c31327381c95f498fa3621e3a4c4c3db259d260e0a683352a4211b425f817081df03bc9864791866a1e424bcc6172ad90b7e18a82de92ef059ca6a4973893650924b3c15f26f113369248631099924a633293028a27190428949018b52553a43fc59d262121f68bd8081009a0e5a43dc4bf29c519a609b8668904318849f5480b80ee1562403c5b522d91fd62a2924e8fdf14ac68246718ce24b7a3e9c2b1056a29423dec2592b2e10422b5c7750ef648ec3f1856b05551e9e1dd83948f4b06840f1473181b25472394c48d0dd716cc31746d18b5a54fa353c5450a091a063c384c28b370ae4ab7855da43e10422a0c5bb0ba1120629a8a1e88fb4afca0f93b0887f0b5c29392788823096492643d7895654a21e4c4db26aa4dca1d5c64b2b850ea62a8833d8aee45b2164c52707420faa14bc2cf05dd09c68c591f7192906be318943e81e318fc16481af04e20a5c1d4829701e209c40d782c90c7e09643f3918b2b7a40244bf833d162e266219ec2c90fce462c0788271035e0a5cade863f04b240244bf833d249e149c3f587830f3a1a042e29257144a151423e85972b7e174a19ec49b13d645f44cc4333818a0392161c5c907310a5e0788271035e0b2431f8297288a478c91095570a82499424b849d133228fc5968b2116060eaca168af6852f09c416480f10fce462c0e895dc84e70e948ef41d3874a16542ea41d187b64da20a3c5bd0ba103c613881af059218fc12c866104e6051c1d486810d4e1fac3f484db0c421e743be923b27620f3407886530886111c0e8900919a2204464d41d1879a289440889f881e3096431f82c9035e09c40a3868104e61a9c1d487eb0f3a4ec4330862109b61fa491d853508fa03c4804829719a103c612c863f059206bc138814704e61a9c29a847d07521fa438981d10d021fac3ce93b10cc2188426d923b036203c43f686970efa20b45038a25093605441e983cf0b8e1b440e942978b8e24a4293853d0a761e9424e843e828f09c40d782c90c7e19940a3944523c64884aab85b924ca1274596834309ca2c0c2d59346828f198412c87e9052e188431f84db24760f340a3833d0b6e1f9c8c587eb0d6209c416492150912051424081b1054e080c2b0899910fa220415893170aba2cb411a8231016206a40dd84f1079214ac2e38b26852f051c139827105922c840d881452429051e20894f10b56096431f87e90e2607443f3918b0efa1fac3ce86b108c609cc10a8271035e0b2433083db0dd6136c310923b0e624e1c32a86530aba0a6414b84430896111c31a82c3028e2bdc4808c612762321416cc4b32b35051e31095d70b3606a401b84ef046208bc16c820304220ab405a814701924bb2161c259133227ac9b881b118d20b0c078833307ae1ca2398c2c904e21cc44058af68e631cc431f82c9035e09c413986eb0a7614f4293866104b21fa426d8621247610442d587e723161fac3a8859b068617241f583a1078e546c3d28497090605149ba82ad040608d23d2c52707d60e8431f87e90e2607443f686970da2131c261828d030e062422380ef2a911cc616481af04e209cc3f686970dd614ac29384110fd6266451289eb036231a42e3814506620fac24183a1092e12c4261844713f11bae4058b208da3149c328873107d51a9e6649009143911f666b90091455119625c868884e7096431f82c9035e09c423e8681036217142a087e723161fac3c1879d0ea216c4318827308ca4bd48c9852724ae1a9c0a68c6d19a2319c2a28cd68d4f281c4f58a250a8a1eec51546819332402458742738c621fa43be871304e206bc25c82c90c7e096414a8623270e0a2c32b852703da111c9278503152e12540d4827313f111f62a0847d0fce462c3f587830ea209c40d782c90c7e18c42ae92f5038246e48c983430d0208243db86ea8d03149c2d8899915ee319c59685c90a8a1eac59394e10bc61a022aec3db10162b2a2a0c271035e0b2431f944523c64884aab8b2d24ca12742a29315160511f6311829504e206bc164863f04b21fa4389877d05164e1c32b81ed088e2a5c4fc89992ac606c2232cb75201226ba21fd315193509ce1ec870f0efa474413943a9a442555c24d8b0e84e318fc12c861f2b961e9c15c8271075225cc21f854112dd10fe30f863f067a122421f43a98f4e09c4ae582b90c3e06bc31f82590fde126c1d4896f244256442cc87eb12f625dc3ce924f0a4e15144bc925712cd10fe12c87bc84e3572c15982b90c3e18fc12c8a0d08ca09c42ae86a708fa156c2cf86d123c64bd43f585270a8a26243ce843e8da3167c2cc89e28d4f15044d0455d93ce15062cf847d868611f2138c465091209c223ec55d079a4c148e984970faa120c8b891b10d4d119612c863f0c3e09c42ae87a5141a572c15c81af09720b2424a85b708ca464c40392bb08fa555c0d887eb0fd2)) (q (ReplayFast.packedGroup 6 0x19c23043e98b92014c026833924310f9e1f391b307d11c4615f92eb0e2209d223dc47b093a127c65d447b9946126c64b42d188f6160c2c5857708ae12141f082d0836f16c40db939e9433013c029844085a3286420284030c620b425bdc3b906e51a36346924a9433115c332943d14322dec21c42d188ae47049d383e105a201f418e91b719a21012627c5b727d92fde05a80bb0b56532a5bdc38506fa1632595c58b0af25672514c33905ca567a3c4c789189d28462da86768f13284468c878919aa46540a28b2a942328443c484b519a9284668c8b7b195a12745fb8d1714520ae45084bf78f124b6466a4b2b965606c45fb4aa187c20d0c90e478994522dec68c8c4f19e21e2468b8a29189e05345bd8d1909362a82678cc4f16f6346424d87790fda48845fb4c89856a4b22550c46d066a4694644429f8fce462c3f4870f0fd61bec358859d040e095c1578629035621fc33d822304de443c13a84f3062a07dc14f4a119a3228443818aa096f70a8c5bd8a2899cb0adc1038cbd8b8a17ca5c8c6432b9d2dee5c884a719aa313c0a682b9189e2cac1048b7b0551312e2d082c10cd52e463428d1696f7487c550c66f154219b2558c2bf240d2a863138b910c4a340c2d0859f1562464c6444a118cfa2fda138c49f079e573c13882ad0fce159c33c46ff8b2a16fc12286ff29cd0a8e1518cf116f64d1a151c2a3197a2dec67b8a11154230de2da9412942333e42de8a11186e081c15a8c4a97c30c7c1824b198c6a19942c183492a4d1ef6332952b09050d6e32387bc85472dec67b82a30d0633c2151ccf90b7a30dc58c82a3142205348d78be0854733e461b85610ada0a8c1ad4b19986e2c646728c36a68f1a0c67b474989ca192c18185cb0756186c292874903454d1626d94409633082458c53178faa19ba3e8c5f50bd217bc2fb87d086b74c5c3bc8c3708de17d49d18b1886ab0d6c2af8354a60b1394271855499db1f8495f4ce599f216f46254c7584ee1022625d11917c12dee625859f18ea166467285a11542464c5bd8b19186e0acc12b8c4b0b3233942cf8c75268e33c467c93710c821fd46764c4b986e312c98251ada35a1f52982cc37260a159c5f0867b0fc61f84337530599f24d143ea9171260a478a2f9c5f326aa17b49b75355a3c6179c2f9534799f22f842de85930c8a478c3f38695268b28449ea8c36a62f33e498b8cf10fda4c148f2533f8b2619aa98dc64527fd4c5e3418cf719f21fb43928c3717c209643228c4b27fd4c460ff81c4a5734ae48c7530f868e0b5257bc3cf093e2bda94bc59f252d4c2e047802ea5874b0c23653078b324cfa982c64517c14c0e2fc85f10e4e320217ac2f50cd54bb631a803f007a0a02971c3bd28d510768c88525174e148217ad21f0555046620e841f05ea0a1c9d4811880b31b04347805902111e9e19c87a6a5bf0ae4ac452dda43e4952960c1a9134545ae31e916aa56f170c28752b18ae20e52952c19d0425264e2cc899309dd499625686030bfa1174090843aa4931a1c516521d8b960c0c1d58175073d3c6e7e28f1aa3a318e48e84bf397e6121a8f4c44326e5477e17887b38a561eca8e8d38b26e546b68b8920aa2fb1df4952512d8b920e52887c22901aa088a884cc2d217f03c45eb4bf381e22fca804d1c52561393619a92989b8b31440788bf89a8f03c45de43b58272036c1da4cf385fa0e52668c6030bfa4f8a662c2b514c9330e07889c487ab16dc1b843d387a60f543474c958c7246ac9a29372990b4c542434789829a126c3c44c678e0619fa626c2b72b65312e15c8a10989344547ba823d21f919c615c8670988f09241d385d4987b19145ea4c338b7a19fa613c5290a81306632295b298170d0c2414ba7864607fc2ac4b51a62a178c95b4b278b26480a58bc63b0b2614bca104ae98b261444a0f91d2952f1df49b94a7fa3560e948d64a7383ea4b124e9c321060923362cf85f10bce47a48e445518f0e1e148fb9171251617c48d344a98b7a4a62243c487162e12a43418486895312a42438551183223343c391f724e6274a466cc47090e23344e9d5cd184d233625483a50aa2306424c88cd0985233e24e864323b512a64e98c0b090e154460c87c709261bac3418c4916a231346238639088e4dcc3118c3d27de194a243cc4b090e30cc2a88c19095223362238c488953312c2438c33189a154460c8643093a233c46684a90986131406d8a7f0f8e1f5495f8c490c3e4be432986570cda29cc293831903f204dca8c82bf242529fe62584871866274e62685511832190c24e91710cf2171457444a9952e4aca243c487189911ee1ed848508f5121e53f8c0b13a6309c1ed84a9090d274e2a88c19093e0f3c4e98c3d0c4a2bde32192aa94ff29fc2538c2694ff274c61e86250aa230644f3c49f2439274e2a88c1913a6121461383cf093e4b0462449d38aa230642538c27093e506c605924118911eee31885028aa331345d3864514fe15443f391e28aa31544625869513a64afc9758c3d16a2312430f926925f2302c8c98a728aa31a0c62385510672302c1a18c2706622e9c626864514fe1eec57b8c328f77165424d83a50cf21fac3f387ed0ea247dc34b835708da131c0ae89d28aa3311c5d384b7189a29fc2a88c2718921eec5398ae90b2e482c12287eb27661e0c61e85d30baa) (ReplayFast.packedGroup 6 0x6b49648d330436387a964c4e909ce00ec985424d8e12399470280351ad638d40998eb31a92011434e86a90fee1b0c027857b09c615cc27484e7007e387c12682630212039c00580eb005e36b40478d330146085498891911ce6179470485cf047a2652126ce1f008a38d4099803509c613a4142946703923824739821504993ace3fb86c3009e38d409992c91bea00fc5c78dad01d63acc08452c98fee1b0c70f87091cca38146b5804f1c6a04cc01a826b26ce04246d6800500222e3c34e803b0dca34cc10d81ac8fef1c247328e05006a1c247328d6b1c6a04cc3fb92109a1b538469947f78092382471a84e31a1a0a146fa826b0fed3436083861709ca180468682809ad70c1c18b830b1ad639a25c4c53517114b0604380d50145486671a8eb384d23922384cdd50e12036470f47099c6a04cc384818a9c9707d470f47099c6a1b7436f87091c9637d490c82631d65486671a8e1f03ea04cc01a84e309d2519c0e482851ce6085470493990496398c11e83871a913ace71a86db0d7e04cc0874e4b8db61afc70e4e338d7e4eb2702c0dd1c3d380e20684e509ce105420d8e6913a6398a6d4c04903da1a720ebc0c303ae1ad26c4c307271a0c3c6b5d21d1cc5351606680d91a8514a629585290f11279626085d08fdf138c27286870a9d0a4e27284e30a9d09fe271829317da09fc60084e517ea2ffc29587ef09c62fb42c286170ae618046a247ef89c64b045f6427f8526185c271857309ca13a4300872b0d061a1453387ef0a9e2f94964867713ca39847188ded038a09fc10e807f07ee34eca4f948c9a8b08c413e8a6724322d124a1c03d09d2139c04a80f5005d1e7e04394048f33081cac4452d89ca13a40fe81de852714b43cf89431c661e6430486150c2e18046b58d8905264bb413f80f302ee05fc0c091ef1b521ef46e88d45010604dc06680c115e22c4491b814d1c031b640c5429385262b326b5ce3309ca13a41448d6a8527139427482931ad7078c70242939c660a4c13184e309d20a246c48e031c0201ec09e81c71ad5380e1318e3309c6139427484e701e635aca3381c71cc201fc2868e4b02460c12700c17702fe36a46e88d45019a3acc91b86d9031604546ac4799809e01443cc4d0f99ee2e6c5ac82b9136133de67b82bf0562316267bca330566276a4f2c4e309ca13a439586830392153c3f792c8928714b44a1899b15e20ad452049438e56250a4a7c9e50bc9250e59a8af10572266a3cfc52d09ca2ca234cce331b9605a4a4094491acd14b629684e30d321e7c6228c5908fa315a49fd44900ca0b323cfc52d09ca121a3cccd890512381234cc4e509d2078c271872b0d061fbc2a78e1503aa2abcac08d0e8a5b138c272852d0d3224fc3958683155e343c2a795808d3314b4104825909ca13a40f185c303aa495c70187990f3e462c34c8e011b823814156824101b2259c05fc089017e1b6249fc25909ca138c6808d15127e4b74926493f89ca0ae4513452d89ca13a40f184e30fde33dc34193b71c0607e47008dc11c0a036409b894f127e256c683895f1a3a14b49e4493f8a5614cc49f8943279234224a7ccf709c613944a5894f1a02344c68a853b27930adc8c253b78412096427184e503aa4edc6808d150c42166496f88bea7874e244c053b79a262ffc0ea8b32a73f4e7c6ec47ef99ee138c27287890fde343a3afc75f06360c64741475f8ebe3a629d4c30f061a3a629d3c4e309ce51729cfcdc10a1a37b21c0c5990c4a0e0495f538d862a0c6c7345161a2c237b29c5d3891576260415c8a7aa7134e2462c82c113b54e2615b82b514654e1e6e382191ba14dee2c2857304614de6a1382ee9ca334bc72483511ca14dbe6928dc7043636fa691cda31b4a086c69153699b7e372c1338dd0a6c70cbc98252c98ae6161411892c91c614d6603c807726094d567148dfd043634e29a3c1f103ea37ba964c6010c2e09f47228dff1cc2099c10c8a50a48b07d406c8250a4430d94177521d89ca139c2168304a4330af492251c1891e0bba8b0d4791b7d438ea4e8dd09bef031c1cd4d1981be020268bc257056609ba681d4851d3d33de2728cf699f312646654cf799ee14d42948d1299ef138c27294471a0d33c66f6946d1b8d33566fe84ed1cd933460059328995b37dc74084ed1cc52e3e07d94a4970f138c272937a962f09a413590e2918f2e645c3852b171d22fe5188a1f0a56289a44bca27146214bc516440b8656102a39cc5710e711e1e1e793628d03167c30f852f283a49a2246c5fd0c062862220c441118e32b4029804d0919196630f8b16891b135c1cb444191d612e4033806b08c211044718cad0d021964461848d0f0d1966656844111c61a0424d8cd5195a014c028804f088618dc325848711b6225c90d84930fd2458488390210efa143414486588f0f0f84a154681917e11044718cad009e110c34088c3093633443c3878523ee45c48e4921b079a0eac2434cd180a60134aa284c28d0332b496c4441995a014c0278681118623ac66883e10882192c24388db0c3e49c48b988be99a312e464b468199e21a0445f8cad00a60134221839706720e841cf84c30b961e1466888ea8d0332b4029804d072e110c1d0868119e3126c4754cd587b22862340c68123ee1a548e485eb24d13346a068486995b12dc2678c9780d6))) (q (q (ReplayFast.packedGroup 6 0x9343af946927811c6e0c6871b01791d6e6db815b1af11c6e6bc86e182d239620c6c0111a6615ec2c1818d0f0251241d7c05307310a4e027875a831b0044699824d017a51a402084e909ce2e2c1d786e10526288402780f31b7a00bc046818c8dc31b8400843af875e36da149c29329211b86699857b0ae617921d7c6e101790a4e51080bd002213946cf871b246a10345f7418d831a3552126c4e309ce004419482ef069602f4699946909ca3a4c09c824d17de10347438317075e48ac227424d9cf63a4c0088329049a02f4699946905264c14186804b027201a40f281ff289236946d1803728750a4e74980bd002234cca3482930dc3057c72c4293861a012c05e813900220ca46998293260a07940ff8df71bf10a4e18680bd0272138c273801106520bbc1a582930b9a1b841db4df7806e490a6eac0d901a634a26e0d3a91cf20c6c7404d7f809601247054b8b82722e2609b8e3c970300dc0198d26831b02f405f818c8fef036ca3d471b9b7a3a3c6cf95030d8b3a64a578e80870326dc07889ca83cf13945c08b89171506b627184e5070102f600887f7002202f469f81ad1bee0ca49828dcb1b8e07d46ed80dd1aba04cc01a84e709c60ca4177804d0082160c2b984e903fa07fc6e08dbf289601240f38de107e60ddc046802f01ce043436186c524221c6c85d8289243a35fa0f3c0491b8e03746ae803508860c5c1268dd503cd37de6f28ded1b961fdc1f98de10ca215ec2b98cf10bca1e226fac36d29c1375627184e9042a4c449b74dad89c6139c19491c0971713945c58b8089df13bc1514d8f863a4702402c59129f91ff6402882b01e21ff26c6c59d056e496222ac30d08a9362615b866a9adf185427184e70c020bbc19384049ad7086493f4d49a74e01042bd85830c2a185c272805317de49b41cd83fd08660412699c4e309ce0c9491049938c4a264a3b2ce7d0eca104c20a8d8e8ecb39e420d8d94817b1d9405e80110af6160c3fb839a9a1b138c273808f06da4b6ca7b4ca1809e03ec964476580221d943fbd3a71bc91d9605e80110af6160c2728399060b12dc5f7424d8c2a138c273860106524de20d6c3fd1bc904762bd839a82130c8490e40119cda37540d6801109aa3992008c0111b5a06b425c84cb021239ba008c1ad09960c140d6824d1cd21fdc24784d5009e00446b7803d01e647bc04181ad0972399408e8d6b01b6113c3b28769246e1b749a9818d1a92057468647f79cde0c140d684b91b1a1fdc36486d909aa399406d8192860b00441828d6e970f182430a804f00a610f2110c04d25f506b60d684b5044124fe0a0870b86561182277c4e309ca3382110c2210d0639b40088d6f07ee125473483bb1cca13bc3858e348eb703cc8f7470b802235bc73683f71cd212541dd8e65062e160c2b98375069624fc2e6857b09ca139c09d8e1f01ba07d41db87570eb61da4385844f04a2103410a94ff2a6124fe73680111ade0fdc739893f1cd2194471a4943a9c20e6249fc2210d060a8c0088d6f1cda0fdc24a8e6907763994277c4c11ba9088627184e50a9e39cc51082210d110e062f1854e8443375439580111ade0e04699893f044236b2231c3691ff10e060b58e488443057c72441ad9cda00446b783f7035a39bc73484bd1ba906b673781ad049a39a427780111ade182430a86170c02088423187bd0ed634cc3c083811a911e06026894289df10342098be11cc50e0673794dd0f021282110c24d1cd206b473780111ade00f4304861509c613a41c0840d0876286421b813d01e60e1c17c91ef1a920114110872b09263fe46998033019613bc0e280171baa37d45c381391c3e39cc0f78d890d4513be03b86830795088612686150c1239bc0d68381086e0e1c6a48045143200446b7803d087603cc8f780831cd212541b4925f1a6600cc065822109c613942a78e7309f638d21c0ce6909c62f84731841313e2327c6fb8ca5092a0da42778a8b046e06a41c042378b0a15cc11b44ef89c6327c2cc862509ca328462587dd0d6213bc29582a29bef27c439584931ff237dc6994be189ca139c5f04df79516028462e424d80220fdc6b741ad835a399473780111ade12ec12641ad835a37523fbc0ed1c06046a384c0f3007a013c8f7857b0b0602341cd41ad802235bc0d68305827209320d6ce6501b600446b781930dba1da40d6824d87ee39a20d6ce651cde00446b78317089e380c08e80f31b19047673780111ade00f42bd85831c0636340278df723dd042606d80111ade0fdc7348139062e064c36e87170ed2047413181091c6904760088d6f287a3634701844e821304e427284e9021207940f581df1c11042614e82a10ca239cc2968e09051205dc6c64011821200440d68d331baa522c736876b1cca047473784bf049904760848011291606b46998dd51cda1dac70f80d91c6a486409981791b1a03a408e810c849b387c6ea80d91c6a0424008948b026605dc0be81931b1a39bc36c80e91c061b24a3b41ad821200440b38dd48213392c71a40118e12399471a81330022363407492190212381408ec0e9008e399471a8133006a139427386bd0d861b24908830727360c2c7318305081a0474144852d1c1100463848e651c6a04cc01a804f1ad61fdc3618e051d663524022869d0dca09346fa826b26ce04246d680e70022) (ReplayFast.packedGroup 6 0x654030410d821e02f41708131006a004403183f307f6138c27486db0dbe1afc0c69453010e34cc6508e871b2e12fc02380e91d36043474a82631cf60c2c90881e5038e37f40f78e28831b004403182e1017a1afc9d683f307f635bc1a5818d00c20c141948ca11b2d0ca6008806307e636da182c01100c60fcc69c410f821e0c14008806307e60fec6b783bb077213ba087c0bd0022018c1fd83f3060a34cca298dd505c204c4194845f017a004403183fb07e6514c6ea82e1026235bc1a586bf031a043c695826304d6519c6934329817a004403183fb07e60c1469994531baa0b840988d6f069634ec22f818d8d521afc0c6430586520ebc182829106ed0c1618c830486ef0ddc1d682e1270a02f21bbc329075a15cc008806307e60fec6b7858306ee02f41708131006a0d2c0438e8719420c647148d031b2e07dc1db804724510ebe008806307e63a7a194c4e309ca153c0088063064e138c27285cd0aaa01a403d8328875b02f406d80d91c450ca6008806307e60fec6b7834b06521d5c1d68e86865300440318583064e15ec1948395099e0d8625b8460865315cc008806307e60fec6b7858306ee0c9c020857b09ca2fbc74a921d081a0e6c04691ef01ce365c366947701790c16008830500c50c1e2c1857b075d0c161f98e86849b34cc03183f3049a02f2170c01100c60fec1f98d78832b004403183f30dc202f2043c01100c60fcc1fd875b0179018e17080bd0022021c9d384e309ce018c19482ef06da52541a583fd294636b429384e5060e3a0c6bb8d371c7a383c713803502ce07d402483611d16065418583051cf10d86505899314250c1e008808700c60ca405e84e309ce0bbc1b683fd1a42004404393a700c636b429380bd09c60c1c4c98a0b06c21012183c4e709c6004404380630652528c6d693a7017a284c18384058982388a1b0c0bd0022021c9d384e309ce018c19482ef06da52541a58dad1032282c40a8e8b098238e469a81f5032a111425b89f2860f02f40088087274e138c273806306520bbc1b694950696528c6d6882f105a284c74584c11c7234d40fa8195088a12dc4fc42e18a5a018a0cac011010e4e9c05e83fd103a35cc34e81670d520294005872c831b334405240a98af6160c4a140638022021c9d3875f017a138c2738b8b032a06340318e991d1e34eca4680db07fa0db46be82ef006a0c74740804b0d461a7436286bf19424eb46de40638022021c0ca818d017a2e2c9d3875f09c6139c1fe80631c7a38e46958d670982036c1b6803505de0c7471b804b0d461a7420b86bf1b0e4eb46508da680c7004404393a707fa02a40ca818d017a2e2c3af8063008a0c1c17084c11a6a37d46a64063810e00441fe93a7017a0d847418d771a6e036c68680630d3a38cc6d84361810e00441fe93a7017a19441b084c11ae634d41b68d0d29c252246d887f7072303ac3964361810e00441fe93a7017a018c15180db0fee123ca708d34815315ec271857309ca00d46bb86510bca02a2183c011010e06540c684e309ca01141708651054624f44a486870a510b8669b8df51a9d018e04380bd00221a7403186bf0ede0d846bb8d37275a34346da4195832a0a460fb81f91c2d06560f284e509d239140f581df1c2906360c680bd01a6004404393a70ebe065414883fd270a35f2148c0bd0022059c1fe8d7c832b021c05e8011052206540b383fd1acd06560088087274e0a440c680bd01a600cc5c5875f032a386471b4291831a02f45c58011010e4e9c3af829105c20ff46bb42e1817a034c019801109c6139c32882a31b1e0ff4916804b1ae10a460c680bd01a600cc5c58011010e4e9c3af8167032a0a44328882924850a461488e78832b138c273831d05de123c675418d817a2e2c0088087274e1d7c2728e8b291a06346b981951c7a07e41488e7917de10cc9be8d94852307e405e816701a600cc27184e900964e6434e86ab0d7e4ca40878e1d0016098c6fd8d1f0145065605e8011010e4e9ca46818d1ae6059c74580d300662e2c3af8041098238e40fc8195052239d4025869d0d7e15ec2c180611b22013c5c78398852302f400884e517de10cc9be8d90832b02f40b38011010e4e9c74580d3013a36c40ca8e75072235220cac0eb05c1063600883fd010f02f40c6876d010d02a64a385291271021e0ca81ad010e139427481e2810f063469c9461017a06346ea83070272138c2738011032a0c94177834b0c2a1804202804109ca13a401987d928de2fbc6e08d7f0d3a02a43548215014a0a440418087170247bc08880f50392348a5c0c04d1aa11f6605e80d3006604e400880410526020c05286a91d3e384418d8da88e3707dc0fa8e44860f065400883250c2a180420284e309ce0bbc1a5818d1a6e02f406983070d521b6c5c591bf01790c1e0528291010e353c3c08db4832b3a4c05e8e870022138c2738573031a160c1bb82ef060e51a409c871b089e1da436e81950edb34e40b58e58832b036c0ca471b817a3a1c00884e309ce15cc0c6858306ee0bbc18e8329060e01fc74f871b03f238fa38dd46909c613a438d80331702071c69582630ca21db238dc1390e3639eca5380db28d228842e687d88e3739ec20b84131d3605e46cb418d817a0044699818d049b036c743418d802206346998e870e3635bc1a580bd103a)) (q (ReplayFast.packedGroup 6 0xc41db803d007600fc020840300b2110c1238297074623f44488b2b231e50c442743a38c62325421988f2852f00ec0208b7b014d091e1db87db0faa1df48b882470c724dcc14b91aa848f0edc2de891724a6248a018c3b70062091c30e91d4848f00c41db85bd0dc2091c72691d50c3e248a123c6e724d2187c48b4031876e1f548b880310bce4792018c0310faa45c412386e70dc20e8c9058899076e482c2de86f087470edc2de88631c9a21a2123c7d522e20edc31a9445112100c625c84f70c621c7425387db0efa1f743c183b70b2616f42e6803110d2248c3f9851908be18e420685d30ba2194c32a824704920e8c09d86a28e3b13dc318871d0faa45c43ed877d076e482c43793af10f11c761db85bd1c9a13dc31886030bfa1f743ce889908ae1bcc255843705e222bc45187b3114d13de3ea9171076e16f437384f68a331f548b883b70b7a146227bc6e109ee1466434890724161bc227bc7d522e20edc2de8e4d10c6482c44c43b7876e13dc44686270fb249a43ea917110e2482c45444f7876e21c42e287d90c6a13dc37386e11222393448f44f7876e1e2430f86390c6a21c42e287d9007e010449892690a321f5429391710a0e19e449a849d09ed0ede3fb83b70e3a1d1441d471d8fee1f641db859f0b8a1c7442488c9040a17ca38ec7990c4a1c7440e82c110012076312871d24aa1f548b8920b11291fde01d803f0f551f663ec87990fed20561048cbc8f3300ec01f87ab0f3220fa3fbc7d90f3222a23ecc03f0fb221c447b83d1126a189438e88d28fb30edc3ec874590de218442e86250e891f661db803b008224043ec45f3856e17ca3ecc8f31b1a22ea353c5a5007e01043534799807600fc3cc80f110861eac4694799807600fc3c487ab109d1dbe12a83ac8edb476c3afc70323a91d6e7d58fd509823f5a3abc7eb0f06051a3a7c85500ae21223a2c64518991cb62de85d28de3190c33c9253093a227425388a08ddb0aec41346e7807a01041ec8457080d1b8601e804107b6121420446d18b7a3932359c639007a010420180590812110c47683db0ca61bc447746478c4200f40208403090a124447788ff0f0e16648e988ed0fba0f643ce84070de612ac2fe88f523be10da137c29504aa09ba2efc4b1154246522a9c62d24c5147e2f891da8a3318e401e80410c3e4b943ed87d50efa4714329916b0886101c1e683db07b24a2c4834509893646aa27bc5270a6a14ac4889315278d117e48f8535123910ce01e803b0082123c201841b89ae0dca202d1e9080d0ede01f80410c620ebe2d28508875b136c91e437783564e3a1b1c59f25050ca6837826d21310c9e75f8fa102ba3e42185c1371f850c16464805711bd0b7e2d08798852f242c24f891c814f23b424f88ee80b300f402084570805015e31586d080ab035410d874f0dda1b9c39986ab05be003c0534007809240647fe830500ae3b5c19380070b5216bc8c883291ff6408c800821b109a212c18584ed20360d8c80b4007860a406400385a500aa016480d80491ffa0c9c18280070b4a46447fd8057075a3b5a02cc0491ffa0c9c18280070b4a46447fd80571dae406418f85df052e40048119017043613b44254007808a3d2480c800700b2408c185837680b3016419380571dae0c1427a84f7202e3fec1d6c351108e086c8004377864e015c76b884d11f202844124059864e015c76b80491ffa40648c883291ff6408c185893711f213b402c8297202d0c9e02b8ed7060a01247fe90190b6e16ac2d8832920460c9c18f805920360c2c47c4327860a16c42db80451e92406414b9017000e40640248ffd060a16ac2d88329204616dc02b8ed706160d4447c4057860a01147a480491ffa40641c3901b064e16dc11685ab0b623fec19490230616015c49b432983fa0c8c28c8552864f01141c68f4880b30c7c18e901b06a2405a02bc4ed00ab405c004c31d052d001e1c3901a800b01540048007000a000c02b826d02da0164a03430b8b9e4002182d01900923ff41828519204636740228f490606366ca5e820307260e1c80d90010bca173c4398913115619244a980450092171412091c70cf10c1680c80491ffa36740228f491b361e94a5e42e1847a092a138c12b277909366618a2e84434afc4e841958c8e147a0c6c68513b1043e47889b2813f004416b86150c02100202dc05b00c6027c02e8d3f019e371a04fc08700c6016c011839d1bc9021e0318ddb01ba371a02ec03b09d2139c110405b810e035402e809f28de2f847108d8501aa389c20b8011058e032c6a1810d0f02016c6d2410d80220b5c30a8601080d027e04f808680bb021c02e809f81ae018c6ed405d8022021c06a80cb1a860e1c71082c71b0a01741c58e2d08360bcca618745013e1afc714806107ee3592043c0631a49016e076805b00ba021a05ec64504b209c2043d3bb0235018e06c80db1a8a3754711808d073a38a2008c011017a018c1268dd480c702f417081310022018c1f983fb021a021ca29818a810f004403182e1017a34cc0878ca106524eb43618087031a1acc1f98327243a39ec025813f009e04c401a80411d0e0c2c9ae92111aa2079468c410f802234cc08780bd05c204c401a806307e606543618e871c52365c25f80471d363a5473d830b242207d471f419585c2004403183f31b2e) (q (ReplayFast.packedGroup 6 0xac41234893866a16541d2889308d923f612e81c491f706942c6484784120aa23cdc347108d143e30d840105ae0042207c63d0f361df4986850f081e194a47cc2bb14f523de3418b9491eb18843a084f1035209f2479ca15145a0e944f648ef9f3605ac75c48ed852a18fc32b48e782da3bba2ebc595074a175a46fc6830f111e563ca835691a747ec0ee42db8a521e2c16d48c9a9a21faa45dc5b30b6a22ec7fc8675228d22ee33a8f20916b122c9ca48b180fa4b42457c1ff050115062ca83a50a8122ae2cf93f524e522a63af88ce914f13b47d748a5a0121f521d6c2570759228e24e849b193522862e085bd1649149697f8fdf0bb2149244ec27d04ba077228bc0e30456532c28b48998066035490848958c72126c33c4893898e0574a90456185661582448c0db0cae194c27b92c68ac715942b1957e8e9f19f424d92ac8bcf179c2f8874e911b126c33e91a70cfe1de498e41d98eee1dec3f181d883af07a40eb45fb86864664258876b0bf519f624d87ed186619f499187888cfb1a0c33e42ad84b20534156467d89361fb499187df0cf922260a68c88854f17e4153467da34e19fc33e85e70ab6474c5fe469f82761a7a441c14d0b3921f619a91cd24d121ee1e3946a90f318b4203487381421d4437d918906a921c6939814d201521be12294b28f23197c3c8486985d204440174863822a00a40e1486187ba0b5242ec28904e1216601980391e523c543288f2690ab00cc01b8039006a3ecc75b836d1f611c463138710909f167c42a484b909624e2279c4f3109e24e442e895b122a1a144ab927711f6167c42c874b22e2480242ec4f312721a144ab91fd094e23ec490859f066a0f3c42a874b238a11a424f895a90b32154253892090ab00cc01c932689e7213c34289570b3213cc3c691712402256a427c4871296251c07888a4909b17e4155484b8b32495470384f3806e00e431284f285270ae4243401b80360a4a205c01b0815212600d8b8e908f006c58c43e780360f9a421c01b10f91a4e00d8692907f006caa342d980360b6241ec01b236520ee00d952c906b006ca88482f803651f2173c01b05cd20b600d91f48dd3006c37444ff803613fa414c01b2899209e00d93d6904b006c99848238036461a410c01b26950f9600d83e4903b006c902433b80360cea1eec01b07b91f2e00d87ca902f006c8bd402f803600ba040c01b0101202600d85ab27ad20062e287a88fef08748c247f3843a086475247d9843a086478147998c2a576400847718b321884901474fa48e11aa3a2c6ad27211cf615f92b8876b0c5c1da47318b2a1cc2252c169207d09c6076827088ab012c22a42d1894a0b422a8c49b0aa1065e02481968d4f1894353469b8b921a6a38ec5a11b111bc62e293028ddb0ce497146e78c3e2ba2371c3092a01001610f800487c70f8cacf46e187c628a213ec63504f9001e0238006867f18d419f46b7826221ea359c6351041076633094ec832f065c0ec46a78cb64ba20c8c65f03211a6e19c95528cab18849ed46478c4e43ba314c63926c9109e01c9382823f18d421340a589364aaa007c351023e1aac0528003001e015a2e9c2c1057a26c22cec2b923b1158634a918b04ae4f342b082a48adf46b49344519a356496c93545078f5a1742170c1e9250e0b8227bc139026e195a140c6350501117e10e816525810bce35b873d2496003c17944338b22164c5f5441b80f201dc2ab4403806a00cc75a43b78c7a111c9b943a383d20c5c09d80dd0d450e462d58235045e16040d4894e84eb0e949398499238a1e14ae94223855e081c12b81ab0c5216743ee87db0faa1ac437d870f2362460c111910f0452345c13a82ab062a07d40b08133072100ae013802b02b10c16097812d22710a0e31a825f050501ce097811a80e31c943f187790fc211bc2af866e80df16d41178235033a071a036cf5320f208f4844405780720d44188929480370edc00d403f8822487c8ba403b8c3e1e22018cf61047a421a00dc0311106239c104805712c60c141598257003625442c98835279a1f548d882ab028a053467e892c803700c44ae803b007e1eac018830510b2015c0188963057a220c037806d003600fc038807303ba22d414a90db21ea06ac0ea92250d4e2532182c03111250a5e31e86e280af015c018894112ba1a0c4a88535110601c40398559076e224c14b94f110b10a5e01f82450356436202cc65f0add00f612c869a806353c4018884f00b20e8c01e8031048a1e2201ec3b700622244018884f052e00c401e803f03561bb486a403d80ae24ea018c071074601cc14b80570ab218e41db8059006200f401f8403060a0914a78874f108620f43108535048e4d9413382691f69100e31c83a300b2234c44682470562208a182c29700ae18e41db805900624ecc1828889048e0ac440b43b7807a00fc13d429780620a5a136c26d04d63c4a1d1c0310d060a5e45888df01e22562123c25726e1029e23c815880b3217443080f110f101061598814806300c41db85cd0cce1a22018c03d007601040538403083600f402080a70806110c01880590dc21b9c14b83b70b7a00fc47e861f0d663254293850711e5029e02c86e10dce00c41db85930b7a123c40488ef014e1dc40a688ba80b300c43188059091e0fd447e864711e5016625386310c6a) (ReplayFast.packedGroup 6 0xdd41a585d5011e056401480e701f6364c71d8521016e05a472940b7808e04c401a939d00c202dc73b86c305ce0a249088e0d062a4b9c74840078baa04c433285870aea198c25c8e8d09823a5c74e849507e60d2c73883750622001c73f82c705ba1ccc36393ad1b76023c0ac80e70cee4e72003c3211d1a0c441a580db026200d433180071c861a242e68a731c5d19de0b48e5e8bab17547468d7b09823a5c1fb8e9c8bab12f425f85391d0a0fdc6ba45b3927a24ea190c321085a150e09f84608a7312fc744452183ea389228ec5730b060dd2282cdeb0976378a27ed35d0d761b8a248cef702ca40b220ecefb2062059485844058c6a09dc30d435583de4372193c32706aa07dc0f490f686ab0c9c87681ed22150c9e0f581f903ea43ca060c18b24720302187c24d13b10b9e06480b506d2033406d80d91c4a3dac02680c9016a0d7c1b68369016616dc14480db01b2018c0bd81832236410487881e3033607742e590d703fa0e5428291252222147417f84ed02be099c017811f134d0b2e06f838d041e1f12152c62b0b5a510c93c429983ae05ac3df428d85320a340978656851702849934243866a16f45c08894847f058c0b28eb483af49441934199847a075a007c311001d06360788a2c81df03bc3418199031a27040dfc0f10f11063612181990d0606a4077825d04a616f414587eb0fce1d443c1918b059625ac1038597054a08fc2d681bf08a61a144dd8493031a26d2165c0ef033203c414587e723161fac3c187510b7a090c12e897d0b2e4dac34282a3059616b40df82e713d206361d293f30baa149c10e818d0ecd0b9e16584530b5a03bc0cc80f105161fac121897d0fce462c49881450b2e1ff43c187010c1a097412f82e70a4e21bc4cb42e7837e25f43b382e706da49842c08997033614843cb8a22859703bc0cc80f105161fac121868505461a0c12e860d2622464450d82cb13d20b6e24986ea85971e0c9f98529299e288a145c199288a48244e1424381de06a434181990382090a139c49b13dd090e9ca823f01e2286c24880f10f124e5490487eb0f06090c29c87e723ee16d410a82a304e6124c4f442738f061d442c884db0b7a0e942ea9413140a0cd424d952108da11343cf42438b22051c248849305460e944f4423f938226f44e194450c4214d42c893ce8333271c5188685033219d42d685b50c1a1a0c2b8841d0b66163c13b86190c0a28b44798a1f144e102431085bb05ae0b6a0ccc0ef0c7e1a0c13b81a90cc2097430286770d0a28545168493282627b44798a09066a09d44fd8199143e06fc0e08981040e08fc2808b19286a155a11fc59505ae13f41a9874b09f24c5451341998b2a186430286210a6a575c9fe86b105ae1f3c202418d85ae0d52077c0ef13b2063434189d4831b03bc4ec91a513ae26cc07789d9031a273c4ed8ce51942149c29a89d125ea25b42cb927905ae114c3f5875113920e941a9848b066a27320c6c18d01df26cc4ed864501de1f548b88cd081df066407789cf0c32181424792bf13a20f441768c74833306644e441d585ca00ba0ccd2e513ad03be4d989db19ca1fac3c1898719d6274413989d501de149c2a28b25090d03be67589d10c0a09744ed89b319ca1fac3c1898704e627542d288d30b8a1fa4389879d0e02191432d87ff10061834129879325ea076c243896d035213740ea92570a261684102819922f20a3c145823f04820c3c16587c1025a090c04585430d221a2c30f80ee84e717142c98d030a4e493c97a89c904e625b2681c86f27e625b48c989c899d726cc4ed95a719cb1914668d557130d32f63ed91d499431fac3c193f3234a2722644c1210285313638192f897c30c941e54b8fa34a1a225c5c159261e00ba5c0c3a50fd610fe2ca87830ea20d4c21f85d0881f14bc20745f3840e17ca5bdd1b122e2096498d4b6d8b7a2caa5b1c5a119c92cae10382b722312c96979920a96330f6422c84068817013420540198ca20062583c22b15fb06740e14ae9826a04e409d8f9e955300d49bf4aa786da4dd2074c0e928ed22760cd81fd11392a862618891098925364a6858c94e316f44914a5d829a2e441554a299eb241fc11e908e93e704cc09b8f86878b25641e2498384ae09645a2496389ba16ec48a43c5878a2a524aec9f1093e27f24adcafd093e2c1a438c20910e11bfe10283a50dfd25664ac849b093a2a224acca9d09322a4a4a9ca2d19b221c4657425584ae09524a8cc21093230ba421d3d31085253e1038870929b0694109802304c1252e3c284c484ab09545d1494984aa1914aae494780a207f404048938ea247dc34b8892833f067c0e449438da6186c95781589263081cad047d98fb224c24a0c16d02d63eaa1e2c49f15150efe1e283bf010124f649e849b093a2d8249ecb6d093e2d8a49dcb7f16ee12645b549399696291c5ae8b39158200f45b849379e463f340b390b0843f087c49ac4ed11fd24c6870821b1e391fce3f98f6304363aa248ac2b5122924b601c803700663c02491c14d0f51245e3bc86d7122d247e0938080923b05343a74017802e53640ac49178142168c4c14915840e168c02c4913974a07545734911969609545d0490b975e09545ac4907974a495c573484da31647dc0a6901508d615b442644358b9210d247fca71155229740788aa6848f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb2707c59324191b1e36389288e8703c456a4285a9c20a1424a42f79e7e08f47f34285896606120fcc74305ed07ce0f981f9064e0a148694e0d81da51da6ebc24514f52536309894c93071df447840d786420e5a007c0d7001d0ed626083b4921718b46eb430b82620c2a43dc9831215029e04c80a690df172443d45fb8bf646521bdc59710dd04a6094837a926b07d449a47a78b921e9a424c04d10910f8e1a083e2823317e408c4e0b8b7e4bba170c04905c11d2625b8748879318841e4405781ae015a340c5bb0d0120fe325883e907718d441d48358c6a20d216cc63505b1054e04481528b0f15f42c3839e8d7325f44b680f112d5092e06780c30d72092a49dc397084604762c1811c853324ec14c4e09896e0e5a702c8a319bd319663294f32561380e552824516391e2e06680d91edd13c63c584f0878b0f144ac8aa49c0318c49e549ef90661fe407887fe907327bc83681f121111ff63fe883899f3303c5428c8f2b322eea63dd23126b633e46744b8398f62e0a6fdc0f1179d1cb68f291eb0e593196a7982330b020e5262ecc7918ca127c62e4c4fa9c2313c1c64df9a1a242542e790c49bef409481985cf205508b60de822c91a7234c84e4df5a87206124aec125030909ce1398a1505ce27ea139c95d05ce09ca6f7d15120d2057c8664deb937203c44e64d7b9bd635ec7d4815f1f2935ee6f581691af537ae7e590af02b641526f1cfbf1fb6173c7ea4ddda22e45542e791489bb704dc09590068183032c7c2912b1e6244ec86681370181375e8d28a11265d03be13d80ef237537560958a009b73396c0af8db89b83066c0f1825d04f931f615e82af18210986a6b8261034a08c25c1cb8318f936ee24a848387b6120a6dacc3905622df227ac4f50a9d36ce8a083511e4906ce91381b28a73164c2ca89ea819714e40654dad9dde3a8c76789651dd52bf657e858c9b5313fc14047978342077229cc0d90a711aee3cb86ba8333033c0cc4da7807200dc8724da382be056c7e74d9d86560f2a042c0850a41366e7ba815f1e9d364e19c92749b0f44546c390929abf364c6af8ebb02d63eea6c9d08b1dda05b47ce4d71825a25926afc16702d23c226aacd551abe3c840ae90549abf057c6af4d199ae234626c7c9af133e0adc4b44d8d8ae6160c1b843798ae6160c1bc48fd91fa46ea694cd292165075619d81d510c123f647e827a9b13430c8a3816b1e55361e0b58f0e9b0b11cc24a4d7b82c640ba6bcc4ff237535de9cb839a9aeb2d1c1d28b4c9ae746ec13d861701f1259614481988cef011c33b493d84ba0a0214cc93d12ca434c0f9910a847f3e940b68ef483af0a640eb823f1db23e3a6b8cecb1e4a059c7e74d6f82d205ac7614d6785620afc5d64d6580fe4e926afc16b1dc935568578ef902ca40ba4d2c9a514260acc4e74d49945e275c15989ac9a8b3bd40b2902a9a6b433c799816b22a534ce07f80b49a573f1c0ad90509a53422c2e790aa9a4715dc9704d1f8ae255e24bbcd1f12ee3ea268fd4df02d605a4763497792ee3be268cd0b31f5a05b477e4c7b8a6a14bc63d47c58b9a34623dfc7bf0f893466a4194569a2f023ca664d0d833a0722116c631277d03e611680f890c321840174d03a9f218c40e3426b84d63e647cf82671f4133fe09f94e499e30cbc9074ceba4f20cbc4f94b81806a00e40198ec08e8f1d1c5c04677809619da3e2c7c51f0e04b47cf4aad8a6a2ab2672c1e503c20c9a668d09b21324294837821f1ddd24f64b2893c99431734272854f19e131d602480471fcd1d1e06c874697031d1c06e80d51de929ce8b0936f11fd14fe008822f1a52386c718821f1bdd14c629b853f0a6233fa3ccc6010f31280604485209103011c44049f38aae153c0ff9540926300e406d89308f2f03643cb48f391e63e9235dc6bb0f2d1efe09887be93df07bc0fa906e8d77037435d496583ee07bc0fa893b21bd030604291bf01821b6c122945e927b24ec49a419f833e0724274861a92770794a1b8326926b07c40fc90d892630c4492148f39f3a173c7d648d3a112173c8524881809201147a04329808e2202135c32904d209ac83848b3897e13048944881808a3cfa282c1f90a090c2e574830a8f8b04cc09881291fd1034606480d1009a02020f5c1eb20ed1f060dd827a8e8f1d1c06980db1e151d1e77680d7211d032e3a38f5101963bb2068c7c10f8a035c0688ea28f8b3bd40658f588f83034c06d80cd1d551efe09b812b1f111e7e02680df01011e5e8eb83b31ed51d1e06980cd1d4d1cce44088b303622592371c32f08c11b1e12e825f09fe0b5641782d48d8704b44f946bb819e3d62354c0ed28b119de0228f448bab086c49a4539819e03547514521a49648dc7004505863646d2001c6a90006028a075c0e3079503a62d48a00816f082417a400781d2001c6ee8de70a0a199425c866307ee357c05b8d8107e6375c188849506961ed436787470cc61a242e683b101ba3722074c0070cca198c6f5840d093a1264173895119be0ae46e940b7800e377428284b90b0e15f41908394800f199433184b90baa04c400384bd097e14e4742849507e60d2c73380b71b66056c07593ad273a1af473b86c905ce03a46c9842d13de126c4fd42e7893a126450440b7800e12fc29c84bd1d0a199425c866307e6399c24a85870aea) (ReplayFast.packedGroup 6 0x33461d8cc1142a053405f40cd819a02746aa89ba819b197431c80cd0b7a46ac3f587e90fce1ac43c1877d23ee39a409784db0c4214d493594fb0ba20f341a6923b08d22ce448840cd986a328c65d8b79153e338c99283cf055e081c1d686f9045102fe6538c3b19822dfc63c8ce90c7a0f3c19a83ad0eea11c205ec18302fa002c05e9055229a42bc7ba8139019a02fc0c940bd896a002c1c080bd0572305c61d8c230f0e0a8a05ec0bd19f50e061518a13142a27c43c389fc86bb0d7416082b914dd0d7655182b518710d564d28db5134a0ae415f8b4c860b1664aa540bd997e329461c8be3029a02f2179c0f1179905e65518b7d18ee0ddc6734153939e39a429a8d34825f301c63c80f1176903064dd82a2810b0ae440a406184ae0bd2005c00b1d2201844c480851dca04bc40380c112b104be74890cd02d645a4403838101830874776408580163a24485806080e7469440380ba802704bc1ae400b8302060c005934d1d1a1aec0608355008a05f40bc90c3219240bc18290a102a64d440fa819b246e02147ff400b83020e2c1c1800b21923fcc7ae9093082e42f4067830d05e61b3c009807280170e2c1c4838300c2198c0be800b1aaa201c076c0e301da3fe21c0c97d088e25c2060d34d0d7605f4060435d82763fa206cc039006e41ca051ceb921223d6c84f8ff11ae24202044c13702564012030c35d014601844c4817f287235ec1398eed20d243347c2808901b20c2c290435d8302028a1aacf031f0503b695e835c8147028c748806113123bb40768def1e02228a076c30504e641a48669169204244ec06c80ed10ba062c88386d90dbe066c36490eb28ee11149c942718f0e0e02051c0610306028c746934d0d760304182815303360d540bc902f218643247ae907526a200dc91b83291ffd05e60af90650982418a0a9c1531fe639c485041539b36057c0bc40a3830601841c180a31aaa054a005ced90015028e77a80a282f3413c7f2904512ca40f20a9c305001640bc86490a11eba424c20b90bd03ea033c9a8880d08aa1ad2051c3890706060c24b80610d12038c5fb80a301f736e46f340db81b609c2060c3051baa40bc86190c91fe642847ae831703ea25949a890830d6a066c6c58085806e41d2005c78b03161b6491b86c9010a14849a8800b20ca417c9a18fe481470c141d085e3014640bc86484c71fe642847ae8417219e1a5c0a986510cfa32ca051c6770f16062c36c86dd246e1b24042852126a20004827906509f641aa042cf4f1f063d1c7bd80ed268501864c48061014605d40bc8ee5010a50e44bb408584e643348b48f850272034c04240a381f65412030c98900c205f477c8e911dca03d40bd8eed043a056404180a302d643348648ff31146105415c93811841028e71d82730182028c866913b2806491277cc0f52a0901864c4817d1df225dc7728273204243347ec812b237e1b6c35f80609df305f47448ef91d813c0615c8f009e1317343444f039efa13047ae4f01a702254277cce891deb0eec3444eeda256449c25e90929dcb3cc479684bd1df13b6609c812b20393abe06980cd1d5d0cf619e91a892ff27644d782af12fd25ee4ea8a2b056e25ea76bd0cd02d23f62525ca4b14ea0aec5a94ecb870227da763c6430c8a26da761ccf716b20ae45cd4c3382fa3a224d5cb93135628ac15989d48eaf1d5c6194ec181c64dd2405c07910153aee78b8ed505123c1a75cceb901b203347b64eb9a122033c7ad450582761412096c12d1fe13ad68b68688834b4a9410981a504f93ace67b89b09d530b045214ea7856e1ae215ec2b7057a267a6a3cc111a8e3232661c9d9198628ba58fcb2315ae2b9c0788b1e9d4b315459881b117f926664cc95c115dd3a769fc945b0bc92a56390877d11da3002545c6430c8a2f0a540ca9f152a2a2c3688a809d2f308c60b8c070da230d2485d16d0b4e46942bb85711216513c07544179fe642f420b90c8875b19841d64e938b7a1ea26edd21502fa49c2182cddb060a3fca748d14d215e12f48a84e8da29a42bc26091469d133a3474484bd097e458a746d0c9219a12ec8614e8b841e00ba744d167098245a23ebc6650fad38168a883c51cea54241394a01819a28026eace0520ca3e0c6ea901c9c0b04e4260906314023df2451c8a3196a12647024e8582224aec0174e7fa70230ea719ce33187139f62cf80409cc7176c73146c78c6a0f843634e77950e39246094e75871a02e47fc8093073506360c687889ce712541f9890093833dfc89191372206259480d418d93aa06344e04e71a10625947ae4e6f980a03c45d94deb9bd62812736c0f1137139a66748c3101e22f6a661ccc314650d6e61d8b7f17ca33bc1ad8b1c9c6738cc67d4e65987230ec24387711861285e63c80a11549273e67a8c3501e22f7a4ddca15137603c44e7493b942e24ea1aac1f506a9398e2f0858c9cbf16847214e4b865e0cac2f24e498b42095c721c20705e938f62e4839e9c7738ec84980d51df138ee06c80d31e1d38e666d910919bd38de008831506123a0271ac54926290d6e14a835a9c6703c45f14e2f8b0620a48f643f98fc60fe2716c2091105389e12e825f04261a4a712c8392309388e2e494eb072938862cf88149c3f30e458d81b117c538762d4955a9c330bf43d34b3984b2095c59c4e15a31a)) (q (ReplayFast.packedGroup 6 0x47140a6846d08d615b42fc82f48dd71d642e8407380e603021b1c62706c51ade2e28e4c8c170bb431893fa878b14d443f435d8b5a21ca039c073078a30ec1ae8e7f25fa0a8c60b8c23079e16f48d587e723ee203424986eb169a188c4a48ba28b4f06a41e843c5878a1a0c039456b829a29742b387a888f7095c3118408878b0d7403983c5194e105466083cf234a31e4a63877b0fc62f948de8b1c881f14d447a44098cc215aa1e2c35d054603c44e78bcd14e22f0a1d6c3cf2b8d0d76ae6807282a7182423d407380e62b9461c8c3b075a2e8c90587e70d2a054c1ae82a30c3e15bc95f87f7025d054e61d8ba324161f9c34a8c3924aa30c4151815322ea228a1d6c07315ca30ec60b864318722d3499b955680e70eb41e280730546187c5f2825905722c74104803f110604bc6608409238633a2204c209057216640e8c1d105e90f1615c8a8b0546187c0a98ddb025e167c8ba92a30faa159c8d881d105510eb671982a28753095c207438b8a4e2c920bcc7e70d2a02d615c93e480e7030403986ad02f20e2c33185a722da46941fb81d7017602d42e4872b29950e2e1c582a31c66054c30f8c3b198238b458e438b82f233f21bbc61f06e34a3499542e58c3e0f3c43e417980e61a0c0bc42cd8ac61ea20bcc6ad05ca0b341ae8179054625dc49f83fb06e61ef40a9817913110b9603985ab02f2051435682a306ee023c68b937506e238041728355071633ec61d8b7f163a33a430f82570412166417a4371927e0fec0a0860b06e10b9631a8c9708120b946bc438b8d5a4dd41518ddb02a50dde2d589771a3e0504725846082f30fdc1f983f500e61ab464b8d650546110c1c582cd12020d740a284950cca20a423c817919f630ec63c8aa50c3e167c103922f05e905e61ae863902f238cc30f932b0fb61df432985272aee23f20bcc35d0446072c0bc8c0714de2d341bb8c3084471694abb83af0bb22bf20bcc1cb02f218e430f932b060a1f6c40a877d0ca62b0c51d886d04462c4a1c5c0730d5a0a8c221838b09120ea46538cfb187618f430f82b926561f6c3be928f1c390ea6151815382a603c471988c517990e2e0a293752aea080c719812f0c3e167461d8095812a2b920a9cc1718721e1c61140b784ae02da04ac56f174501ce15184430d1201cc50a8a0f13e216f444391a508a6282c1d68c95092e0ea2039c6890d5a054c0398689012a054c8d2862d0cc61ab464b83f307ee075c05a80bb004a008c10885b5104a4ddc675854d07030e040af81631f590e067cb81692065054e34491a50d5a35949ba83810546114c989815287031a2424583f70d5a02548d2937507020e2c73f82b507890e0634483f707e6122c3568095234a4dd41c0838b82fa1b7a1c0cd6505460e2c73f82b10b6646e49898c7b0a6a346204ac0950d121ab41c0807380e635521c0c62d0cc61ab464b83f307ee124c33a81d7016a02ec0128023042220949bb8ceb0a9a41646d190b2812b242c0be8689234a0e0435693750e8a1a244bb942f01ea18bc0ac80950e710e0634486ad05460fcc1fb84930e8a4dd43ba838b1cfe3174a9e86b7070216542df820900b20bce1798cc08d6f35a47238e4f0d6e34b2485d5cd0d1123163c38bc29147133409748878916124c4fe8e4d13c1217632482592475211e25a8494905b35646e847b99c2a1ee2406cc17180e472c61147f7a32630c23deca1727e23c822adc55b0cdd1e2e996918d19010fa61f494928eeb45441fb86de8cef185430486768dbf1b7c49b46f9aaae463442346df92823bec0b48ec88d67387c67d4093a4e24dd405a8093090519de30b88290f79182e37182728b1f3ddc89a9013222e43fc2bfc0cf1ae115e66d9914a8aef055c0aa83e707e62e2a19ec48b067907ce49a81f321be07bc885454d99c20a8a290c59326691056660814d1875104e20a84131fdd0cfe0ce833e83e707dc0f9451d80220b5c28e450fa446101411744fb806a00cc75f447b8c02185c30a850e88e32dcc2238b6084db3afc1368efe882f07d43fb43c18a9a152c04043b5a06212ec81542738aee15fc2f2410386d2001c1b740cd9266221c462864710d902f668f83ea813f15e42c085e48017027c00580bd020603341d48273234a45b42b8880718ba0f1473f82b51c0903360058103017a0a8c34191a5075203346f78a15075b27c450789e10da227f2066c9bb019a4542081c0bd0016040c1d694db1cfe48fc13982b91af637d48a69055029a324c20a817f20210eb60058103017a37bc06042af905a46ea081c00b13120abc73f923f04e60ae408185b30c6a45348578e5b02720eb40ac80f50c161b4a1d6c083011e02547ba8eaf249648e40c94103801626241578e7f04e648fc15c814504ae189c0818e5f0789040e0058989055e39fc139923f0572040c857438b88f633d21c0c95b1639040e72d914d00561a242e685ab0b920ed4ac29147020603d41dd83c125ad0abe05e9151131202f40058381019b433476b816b01ea541479840bf8c4e390a05ec00b017a0a8c3418453092e201c0be833d234a45b431680bf0b1e0abc61d8cc1154a033450a42af8c722a0415791ab0fce47dc1a68cb7193e472c638434d8fd21df43f586b10a6a1acc30c94fa855f283c61a8cbb019b0ad40a69054817f201c151868308a646948b6862d0b1e) (ReplayFast.packedGroup 6 0x1fb434b8359118a111cae98a7f1aea248c5ae48c596aa248c5b94359919e1fa43be85bd093a190c43684470c4623b453f8b9d048e0d62436c6430f62091c4918b0c8f632854615474596ce2d240788b3688f7306c1238afe88df231460f43a996aa2e5c56482b90df10d3e4368c5482c3005457e8b2102c232cc5b58c9d195e318c6108b050c460ac412b814d066a165410485bf08de4ed20b0c16117322ddc5ca827516bd058659682b102c231bc64783cf0932053431e847b08d505865968257056216d4331880702c22cbc104895282c32cb44388623088e095c158827f09720e942ca8275162208242df83a90b962ce43a286ad07e60fdc72794c5227a3f1c78e834f02c24ed21d4c2750cc2334c1d4852f0f612ce65ec8295226121c612b82b119ba21c45994b2d985e314c609827518ad2c86ae68afc8f631ec42a0425b98b2347412d8cde952b2ddc9208b5e816f3b0c00a8cfd028a2a5465a89f116d632bc6108b050b2602da54acec31642316468e8b9b166a095c2238623152a55c2590cb2116b22b365cc8b5f159a00fc5a24b21a5d6189c3ed87d50efa46c459082572ae22ccc22388ed15b92c863138c57088e2c4e4768bae95fb119400a43df8b8a0f7a57bd24f282e364a2adc55b240d2b6e63680a115352b4611e824a9587190c4438e4d124630424b2c2570ad520364b2880c837f285c0df8b56942f0aec15882bf14f102fe2d08257017d224e3f587e711261fb24a7c257129d221e4438c2c918b2b842b78b9e8dff285c54e45d3918a174c15f8a508ae32a7466c86ff18dd140e2b8850288131024a3144f18b2213c2551cdd31b56395c0ae84c11a620da472948a3985e228c5ec4a9f966a2c444558af8952f05ec0bb8f75202244cc88a857f21f92a2e02680531c792a0688b909502be411a4ffc0b913fe02ea538c0250c152976a54815f02d63b6a527cf13221a426251dc5c9071a497c73a4a17814231ba507c623252127c630f862716cd269630f91d492cb0afc1608a44922b4a5c8c78a7c91d34ce4995931f150923165cd82bb157521f616082bf148d20365b482bb152120065cc86271a391f3610394e70dea47148d887cc816b0cd448a82b50169089e2cb8245040a089a3e8c0f117a51ea62fa95c6802b01cc34280148e6303c452b440f829a0cd405a93a286b32bd44918af2816b17a42374015802a02d40398c5906b22bba1d6cb2517590d662e28c1f095e31542538c2d093e0f3c343925318a21f9c8fb91c918220ee48fe848f188613642218c94816b01cc00a80b4837f0ac415a8a4e81ff20f43e540b5816a03fc24791fd0772129c25784d90d0e110c0df814d06b20eb468e8c011a2a564c68d43ad83623a945fc91d117d50d6659a8b0316622c8459682a9893e32520dfccdf19b633248e88cd681ff12bc05a83b9091e0ce42e586330dda031c07f82d7095e0ee424791fd094e136434384430296053415481bf12810aa665a8d1d1a12346c31e8654837f3a940d8935717f219545f5414b8552336a05ac4a7016a250459a40b5816a0824154814b196a30040df82ac829703c40a542a9a17e337a12dc14d196a32445cd863d079e0eb467b847a84a705342e28639048e1ea45b441bf8e4a1de40a68b91075a32420a5cbcb18022b6c02c8bd6816b32c468e8b3119b601660a688008077187c329401592ca01cc01d801518a62fec65782b9094e33640a683cf00e210445974015807601cc02c8af1184201cc2538c2f079e2ebc32484af002a02d462b8c130c3e0ee48fe848f23aa311426c87db0a6a45f205ac4a7185e0cd415f8b59058229ec2c98c570c3e475443e87dd0fb605943a8835905ae46e462286a70a6a203200ac07318422ebc32484af002a0ee48fe848f188a136492a844318ae2a5c3ed4015982616fc03984a7185e4f943ee87db0faa1d4437d87832b6e29ec61083cf18264714a63814902961df43898335175e192447488e50b26196c62b861f04b600548fc923b0406094c43d93e1081e311200ac4df002a17dc1468dcf0e62064a02cc0b5160a129c64e814d0572164c10485bf23ba1f443128059134902d605a84a7118a33745998209055102d656e8209094e0aa45ec403b80e602d401d84a713e100ee01d81bf178d00ee253803b0572306457b8bd2816b01cc05a8a0f173e283460e4a0f941e129c2de86250c3e310461591fd142b39346074a0f894e2bdcac88ba08a4345c48f240b58a42164c15c8815016a1f545bd8ad08a430ae4321852093fb18e43218c1c93e31e2460d878718510ea666983a916ed27863ea8257029a46c4ab845698c3e18f412b856925d526ee31c8246934b32a48fe8c6285530ae41e7814d00e20aa24b8cdfb198d2596343807292b731149d8848688df17d42f785f7081211ba4a4cb4301e22e5a4a0cadb01e22cc249bc7e70d2a4caa49ac0f1178124ce62f80f11761242e322890a8a4314848f249118bda15aa485c259057221ca462c61f05724cac12c864905721f542b491b111471044588488796ea091c587487f8572164c8f288150fce1a549f445698faa47143ed865b079e15a2439cb7b20064c5a436cb9716620ac43dc4825857e0ae45a5480d84a623d23fbc90117de1e9a3dec6312aed1dee0a682a7854e541a3acc14d0cd6157c236460b8b5e182a335c66b0faa))) (q (q (ReplayFast.packedGroup 6 0x157c2d38228848f1e242de88c4829312745238b7308e22dc42de88cf192a29fc2cb87eb16de2d743c1849315ed046605f8683002a016403080bf0292188c223849d0c8609941a5829b079e259408c900911aa2344123429b802a573412d8623088e127432188cf192a1fa43be86530a4e493c4b88c2484cb005403080bf2b9a0d6208cc643088e12741e790090f8e194c3c284c30632195c297811884b71f446144149ab9a237c321865d0b7a233c3f587e90f06052412d83cf2532248c2af849315ee31043b78baa84b71fac3c185bd124a248454c8c2b053e165c2498af7198d052646787eb0b7a1ec4491892512422a64635829f040e18b41d2835d198d02fe0308059017e052412d8265037e1e1c43e4265972e0b04526425b8292016403080bf002a127412d826512922d5a132c49d0c861e1c52383df1581096e3218b9716e605862ad83cf1149052602c8061017e005424e86430cba0584223862302920afc15d8a9b079e40243c287c704a7131432b815f04ca0b320a4c05900c205843118015088e02fc24e864315fa17342e48149069616a44008e39079e096c80488e111ba091e3c287c71541052631184470c8612e424a914d0d5a02ec790814915b6096c60880a114f105262e68447093a190c3c3862325d64acc3ee87db0faa131426186fb0efa45c40c481870ca6195c33c83190536159c2e28a3915ea219c435824f29cd046624e8643079e40243c284c5030e16f44678e93253255743f48149066e1d8408c4161817e094c00a40bf802a127405f8161088e091c0df82c985723aa2123c4b5002a12e4344914f14761dd20b0cb9716aa29342d082b50cde1f545bd8b40817f12d400a849d0972285c3448a3b017e111c3ba914e817f285c25a849d14763c8c3218ddb142e33f40a281610142323405f8c0e82c32a1453b8ab70b3e095c31382f50ace508a030c161234a005402c806102c20dc42938e1d08c9058602c8061002a058412382c916ee2d7c13a88f68593091c31180b70c7a1a0c596825b0ae22c4212dc3cf04ae05342044247991e2e6466e8c57157202dc4a7416180b2018400a84b90ba612540b08447048e096c8a686ad01763c8437f8499248215a460942478b662a545cd4161991e33744558d1c80c3376cae68060816f1f4c47c40618ba633f40a2806116b22e6c5cc8a51040e168430f887b05e9018600a85d313120d0c05b84b919fa4fc40a2866504fe018422386230446058473b8c9082c302840b042239e3e35941fa942f07e6088c0e5826c82c32aec53d859f04ae4a82030cc571572081c03040ff8576081c12b814d23460aaa02cc1610d06179c0b085c9002a03fc70e85271bb60164378847b09360b2431c846f048e05348bf8b02859330746588257195501662d58643069e0ea41648b7516ae016456542c9893a190c3c3861f05924cb4560434f893a190c129862322d61f243e391f722e219e42b288010f42221a129c49d0c860d3c31389731856091c58640ff8b92005407f82530de211ec2f6849b0c7211bc1588247029a2c0c1b18af288df2b8460f85c51561094e2d5864308de0ea44a0856316ea094c56545638f0e0ae45ae8e2115810ea65aa83a9029a2dca237c49d0c86197423786231002221c56183cf0b8a158c12b8aee88df1274321834f10da189c2e28973161903fe00a8343096a33f4545814510521f5c10180ff08de2da45a489f10b3911be67e81450bda18e4311846f04ae0ac41238b0315e6167c17a446f8c4611bc60145ed983a32c462f8e7d160103fe0ab84b506862a2c41487d7041e03fc0a285c90c86127432383a912822544565878b265a17b41644951888e127432185c90c3e0ae416492b3233e486c2618ac507424ee24a0c49d0c862d5c55e861f0b8a0b2433c4647893a190c25a8343151620a43eb8203028a16ac2e486470c46200416486790b8a21c64a08aee8593111c3f487ed0efa1a5c8b582c9098520063118447093a190c97592b30fb6130c3be83a12a6a45aa323c34f057e4bac3ea9171236219e42e292cb15d9179e0b0868302c2005476186471c3a149c6ed8371196a2dac6108b05193a278497543719d860dc45cd8b99265618f4223861f25190dc6761837104ae179c31e84470c46194c3e486950cda337c24c884c8bcf337468e8801079e12640a6866d0bce06421b8cc5718b218f4223862306e1191e7618647196a2dac6318c21160a27c42cf825704120bd40a2814d19fa3272323c0151d86254c12d864716ee22ac5af4647802a3b0c54f825b0b924bac31387db0fbe1df434b8871088e45ac29383eb0742130c323895090e3323c4388c5692a73b0c13f87d719fa05144a98b59159a2e6a4a9c20300c2111c311895304ae0aac39087e30efa1f84476866d1801254e3118c1318b245d43ed877d162501866478d1d1002315c2cf80608de312e42d98b6116922afc0a686f10e9d11ee60a8afb137632620b0c161234a2bf20b0c01502c22c841ac89530f122d9431c847a92a712e42b589530b662d9c5b08b5b13fb224c8d549538b7a0ac44a98639048e2bcc57d849b112622524a9cc9918be2c042ca840e8ad712e49c089fd182a300c44991da86b30d644a9856b16e20164563456b8c860ac412b82470ad62c2a4a9cc290d6f303435b8aea86b3127425c85bd119e) (ReplayFast.packedGroup 6 0xb2618b867083874244328909682670c2c5748132816f0b2400cc68909a613f402c95830032016427e868909a610e402982f1038628fc2d9817b2a0a078c31b80e701ea02dc3df86bb110210e425c840d08120d7417c82eb03ca155c19342eb862e0aac17580351f1507c636a8d768387006427e8689030a123ca70401989fa00a468f8d23003205ec1cd401980b213f434484d308720bc425c91f10c6e192c00c80b79d862e4c05b91e507521fac3ce95b9090e0ae45c6401983ae006402c40298d12134c02c840d0052048ca1e81bf026a0ccca82855f053e156c1c683b30972123c05d80b900ee00940e181dd0ace0fe4155883903e207d42528fae8ab7156c85643f9806a00dc7d7433380520b26a1e817703ad08061ec8631128506fe0df8a17059100a634484fd00520e340c2848f27e100a634484d309fa01648f885fd00b210e425c91f10c960804398817b03ae00661fe803300261d1c029840d06660be41fc8081022a079401480e703c600640ff892d0bce064c36c86dd0d921da408d805f089d179e63a90ab0ad21a8a009c13900250fe63a3807b024e155c0f08ce5003100ce85683f920a5006600c81930dba1da422783170bcd00667788c75213242cc865803300311cc68f8864b091e10e425c840d030a28fc0f1873905f207ca100c1bf016e0b220f9c88101ca1d1c1ae8409062e07cc9fd940907fa07943df84fb0d4507ce02981c90a9e002449681f30402247c351446588ca3faa218c26108611bfea5e82f904561e94100879e886310c41cb46f187b246949c88be1080d146e1ae858f09761022053c1e30c96146c05342bb869e292415d8a6e8a2722848f187eb0fce1e748c5851305621bc407882ad16e51bc65a08b3d0f662cfa289c48723e6144c29489128bdb17b46ee41639bee23cc0b18d288b67023c2d941338266427a369cf510b9e3d82099c133026e3e9a2b1cead0ac63d6a338c31106324572329c30d0626455a323c3130636456a204c409222517b66f181691bf1179e189913c8ba70d8c85645b3947e208409181588b4f12f47e9459d8dbe076425f84bb1dee05b47d34571898205a47eb456b808e01147a1456382ce3ce20ecc1d90982451209ac5631f4204d48564569862e0c4489f4567809201147b24563827204c47e4455f9a5642aa2add56520a513f625b8058869f0a8c5bf8b3b01e22d3211fc34f1ade08fa23dd4a71ba111c67f08f4b209641042bf903886bb44bc806911106ba3dc2237c8e71f3d099e135816902d63af41338eb688cb3e2c0b38ed2881344c48078f730afe43ea1fcc15d1e3d0d3e7e3834f21550f7e0b18f9c878b0f146a2815f02d63b821e2cf1d20a205748554371a0523d5485384fd2151086e135826d02ce086c7d743639f92059c78f435d8afe43e21acc35902be05a47c94359a056058c7d2434f82ce3c7219bced722a10b8658d8ad5162a0a549a740a789ca3da43698a25107e029c47d42cda87a0fdc21d42ab862e1a8a14fd0491f82056c84c429b897a12ec8554265819e0b8202bd0a721563bc463a8056848f04a49998c8283b342ac85884bb21590746804894a832321343f34171a2921304858414987f2493208cc20904b24b7a05fc3cf0932064205bc2bf13560ac44cc8d6718aa283c24340618c4623b202cc05900c202fc34180b681ff19742e2820522ed02de00a84b9016e2dac5228b6716ca57342d98b6123561f9c5a482b5109902de8d295cd016e005408c81490c7205c424d80ff0ad6306a0b8c9351829052664c8789183a317c24d814d0b7a0cd40ec846c823325645478a89151a27f453e40b7802a2a4c6598caf016e308412b82072b9a32740a682ab0e461c9435887510f06245c1e28c63023232a205fc06100b2005425c880d029202fc2d98a4516ce2d845b4861f0b4219ac5a440bf95fa0054030814900b202fc406824702e218e413281d1053e0a6a0e8c4b90936326c0e88e0725d5099600a880d017e091c0b8863904ca11ec14fc0ff08dd0a6e64d83df15f5099625c8495101a125c24d8a3b2a12316a123c01512b22a3c5448a910c7245fc0a68a6a844718e430f876c82e332c464c8c1d0c4e168424d866a8293016403080bf002a2bf46ed8745029212d451d83431516199440684b919fa051441482470c4605c41328223014231847248c02844728ec1118f2084cb12d425e8f230142094e4998c0282e3094c12b820705561c943f186d70fc205c448a80a118c1094e6018c1f01421cf2123ccb1183a189c2d0867117910526547873114d502fe4068015097232d45b592eb0fba1f7c05f8afd029232745b592eb0fba1ac43138a930b4207443358c2083a3125c51d87f712021fd416b918318f5052664e8751002a2a4c631891718410466549924f0a4e0dec58240bf96d632d43138a930b4220346108257040e0742030c05900c202fc08c8683002a5734129849d0c8605241e782472012111c3c284c502be1d3a0a4c14904a71a0c15882bb14da094c8d2826484a7190c24e83cf20121f1c3c2865d088e188c1294265950a1b443c44119817e1a0c08c801500b2018405f95cd093a190c0a483cf20121e143e38247088e1314261826506960a6c5a9888f11162444448429b8c8612741e790090f0a111c26286f50b7a32547498923253205745218b4f0ada)) (q (ReplayFast.packedGroup 6 0x9840ce925d010615da066c001019a015408a847900b212cc1f08665021a398c107813502ea05dc21c417580a60b3c41e413580b2101c0bb806e819b015400085c907d5015600081f3022a11e410d80cd00aa0fd40aa80590cca04d402881a31c5e24a43d28e62826b000408a866500b20f8423c80cd0d0607cc10d805507ea17841f9927b026a34640df8f1b062a357c0fb85cd02ce012427d8d5f149e05dc0bd86c301964614127823d0fe5059e7828fb702ce41ea09acd0d033e18247314055800217842ed80590966055c1f08665021a398c0008683037e174c68c86df1abe051434385cd00b2084c952802d03421eec74e94e91e36101c100806f097a05d477880550196028412540cd828a045433280590966055423c81f300021a0c10d81bf1a32357c0fb8747019a0fd41f99577026a1b7c1338051034638bc0418e2284cf00043418d19037e3c6c18a8d5f03ee173402c840d01ef1d1c27d8d5f149e05dc0bd86c30ad60d7407b824f097e1b3c7d087b505ed04d600080590d0e1a0c0df8b510401033627d805909661b7c00086870d0610342e9813506360a6c06686a2849707dc5c08f1b026a159c18a918484371dac08a81f30002016425994e1086908061a7825505461acc7328e690c420c1495041f3822a01640efc4b324e100a6845907b00523faa080d08b02023e820ecc0010d0601640bb817b0872146c17881639d8647cc24382b105722522093ce1d0001045600086870d06569424a4101806a461202ad07b20e2015477840d78b9a42d48c28dc91b8e398a000c00100b2035c8cc40e186360c5485c40d781ae0004245868881af01641688000818b396c0038354814f0dcca5b8c4f0c6501be2fe86030875000600080c500de029c06b8d54814f00040628d7a80df0314053800100b212b426b8d7b287a01ba062c0a7018a46dc0708b8f1161038606291b700f601641ec80a7285e50f4a3780f5000212b434291f124ca10e4303864b08020b4c1eb838528b60784ac285b1037e2a5a062c0a7000225dc0628ec106d63ad2062c3b91d81029e0538001018a3554344916d02fa05ec39c40c5814e00040628d7b01af1a248d2880713fd031605380010d12201c16440a780020164256845709b1020e2158422805315fc7aa40199eba420c7f990a10afe424a000c05909fa000426a86890ce60064014805903ae50f41fb806f830a0e1c21c402980b2000426a86890ce6006433a866309fa0f648d28749116246dc37886df00ee0324070841b234a22c48db8059003234646af866307b21d2451f81df02ee00a404183f319d6340c03780a704d6099c136821b1f8a059c45388fe814f24e424d88c68107357c0fb80590cc60f643a491a5147e00ac2068879087251bca2d83852812561410a80e7010612f41b1856302d22b44477408391021efc0fb8403014636b418d889928a21b3c08d82f680530a8c1a7812f139e14bc2ca848719de2c5465c82b1081d00661b480eb073a51544588023022a2c62000c02900021a1433986750cc613f402c801903ae0f14a1e83f708720614178808305460d3c1ec91a507fa0b34097941905f20e4c1c786370c120a944f9854d0b1a15e410182b10a2630ea041c1d9018a12441da84bb02ca3bea00cc0010ce613f402c817b0032198c1ec8397023a10ac4a1401980320ff400c8001005605dc27e805908720c74a5182d70022198c3398675147e029c0bd80290d0a08fc6af859d0546273c8d282010b9e192c68c80d725fe08ba00cc00102ee05ec02c86630ce619d451f84fd0872029c44080290e8e1a142a991b701ea0f648d2807d024e05641668083012e192c8d082a50a9e072414c8019125a1a4491b924b01ae146c52581011d5605ac7ac4101874a1b4c5c1816b1d61035e02c840d057607ca014c029000213f406b8163000205ec02c80292a0a0404339866309fa24ea06bc0010d0a13f40bf80d68053000427e830b00523be40b1c163030903160ec84bf0982057c833402980b213f400086750616560c21c829f0e5619cc33181430052061406280c705f21bfca7b89f2805304cc27e8059061610e402980010cea560c14f8215013a1a143398663011e28fc2d9817b014e0f9431b86bb10f20b5c1b68aa708360c9c134851b049600a40b485a71381092e0518319097633347ac8a29049509a602c840d05460d3c09789cf0bda165413481930db21cdc25084a3264e473c8f242699a52234c13488f286333fd484a90a3210a15fc7af430b80020a7c39580590cea19cc33184fd024605fc218429f800213f41c6829f030a0b268d293f0853f016400086750ce613f4a1e855306da02ec05c83d900f201dc013802528325024a514163a34a538205bc4bb212100a60ec84bf0ae10066164864722ca0c548ac400180b2006409180b72a0a50f434484d3097213f42068133005205fc0cd86bb03e20a7c97f832702c6064c18586d90dba0c6491b87690666113c01a800126a63ce214fc05907b207c435d8133081a101c2fe8631086e2e9c193816303260c2c36e83190ed20ccc227803500723f420b1c1630f122e4c2ad953b053d0e0601a80391f450d661ef902483e30d642af402989fa00a400c817f03e10cce3b486a1089e01240228f6686170e046d1905885d70bac8608313216d0bae18b83112171) (q (ReplayFast.packedGroup 6 0x15ec2c1861509ca139c21d94ff0729092e1258de084cf04ec09c8dca84c34d1c70b42558092011c6c1424b9a6e05ac72a4165a94e11ec69281651b41083e25c84ad0029080615a87cc83d701ac03283ca83b3080482c4133898205ac75d40d98302020a057c1f503d5020e0be81d9010612dc331857d0aea03ec332849506d2179403980010cc603ec33284950c2646ec44e83f703062a8c058815f08e21304057904d1e9a40ec2bf8fe2810712dc12581d904d605f4000807307d216a42e494cb0e7e38741b4836d06be0d2c2e6863504c6060c10786bb05862274099832304da0fc41fb84050c36020c1e880d909fe389c17f82150aaa09540f2826105d64614962908e84c3057c133826120b60c4c830426d8b92532c8dd8d731c4d09ae1258683108d09a613490970a0a4222134c327049e00c4282806c84cf1a74372815f04ce02bc2609185043240da133d035208235ac81c426189820c4482e425581b21aec204835d0ad21304712908a849707640be84b71af6002c1fd86ad0b9203a45fb421b804e53fa107c047008a15ac194815f1e7907ce79a816d1d4501be0f985050ca201ba0f9d143084e45020ecc1f302fa355434181d884033ba40b5903283e705f40eb41638af615cc0b141e380d601a498240d9807200dc6d380d90982439a0f0c19b127a4a6a0ecc4b50245072e18b8652835f4a9449e821282c710a40b141a38bb21774a6541a1884a0b0a0cfc1651df905c652e949880f301e4ae24133826619320b1ce4b0a85056e6908d251ba205b46ae4023804a007401182110d2504d618483131cf104b66a38c908027004c044812d213d04ce04f8515058501ee03b807b28e100ce0198127892205ac0af8ee28247048c24a411587ba0452092c6510f11048e48083fd29dd046e477816d1dd5015631f8054822b0bb43188406820b2a641228b0c81ef375c578405980b244ea058c0b11b9101be425895680bf112c8c2400d801a05ac0af8ecc801b3b3c0b28fdc80030004341800c80b33e1489590210afe441a006c059001a466407b805f09fa0164000800d00de25da07bc05900be54140918001001a13f403780010d0e016420681051dae3b0c1aa849b01ed04168998fcb20222a5c3da819b0d962c5c35f812880df50f407a942f1df20f6421c806f0876100430386090b9253bc00485a52b09040694d950b03c503e64388b34818b0f04927405f89fa0004343800d00b235546bd943d030a172451d94e101d20eec3d3942d1c3a0ce41fd8e89018a0bc4293805f07a2040207bc8251c71033652794bf019901e607b80791ddd03de0af816b1db9039e7c58fb71e6e15fc7dd40cd88de426203cc165204d015631d8bf4801b003402a807900021a0c02c868707fa24048ca849480f30034a1e805500021a1c3418059050a000402c86830d0e00341fb807906d2049c2ec852706be50f41ec80cd03060b3421c95830c0e182417880f907a204040b180dda28a0a6c0b840cd80b20154006943d01ed02c66c08d411b9a15fc6e140af8982057c82140838026061c051407980b20154006943d071a03da006c00d00aa465402c400d80021a0c34380791ce6016425b800c80bf519c07c400d8002020c2f1805500b21a1c341849500f20f642ec85dd07e60fd41af80cd065e116c05881f1015e08541a585270b9a10341cd804d02fe1e7c1e087bf03ca07fc2a487a71c320b2c178802f01ce040400680dd00be0942006c00d06b212fc540405f8e0e1c34366875d02360ec402f83111f1a05a47f6410185460d541a7835b1cca26ec17040cd80021a1c3418059071a07c40df882d129a033407bc4b703090336416840d02460c8409283710c3635b40ad8daa80f301540eb805500b2465400080830bba176402a86870d06016424a83d9021a0db41af94270bfa17fc302863106de532c19f885500f20854058820f253603340268822819b04cc02c8c890002178c0f885d90a4e1a0c2e6840d0d760e6c0c0843d020a22041788817105e07940b1855b0ad20aac26080cc80f301641ec92bd00f201dc40885548107015402c919501050336080835907024612041c0010d0e1a0c70e849480ab0004343868300b2051408a866507c212cc23c8055020e50f41fb91b707fe0b3493883fd00fa01ec03a86090c96024c04185270bb2178c2ee85550b1a0ebc3cb81a903b20d3c35982550e21020e03d80012aee020c3d59575033a53e2041c14500021a1c34181bf039605ec0f082010b1e102425e908b20f63d547f5857f19a1015608a847904360154066813507e60fd402c845908b600042ee85e302ae05542598665028a1a0c2e6840d0dbe1eacaba922304c20674041886108821ccc15c80f6826b033400080550bba178c2ec821b022a11e40ab805909660f84332810d0b1a083c09a81750e6a319209ac20f00b2101c2fe848d1045033600080550bba178c2ec85270d0607cc10d811508f2016425981450b9a10340df86df019a0fcc22d845901ef3c6c27d8d5f0e8e293c0bb817b0d8607d4072856b128e059c1ae8311049e03dca1d823d1ea9033602c84b300021a0c36f81bf0cca1a1c08685d30b1a0a6c10182a3069e38cc09782550c4623a42cf82f50fb6260c5d140558002086c08a805900aa03341f983f5035e16ac0aa84b307c219943d595752446) (ReplayFast.packedGroup 6 0xc00882d719aa08ca022c003000a1e640018e870282006c6f2800f0022011414d8e951cf6012c1a880a91a71012e00882c700063a1c74f831500c6138c2728b8305ba1cec3aa83b0808b000c74f857b0ae61794277401b80063794031801105ae138c272854f26b20cbc9b18e290b9a251c0f281ff1c7e384409b804501d2006a022c00300220c241888e7b1d0e0e1c0848d510afe365a00dc0031c220124714801100724614127821526aa4cbc168400f800a135c00284e509ce133ca47845713a5001630781530007000c033806b001e012c1b0801b0e56000c007804b00ca007405980050089006e001800f0036012e0f1805300a2013c304861509c6139450c8c970eca2464484890d121e14aca55939e8037012c001801d00360e74002404b8006138c27288311056206c40f80450c3e4afc31d852b08864a32002c00300ce0194034806b000a0592022cb8703c6014c02784e309ca203c415881b103e14ac362401b80060134183400588e6005a001c0050d060014395800308c60174022801b001e004416b857309d2012c037876700fe01dc24983ca80df004416b84e314e614fc15d806f2955012e2778e311bda34ecad78e608007017402280030036003c2bd85730bca37a42778ded1cc2021c025816b289234ea02ec3f700050116a4d80058006003c002801b0d120bac0914005801e000c1fb80ab0af615cc08e801b04d6000e00880390b0a138c2b980d7021a08d40ad80d502c6017429f82c9059623fc00283150522011427685cd1a4e358c12881310e0a000ca394005859637fc6be8d3b268207bc00281310d5e2aa2086c0d7021a058c395800f0af615cc055811d8bca1a22086c0d70c2e46ec02e947f0b0a15cc118801b001e15ec23185e503ce38c47508e611d1e37fc6be8219097e05a44ba40ab81c602aa06bc1ad09ca138c2a785850c2e15cc27480d7046a056c988828103561a0c30b84e909c64c44140815b28fe363a06bc1ad0036138c27280d703fe1554191948e81af1394271854f003616142b98231147502ae00d800f06d2024c24a406f8596011200dc01b021a01bc05586830e56118c06a838307ee004401c817d02ca28847188e611d32391469d8e811b7a1c6c22a86ab08bd02ae007810d00de0fdc2b9857b0bca004416b84e309ca02ac043804b00021a64a24878104c619a428e8e511cc2438c5c18c72815715cc2bd85e509c637b46e58de119420492043c5730af617940088a211c623a3c74c948d0e3604e4409893080df526c00d404589c6139447f8529155a2aaa00dc10d07ee0434007857b09c615cc274801b0d12099c2e685e5070604d4037804508c6035404381c9038a464413181e51afe099c00880390306484c1348de0810f004401c84e304c208e429f82cd059101162b9857b0bca1734008803905ae160c2c28215244608c41ce9449011a011405580871b8e34fc06780d6815713940f28d0b28c1021e0318011007251cc3508e1b1c2e36946a186dd12cd01be2b9857b0036003c34485e5070604d42e68267021a004401c82d70c2e138c274800104c609f404381c508c625e40f280d502ca092c6bf8d850f021a64134834b0cd201ba043c01100720854911839d2892023414280450e364614a39829e80bb16142b9823100220b5c27182368097525ca5684ee8037043400880390c2e138c27481ad054a021c133804b00364c4413e8261287a14b408e825524264da200dc26709c6149c007922326f651240d481ff0156017427184e50aaa0c8c10a8087054a153c2e680110072006ca508dc680971394271854f0b9a004401c861709d2000413e931103fe08542aa8d3d06460a1410f804b230a07d43978dca843f36bc6ec410d821a1cac34184e309ca153c16f81638c2e138c27491bb039104360868e9504fe38dc007801105ae15ec30b84e30ae613a430091bb0d120a642f2816328ea087c0e481c7244635941b484b10929087e02d85730af6179400880390b0a185c14082310002118c10f82b124250b7e2c286170ae60a041188001144238c47308dff268208644b4427f821a185c1979305115e07fc000947f023b138c27289af135a269c4d4877104fd003e26a84d305be0474265810d24460b840b2943d0af6185c271857309d2099c13e8979262251842f28a2100223a3c0078d3a823b0b7c265810d023a132c15284b902ca1fbc3438a211d3236f475086a91b3d0b7e265848f05bd0bae3008676823b1e0408e42e19092047216fd4e102390b4e15b82de84671614271857304664d5447f42d19c52384411e8d50859b4614165c219043a349a158c1310256355a11cc01105ae138c0258cad103102ae50589a31425017602e8dcb03ea371a02ed4671b62044402e8a010561006e1528011007208e4165801b027a02340558817008a484a165cd910982365211bcdbf22c24e1c47f421f846e0044271821e859300442718d2f1be6175473042bb9caa12f472e40d580c6371c06a8d24856334fc6a684c11a9d04d609a8010835708dc00882d70b0615cc1ba84e31ca237cc4f189a1035625ba130c261268e07bc6f8426784ce2e246f04045809601146a542a580220c441898e82853f033c69f429b9d363a1c25f8de4850b386c6d2815f1b8d09b60ff827c843f36fc6e88d25043e37b2135c7090c12))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc6f540a99cda2812037c40d09725064054806f015726d407889e880df506420684b900de27bc0788165026d01be19a806f14461fac26e844d132d02a63ff89c913ae059424340a7807e0ff4242808701aa1a1c05480a702b603c405540d593f628cc4f68a091462276c095861f029e054493487dd0d0e28cc2cf8a31106e20cc25c8a2d133616fc104879109be1384347868b0dba1af40c78ddf1ab6112408540a7821a035405340a993aa16f40544135897228cc4f68a31249220cc20681652832289a06acec7021a03543f391da825727ec51989ed14120b9451840a78b7a029a086ca030f1228ac3c389f481af18e432289c281ab1a548fb81e725ca071a043c4cb007e12141fe83ef010e121425c80151c7204b400083ef07fa1a1c06a80d7021a18e40788bf90b7a02d453287c10a422fe416b878d24d604ac5f540b5829a02d206bc6871c7212e400a800105ae2eb462a8c510c7e1654290878d0e9649ac1458c4314f24bd43e080d681ab04b400082d718b2346c600814d0b2a035455d87c1026a46c48de80f8826b347468d82d70f1a49ac684812ba5ea035ea0c918081ab05349c4828b040e263c3a540878972005420682d709721a1c06a80d7010e04ac3c48bd5185604960bc9208810f00043e08687024a021c15c814d03da4caa043c61f026a021a092c68700021e2409282b9029a4f9470787d516f605245dd41258f12164ca0c848723024bd490186251881035e343840d0972035c092812b836606b4078812b176504963c48a9917aa07bcada8c2a81af1a1c54184b902c6187c8e987dd0ea2035c09280f114c20a2c5dc412594ea0a2c60640d781ae0494078861f23a61f743a8840d0516213c0b2941914bd035e092861f23a61f743a8840d109e035a0b1c78902c607be15c82c114ed058e2de88e919f21f540a4804481ab1a1c20684b901aa07bc66e40d58d0e12e406a81f30572058a0f9d32b0faa47148d8877b02c710346298c1311ca035e0b280d681ab1e2462b8c8f0b260ae40a6866f02c603520f7ccd918de24ac0b2941919a507b63ea91b1238a0a9a016c027005a0d1c3e5412b97aa226c5e081650255056e0ad8a04838f071c4ef41e793d228148e589f683cb0af44b682b312d100fe343803e8357315415a8ab68287044c0a1403f807e063401f87890356078e6e28d1a83571e2424281b30356322c0e4cbb901e230320d9c25b19b106ae30f92690faa46c48e281ab010f314c0438aea807f00fc661803f090a12e400a83d9021a04b471c84b9002a12b407c81b3283206ee5f98d1483670cd42ca84dd0a5e06cc0a693a32b2630020d9c3ad18b1043666d8d1d17fa31540a681b1166100fe0868485007e281450481358c3e475403dd5550fa900fe08684b9007e103425683d9026a187c8ea87d522e227bc03d8165283206ca03dc07b13d906cea228a26826b0f6451889c32832288c09a89ad0c4e564209ac5bd1386275c5958b2712fa18948dc8a1a807f043409a81c7037609c40d98eb3133600fc4e341c793da1e1c4ee41bb8366187c13889fb138e0f3c31e82590d4e287c8dc82d3130106ce4e5878713b504d6518813502b7127c4fb410d821a121425c801502b6187c8ea87d5236245c40d682b9288a228a0d6c61f17425644617415b87b23374256815b0001043625c8015095a0f6408681ad024b187c8ea87d522e2511409241ad8c3e47543ee875107b2103425c884f02ca187c8ea87d5236247142569419090e06ae15c877a82cb187c8ea87db0efa1f743c185930cb21b9c34094d32a2e01240f483a70239043625683d900020434647815ba832056c381806e821b00041ec810d02b6058e3ea8149895a1034a0c814882b74f9495f82c10572054e62091b914ed052627983350b26196c25c91c522e201bc4af84a31a26315c3bf84f92b8e082c10683d2821b0004022810d029a315a09bd419137d04d64f48045146104c62de8c6727c9022631d8088825750645e841258c3e47543ed877d0fba1e0c2068593120a240ca0c8c870b7614bc32c86e729a6545c1d185d0823b04ec155410d866a11b496987790fbe4f948ea82c10c3e042655c91b91a0d035ea0c848681ab164c9f287d5238a11b423583350bd619ac60940ab9372127c4db40a9939a272472689ca814f281c4f58e4d13f102262dd9586810f2ea42b78c0c80ff07dca28407ba88a27a2037d445240248245f8406383e63d5202ec3b9014d016e2e2814880230ad400840558c720152025c139011101168f388cd23b5006e31f828c80231d4c48b400f8c5633aa002c5a10be5000e0018de5000a003c307800302a6325c20681e300a638dc027805b00a2010c00180110072365c7088e7b1d3e04ac0f682c70a1a07e43484005800a003c001801100720b5c6f280630f32050400d8e9f062a01141a58d8d06f20cac49f80e3289210340408db703ca012c6cb8047025649f4706404b881a000c0088109298639ea022c003000a1e640a0801b1d3e3794022832b00ba000c69c8045002200143cc814100363a7c18a8de500c6003c01c8e29009638fc09b806f00ee07ec6ce8e110b9a012420b8e5880df000c3cc84e30ae613a427381c7038a0444413405d80c6000c00882d701c63b04a708ff9010236dc6a8821503ca01ec0dd935104c633540d98dfc8097) (ReplayFast.packedGroup 6 0x5945728aed02162bac1d286810579059625c8aed02162bac206885f04662b7c0b286f3090d042e085868715c9042e578810b15c6126c1658abd05ba2b9c0f587e70d2a0b1a16ec2cb157a2bb40858ae30936103495f87db0faa1df48b8921b2a26149c4788ace85972bb431c861f02162b8c05283cd09360b2c57392bf0faa45c425b921b05b3121c09fc13f10210b2e11b810b15c6126c0f591e70ee62b7c16082c9a32628da0f5d21b2abe121a085c3e10cca2bb42e484b118160d0c2ef9199090e21bc0ab8155046e00043b88ae70b4a04ac31a800d04264a9404381db07e6042c0f542c7a5d608da15ec5df090d07f610883450255073e2df82090495010632095570fd61e0c3ce85930082187c29780f101121444a6981fd0c52073c124830d0d3d0abe19a83a5087d0a46255813f860604fa138c5c50cfd099e26584d509a60952130c635069900360068290846b0034130420d801a08320fcc00d03f100b6006802c843b00341574115801a0452062c00d018907ae00683c083ab003474241cb801a1b1a0b8c00d1af104ce0068da8826300340ea4127801a0efa068c00d10d102de0068808810700343cd4081801a0f9a035c00d05b101a6006883a80cf003441a4065801a1ba202dc00d09fd014e006882680a300341f2404f801a0cea026c00d0f9500be006802e8087003404040299166447a010c8b3224500762cb8270802f425405b908e801b01340298017072e1ff4032801d00b602cc000826300420af4039801700ce014c028804f00d201ac0be8d5501a205c411a807907ee0ff40fa80330396010c014800d078a0a241658133043a3baa014c2bd0051016e15e805b0053005c028804f009a0d74010807300ce01ac2308409098200a484c405b80b605f40988021057a01cc041806700a6013c034806b024e19840f5894512aa246c45b864904b211842ac8961088e14d41e4915f0832407a0f5c7fd00420af4039849704d212d40f541318ffa000400b8053009a4f842c0858b0731049e3fe800100420af403984970106019400e88d711d6230422088e3272a236c2238c95024e232ca7b91b880b71ff40008021057a01cc0418065003a016c15c88d711d6230445486251196464c0e0956a80b7125c041805b11ae04c4475405b8ffa125c02d85930262221415388b680b7020c4aa88ad00b621d211ac1d70ff907ae16e892e8043005c02680531c11007ea0e94c0802f020c033806500d201ac010801f03d6376c00b401f897200843fe801f003a05f40ac8015058e099a010c0210ffa08d4026804f030a020c1078688846b020c3428807092607aa010c2e10ffa019400e80b301060144010804d009e35541fb8185041e0dfc10981eb096a12dc1c491a506ce04ac43282350162230c46088eb02be0b22170c7fd03ae35ec1b494928107020c170806500ce01a40358016857b1ff425c820f057a0052170c4b500a6013416fc5c906860e7a041c7fd009e01340c2820f01050b2e42d82cb10810b7644f892701e2230a168c591184d0b3646494448597211407888528593190caac404380861fc434f42c789a2466215ec45704cd0aae2d08815046d07f631c940f288904fe15e9315065e47fc0fe864b0b96548c1ec83ab027e02049e983d9075604fc98a864b0b96548c19791ff03fa02041e383bd08164c4c9e285870c620d041a282ab0e910af698a832f23fe07f432585cb2a4611741df8842816f12fc05b4291852246e215dc44709324d7c3d084c305e20cc41d0912c8563157433642ab8c6a13fc09042a9a22e444c25e908a854f0ae42ae93d4854b16bca05429f8fea1e2214dc49b0eee1fac28f846880e317ac0384299800226b2148c2e904190a36341818c84bb1d248ff931504ba4a6a0f3c5c303cd0a2e15b82f482b7000411b40eb81d60e140ad428582725742140c263000109fe35c898080070e7423193a10b56000a138c205048a382a135c5bf0a5e1bacac54269829a247433e85f10bf21de480a856d0aca56520f2c6450cfa1de480a856d0aca1c9c15641bf837e0792133c04f24cd09861f0879b23d9096e30f86392aa1095601f84d884a7094c63141d189360742127c0f11339092e26d85350f45036e3bc86970ec6518c26284c301b6107a11cd1bd138d08de4cd8987130a03c44cb41b584ba06d20f7c61907e246ea02dc25900b506ae0f781aa846b0ae415a8856846708cc25c8987002a123c10f42338d0e1a1425791fd091e0ee425c823309b2110c22b80151336262c4c889950552265a119d1fd094e2c3c5848625131a0ae45698c191621087e22b83d6841b084474541e583ca25fa105c61f284107fe264803e83f717241cd41f9903a33cc01741b5836a09f20f9c5270a5e3212055c0ab139107b62df9344807f1a1401f41e789ba08243f24023a37a1c8c39287910ef21ea2001c0030045068e00181a28107000c04140d980060362081c0030205071e001840481db000c07641b38006398a0d6c0032989063e001952e82f3000cac241638006145a0adc00317ed0526001873e826f000c98c411f8006047a09ac003084104ae001858c8243000c30d410d8b26051a085c1210285035616b86ee814f09644e3403f891e00fa043c63503720eba037c1b30f1100fe043803f07de029c26581350d0e0c3c242818d0a72)) (q (ReplayFast.packedGroup 6 0xe94082825d0b6a1fac3f692bb0f061a5c9f9852725ea0abc6158cc705a2333c03f849d018501fe1d2878327e6149c97a8cc705a2333c29b89250b7a074c0fb82150cba131c2618189030e0a14221807f26421ad4321808b0f86172c0e681fd0a46002417f9309005d0bc663581d5181d0416ae6803d0d061e2434282a304ba0414157c49b1125041634187890d0a0a8c01e85bd2b9a09743f58783020a074a12ec2a323ca223461e423b85020b6c14c40cf91b20754490403d85020a6416d8c57007a05140a6833d19b900f66478c570cc21a0c3c48685054600f466e833517fe2ccc2df8209237a1c8c15793451a0d00f662b8bff0d061e24647828105322ccc01e88b51571030e98a8c988117033c061924b0476022c9a2416583aa2ea40b2825d16490bb67378c6a85d71dc424342e582b61d0c58e402d805a120c1a4802e85c70b941718bea85cb2fb45d289bd05722fa40598ad685c70b8c3418be685c72fb417187d517d20b944d28bea85cb0b943428bda85cb0b8c3ea89bd05d60b945e781d517490b8e8b882e285d72fac21993d517490b965f482e5178a26f400086850e522edc5ed82e7893a111c53f42e589664b62171d44517d10a46255829104a90b861d0875b097e12ec7d342dd8bb21774095429f853e12749b042cda26a05ac78c42cba7be4a4a11ec335074a54dc14d42138002093a063c0c704250666624819902d23d74841823d212506667de8fb9047a3cea051c013014610240b58ebb1e1a3b5475681991e0d0b0e133868883ff07fc06c42a5815627b214fcb1109322c12130c63904c246aa145c24d131109de2e2823684d323c44e3424d892609a41268a3284d309a412689da84d3123c126898101820d2c15b8a312656029c3ee89fb0f3a0f6425b813f144e012c31d88bf143e264ca6192b7046d0936126848f091209a44b58237018226e42e289c30c3e313444a42698d72093411b920b0fd61f9c3c18695257e4be430f8a1b249e149c025837b053d0936126849313b10936249824d092609a4074826f84b219144394269892625ac0c082aa82c3190c0b0424f933e26c4127829884371a1c06041199a02121c68a85990c4a04620c0c115030107e6330885c818b03144bd41e58c4609ba0eac49b04d1068624d81e48317134401f41838b5607520b1c2b90eb104d609a893a81db058c07641819366271415b896a82ff26cc4ce82b3138904862408a30822b045415c8cc4822b294c1608bac8217042c15c80f880cf019c241411383763442074ccc31d4e4f0a064c8ff056a0b0462140c5818a0ae415a8ab2818b29d41608c50816718e449b9556816300046aa838d29c2060c0bf8d7b067202c405983d5260237040d380c5011a0e4c08881f8818b0fec21c40b3a9c20e342db808d06ca4aec1f18111005d02c6a7083391af6023406f80150972002c1fd893f1a6502b63038611087501f612f827c80eb36647208d531c5615fc709404b867218c4176924f23fa012c03a8611080e0cbc03e8901077628ec1c680b1058602cc212821a80fb493c025863105da01d4308840719e20f4203ac5af0c620bb4a19924f015a01f403a855712024af40a440ad8b5e18c41769433249e0f44062954d015a2c1c3058149004a106c05940ad85da16bc9278631286602b4062c32d077a010a056c0e9092647f492780ad0a961a22056c2ed0b5e55341e881b9009618c4a1991fd008602b408a80b18b5e55341c68339054a1ab40d08a3a809703a42d7863105da50cc8fe924f07a213ac19c834b07e20fdc14589010776172451d838d02260e640628863019202b40dc930904ee036401780c1058a0bf4025864d0241012e0c0889d0162012c0c586db0e760b8c73584c11ccd0a2e074849323fa1a22089c075022629c405940e98b5e18c41769433249e485c074832d0aad00d601a84e109be54ca11cc4e109be1a320efd3a30bea17a42f785f729e9036e3be87410c6a53ec30c88f4817f091416640a78c3e029c8b58527059602fc11c8cfc817f187c053916b0a4e0b2c31e84470cae282417391d30fb61f7c05f876103be036a053c61f0f9247dc34a80a714124b343d040a793b61f2434a92e513da1f1c145861f0cb618f420684cd143e136c05386a485170f3c50484470c7a0a2c01d87c90d2a4b946ed89ec8517149c14582cb8b3e16644f6924f143d0a2e1e78a0919fa276c0a285f90c3e0b741658981040e0a2a16ec9db028a187c3338eb325410b2e29383cf141233f44ed814525ea287c4e38237237a1f8c6764239828a187c8e987d513b646c411c823685933b2c4fd405d895e0172163c0f718a50af600089da850f16f419a82af05350976295852f187d056e0ad823683bf0a1c20f415b857a042c5708aed04ba2b94223815b15de1a0c5758af114fe077a15ec25d15ca042c570849d15e1056e576810b15c218f40ad87d522e2469c578415b95da187c0ad92e5257e312c56f82c915cd097625c810b002a08da0f5c2d70a31042e578816502161a0c577416582ca042c3428aee82cb2bac0b28ae502162bbc57681eb0fd61424ae68ae283d7042c5778aed0a5e2b943c193f303bf469456f416582162bbc33184870c960f64316825d0241042e0b28ae502162bac2c98aed0c3e077c57191d30faa45c42848af083bf07ac0ef8ade83d7) (ReplayFast.packedGroup 6 0xdc01e80390a120abc5ce83d9001e00e403b848700ff12dc09f40778a121fac3ce958b02b500f601c800f0c7201bc60283a5007a1fac8f2403d8b2a003c01c878303e6051a01bd1a5001e1a0c01c803d00ee00dc03740778d064694007803d0d6e003c9c080390c724694341803d079e402437a844703a2233c1578c951d2630240ae815f08a657840ad822714d100f600793810072305460d89fd04a500de1738c04804b0ad424d81910a1100468d2800f002202aa011cc6905c50046ae686830d0a0304008800f0072008c07889b900221a14060800f050e0632011c039001e275412189cc80230a3401c800f0d0a0304ae48039001e274407889bc801f004434280c1002200dc4c08025046e09142df8023049e276c00781d32af61eba01bc62d0022276c01c80230cc2009400785950b9a198c61b86851412030419a8275074a0b241ec82370b7e08243a488970a0e289a012c683002228b2011c0110d0628b4011801101dd008e342800f0b2a004401c866313b60304330802308a6009450495e107fa0fc419a82751302550c93c81c70592081c293864b144e1eb42a040258046122c22940238d0a0044060800f0072287c01195cd1411008e1d289db0cc2165419a81cf046d004634280110c5a30ec3308023001e000434192d919ea2f946608415066a009450895e119d22c748de820903da1c8a012caa51c060802011c011096e0052008c683001e198c01185a30142009462982b5040e00dc33a803d00ee3364008814d016a000437e8edf0b7208a40bc81a901ea0a0a03bc48b006d00f6629800f042a0d2c331818f0b7202d42458cd8806f008c0128c53056a085400784b9069600dc05d93f11ff24154746814d0d5a466466c40378046009462982b52a12003a012c00f0046028410a84b9069600e41d28037011201fc01288b11ff200f43858f2d088e114c654403d8046003c05083a5006e01fc01c80892332114c01e40259e5643a405d80b900ee009422981c480ff008c0458245001e19d410a941300fe0f6425b813f058e2c444b18b2880ff19d4a098023042a01fc23184b9001e0d2c458803901421c2c0618033088e308464e82b5029a3b7a061c07f0cea504c011808b048a0854231817d0972003c1a588b10e16008c0508039053e3c8c79782b5088e3082045c023042a01fc2318d5f0046003c33a8039074a028401b808907ee504c1fe83f1019e149c29792791a022044045407f8cea003c1d28023006e08541a58663091601fc05d93f10172063c03b81f1004a0ff406190d7019e149c3b340c38b72085412282c7016a2c4203fc00f074a008c05082151e3a3c2c15a82c6806f003c1d28023014208541a5803700fe122c7878ff9224101fe01b800f074a008c10c800f0046028445d9412806f06a401b807f000100de0078023007206a401b80cf074a02841a58219042a030c05d8ff91016452a067c3a50142168c2eb87af0e9a1bdca908357185e15b4ad440c3835208643ec8f211e4a202c8cb407f8b5a114c3db93aa807b332c62282e300220ad4103814d0e4a1e3a01bc5270a6a14bc8f08d01262a022a011c00f09720d2c01c8663007a0e94000807f0b6a4e5495d8c372bc2008c0458535018606a401b822f29c21b5411881ad26da01dc356880b218e45947c0912503ba061c22582652209030e29a8621074a13c4aeb85bf0d621f3c1db8b048117332c13a8ca8811316540444023a72a578461b85b5001e008c01c40898c4214d427895d70aca1e52011c5950112332c62282e31646053410485bf004502261d2859501122ebc5ec808b15b9022695d83a50b2a50d4044826b19a6121c045c65f066a073a044d2bb286a14d431083a50b2a2c44594865f066a16ec12584f1040606a4118407f801e00f401c95cd153a09d454984b714ce2a7413a8a9307b229ec0a6813f155e564c520403d956a000440395e118a600e400785b5282633645fd8259029a341426d8621052e32bc01e85b5257650d201ec71f0a5648cc597400f8d0a469401e8c7f0b5a022c31795e1011600f48d28c7f0b5a18bc0f7800f02fa00f48d28c7f0b5a022ca09800f27e227b463c808918de053454382b50d06322c2cb862f0072198c03f884d21621b7c3d7811107fa0fdc0bc9279229e16e429389e480ff31e424c8253027e01fc5df400f8112469401e8c7f13da2a1c15a85ad0116504c637814d0c5e1a0c63c90290186415c24c84bd04a6414c09f83f3001d030e8d2803d18fe27b463c808b0b5a504c0448c6f029a2a1c15a86830c5e00e40619053088e12dc12940c38b5a198c1f983f7001e075c2e5818e8117469400089ec807b00f4044cc1305b60af201ec683234a27b400091a51916164401c853513da00f46378c37067a122c5438145040e0ad45df863f0f1e036c390403d8d0a46944f6814d191600e463c8089007a094a044d46525120eda01ec3d9177e18fc01e8443102201fe643959315f100f6206865526e6530c3e7879d096e022409f8c868073573401e8a31007200f48d289e880731a0c3c485bd0d0a0a8c2ca83a500fe126c33e823d066a15443ab87790ea600e418a929905360d5c23484c323361e0c04e85f501a604e40e9879103ee080c10b93212342214203fca05007b1a0c3c486850546198c1408299007a08ecae680cf05e2))) (q (q (ReplayFast.packedGroup 6 0xacc0928487044e18e431185b71bb6273403080c10de60ee48fe848f0592485c4e8849f03d504960bc8125044d05e6311859302f24a9ca8b417984c60a540bf412583a203c40e9404181e226fc07887fb0ff2010411b40c3842a09d40d689db0c3e4a043ea91b10822271a042c26508fd01c60388ad902b605e40928b3280e316fc01084b9002a02ac0c4808518ae2ffc66e820905720ab40a68071110502162df84b9002a02ac0c48593010a2eac61580c3050a087c01e418982da07bc0c781c5041205348d74187822a25f40fb8593147a2ae40d5881514ed045608a8a31138608045b689d6827717341404115822a0914599817915b216f4595815a822b0454095c5cd00ee099c88a4115842a06aa06dc9f703e232cc60e82b904de2f2205ac2691461029651894bb145a01dc13384eb024228c40d685990c4a036c65e403d973a04546098645007a302431280a5016a301c0308c050256121c2ef82530532233a095c1150256304a05acc13022a02d4243812b807a30243b88c0e816b02942e6803d016a4c548ff8291065a4a7a063c4b9002902966098115181e00f46048645117222f40528253016a301c223849d1392166431292b5030e062410592b30a7614f496284c2816b12e414340a5981e303401e8c091826045425b80b5180a0a5c3128645014a1dc41e682d8816b177c175406189361db201ecc0f007a303408a8a0d182500f660980610a4e151401e848680c3045405a8a690b42304c30f8687180e04ec24385c100c23014954889480c304ec030863503b606e42d285010b9202d43328343025612d406382df17de05d48ce413ba62a304c1298687180e127408a80b514d2168430f933c816b018497a8c13022a187c14d84870a8a564460640619826045430f8645168e018460685930b7a04ec9514061852e2d1c08a80b514d2463c11787db0e1e1df40f288f100c206a4293844707da094c0f98c0c816b16c45a38631056a02d43f482ae856b2d1c09d8114855f304c905815a85374bd41c5815a85330454312875e852f1a1c603428d8c6202d2143c015139104ee15f89c8808b1a1c629813b008a129c614404584ce1a1c2cf8335008a1e2430f878724d2306c3ee84570de612ac3a8848709b20e843b88353187e0b5c318929c808b011424b8335095216f4133859f09720a1c31c861f24d21f743ed87830efa54940f980151d950a1e19a84a9183a2eac142c645008a125cac891e50c3a1fac3a880be814f06b40538a3085070fdc96740c3890a123c25c80c30029078e2ba8589046102ee0b580ba801f003c0f14113801e044a140c00f0585042e007810a84eb003c9e1426b801e4e2a074c00f01d10606007818082ff003c0bf4119801e0462064c00f019109960078dba84c3003c66141ab801e06aa0dfc00f037d06ee00781ba84bb003c687412d801e04b2126c00f1c71092e007830e8487003c29c4123801e048a07cc00f01f1052e007814a847b003c719423b801e26aa062c00f018908be0078c7c8453003c6a44227801e33da10cc00f26ad085e0078d088407003c5d64201801e28ba0fbc00f156d07c60078cb083df003c62a41ed801e307a0efc00f140d074e00789c483a3003c4ec41cf801e27aa0e3c00f145507160078cda835b003c5194191801e30020c7c00f17f905e60078b3082db003c68e4169801e2cd20b2c00f1969051e0078c58827f003c55d413b801e314209cc00f177904560078c10820b003c53c40ff801e2872077c00f188503560078494819f3a3423980dc8187003c24a8457007d02fe22b8255007e0e8406a929c805302fc0148a60817f02fc3438a5a817f003c52980bf14ae030c52c8a67232a177c0a28a5f0302190437c8a348187299c24d80bf14ae003c1ec8a65096e04fc52f921b0fce479c34a8a55257e012c47f40bf881a25ac0078a65017e295c06187d522e2299c00a849d0c86469a061d3392656298a05fc00f022900a60078a6514c6187c2c992a914ce511453140219e12003e342800e802f005c01084bd0051020e23a8082817712f40b48ec48173083495e40b58efa1c3c478948703c90146017805105a902ae13391988143149c29a92f505c5022e2df8c46803f164c00f4077801e1a2201cc13b08a100de007824d092900860109094804b05b477b4011a12a05ac788400f801e0004008400f801e1a0c01c8011234a00dc078807701162ee40508a550b2e009405582ec814300e400780f1234a004461b81d51765022e01c800f01e20044341808b014230dc05c40a18072003c07886830022298415a80a1016a02e60ea8bd2816b469424583db2ad23c82055c48b25b2114c24b826105c5022e01c800f002202ac078808b272a30dcaf095c9179d022e01c800f002202acae6808a81570abc284408b81e216541d285bd14b202fc56940778072003c01b80f1234a1a0c5ef812f0b2a01dc96c8089896e01ca03bc00f007204bc0788011179a0cd40a681df05c900de8d2800f0d06573401b8c351d2e2e8c1ec800f007212dc09f84870a5e00f6592815a806f4694008800f0d0600e401b807707b200f424d808b028a022425b8a75027e37bcaf081650e3d022e6068335093618e496140898d06469460685a3066a003c24d83d9007218e425b813f0e3e137407f815a80ef003c34191a50022) (ReplayFast.packedGroup 6 0x29408e80fd04be03ac1808003016d03265188041018a12244f692e50fba1ac4002805d04fe578450f95d7035203a436a85fa80bb007c4e382591462187cab1805c818b4664006401b810a0016006802108ae12b412a83a10036010406b801f0b7a098400291e304fe1fac3c1810d0a4e4bd498a87c48037006c02040318062425a021c0c9018a010a094c129051223ba073c46502ce039c1448246822b18e4a9c410584ce02c207bc15b090e30845928b9e807700ec1bb820b0f9e0ae42cc879d120e121a04ec5890a1d0126115813b02e5010602080010426007c1598260808300041308001003e0104109862704ae007c06b95a28083084c00089c70c4e007c1588236803b05a400e801b04d60084020812b030e03dc09f861f267e1f548e291b10ef6228a00ec635004204ec0bc817f01f2092c00a80411b0e093404e801d0052041407881f6803b165c08a8205288a18e43f587e70e5a1bec8c585270a5e50041128889090e01240d4864b0a0600720bfc5bd02fe001408a801f0582096a0bfc59302f200a435c8645002a21fc396840d14ee149c297951482f3061c0bc861f04b656440c04179830e03e4122802901e204120b4c4b9004104fe09f824502d1034606892f48093173402440378b9a13d2007c037001d05ce16e800e82df07fc00741638576003a0b0c1fb001d021e043800e82a31ef400741238246003a0a7c1a3001d036606c800e8203040400740fd81fa003a0a4c435001d02f605e800e828b09cc007409f813e003a099c1b3001d04c6aba800e825b38d400741259c3a003a090c391001d02de05b800e823b0bec007410faaee003a083c5cd174d03fe0a4800e81d70fac00740e98f56003a071c793001d034e92f800e81a3151400740c98a92003a062c547001d030e2f1800e817f178400740b58bb6003a055c5c9001d02962e3800e814316ac007408b8776003a042c687001d00be01782ff026101de1a1808480df07a4568403581c600d2022c66103cd00e618d80388007062c001403f856e0aaa01ac31f01d5003e01f801f007e01dc01a8ba90de6121c629800f000201143f38695257e4cec61f829b14e9011601f80771752314c9058233008900fe03b8035095a103425c806f001e115c01f87890116187c0c68001029a0ae499586350fba1f6c3ea87df25aa1d443be91c50dae041c05f816302e605bc06984f703261b6439b84a3016608cc0e4403580ee12e401a408b8f1218e497b8bfa80df01dc25384b900de0054501406f80de02ac03b4045808a00f2007c00f0f11012613580c503564ecc06440478092011c63a816b1da101ee11e861f090e0154ad18cee80c300f415c812c80bb0adc72f4041897202ac00a4035802a003600682c8803728c400d80411301006e2e68125035a187c2c9801b003d003601a8687018200340534035801a06b4518861f006a007c516859300ba029450f801b846e271c12c9193003656c202ec00d145a28c40d68035003e093c12e82790fb6017409085b1051a271a02ec00d035a007c12782790fb61df405a400d803e08dc006805d138606c40a2826700c2543c502406180ba270c00f82370c8617148f187e704c2158412787e9006a0f3c72682a52326286c26d862503f10176130861f003e03c400682370c8617148f187e70ac2093c3f4877d0fd61e0c01a82670d0e06342c980a1095e5492006c035001a007c11b86430b8a478c3f382610ac2093c34a803700974afc17180f1143500de8dc81c127c20ba4108818302650036060849d0c86007c11b85c523c61f9c34a87e90efa00d401b8261031a012c95f8a1b038201f400693e08097190c0788447014200ea01bc01f049e1ee411d8061045100d602e804b006e09fc03d81c7006a073c8fe80ff046609149d98114806b01ec0e3803700960d2c253803480f700dc025827f003e0adc03d84a71406127c0b0407b8096007c2de800480bb1a1c01b404b930228c4020c0c3046d00de00f826104fe03a415580a7018100d60e786d103bd007e01a80c103a2275c01b89c913b601041d083c313aa16f400d801f03e605fc1644041806a0304257825513b600dc4e481d113ae187c01a80c108ae129c16489e7139900de4ed8035018208dc2e284af13ae18e40e8861f10061ffc938848f23fa273402e89d105ae166401b89d50a6a146432a94b9100a0b2c24f81f50492047201bc21b006b276c4eb81d1006a272497287d522e2010424d849d139a0b242ef9201090d00d64eb8035051600da020c9d70c7209dc33c403783a2273424d803713aa088c4eb4037939a126c0e884b90082274431292bf12e61f5416491712436121c18189d7006a00dc34d40418fea012c4eb803580f6022c12787e70d2a1fa43be80350081022e3f3869503a2464c110407b9bb622344e6404193a2493c293810e806b4afc0e8401b854a27bc130861f0cb6090c030824f23aa1f743ed87d50e021e743c187130efa46c403d883713b609ac4e38259003608dc2df82092b16022c8de8041028a172c67e8a09066a1e440a8814f268a137c11c8035143e09040e091b90b6206dc0cb8d6103c607f40684125814a287a020c041144d0186311812504c20acc243822702f2272431c817f1d96177c37989cd00c203020bfc5bd1c9a273425382e7018105e613181bf04c2)) (q (ReplayFast.packedGroup 6 0x28402982cf004200c4016401582e609b41918fdf034a46e42aa400f801a055c332801d00120364000800f001611dc23c801f018605cc07281a5002a19340a18042803f003400e800901b2003c00584790026055c33280cb00360004131801f02660ff40d2821501d2066c44080a3064e008406d8031088a21dca28402190b2017a00fc00d003a002406c800f001611e40b0400f80120fdc0a0893f0dc60514937400d801202140048021001e003404580070035003e00f800d8042003c011800d01a9007e00f800901fd008e0078d7a8043002406c401f8002007c00781d7012206ba00fc58b0b02162400780411ae6075a007c02104ce0024013800100420fdc0078023003600a400f838d01be0234a70839d29ee46e40da835f000e0374026812500920ae401a852700fa0454017803b088e03da00fc0230036008401383f7006e00240198079083a194425d83c50186007c0ec40378036008401383f7006e05740b58033097a415a01bc01b0042009c1fb8033097a3b9c0af8f228053008c00d802700420fdc0149195006b000406a81110012048c05586e10dda02e4081402981f2006c0148165028e111c01a8cfd029500d624c814d20cd00a610c801b0012555c3f487e70fda1d848fb869719fa09340ea816303d9008e0138001004204441fe8029004600b607c803502b5008e011801a8053063c0008111004e2b64014801a801f009c0008021030a37d408b80f307fa006c01b800f0046063c014cbff17562d8c0ea802900ce2f52011c023005a315c90587e70d2a4cec95f8152805b0a9c48585a10b320422011c16d03de17140d082092232052c03381aa801f00840138df5030a045c07980370012006c1fe83f70046003c01e80f104b2012c0048001005a01ac0438113042e14ac38a403d8042009c1fe80010012006c01b80230c7e0fdc0a395570fd61e7401e802d00d6021c08993b101dd00f6004802700960082007c021004e37d40c280f307fa002400d8117006e008c30f859b001e15bc069803c801f00840008009004e00dc1fe801b0046187c2cd804504d6003c0da8067188a035423e809b009e014408c4045804200040048027006e0ff400d80230c3e166c1fb932b0fba1e74022804b81a60352022c02d00d6021c4ad4023804606445d7861f0412220c67e8bd88047002400086392aae1fac3f38695008a080c0ea814b24e247b401681390662021c011404580124cac95f8181001e0b8a01bc001021603e40ad803526561f6c3ea8713238a46c43bd803719fa2b4a01bc61f0c7e03c412c828f16220b4c0e6802d034e290201acb3312162b62013c021001205ba010c01d004250e400480d9008900866aa80090002036408880b1030a006c07d802112ba4f9c74480b5017e03b2010c01b07b2002406c8635026e008421b929d1d120d9401a4021801210b40558065073d00760048084802b027409840098042083c0108267001235540258001018e18d400e8015030a04f422b929d07b209541928b8506ca049c03f802701220bbc0de822d006e08c200ac009020a0082004c021097200540bb802108ae12ac12a8439070a0084255845704aa0ee400080210956099c25c825508724d247608387003a361c942827d00e2066c0098009020e4bc444088591a6a3394298943b0031012e025802104ce25da025c02104ce35ec010808f0002129c0158170808b02c40c2403f85421c6444094b1007e12f483e8f57211a15fc7f6403181460c9c009803100da12f41664031819622041508719296200fc25e908d0062038444c8ef2807f440480b911d0afe3de200fc19f2165006e151823d0c3e006c61d8be505720ac458e401b8546006c15c80b305c9006e151861f0036025401e401b854608f430f801f18762e8cac882a3003e30ec044807317460494045930105ca149c592801a803f0a8c11e82b900e612dc938932b0faa47148d8877b05e50016002848900ee001400f847907ee0fd41f9803f0d5a024c0108cff1aca000c0aa81570cca1efc6af8041000601141d081af013e083410a81e1058a1b7c06684bf015e05ec02b806300de046a022c3a102e602f408788fc807f0fcc1fb804102ae0f8c0b8401f800a122400183f707e60a8c221800100e604bc11e859f003e09940ab81cb00aa006c32c803f0a4e14ac0a88e68807f0a8c105823c803708f4149801a803f000c00084790106075c21795de803701ec5ee8259090d0036001821d00010016001802102dd000e130800d008a006c06080050006126c00f8041046e00fc138827f0fce003c34a804a808b000c00f80a9008a00fc13f40458966010400f80050006028495d808100ba003c05280f1008a26fa052c00314464c1c50d405d8c6a02943258929046a097c0ab883e808b007c00180f10c3e01048b99307054a56ac17140039462187c00f8003008a2602001c0410006289c00280d1143e001402080a12576000c513800d0c96029402e85270186268c09081a903c6047c0a7883e80bb000c51393150019000e00189811462187c00f804584d6081c38e87d5236219ec4e34003800a0104007801f0a1628c430f80031412196c50f88bf0b3208dc4e380452466096423381948007129c0608003014e27ea001c0c50cca0104064800300ba09fa001c527000a4bd445f864b2852) (q (ReplayFast.packedGroup 4 0x10431a8263001a0044000801d12ee1b7c6af801b02ee05ec06a8477001e032c0ab827b23761efc0d780cd033a066c306821503ea039c12887070e2e1b043b4829d0252001420380a3017605d4292841300723fda002c009008200046af801d019a07d400681770f7e098c0bd80cb0016006c007897701aa055c0d7821504a21c1c38b829d054209ec0cd80e700c2011c0e091bb0c1a00141f9823f1702030c8c28d1901c614cc29d864f037634042b78b1e802305f40064001801a05dc0bd8000801f002406c800d12ee1b7c06a84790cca04cc11f8005097612fc1708025019d002e006817d001200340bd80d28003007400480d90196006c0008263001a002c3328157001e361c23c83f70026005c15480c302660ff40d280e90336028c1938011097a42240e1803e8017003407a801d0012036400d8a3f02b2026404b801900160fdc6b281dd0029002e00e80090246002a00cc01d00120064056817302663a2409280d48033000400483f7002a07740968dc0802b002403a8059003204cc25f8d88801f003407a800f07c20a0c00e800901b2006c000800d00d201ac9a4843927ce00548b7837d18650056004801d01b200046e0800d02ae199423c801519ca007c952813302c1007e00480a31102004c00e80d90196006c0008263042a) (ReplayFast.packedGroup 2 0x60024006800b00025384760808501b200140a48ef8800b0034005800127e23b0400480a100824aec080808501b2006c00394e1011e18d40028199066e3a24040829f0056016c09a40058012002c00680011d820214a7080d902920352000c00b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31796 : (runProg 6 (evenMask 217) (s31796,get4 s31796 0) p31796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h91 h95 h96 h103 h106 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u78 78) u93 93),(R Z7235 u88 88),(R u1 Z4 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4878 u78 78),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 Z2183 106),(R (R Z5508 u91 91) u127 127),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2932 121),(R Z6402 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4248 u87 87),(R Z7418 u80 80),(R u68 Z174 68)⟩,⟨(R Z1338 u92 92),Z5131,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2346,Z5698,Z2346,Z2346⟩,⟨(R Z3237 u31 31),Z6646,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u65 Z430 65),Z4508,Z7609,(R u65 Z430 65)⟩,⟨Z1805,(R (R Z5282 u87 87) u124 124),Z1805,Z1805⟩,⟨Z2607,(R Z5856 u127 127),Z2607,Z2607⟩,⟨Z3540,Z6798,Z3540,Z3540⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R (R Z4767 u78 78) u127 127),(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨(R u103 Z2007 103),Z5403,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2745 117),(R Z6176 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3754,Z7025,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4033 u78 78),(R Z7287 u46 46),(R u65 Z26 65)⟩,⟨Z1095,(R Z4894 u78 78),Z1095,Z1095⟩,⟨Z2216,(R (R Z5558 u93 93) u127 127),Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R Z6466 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z248,(R Z4342 u91 91),(R (R (R Z7440 u46 46) u80 80) u92 92),Z248⟩,⟨(R Z1420 u32 32),(R Z5175 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2423 u15 15) u39 39),Z5797,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3353,Z6702,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z526 79),(R Z4637 u124 124),(R (R Z7674 u46 46) u88 88),(R u79 Z526 79)⟩,⟨(R u68 Z1853 68),(R Z5301 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2661,Z5958,Z2661,Z2661⟩,⟨Z3593,(R (R Z6844 u46 46) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R Z4787 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,(R (R Z5423 u91 91) u93 93),Z2030,Z2030⟩,⟨(R u53 Z2762 53),(R Z6234 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3799,(R (R Z7072 u80 80) u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4132 u91 91),(R Z7337 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5072 u87 87) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2241,(R (R Z5574 u93 93) u124 124),Z2241,Z2241⟩,⟨(R u57 Z3010 57),(R (R Z6520 u46 46) u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4388 u93 93),(R Z7474 u80 80),(R Z304 u39 39)⟩,⟨Z1520,(R Z5200 u87 87),Z1520,Z1520⟩,⟨Z2472,(R Z5822 u127 127),Z2472,Z2472⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z587 68),(R Z4690 u127 127),(R Z7746 u94 94),(R u68 Z587 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5324 u91 91) u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2684,(R Z6044 u80 80),Z2684,Z2684⟩,⟨Z3641,Z6904,Z3641,Z3641⟩⟩,⟨⟨Z908,(R (R Z4809 u78 78) u91 91),Z908,Z908⟩,⟨(R u103 Z2062 103),(R Z5473 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2817 53),(R Z6298 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3840,(R (R Z7118 u92 92) u94 94),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4198 u87 87) u93 93),Z7383,(R u4 Z157 4)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5098 u91 91),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R Z2293 u124 124),Z5678,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6562 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4415 u93 93),(R Z7525 u94 94),(R u68 Z367 68)⟩,⟨(R Z1736 u42 42),(R (R Z5226 u87 87) u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5838,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3475,Z6773,Z3475,Z3475⟩⟩,⟨⟨Z657,(R (R Z4728 u124 124) u127 127),(R Z7827 u46 46),Z657⟩,⟨Z1961,Z5382,Z1961,Z1961⟩,⟨(R u53 Z2725 53),Z6113,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3719,(R Z6944 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4842 u78 78),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),(R (R Z5491 u91 91) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2899 128),(R Z6330 u80 80),(R u128 Z2899 128),(R u128 Z2899 128)⟩,⟨Z3879,Z7182,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4002 u78 78),(R Z7249 u94 94),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R Z4882 u78 78) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2187 106),(R Z5526 u93 93),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2936 121),Z6418,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4290,(R (R (R Z7423 u80 80) u88 88) u92 92),(R u1 Z186 1)⟩,⟨Z1349,Z5157,Z1349,Z1349⟩,⟨(R u106 Z2379 106),(R Z5702 u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z6660 u46 46),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z461,Z4596,(R (R (R Z7633 u88 88) u92 92) u94 94),Z461⟩,⟨(R u4 Z1822 4),(R Z5286 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,(R Z5862 u127 127),Z2611,Z2611⟩,⟨Z3548,(R (R Z6819 u88 88) u94 94),Z3548,Z3548⟩⟩,⟨⟨Z773,(R (R Z4772 u78 78) u87 87),Z773,Z773⟩,⟨(R u103 Z2011 103),Z5408,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2750 117),(R Z6194 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,(R Z7042 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4039 u78 78) u124 124),(R (R Z7297 u80 80) u94 94),(R u65 Z31 65)⟩,⟨Z1101,(R (R Z4898 u78 78) u124 124),Z1101,Z1101⟩,⟨Z2222,(R Z5562 u93 93),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R Z6478 u46 46) u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z254,(R Z4354 u91 91),(R (R Z7446 u80 80) u94 94),Z254⟩,⟨(R Z1471 u31 31),(R Z5182 u127 127),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u79 Z2431 79),(R Z5806 u127 127),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3373,(R Z6721 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z548 4),Z4641,(R Z7679 u88 88),(R u4 Z548 4)⟩,⟨(R u68 Z1860 68),(R (R Z5306 u87 87) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2667,(R Z5982 u88 88),Z2667,Z2667⟩,⟨Z3598,Z6861,Z3598,Z3598⟩⟩,⟨⟨Z864,(R Z4794 u78 78),Z864,Z864⟩,⟨Z2047,(R (R Z5427 u91 91) u93 93),Z2047,Z2047⟩,⟨(R u117 Z2782 117),(R Z6254 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3809,(R (R Z7078 u46 46) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4166,(R (R Z7343 u92 92) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1192,Z5081,Z1192,Z1192⟩,⟨Z2252,(R (R Z5578 u93 93) u124 124),Z2252,Z2252⟩,⟨(R u57 Z3015 57),(R Z6538 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z334,(R Z4398 u93 93),(R (R Z7479 u46 46) u80 80),Z334⟩,⟨(R u1 Z1668 1),(R (R Z5205 u87 87) u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2481,Z5826,Z2481,Z2481⟩,⟨Z3422,Z6745,Z3422,Z3422⟩⟩,⟨⟨Z606,(R Z4699 u124 124),(R Z7756 u94 94),Z606⟩,⟨(R u117 Z1917 117),(R Z5331 u93 93),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2699,Z6070,Z2699,Z2699⟩,⟨Z3651,Z6914,Z3651,Z3651⟩⟩,⟨⟨Z915,(R (R Z4814 u78 78) u93 93),Z915,Z915⟩,⟨Z2068,(R (R Z5478 u91 91) u124 124),Z2068,Z2068⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6304 u80 80) u88 88),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,⟨Z3859,(R Z7132 u94 94),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4222 u87 87),(R Z7392 u46 46),(R u68 Z162 68)⟩,⟨Z1300,(R Z5103 u93 93),Z1300,Z1300⟩,⟨(R Z2316 u46 46),Z5683,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6610,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4419 u93 93) u127 127),(R Z7553 u46 46),(R u1 Z389 1)⟩,⟨(R u106 Z1746 106),(R (R Z5230 u87 87) u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5842 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z6777,Z3493,Z3493⟩⟩,⟨⟨Z664,(R Z4752 u78 78),(R Z7843 u46 46),Z664⟩,⟨Z1965,Z5388,Z1965,Z1965⟩,⟨(R u53 Z2731 53),(R Z6129 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3727,(R (R Z6972 u88 88) u94 94),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4846 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2128 121),(R (R Z5496 u91 91) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),(R Z6338 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3883,(R (R Z7191 u80 80) u92 92),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4021 u78 78),(R (R Z7253 u46 46) u94 94),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R (R Z4886 u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2193,(R Z5530 u93 93),Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R Z6434 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4302 u124 124),(R (R Z7429 u80 80) u88 88),(R u65 Z207 65)⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨(R u106 Z2386 106),(R Z5707 u127 127),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3323,Z6668,Z3323,Z3323⟩⟩,⟨⟨(R u106 Z476 106),Z4606,(R (R Z7646 u88 88) u94 94),(R u106 Z476 106)⟩,⟨(R u4 Z1831 4),(R (R Z5291 u87 87) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z5866 u124 124),Z2635,Z2635⟩,⟨Z3570,(R Z6826 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4778 u78 78) u87 87),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u103 Z2021 103),(R Z5412 u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2754 53),Z6210,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,(R Z7058 u94 94),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R Z4044 u78 78),(R Z7304 u80 80),Z35⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z4902 u78 78) u124 124) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2230,(R Z5566 u93 93),Z2230,Z2230⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6486 u88 88),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z270,(R Z4362 u91 91),(R (R Z7450 u80 80) u94 94),Z270⟩,⟨Z1506,(R Z5187 u124 124),Z1506,Z1506⟩,⟨(R u103 Z2438 103),(R Z5814 u124 124),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3382,Z6729,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z557 4),Z4658,(R (R Z7692 u92 92) u94 94),(R u4 Z557 4)⟩,⟨Z1871,(R (R Z5310 u87 87) u124 124),Z1871,Z1871⟩,⟨Z2672,(R Z5992 u94 94),Z2672,Z2672⟩,⟨Z3603,(R Z6878 u46 46),Z3603,Z3603⟩⟩,⟨⟨Z888,(R (R Z4798 u78 78) u127 127),Z888,Z888⟩,⟨(R Z2053 u39 39),(R Z5445 u91 91),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2786 117),Z6270,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3828,Z7087,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4179 u124 124),(R Z7356 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1208 u32 32),(R Z5087 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2266 u42 42),(R Z5582 u93 93),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,(R Z6546 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z341 4),(R Z4405 u93 93),(R Z7486 u80 80),(R u4 Z341 4)⟩,⟨(R u65 Z1692 65),(R (R Z5213 u87 87) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z5830,Z2491,Z2491⟩,⟨Z3428,Z6751,Z3428,Z3428⟩⟩,⟨⟨Z619,(R Z4718 u127 127),(R (R Z7763 u46 46) u94 94),Z619⟩,⟨Z1937,(R Z5335 u93 93),Z1937,Z1937⟩,⟨(R Z2714 u124 124),(R Z6086 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3675,(R (R Z6934 u80 80) u88 88),Z3675,Z3675⟩⟩,⟨⟨Z926,(R (R Z4820 u78 78) u93 93),Z926,Z926⟩,⟨(R u57 Z2097 57),(R Z5483 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2880 u64 64),(R (R Z6310 u80 80) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3866,Z7147,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4238 u87 87),(R (R Z7401 u80 80) u94 94),(R u68 Z166 68)⟩,⟨Z1311,(R Z5109 u93 93),Z1311,Z1311⟩,⟨Z2321,Z5687,Z2321,Z2321⟩,⟨(R Z3183 u46 46),Z6620,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z405 1),Z4483,(R Z7572 u88 88),(R u1 Z405 1)⟩,⟨Z1765,(R (R (R Z5234 u87 87) u93 93) u127 127),Z1765,Z1765⟩,⟨Z2582,(R Z5847 u124 124),Z2582,Z2582⟩,⟨Z3501,(R (R Z6783 u80 80) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z676 u46 46),(R Z4759 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1971,Z5393,Z1971,Z1971⟩,⟨(R u117 Z2737 117),Z6142,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3733,(R Z6995 u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z984 4),(R Z4869 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2169 106),(R (R Z5500 u91 91) u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2921 57),(R Z6358 u92 92),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R Z3914 u91 91),(R Z7197 u80 80),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u78 78),Z7275,(R u65 Z21 65)⟩,⟨Z1087,(R Z4890 u78 78),Z1087,Z1087⟩,⟨Z2204,(R Z5554 u93 93),Z2204,Z2204⟩,⟨(R u121 Z2944 121),(R (R Z6453 u88 88) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4334 u91 91),(R (R (R Z7434 u80 80) u92 92) u94 94),(R u65 Z219 65)⟩,⟨Z1404,(R Z5169 u124 124),Z1404,Z1404⟩,⟨Z2402,(R Z5793 u124 124),Z2402,Z2402⟩,⟨Z3339,Z6682,Z3339,Z3339⟩⟩,⟨⟨(R Z514 u15 15),(R Z4612 u124 124),(R (R Z7650 u88 88) u94 94),(R Z514 u15 15)⟩,⟨(R u4 Z1837 4),(R (R Z5295 u87 87) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,(R (R Z5870 u124 124) u127 127),Z2649,Z2649⟩,⟨Z3585,(R Z6836 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z833,(R (R Z4782 u78 78) u87 87),Z833,Z833⟩,⟨(R u103 Z2026 103),(R (R Z5416 u124 124) u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2758 53),(R Z6220 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7068 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4048 u78 78) u127 127),Z7326,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5065 u87 87),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2237,(R Z5570 u93 93),Z2237,Z2237⟩,⟨(R u57 Z3000 57),(R Z6510 u92 92),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4373 u93 93),(R Z7463 u80 80),(R Z279 u78 78)⟩,⟨Z1510,(R (R Z5191 u124 124) u127 127),Z1510,Z1510⟩,⟨Z2454,Z5818,Z2454,Z2454⟩,⟨Z3388,Z6735,Z3388,Z3388⟩⟩,⟨⟨(R u4 Z564 4),(R Z4681 u124 124),(R (R Z7723 u46 46) u92 92),(R u4 Z564 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5319 u91 91),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2679,(R Z6014 u46 46),Z2679,Z2679⟩,⟨Z3632,Z6896,Z3632,Z3632⟩⟩,⟨⟨Z899,(R (R Z4805 u78 78) u91 91),Z899,Z899⟩,⟨(R u103 Z2058 103),(R Z5450 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2806,(R Z6280 u46 46),Z2806,Z2806⟩,⟨Z3833,(R Z7103 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4186 u127 127),(R Z7360 u94 94),(R u4 Z145 4)⟩,⟨(R u57 Z1248 57),(R Z5094 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2270 106),(R (R Z5586 u93 93) u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3077 u64 64),(R (R Z6554 u46 46) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4409 u93 93) u124 124),(R Z7510 u88 88),(R u4 Z351 4)⟩,⟨Z1718,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1718,Z1718⟩,⟨(R Z2502 u80 80),(R Z5834 u127 127),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3469,(R Z6764 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4722 u124 124),Z7803,(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1949 u46 46),(R (R Z5339 u93 93) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2718 u124 124),Z6106,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3692,(R Z6940 u80 80),Z3692,Z3692⟩⟩,⟨⟨Z940,(R (R Z4824 u78 78) u93 93),Z940,Z940⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5487 u91 91) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u128 Z2890 128),(R Z6322 u80 80),(R u128 Z2890 128),(R u128 Z2890 128)⟩,⟨Z3875,(R Z7167 u46 46),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4242 u87 87) u124 124),(R (R Z7412 u80 80) u92 92),(R u68 Z170 68)⟩,⟨Z1334,(R Z5113 u93 93),Z1334,Z1334⟩,⟨Z2330,(R Z5692 u127 127),Z2330,Z2330⟩,⟨(R Z3232 u64 64),Z6634,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4499,(R Z7591 u94 94),(R u65 Z422 65)⟩,⟨(R u103 Z1796 103),(R (R Z5257 u87 87) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2600,(R (R Z5851 u124 124) u127 127),Z2600,Z2600⟩,⟨Z3530,(R (R Z6789 u46 46) u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z744 79),(R Z4763 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1975,Z5399,Z1975,Z1975⟩,⟨(R u117 Z2741 117),(R Z6154 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3739,Z7013,Z3739,Z3739⟩⟩,⟨⟨(R u4 Z990 4),(R Z4874 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2176 106),(R Z5504 u91 91),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2928 57),Z6378,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7205 u94 94),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3995 u78 78) u93 93),(R (R Z7238 u92 92) u94 94),(R u1 Z8 1)⟩,⟨Z1023,(R Z4879 u78 78),Z1023,Z1023⟩,⟨(R u106 Z2184 106),(R Z5523 u93 93),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2933 121),(R Z6406 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z175,(R (R Z4250 u87 87) u127 127),(R (R Z7419 u46 46) u80 80),Z175⟩,⟨(R Z1339 u94 94),Z5134,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,(R Z5699 u124 124),Z2347,Z2347⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6654,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4509 u127 127),Z7620,(R u65 Z431 65)⟩,⟨(R u103 Z1808 103),(R Z5283 u87 87),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2608,(R Z5857 u124 124),Z2608,Z2608⟩,⟨Z3543,Z6800,Z3543,Z3543⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R (R Z4768 u78 78) u87 87),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨(R u103 Z2008 103),Z5404,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2747 117),Z6182,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3756,(R Z7027 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4034 u78 78),Z7290,(R u65 Z28 65)⟩,⟨Z1098,(R (R Z4895 u78 78) u124 124),Z1098,Z1098⟩,⟨Z2217,(R Z5559 u93 93),Z2217,Z2217⟩,⟨(R u57 Z2950 57),(R Z6470 u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z249,(R Z4346 u91 91),(R (R Z7441 u80 80) u92 92),Z249⟩,⟨Z1455,Z5176,Z1455,Z1455⟩,⟨(R (R Z2426 u15 15) u39 39),Z5798,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3355,(R Z6716 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z532 79),(R Z4638 u124 124),(R Z7675 u88 88),(R u79 Z532 79)⟩,⟨(R u68 Z1854 68),(R (R Z5302 u87 87) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2662,Z5966,Z2662,Z2662⟩,⟨Z3594,(R Z6845 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R Z4791 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,(R (R Z5424 u91 91) u93 93),Z2042,Z2042⟩,⟨(R u53 Z2763 53),Z6238,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3801,(R Z7074 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z88,(R Z4134 u93 93),(R Z7338 u88 88),Z88⟩,⟨Z1185,(R Z5074 u93 93),Z1185,Z1185⟩,⟨Z2242,(R Z5575 u93 93),Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R Z6524 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z4392 u93 93),(R (R Z7475 u46 46) u80 80),(R (R Z306 u15 15) u39 39)⟩,⟨(R Z1526 u32 32),(R Z5201 u87 87),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5823,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,Z6742,Z3417,Z3417⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4691 u127 127),(R Z7752 u94 94),(R (R Z595 u80 80) u92 92)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5325 u91 91),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2692,(R Z6054 u88 88),Z2692,Z2692⟩,⟨Z3642,(R Z6907 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z911,(R (R (R Z4810 u78 78) u91 91) u124 124),Z911,Z911⟩,⟨(R u103 Z2064 103),(R Z5474 u91 91),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2819 53),(R Z6300 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3841,(R Z7123 u92 92),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4218 u87 87),(R Z7384 u46 46),(R u4 Z158 4)⟩,⟨Z1288,(R (R Z5099 u91 91) u124 124),Z1288,Z1288⟩,⟨Z2295,(R Z5679 u127 127),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6602,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4416 u93 93),(R (R Z7527 u46 46) u94 94),(R u68 Z373 68)⟩,⟨(R Z1737 u42 42),(R (R Z5227 u87 87) u93 93),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5839,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3481,Z6774,Z3481,Z3481⟩⟩,⟨⟨Z658,(R Z4730 u127 127),(R Z7833 u46 46),Z658⟩,⟨Z1962,Z5383,Z1962,Z1962⟩,⟨(R u53 Z2726 53),Z6114,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3722,(R Z6949 u94 94),Z3722,Z3722⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4843 u78 78),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2123 121),(R Z5492 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2902 128),(R Z6332 u80 80),(R u128 Z2902 128),(R u128 Z2902 128)⟩,⟨Z3880,Z7183,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4003 u78 78),(R Z7250 u94 94),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z4883 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u106 Z2188 106),(R Z5527 u93 93),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2937 121),Z6422,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z188 1),Z4297,(R (R (R Z7424 u80 80) u88 88) u94 94),(R u1 Z188 1)⟩,⟨(R Z1363 u31 31),Z5158,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u106 Z2380 106),(R Z5704 u127 127),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3317,Z6662,Z3317,Z3317⟩⟩,⟨⟨(R Z462 u42 42),Z4598,(R (R Z7641 u88 88) u92 92),(R Z462 u42 42)⟩,⟨(R u4 Z1825 4),(R Z5288 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,(R Z5863 u124 124),Z2613,Z2613⟩,⟨Z3550,(R Z6823 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4775 u78 78) u87 87),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u103 Z2012 103),(R Z5409 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2751 117),(R Z6196 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z7043 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u78 78) u124 124),(R Z7301 u80 80),(R u65 Z32 65)⟩,⟨Z1108,(R Z4899 u78 78),Z1108,Z1108⟩,⟨Z2223,(R (R Z5563 u93 93) u124 124),Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R (R Z6480 u46 46) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z257,(R Z4355 u91 91),(R (R Z7447 u80 80) u94 94),Z257⟩,⟨Z1472,Z5183,Z1472,Z1472⟩,⟨(R u103 Z2432 103),Z5807,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3375,Z6725,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z551 4),(R Z4645 u127 127),(R (R Z7682 u46 46) u88 88),(R u4 Z551 4)⟩,⟨(R u68 Z1862 68),(R (R Z5307 u87 87) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2668,(R Z5986 u92 92),Z2668,Z2668⟩,⟨Z3599,(R Z6870 u46 46),Z3599,Z3599⟩⟩,⟨⟨Z882,(R Z4795 u78 78),Z882,Z882⟩,⟨Z2050,(R (R (R Z5428 u91 91) u93 93) u124 124),Z2050,Z2050⟩,⟨(R u117 Z2783 117),(R Z6256 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3823,(R Z7079 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4167,(R Z7347 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1203 u32 32),Z5084,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2259,(R Z5579 u93 93),Z2259,Z2259⟩,⟨(R u121 Z3039 121),(R Z6542 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4400 u93 93),(R Z7481 u80 80),(R u4 Z335 4)⟩,⟨(R u1 Z1672 1),(R Z5206 u87 87),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2483 128),(R Z5827 u127 127),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩,⟨⟨Z608,(R Z4705 u127 127),(R Z7757 u94 94),Z608⟩,⟨Z1924,(R Z5332 u93 93),Z1924,Z1924⟩,⟨Z2704,Z6074,Z2704,Z2704⟩,⟨Z3671,Z6926,Z3671,Z3671⟩⟩,⟨⟨Z916,(R (R Z4817 u78 78) u93 93),Z916,Z916⟩,⟨Z2082,(R Z5479 u91 91),Z2082,Z2082⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z6306 u80 80) u92 92),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,⟨Z3860,(R (R Z7133 u46 46) u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4223 u87 87),(R Z7393 u46 46),(R u68 Z163 68)⟩,⟨Z1302,(R Z5106 u93 93),Z1302,Z1302⟩,⟨(R Z2318 u46 46),(R Z5684 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3180 u64 64),Z6612,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4420 u93 93) u127 127),(R Z7561 u46 46),(R u1 Z392 1)⟩,⟨(R u106 Z1749 106),(R (R Z5231 u87 87) u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2560,Z5843,Z2560,Z2560⟩,⟨Z3495,(R Z6780 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z666,(R (R Z4753 u78 78) u91 91),Z666,Z666⟩,⟨Z1966,(R Z5389 u127 127),Z1966,Z1966⟩,⟨(R u53 Z2732 53),(R Z6130 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R Z6976 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z978 4),(R Z4847 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2163 106),(R Z5497 u91 91),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2917 57),(R Z6340 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3884,(R (R Z7192 u80 80) u94 94),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4023 u78 78),(R Z7254 u94 94),(R u1 Z16 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4887 u78 78),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2194,(R (R Z5531 u93 93) u127 127),Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z6436 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4310 u127 127),(R (R (R Z7430 u46 46) u80 80) u88 88),(R u65 Z208 65)⟩,⟨Z1397,(R Z5164 u127 127),Z1397,Z1397⟩,⟨(R u106 Z2391 106),Z5789,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3325,(R Z6674 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z482 106),Z4607,(R (R Z7647 u88 88) u94 94),(R u106 Z482 106)⟩,⟨(R u4 Z1833 4),(R Z5292 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,(R (R Z5867 u124 124) u127 127),Z2639,Z2639⟩,⟨Z3575,(R (R Z6829 u92 92) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4779 u78 78) u87 87),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u103 Z2022 103),Z5413,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2755 53),Z6212,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4045 u78 78) u127 127),(R Z7305 u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1125 u88 88),(R (R Z4903 u78 78) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2233,(R Z5567 u93 93),Z2233,Z2233⟩,⟨(R u121 Z2981 121),(R (R Z6494 u92 92) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4364 u91 91),(R (R Z7451 u80 80) u94 94),(R Z275 u78 78)⟩,⟨Z1507,Z5188,Z1507,Z1507⟩,⟨(R u79 Z2440 79),(R (R Z5815 u124 124) u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3384,Z6732,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z560 4),Z4667,(R (R (R Z7693 u46 46) u92 92) u94 94),(R u4 Z560 4)⟩,⟨(R u53 Z1877 53),(R (R (R Z5311 u87 87) u124 124) u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2674,Z5998,Z2674,Z2674⟩,⟨Z3613,(R Z6879 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z890,(R (R (R Z4799 u78 78) u91 91) u93 93),Z890,Z890⟩,⟨(R Z2054 u39 39),(R Z5446 u91 91),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2787 117),Z6272,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3829,(R Z7091 u46 46),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4180 u124 124),(R Z7357 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R (R Z5088 u91 91) u93 93),Z1235,Z1235⟩,⟨Z2267,(R (R Z5583 u93 93) u127 127),Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R Z6548 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4406 u93 93),(R (R Z7501 u88 88) u92 92),(R u4 Z345 4)⟩,⟨(R u65 Z1700 65),(R (R Z5214 u87 87) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2492 128),(R Z5831 u127 127),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3430,(R Z6754 u94 94),Z3430,Z3430⟩⟩,⟨⟨(R Z621 u15 15),(R Z4719 u127 127),(R (R Z7764 u46 46) u94 94),(R Z621 u15 15)⟩,⟨(R Z1945 u46 46),(R Z5336 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2715,(R Z6088 u46 46),Z2715,Z2715⟩,⟨Z3677,(R (R Z6935 u80 80) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z928,(R (R Z4821 u78 78) u93 93),Z928,Z928⟩,⟨(R u57 Z2100 57),(R Z5484 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2881 u64 64),(R (R Z6312 u80 80) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3868,Z7158,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4239 u87 87),(R Z7403 u80 80),(R u68 Z167 68)⟩,⟨Z1312,(R Z5110 u93 93),Z1312,Z1312⟩,⟨Z2325,Z5689,Z2325,Z2325⟩,⟨(R u128 Z3196 128),Z6622,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R Z7576 u88 88),(R u65 Z415 65)⟩,⟨(R Z1787 u39 39),(R Z5249 u87 87),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2585,Z5848,Z2585,Z2585⟩,⟨Z3505,(R Z6785 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z677 u46 46),(R Z4760 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1972,(R Z5394 u124 124),Z1972,Z1972⟩,⟨(R u117 Z2738 117),Z6146,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3735,(R Z6996 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z986 4),(R Z4870 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2173 106),(R Z5501 u91 91),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2922 57),(R Z6362 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3943,(R (R Z7198 u46 46) u80 80),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u78 78),Z7280,(R u65 Z22 65)⟩,⟨Z1088,(R (R Z4891 u78 78) u124 124),Z1088,Z1088⟩,⟨Z2207,(R Z5555 u93 93),Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R Z6454 u88 88) u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z225,(R Z4337 u91 91),(R (R Z7436 u80 80) u92 92),Z225⟩,⟨Z1409,Z5170,Z1409,Z1409⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨Z3341,(R Z6690 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z515 u15 15),(R Z4620 u127 127),(R Z7661 u88 88),(R Z515 u15 15)⟩,⟨(R u4 Z1838 4),(R Z5296 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2658,(R Z5871 u127 127),Z2658,Z2658⟩,⟨Z3586,(R Z6840 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2027 103),(R Z5417 u127 127),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2759 53),Z6222,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R Z7069 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4122 u87 87),Z7327,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,(R Z5066 u87 87),Z1132,Z1132⟩,⟨Z2238,(R (R Z5571 u93 93) u127 127),Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R Z6512 u92 92),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4374 u93 93),(R Z7466 u80 80),(R Z280 u78 78)⟩,⟨Z1517,(R Z5192 u127 127),Z1517,Z1517⟩,⟨Z2459,Z5819,Z2459,Z2459⟩,⟨Z3390,(R Z6736 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z566 4),(R Z4682 u124 124),(R (R Z7727 u46 46) u92 92),(R u4 Z566 4)⟩,⟨(R u117 Z1903 117),(R Z5320 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6022,Z2680,Z2680⟩,⟨Z3633,(R Z6897 u46 46),Z3633,Z3633⟩⟩,⟨⟨Z901,(R (R Z4806 u78 78) u91 91),Z901,Z901⟩,⟨(R u103 Z2059 103),(R (R Z5451 u91 91) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2807 53),Z6284,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3835,(R (R Z7108 u88 88) u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4188 u127 127),Z7371,(R u4 Z152 4)⟩,⟨(R u57 Z1250 57),(R Z5095 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2272 106),Z5672,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6556 u46 46) u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4412 u93 93) u124 124),(R (R Z7512 u92 92) u94 94),(R u4 Z352 4)⟩,⟨Z1724,(R (R Z5220 u87 87) u91 91),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5835 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,(R Z6767 u88 88),Z3470,Z3470⟩⟩,⟨⟨Z653,(R (R Z4725 u124 124) u127 127),Z7806,Z653⟩,⟨(R Z1950 u46 46),Z5354,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6109 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3694,(R Z6941 u80 80),Z3694,Z3694⟩⟩,⟨⟨Z941,(R (R (R Z4825 u78 78) u93 93) u127 127),Z941,Z941⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5488 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u128 Z2893 128),(R Z6326 u80 80),(R u128 Z2893 128),(R u128 Z2893 128)⟩,⟨Z3876,Z7170,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4245 u87 87),(R (R Z7413 u80 80) u94 94),(R u68 Z171 68)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z5114 u93 93) u127 127),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2342,Z5693,Z2342,Z2342⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6638 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4501 u124 124),(R Z7592 u94 94),(R u65 Z424 65)⟩,⟨Z1799,(R Z5277 u87 87),Z1799,Z1799⟩,⟨Z2601,(R Z5852 u127 127),Z2601,Z2601⟩,⟨Z3531,(R Z6790 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4764 u78 78),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1976,(R Z5400 u124 124),Z1976,Z1976⟩,⟨(R u117 Z2742 117),Z6160,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3741,(R Z7018 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4875 u78 78) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2177 106),(R (R Z5505 u91 91) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2929 57),Z6382,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z3991 u78 78) u91 91),Z7212,(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u78 78) u93 93),(R Z7243 u92 92),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z4880 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2185 106),(R Z5524 u93 93),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2934 121),(R Z6410 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4252 u87 87) u127 127),(R Z7420 u80 80),(R u1 Z176 1)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5135 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u106 Z2375 106),Z5700,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6656,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z436,(R Z4511 u127 127),Z7621,Z436⟩,⟨Z1815,(R (R Z5284 u87 87) u127 127),Z1815,Z1815⟩,⟨Z2609,(R Z5859 u127 127),Z2609,Z2609⟩,⟨Z3546,(R Z6808 u94 94),Z3546,Z3546⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R (R Z4769 u78 78) u87 87) u91 91),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u103 Z2009 103),(R Z5405 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2748 117),(R Z6186 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3758,(R Z7031 u46 46),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4035 u78 78),(R (R Z7295 u80 80) u88 88),(R u65 Z29 65)⟩,⟨Z1099,(R Z4896 u78 78),Z1099,Z1099⟩,⟨Z2220,(R Z5560 u93 93),Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R Z6472 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z250,(R Z4349 u91 91),(R (R Z7442 u80 80) u92 92),Z250⟩,⟨(R Z1469 u31 31),(R Z5177 u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2428,Z5800,Z2428,Z2428⟩,⟨Z3357,Z6717,Z3357,Z3357⟩⟩,⟨⟨(R Z543 u91 91),(R Z4639 u124 124),(R Z7676 u88 88),(R Z543 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5303 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2665,(R Z5970 u80 80),Z2665,Z2665⟩,⟨Z3595,(R Z6846 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z854 65),(R Z4792 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,(R (R Z5425 u91 91) u93 93),Z2044,Z2044⟩,⟨(R u117 Z2780 117),(R Z6246 u88 88),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3803,(R Z7076 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4136 u93 93),(R (R Z7339 u46 46) u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1186,Z5079,Z1186,Z1186⟩,⟨Z2247,(R (R Z5576 u93 93) u127 127),Z2247,Z2247⟩,⟨(R u57 Z3012 57),(R Z6526 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R Z4395 u93 93),(R Z7476 u80 80),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1659,(R Z5203 u87 87),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z5824,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3418,Z6743,Z3418,Z3418⟩⟩,⟨⟨Z599,(R Z4692 u127 127),(R Z7754 u94 94),Z599⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5326 u91 91) u127 127),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2693,(R Z6062 u94 94),Z2693,Z2693⟩,⟨Z3644,Z6910,Z3644,Z3644⟩⟩,⟨⟨Z913,(R (R Z4811 u78 78) u91 91),Z913,Z913⟩,⟨(R u103 Z2065 103),(R Z5475 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2821 53),(R (R Z6301 u80 80) u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3854,(R Z7129 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4220 u87 87),(R Z7388 u46 46),(R u68 Z160 68)⟩,⟨Z1289,(R Z5100 u91 91),Z1289,Z1289⟩,⟨Z2308,Z5680,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6606,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z4417 u93 93) u127 127),Z7540,(R (R Z384 u80 80) u88 88)⟩,⟨(R u106 Z1743 106),(R (R Z5228 u87 87) u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5840 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z6775 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z660,(R Z4732 u127 127),Z7835,Z660⟩,⟨Z1963,Z5386,Z1963,Z1963⟩,⟨(R u53 Z2728 53),(R Z6122 u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,(R Z6961 u94 94),Z3725,Z3725⟩⟩,⟨⟨Z970,(R Z4844 u78 78),Z970,Z970⟩,⟨(R u121 Z2125 121),(R (R Z5493 u91 91) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2908 u88 88),(R (R Z6334 u46 46) u80 80),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3881,(R Z7184 u46 46),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4013 u78 78),(R Z7251 u94 94),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R Z4884 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,(R Z5528 u93 93),Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6428,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4298,(R (R Z7426 u80 80) u88 88),(R u65 Z202 65)⟩,⟨(R Z1364 u31 31),Z5161,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2382,(R Z5705 u124 124),Z2382,Z2382⟩,⟨Z3319,Z6664,Z3319,Z3319⟩⟩,⟨⟨(R Z464 u42 42),Z4600,(R (R Z7644 u88 88) u94 94),(R Z464 u42 42)⟩,⟨(R u4 Z1827 4),(R (R Z5289 u87 87) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z5864,Z2623,Z2623⟩,⟨Z3551,(R Z6824 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4776 u78 78) u87 87),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u103 Z2013 103),Z5410,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2752 117),Z6202,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,Z7045,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4041 u78 78),(R Z7302 u80 80),(R u65 Z33 65)⟩,⟨Z1121,(R (R Z4900 u78 78) u127 127),Z1121,Z1121⟩,⟨Z2224,(R Z5564 u93 93),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6482 u88 88),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z258,(R Z4356 u91 91),(R (R Z7448 u80 80) u94 94),Z258⟩,⟨(R Z1473 u31 31),(R Z5184 u124 124),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u79 Z2434 79),(R Z5811 u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3376,Z6726,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z554 4),(R Z4646 u127 127),(R (R Z7683 u46 46) u88 88),(R u4 Z554 4)⟩,⟨(R u68 Z1863 68),(R Z5308 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,(R Z5989 u94 94),Z2669,Z2669⟩,⟨Z3601,(R Z6874 u46 46),Z3601,Z3601⟩⟩,⟨⟨Z885,(R (R Z4796 u78 78) u124 124),Z885,Z885⟩,⟨(R Z2051 u39 39),(R (R Z5429 u91 91) u93 93),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2784 117),Z6262,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3826,(R Z7080 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4175,(R Z7348 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1205,(R Z5085 u124 124),Z1205,Z1205⟩,⟨Z2261,(R (R Z5580 u93 93) u127 127),Z2261,Z2261⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6544 u94 94),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4401 u93 93),(R (R Z7483 u46 46) u80 80),(R u4 Z339 4)⟩,⟨Z1680,(R (R Z5207 u87 87) u127 127),Z1680,Z1680⟩,⟨Z2485,Z5828,Z2485,Z2485⟩,⟨Z3425,Z6748,Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4706 u127 127),(R (R Z7759 u46 46) u94 94),Z609⟩,⟨Z1925,(R Z5333 u93 93),Z1925,Z1925⟩,⟨Z2705,Z6078,Z2705,Z2705⟩,⟨Z3672,Z6927,Z3672,Z3672⟩⟩,⟨⟨Z917,(R (R Z4818 u78 78) u93 93),Z917,Z917⟩,⟨Z2083,(R Z5481 u91 91),Z2083,Z2083⟩,⟨Z2859,(R (R Z6308 u80 80) u92 92),Z2859,Z2859⟩,⟨Z3861,(R Z7134 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4227 u87 87),(R (R Z7399 u80 80) u88 88),(R u68 Z164 68)⟩,⟨Z1305,(R Z5107 u93 93),Z1305,Z1305⟩,⟨(R Z2319 u46 46),Z5685,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6614 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4478,(R (R Z7567 u88 88) u92 92),(R u1 Z398 1)⟩,⟨(R u106 Z1755 106),(R (R (R Z5232 u87 87) u93 93) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2576,(R Z5844 u124 124),Z2576,Z2576⟩,⟨Z3496,(R (R Z6781 u80 80) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z669,(R (R Z4754 u78 78) u93 93),Z669,Z669⟩,⟨Z1968,Z5390,Z1968,Z1968⟩,⟨(R u53 Z2735 53),(R Z6132 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3730,(R Z6977 u88 88),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4848 u78 78) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2164 106),(R (R Z5498 u91 91) u127 127),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2918 57),(R Z6342 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3885,(R Z7194 u80 80),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4025 u78 78),(R Z7255 u94 94),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z4888 u78 78) u127 127),Z1076,Z1076⟩,⟨Z2196,(R Z5551 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4314 u91 91) u93 93),(R (R Z7431 u80 80) u88 88),(R u65 Z212 65)⟩,⟨Z1398,Z5165,Z1398,Z1398⟩,⟨(R Z2398 u78 78),Z5790,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3331,Z6678,Z3331,Z3331⟩⟩,⟨⟨(R Z487 u78 78),(R Z4609 u124 124),(R (R (R Z7648 u46 46) u88 88) u94 94),(R Z487 u78 78)⟩,⟨(R u4 Z1834 4),(R Z5293 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2647,(R Z5868 u127 127),Z2647,Z2647⟩,⟨Z3579,(R Z6831 u92 92),Z3579,Z3579⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4780 u78 78) u87 87),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u103 Z2024 103),(R Z5414 u127 127),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2756 53),Z6214,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3782,(R Z7064 u46 46),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4046 u78 78) u127 127),Z7314,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5058 u87 87) u91 91),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2235,(R Z5568 u93 93),Z2235,Z2235⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6502 u92 92),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4366 u91 91) u127 127),(R Z7461 u80 80),(R Z276 u78 78)⟩,⟨Z1508,(R Z5189 u127 127),Z1508,Z1508⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z5816 u127 127),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3385,(R Z6733 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z561 4),Z4678,(R (R Z7694 u92 92) u94 94),(R u4 Z561 4)⟩,⟨(R u53 Z1879 53),(R (R Z5312 u87 87) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2677,Z6006,Z2677,Z2677⟩,⟨Z3620,(R Z6886 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z895,(R (R Z4801 u78 78) u91 91),Z895,Z895⟩,⟨(R Z2055 u39 39),(R Z5447 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2788 117),Z6274,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3830,Z7093,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4182,(R (R Z7358 u46 46) u94 94),(R u4 Z143 4)⟩,⟨(R u57 Z1239 57),(R Z5090 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u42 42),(R (R Z5584 u93 93) u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3074 u64 64),(R Z6550 u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4407 u93 93),(R (R Z7502 u88 88) u94 94),(R u4 Z346 4)⟩,⟨Z1706,(R (R Z5215 u87 87) u91 91),Z1706,Z1706⟩,⟨(R u128 Z2494 128),(R Z5832 u124 124),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3445,Z6759,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z638 79),(R Z4720 u127 127),(R Z7766 u94 94),(R u79 Z638 79)⟩,⟨(R Z1946 u46 46),(R (R Z5337 u93 93) u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2716 u124 124),Z6094,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3690,(R (R Z6936 u80 80) u94 94),Z3690,Z3690⟩⟩,⟨⟨Z935,(R (R Z4822 u78 78) u93 93),Z935,Z935⟩,⟨(R u57 Z2102 57),(R (R Z5485 u91 91) u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2883 u64 64),(R Z6318 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3873,Z7160,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4240 u87 87),(R (R Z7407 u46 46) u80 80),(R u68 Z168 68)⟩,⟨Z1313,(R Z5111 u93 93),Z1313,Z1313⟩,⟨Z2326,(R Z5690 u124 124),Z2326,Z2326⟩,⟨(R u128 Z3198 128),Z6630,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R (R Z7578 u92 92) u94 94),(R u65 Z418 65)⟩,⟨(R Z1788 u39 39),(R Z5250 u87 87),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2598,(R Z5849 u127 127),Z2598,Z2598⟩,⟨Z3527,(R Z6787 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z742 79),(R Z4761 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1973,Z5395,Z1973,Z1973⟩,⟨(R u117 Z2739 117),Z6148,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3737,(R (R Z6997 u46 46) u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z987 4),(R Z4872 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2174 106),(R (R Z5502 u91 91) u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2926 57),Z6370,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z3984 u78 78) u87 87),(R Z7199 u80 80),(R (R Z3984 u78 78) u87 87),(R (R Z3984 u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u78 78),(R Z7283 u46 46),(R u65 Z24 65)⟩,⟨Z1090,(R Z4892 u78 78),Z1090,Z1090⟩,⟨Z2210,(R (R Z5556 u93 93) u124 124),Z2210,Z2210⟩,⟨Z2946,(R (R Z6456 u88 88) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z228,(R Z4338 u91 91),(R (R Z7438 u80 80) u92 92),Z228⟩,⟨(R Z1415 u32 32),(R Z5171 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2407,(R Z5795 u127 127),Z2407,Z2407⟩,⟨Z3351,(R Z6692 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z517,Z4626,(R Z7664 u88 88),Z517⟩,⟨(R u68 Z1848 68),(R (R Z5297 u87 87) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R (R Z5872 u124 124) u127 127),Z2659,Z2659⟩,⟨Z3589,(R Z6842 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4784 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z2028 103),(R (R Z5419 u91 91) u93 93),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2760 53),Z6224,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R (R Z7070 u80 80) u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4126,(R Z7328 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R (R Z5070 u87 87) u124 124),Z1135,Z1135⟩,⟨Z2239,(R Z5572 u93 93),Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z6514 u92 92),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z281,(R Z4375 u93 93),(R (R Z7470 u46 46) u80 80),Z281⟩,⟨Z1518,(R (R Z5194 u87 87) u93 93),Z1518,Z1518⟩,⟨Z2461,(R Z5820 u124 124),Z2461,Z2461⟩,⟨Z3412,(R Z6737 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z574 68),(R Z4683 u124 124),(R Z7742 u94 94),(R u68 Z574 68)⟩,⟨(R u117 Z1905 117),(R Z5321 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2681,Z6038,Z2681,Z2681⟩,⟨Z3635,Z6901,Z3635,Z3635⟩⟩,⟨⟨Z903,(R (R Z4807 u78 78) u91 91),Z903,Z903⟩,⟨(R u103 Z2060 103),(R Z5452 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2808 53),Z6286,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3837,(R (R Z7114 u46 46) u88 88),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4194 u87 87) u91 91),Z7372,(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),(R Z5096 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2275,Z5673,Z2275,Z2275⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6558 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4413 u93 93),(R (R Z7518 u46 46) u92 92),(R u4 Z353 4)⟩,⟨(R Z1734 u42 42),(R (R (R Z5221 u87 87) u91 91) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5836 u124 124) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,(R Z6768 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z654,(R (R Z4726 u124 124) u127 127),Z7810,Z654⟩,⟨Z1954,Z5355,Z1954,Z1954⟩,⟨(R u53 Z2722 53),(R Z6110 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,(R (R Z6942 u46 46) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4840 u78 78),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5489 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u128 Z2896 128),(R Z6328 u80 80),(R u128 Z2896 128),(R u128 Z2896 128)⟩,⟨Z3877,(R Z7173 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4246 u87 87),(R Z7415 u80 80),(R u68 Z172 68)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5129,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2344,(R Z5695 u124 124),Z2344,Z2344⟩,⟨(R (R Z3234 u31 31) u64 64),Z6642,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4502 u124 124),(R (R Z7593 u46 46) u94 94),(R u65 Z427 65)⟩,⟨(R u103 Z1802 103),(R Z5278 u87 87),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2602,Z5853,Z2602,Z2602⟩,⟨Z3533,(R Z6791 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R (R Z4765 u78 78) u124 124),(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R u103 Z2004 103),Z5401,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2743 117),Z6162,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3750,(R Z7023 u46 46),Z3750,Z3750⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4876 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2180 106),(R (R Z5506 u91 91) u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2930 121),(R Z6386 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7224,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4001 u78 78),(R (R Z7244 u46 46) u92 92),(R u1 Z10 1)⟩,⟨(R u53 Z1032 53),(R Z4881 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2186 106),(R Z5525 u93 93),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2935 121),(R Z6412 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4287,(R Z7421 u80 80),(R u1 Z180 1)⟩,⟨Z1344,(R Z5137 u127 127),Z1344,Z1344⟩,⟨Z2376,(R Z5701 u127 127),Z2376,Z2376⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z6658 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z440,Z4590,(R Z7627 u46 46),Z440⟩,⟨Z1818,(R Z5285 u87 87),Z1818,Z1818⟩,⟨Z2610,(R (R Z5861 u124 124) u127 127),Z2610,Z2610⟩,⟨Z3547,Z6813,Z3547,Z3547⟩⟩,⟨⟨Z771,(R (R (R Z4770 u78 78) u87 87) u93 93),Z771,Z771⟩,⟨(R u103 Z2010 103),(R Z5407 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2749 117),(R Z6190 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3759,(R Z7038 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u78 78) u124 124),(R (R Z7296 u80 80) u92 92),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z4897 u78 78) u127 127),Z1100,Z1100⟩,⟨Z2221,(R Z5561 u93 93),Z2221,Z2221⟩,⟨(R u57 Z2953 57),(R Z6474 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z251,(R Z4350 u91 91),(R (R Z7445 u80 80) u94 94),Z251⟩,⟨(R Z1470 u31 31),(R Z5180 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u103 Z2429 103),(R Z5801 u127 127),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3359,(R Z6719 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4640 u124 124),(R (R Z7678 u46 46) u88 88),Z546⟩,⟨(R u68 Z1859 68),(R Z5305 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2666,Z5974,Z2666,Z2666⟩,⟨Z3596,Z6858,Z3596,Z3596⟩⟩,⟨⟨Z859,(R Z4793 u78 78),Z859,Z859⟩,⟨Z2046,(R (R Z5426 u91 91) u93 93),Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z6250 u92 92),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3806,(R Z7077 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4143,(R Z7340 u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1189,Z5080,Z1189,Z1189⟩,⟨Z2248,(R Z5577 u93 93),Z2248,Z2248⟩,⟨(R u57 Z3014 57),(R Z6537 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4396 u93 93),(R Z7477 u80 80),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u1 Z1663 1),(R Z5204 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5825 u124 124),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3420,(R Z6744 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z605,(R Z4697 u124 124),(R (R Z7755 u46 46) u94 94),Z605⟩,⟨(R u117 Z1914 117),(R Z5328 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2698,(R Z6064 u94 94),Z2698,Z2698⟩,⟨Z3647,(R Z6913 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z914,(R (R (R Z4812 u78 78) u91 91) u127 127),Z914,Z914⟩,⟨(R u103 Z2066 103),(R Z5477 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2833 117),(R (R Z6302 u80 80) u88 88),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3858,(R Z7131 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4221 u87 87),Z7389,(R u68 Z161 68)⟩,⟨Z1299,(R (R Z5101 u91 91) u127 127),Z1299,Z1299⟩,⟨Z2313,Z5681,Z2313,Z2313⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩,⟨⟨Z387,(R (R Z4418 u93 93) u127 127),Z7541,Z387⟩,⟨Z1744,(R (R Z5229 u87 87) u93 93),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5841,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z6776,Z3491,Z3491⟩⟩,⟨⟨Z663,(R (R Z4751 u78 78) u87 87),(R Z7837 u46 46),Z663⟩,⟨Z1964,(R Z5387 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2729 53),(R Z6126 u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,Z6966,Z3726,Z3726⟩⟩,⟨⟨(R u4 Z973 4),(R Z4845 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2126 121),(R Z5495 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),(R (R Z6336 u46 46) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3882,(R Z7189 u80 80),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4016 u78 78),(R Z7252 u94 94),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z4885 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2191,(R (R Z5529 u93 93) u124 124),Z2191,Z2191⟩,⟨(R u121 Z2939 121),Z6430,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4299,(R (R Z7428 u80 80) u88 88),(R u65 Z206 65)⟩,⟨(R Z1367 u31 31),(R Z5162 u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u106 Z2385 106),(R (R Z5706 u124 124) u127 127),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3321,Z6666,Z3321,Z3321⟩⟩,⟨⟨(R Z466 u42 42),Z4604,(R (R Z7645 u88 88) u94 94),(R Z466 u42 42)⟩,⟨(R u4 Z1828 4),(R Z5290 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,(R Z5865 u127 127),Z2634,Z2634⟩,⟨Z3566,(R (R Z6825 u46 46) u88 88),Z3566,Z3566⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4777 u78 78) u87 87),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u103 Z2016 103),(R Z5411 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2753,Z6206,Z2753,Z2753⟩,⟨Z3776,(R Z7053 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4043 u78 78),(R (R Z7303 u46 46) u80 80),(R u65 Z34 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z4901 u78 78) u124 124),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2225,(R (R Z5565 u93 93) u127 127),Z2225,Z2225⟩,⟨(R u121 Z2979 121),(R Z6484 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z264,(R (R Z4358 u91 91) u124 124),(R (R (R Z7449 u46 46) u80 80) u94 94),Z264⟩,⟨Z1505,(R Z5186 u127 127),Z1505,Z1505⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z5813 u127 127),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3378,(R Z6727 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z555 4),(R Z4648 u127 127),(R (R Z7691 u92 92) u94 94),(R u4 Z555 4)⟩,⟨(R u68 Z1864 68),(R (R Z5309 u87 87) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2671,(R Z5990 u94 94),Z2671,Z2671⟩,⟨Z3602,Z6875,Z3602,Z3602⟩⟩,⟨⟨Z887,(R Z4797 u78 78),Z887,Z887⟩,⟨(R Z2052 u39 39),(R (R (R Z5430 u91 91) u93 93) u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2785 117),Z6266,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3827,(R Z7085 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4178 u124 124),(R (R Z7349 u46 46) u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1207 u32 32),Z5086,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u42 42),(R (R Z5581 u93 93) u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3067,(R Z6545 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u4 Z340 4),(R Z4403 u93 93),(R (R Z7484 u46 46) u80 80),(R u4 Z340 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5208 u87 87) u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2486 128),(R Z5829 u124 124),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3427,(R Z6749 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4707 u127 127),(R Z7760 u94 94),Z618⟩,⟨Z1931,(R Z5334 u93 93),Z1931,Z1931⟩,⟨(R Z2713 u124 124),Z6082,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3674,(R Z6928 u46 46),Z3674,Z3674⟩⟩,⟨⟨Z924,(R (R Z4819 u78 78) u93 93),Z924,Z924⟩,⟨(R u57 Z2095 57),(R Z5482 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,(R (R Z6309 u80 80) u94 94),Z2878,Z2878⟩,⟨Z3862,(R Z7135 u94 94),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4230 u87 87),(R (R Z7400 u80 80) u92 92),(R u68 Z165 68)⟩,⟨Z1310,(R Z5108 u93 93),Z1310,Z1310⟩,⟨(R Z2320 u46 46),(R Z5686 u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6618,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4482,(R (R Z7568 u88 88) u94 94),(R u1 Z402 1)⟩,⟨Z1761,(R (R Z5233 u87 87) u93 93),Z1761,Z1761⟩,⟨Z2581,(R Z5846 u127 127),Z2581,Z2581⟩,⟨Z3498,(R (R Z6782 u80 80) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z675 u46 46),(R Z4756 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1970,Z5391,Z1970,Z1970⟩,⟨(R u53 Z2736 53),Z6138,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3732,(R (R Z6978 u46 46) u88 88),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z982 4),(R Z4868 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2167 106),(R Z5499 u91 91),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2920 57),(R Z6354 u88 88),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3886,(R Z7195 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u78 78),Z7269,(R u65 Z20 65)⟩,⟨Z1079,(R Z4889 u78 78),Z1079,Z1079⟩,⟨Z2198,(R Z5552 u93 93),Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R (R Z6450 u88 88) u92 92),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4316 u91 91) u93 93),(R (R Z7432 u80 80) u88 88),(R u65 Z218 65)⟩,⟨Z1403,Z5168,Z1403,Z1403⟩,⟨Z2401,Z5792,Z2401,Z2401⟩,⟨Z3337,Z6680,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4610 u124 124),(R (R Z7649 u88 88) u94 94),Z493⟩,⟨(R u4 Z1836 4),(R Z5294 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2648,(R Z5869 u124 124),Z2648,Z2648⟩,⟨Z3583,(R Z6834 u92 92),Z3583,Z3583⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4781 u78 78) u87 87) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2025 103),(R Z5415 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2757 53),(R Z6218 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3784,Z7066,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4047 u78 78) u127 127),Z7315,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1127 u94 94),(R (R Z5059 u87 87) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2236,(R (R Z5569 u93 93) u124 124),Z2236,Z2236⟩,⟨Z2999,(R Z6506 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z277,(R (R Z4368 u91 91) u127 127),(R Z7462 u80 80),Z277⟩,⟨Z1509,(R Z5190 u124 124),Z1509,Z1509⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5817,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3386,Z6734,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z563 4),Z4679,(R Z7720 u92 92),(R u4 Z563 4)⟩,⟨(R u53 Z1888 53),(R Z5318 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2678,Z6010,Z2678,Z2678⟩,⟨Z3625,(R Z6891 u94 94),Z3625,Z3625⟩⟩,⟨⟨Z897,(R (R Z4804 u78 78) u91 91),Z897,Z897⟩,⟨Z2056,(R Z5448 u91 91),Z2056,Z2056⟩,⟨(R u117 Z2789 117),(R Z6278 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3832,(R Z7097 u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4184,(R Z7359 u94 94),(R u4 Z144 4)⟩,⟨(R u57 Z1242 57),(R Z5093 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2269 106),(R (R (R Z5585 u93 93) u124 124) u127 127),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3075 u64 64),(R Z6552 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4408 u93 93),(R Z7506 u88 88),(R u4 Z347 4)⟩,⟨Z1712,(R (R Z5216 u87 87) u91 91),Z1712,Z1712⟩,⟨(R u128 Z2497 128),Z5833,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3456,Z6761,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z640 79),(R Z4721 u124 124),Z7797,(R u79 Z640 79)⟩,⟨(R Z1948 u46 46),(R Z5338 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2717 u124 124),Z6102,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3691,(R Z6938 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z938,(R (R (R Z4823 u78 78) u93 93) u124 124),Z938,Z938⟩,⟨(R Z2105 u42 42),(R Z5486 u91 91),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2885 u64 64),(R Z6320 u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3874,Z7164,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4241 u87 87) u124 124),(R (R Z7411 u80 80) u88 88),(R u68 Z169 68)⟩,⟨Z1322,(R (R Z5112 u93 93) u124 124),Z1322,Z1322⟩,⟨Z2328,Z5691,Z2328,Z2328⟩,⟨(R Z3209 u94 94),Z6632,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u65 Z421 65),Z4498,(R Z7586 u92 92),(R u65 Z421 65)⟩,⟨Z1789,(R Z5256 u87 87),Z1789,Z1789⟩,⟨Z2599,(R Z5850 u124 124),Z2599,Z2599⟩,⟨Z3528,(R Z6788 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4762 u78 78),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1974,(R Z5396 u127 127),Z1974,Z1974⟩,⟨(R u117 Z2740 117),Z6150,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3738,(R Z6998 u94 94),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4873 u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2175 106),(R (R Z5503 u91 91) u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2927 57),Z6374,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3987 u78 78),(R Z7200 u80 80),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u78 78),Z7285,(R u65 Z25 65)⟩,⟨Z1093,(R (R Z4893 u78 78) u127 127),Z1093,Z1093⟩,⟨Z2212,(R Z5557 u93 93),Z2212,Z2212⟩,⟨(R u57 Z2947 57),(R Z6462 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z243,(R Z4340 u91 91),(R (R Z7439 u80 80) u92 92),Z243⟩,⟨(R Z1419 u32 32),Z5174,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2413,Z5796,Z2413,Z2413⟩,⟨Z3352,(R Z6694 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z520 79),Z4634,(R Z7673 u88 88),(R u79 Z520 79)⟩,⟨(R u68 Z1851 68),(R (R Z5300 u87 87) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2660,Z5954,Z2660,Z2660⟩,⟨Z3591,(R Z6843 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4785 u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z2029 103),(R (R Z5422 u91 91) u93 93),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2761 53),Z6226,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3792,(R (R Z7071 u80 80) u92 92),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4130 u91 91),(R (R Z7333 u88 88) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5071 u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2240,(R Z5573 u93 93),Z2240,Z2240⟩,⟨(R u57 Z3003 57),(R (R Z6518 u46 46) u92 92),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4376 u93 93),(R Z7472 u80 80),(R (R Z303 u15 15) u39 39)⟩,⟨Z1519,(R Z5199 u87 87),Z1519,Z1519⟩,⟨Z2463,Z5821,Z2463,Z2463⟩,⟨Z3413,(R Z6738 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z581 68),(R Z4689 u127 127),(R Z7743 u94 94),(R u68 Z581 68)⟩,⟨(R u117 Z1907 117),(R Z5322 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,(R Z6042 u80 80),Z2683,Z2683⟩,⟨Z3637,(R Z6902 u80 80),Z3637,Z3637⟩⟩,⟨⟨Z905,(R (R Z4808 u78 78) u91 91),Z905,Z905⟩,⟨(R u103 Z2061 103),(R (R Z5453 u91 91) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2810 53),(R Z6294 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3839,(R Z7115 u88 88),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4197 u87 87) u93 93),(R Z7379 u46 46),(R u4 Z156 4)⟩,⟨(R u121 Z1271 121),(R Z5097 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z5677 u124 124),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6560 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4414 u93 93),(R Z7520 u92 92),(R u68 Z361 68)⟩,⟨Z1735,(R (R Z5223 u87 87) u93 93),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5837 u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,(R Z6769 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z655,(R (R Z4727 u124 124) u127 127),Z7825,Z655⟩,⟨Z1959,(R Z5362 u127 127),Z1959,Z1959⟩,⟨(R u53 Z2724 53),(R Z6112 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3697,(R Z6943 u80 80),Z3697,Z3697⟩⟩,⟨⟨(R Z967 u91 91),(R Z4841 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5490 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2897,(R Z6329 u80 80),Z2897,Z2897⟩,⟨Z3878,(R Z7178 u94 94),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4247 u87 87),(R Z7417 u80 80),(R u68 Z173 68)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5130,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2345,(R Z5697 u127 127),Z2345,Z2345⟩,⟨(R (R Z3235 u31 31) u64 64),Z6644,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R Z7594 u94 94),(R u65 Z428 65)⟩,⟨(R u103 Z1803 103),(R Z5281 u87 87),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2605,(R Z5854 u124 124),Z2605,Z2605⟩,⟨Z3534,(R Z6796 u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4766 u78 78),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R u103 Z2005 103),(R Z5402 u127 127),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2744 117),(R Z6174 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3753,Z7024,Z3753,Z3753⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4877 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2181 106),(R (R (R Z5507 u91 91) u124 124) u127 127),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2931 121),Z6394,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R (R Z3993 u78 78) u93 93),(R (R Z7228 u88 88) u94 94),(R (R Z3993 u78 78) u93 93),(R (R Z3993 u78 78) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31796 ok31796)
