import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s25276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927828393583034398) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 927836087681400876) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1022424877485293588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 7674737329858134196246) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624254603) (lf 1116991671687872519) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 1116991671687970868) (lf 131404458762415) (lf 131404458762415)) (node (lf 131406606491791) (lf 1044959920468590648) (lf 131406606491791) (lf 131406606491791)) (node (lf 2039929) (lf 1153024870511509552) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 1035945570965700694) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 1117010363385823296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882121) (lf 7231862344203410636812) (lf 66526426882121) (lf 66526426882121)) (lf 3260681)) (node (node (lf 105014031999119) (lf 86867861569566) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 126451354222688) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798886) (lf 1153025967741452302) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841))) (node (node (node (lf 1204363) (lf 1144001175697211422) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 9371783754641110941742) (lf 12550758563) (lf 12550758563)) (node (lf 7047028807) (lf 1022439171270885398) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510992464) (lf 8191201130125690634266) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723245044590043142) (lf 117656670355520) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 62126769446953) (lf 8486529193584326639668) (lf 62126769446953) (lf 62126769446953)) (node (lf 101553310987325458780586000) (lf 1022425980218163268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185305) (lf 8560136028093227171896) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563877015) (lf 139646433230855) (lf 14563877015) (lf 14563877015)) (node (lf 16577454231) (lf 126452159529024) (lf 16577454231) (lf 16577454231)) (node (lf 53332690001999) (lf 7010609501709550452748) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 794641) (lf 927828392173748254) (lf 794641) (lf 794641)) (node (lf 1564735) (lf 9372063007504822370404) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 7674539170375017906196) (lf 62129454243913) (lf 62129454243913)) (lf 3359079))) (node (node (node (lf 188423) (lf 1144008872278605868) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 927837187193028654) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 1022424878559035428) (lf 5302231115) (lf 5302231115)) (node (lf 1859763) (lf 1153018272636338212) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 8322023429) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 927843784262795322) (lf 1482931) (lf 1482931)) (node (lf 2007189) (lf 1022439175700070488) (lf 2007189) (lf 2007189)) (node (lf 1711436586065690684) (lf 8191291220809935880252) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 221197) (lf 139647037456496) (lf 221197) (lf 221197)) (node (lf 12416622745) (lf 8322285644) (lf 12416622745) (lf 12416622745)) (node (lf 14966972575) (lf 6493920524759159963662) (lf 14966972575) (lf 14966972575)) (lf 3424565)) (node (node (lf 125905692598437) (lf 8486529181489698734110) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200551866527) (lf 1022421578413490188) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 7969840197942238478356) (lf 893003) (lf 893003)) (lf 3473779))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 26941189349415) (lf 1035923579323858990) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 1022424879364341808) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523817079) (lf 7674674288259443916838) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 963883579015348302) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 6443073600) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881943) (lf 7231790286609372577804) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153061708849987774) (lf 1153030369411907652) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375596055) (lf 783713204097630238) (lf 6375596055) (lf 6375596055)) (node (lf 103916399648923) (lf 9371981930616901648462) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859779) (lf 7674584203072756809742) (lf 1859779) (lf 1859779)) (lf 3260741)) (node (node (lf 1384489) (lf 783720901484331052) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 1022421578547707918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1071986468854513834) (lf 6936669408524805292054) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 86867861291013) (lf 286731) (lf 286731)) (node (lf 15637881001) (lf 94566322274348) (lf 15637881001) (lf 15637881001)) (node (lf 127007486173379) (lf 1022435872601735188) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 1153040261929697302) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624369291) (lf 102263507386426) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 98962489573428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 936852083230507068) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466164312) (lf 8560172052492199690288) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677910037) (lf 1144031962157006934) (lf 1677910037) (lf 1677910037)) (node (lf 12416606359) (lf 126450683084864) (lf 12416606359) (lf 12416606359)) (node (lf 12691900407449987383320) (lf 7674593209172499939340) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244303)) (node (node (lf 855771350710796430) (lf 1116979577060065310) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311917) (lf 136347495825504) (lf 68723839311917) (lf 68723839311917)) (node (lf 135805324288167) (lf 1153029266276384782) (lf 135805324288167) (lf 135805324288167)) (lf 3342681))) (node (node (node (lf 1597587) (lf 810742499852582956) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 95663954591790) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 1022420479841370138) (lf 5973352521) (lf 5973352521)) (node (lf 958563) (lf 8191291202118238208026) (lf 958563) (lf 958563))) (node (node (lf 113811198828687) (lf 6442975239) (lf 113811198828687) (lf 113811198828687)) (node (lf 91882494649641645491159056) (lf 927843783054721082) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912791167120) (lf 1044959921273897028) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302812360920) (lf 7674737348549831868472) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269787) (lf 125353251962980) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270038) (lf 139646433361984) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332689936415) (lf 8191201122429109239820) (lf 53332689936415) (lf 53332689936415)) (lf 3195173)) (node (node (lf 11208532131) (lf 963857188119035934) (lf 11208532131) (lf 11208532131)) (node (lf 35738356146207) (lf 9372063008604333998182) (lf 35738356146207) (lf 35738356146207)) (node (lf 62129454227529) (lf 7674584206371291693076) (lf 62129454227529) (lf 62129454227529)) (lf 3359083))) (node (node (node (lf 1237127) (lf 95666571837486) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 963865984212058158) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 936838890701586468) (lf 1663171) (lf 1663171)) (node (lf 8121131109) (lf 8191201135623248773156) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 139646432968711) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 963872583160873018) (lf 1532083) (lf 1532083)) (node (lf 52232775721043) (lf 140752723886174) (lf 52232775721043) (lf 52232775721043)) (node (lf 14093884496544902529086) (lf 1153040264479834172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093861901) (lf 7895981169550786134046) (lf 4093861901) (lf 4093861901)) (node (lf 136901614280873) (lf 963883576398102606) (lf 136901614280873) (lf 136901614280873)) (node (lf 140202699579551) (lf 1153002877996924942) (lf 140202699579551) (lf 140202699579551)) (lf 3309881)) (node (node (lf 8412526037914533249156) (lf 9150620975343705309214) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551768223) (lf 1022435872064864268) (lf 140200551768223) (lf 140200551768223)) (node (lf 614443) (lf 7674701299961603538964) (lf 614443) (lf 614443)) (lf 3424633))) (node (node (node (lf 1384593) (lf 98964972601396) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 1144009971320356910) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1022435874480783408) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800663) (lf 7674728331454972461094) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 113258624057422) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 8322121792) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804653068487) (lf 1153002877862707212) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249059064) (lf 1153049061109858372) (lf 17249059064) (lf 17249059064))) (node (node (lf 17044242358287) (lf 810734798640676894) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844155546) (lf 1026938369496318038) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280612) (lf 7674593210272011567118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260743)) (node (node (lf 7046766631) (lf 810742499248603180) (lf 7046766631) (lf 7046766631)) (node (lf 13624729795) (lf 1022431474152505358) (lf 13624729795) (lf 13624729795)) (node (lf 7584194637) (lf 1153006177068728342) (lf 7584194637) (lf 7584194637)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 1026907585385365534) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 810743595539005486) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 1022401787874983958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 1153012774407028762) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 1026922978548154426) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 963869282746941492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 1044959920737026108) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303956299961) (lf 8191291214212866113584) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 204821) (lf 8926396512) (lf 204821) (lf 204821)) (node (lf 12416508055) (lf 139646433230912) (lf 12416508055) (lf 12416508055)) (node (lf 16711885001) (lf 7674638245168773726220) (lf 16711885001) (lf 16711885001)) (lf 3195157)) (node (node (lf 999903581552427150) (lf 963857187447865374) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107765) (lf 1144050653250650208) (lf 8389107765) (lf 8389107765)) (node (lf 9076870068535266394310) (lf 1153040261392826382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375457))) (node (node (node (lf 172037) (lf 94567060209708) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 1116988373153087534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 1022435873004388378) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 1153049058291286042) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581174406) (lf 126452763508800) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 797232803100295312) (lf 1035930175722225722) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777861) (lf 1022439174492110918) (lf 1777861) (lf 1777861)) (node (lf 9445854497302006923448) (lf 1153049060304551992) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10671579283) (lf 125353252061284) (lf 10671579283) (lf 10671579283)) (node (lf 1515577) (lf 113256140750924) (lf 1515577) (lf 1515577)) (node (lf 69825364418591) (lf 8191210129628363997196) (lf 69825364418591) (lf 69825364418591)) (lf 3260711)) (node (node (lf 55528894308389) (lf 963857189998084126) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 1022398488668962828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117020816129425608) (lf 1153018271562596372) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375473))) (node (node (node (lf 335889) (lf 95663954444293) (lf 335889) (lf 335889)) (node (lf 130304812884109) (lf 1035923578652721198) (lf 130304812884109) (lf 130304812884109)) (node (lf 12248998395249496195084) (lf 1022413883576811558) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7852564533) (lf 7674728330355460833316) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 8926265420) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1116994970223116346) (lf 12550824083) (lf 12550824083)) (node (lf 65427317923927) (lf 7674485122781442850828) (lf 65427317923927) (lf 65427317923927)) (node (lf 141304358953183) (lf 7969930293024530235454) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 4093812749) (lf 6862972508620426952734) (lf 4093812749) (lf 4093812749)) (node (lf 34638710399003) (lf 1035941170838765646) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510338137) (lf 8191029986742780477454) (lf 6510338137) (lf 6510338137)) (lf 3473723)) (node (node (lf 88859811084653856798556166) (lf 1144001175227334686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592317) (lf 1022398488803180558) (lf 4362592317) (lf 4362592317)) (node (lf 1941707) (lf 7674737328758622568468) (lf 1941707) (lf 1941707)) (lf 3375485))) (node (node (node (lf 1646761) (lf 98964972765236) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 837768493180338228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 140749300523056) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130775) (lf 6936804530807277813808) (lf 16712130775) (lf 16712130775))) (node (node (lf 3556974613) (lf 113258758373454) (lf 3556974613) (lf 3556974613)) (node (lf 103916265447573) (lf 1035941170838618176) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568621101254) (lf 8191029985643268849676) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105592) (lf 1153040265822011472) (lf 2105592) (lf 2105592))) (node (node (lf 52228882882575) (lf 837756396404949022) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222026805) (lf 1144031961552781398) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003074085041039229124) (lf 7674674275065304383502) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 3825606697) (lf 94563100786732) (lf 3825606697) (lf 3825606697)) (node (lf 11953940559313576148996) (lf 140752723230734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 1153018271696814102) (lf 7315693613) (lf 7315693613)) (lf 783713205506916382)))) (node (node (node (node (lf 1138823) (lf 86870479208478) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 837765193303277614) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1022424877619511318) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 1153018271965249562) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 5100797957) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 98963563479092) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843418185) (lf 1022424880303865918) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303956283609) (lf 1153043562209460272) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 729113) (lf 8926494816) (lf 729113) (lf 729113)) (node (lf 12819259543) (lf 125352647884864) (lf 12819259543) (lf 12819259543)) (node (lf 1826971) (lf 6936804511016068513804) (lf 1826971) (lf 1826971)) (lf 3227927)) (node (node (lf 4362330129) (lf 7896134291938117009438) (lf 4362330129) (lf 4362330129)) (node (lf 12685099188) (lf 9371981942711529554020) (lf 12685099188) (lf 12685099188)) (node (lf 1908841) (lf 8191029990041315360788) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 1220741) (lf 1026915281966759980) (lf 1220741) (lf 1220741)) (node (lf 103915460059301) (lf 95663954690094) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012101) (lf 1022413883442593828) (lf 15638012101) (lf 15638012101)) (node (lf 2007267) (lf 6936768495413189017636) (lf 2007267) (lf 2007267))) (node (node (lf 139279) (lf 9060614208) (lf 139279) (lf 139279)) (node (lf 97318457376912) (lf 1144016568389730362) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564237461) (lf 1022439175163199568) (lf 14564237461) (lf 14564237461)) (node (lf 1007675) (lf 7674737350748855124028) (lf 1007675) (lf 1007675))) (node (node (lf 12550627475) (lf 1117019159478976517) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289616048152) (lf 117654187327564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967038159) (lf 1153040261258608652) (lf 14967038159) (lf 14967038159)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 86868935573534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 1022408384273760268) (lf 12819325087) (lf 12819325087)) (node (lf 1117020816129196200) (lf 1153022669609173012) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3482023))) (node (node (node (lf 1253511) (lf 1035923580733145134) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486540) (lf 1144009971320225838) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1022431475763118118) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 1153049058962374692) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 136348368306252) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 1144016568390123578) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 6493920523659648335884) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304358756543) (lf 1153043563148984382) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4228112411) (lf 7895990176750040891422) (lf 4228112411) (lf 4228112411)) (node (lf 94905178115550791936065562) (lf 1144027563506270286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 7010456380421731205134) (lf 827491) (lf 827491)) (lf 3522881)) (node (node (lf 127005338427555) (lf 783720898263105580) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738222010417) (lf 1022408384407977998) (lf 35738222010417) (lf 35738222010417)) (node (lf 1958059) (lf 1153040261795479572) (lf 1958059) (lf 1958059)) (lf 3473789))) (node (node (node (lf 1812062219) (lf 1026919677798285319) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 963869282075672628) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967695) (lf 936849884207251512) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089207) (lf 1153022671488221232) (lf 2089207) (lf 2089207))) (node (node (lf 10256524826167014998022) (lf 117656670437462) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6936804533563976614036) (lf 1144027563506122816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 7674539165976971395084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3383707) (lf 1153049062452035672) (lf 3383707) (lf 3383707))) (node (node (lf 122606218076311) (lf 9371783745845017919518) (lf 122606218076311) (lf 122606218076311)) (node (lf 4094124085) (lf 125351842578528) (lf 4094124085) (lf 4094124085)) (node (lf 9003074083391570215076) (lf 8191201123528620867598) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490127)) (node (node (lf 11879653543) (lf 1116987273641459756) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 1022408384810631188) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676909) (lf 8191201127926667378710) (lf 15906676909) (lf 15906676909)) (lf 86870344597534))))) (node (node (node (node (node (lf 155653) (lf 927828393717252126) (lf 155653) (lf 155653)) (node (lf 15637749925) (lf 1026915279752134700) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821735768226848774) (lf 1022425976996937748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211023) (lf 8191246163922941165590) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 98964972994612) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 98964368523316) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297862) (lf 140752723574840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306077785) (lf 7674701315354766327856) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 117656670568534) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424645268) (lf 117656066375744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769417) (lf 7674584201973245181964) (lf 66526963769417) (lf 66526963769417)) (lf 3293449)) (node (node (lf 122606218043535) (lf 1026907583170478110) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575925) (lf 1117019159478976608) (lf 4362575925) (lf 4362575925)) (node (lf 108203214782563297027211302) (lf 7305793436785970806798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211609))) (node (node (node (lf 1335435) (lf 1144001175831429150) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 95662612414510) (lf 12550758539) (lf 12550758539)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 13577312605488510992432) (lf 1153024869035114522) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 96217938911371) (lf 117653516058631) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446929) (lf 1026919678603984948) (lf 62126769446929) (lf 62126769446929)) (node (lf 101553901350691461298454544) (lf 1022431477776384068) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303956185273) (lf 1153024871048380472) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393365) (lf 139647037456480) (lf 12416393365) (lf 12416393365)) (node (lf 16577257623) (lf 1144040757645852736) (lf 16577257623) (lf 16577257623)) (node (lf 69825498701911) (lf 7231970430594467725324) (lf 69825498701911) (lf 69825498701911)) (lf 3244321)) (node (node (lf 794689) (lf 9150512888952648220702) (lf 794689) (lf 794689)) (node (lf 35738356244527) (lf 126452159610982) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129454243881) (lf 8191048004439824875540) (lf 62129454243881) (lf 62129454243881)) (lf 3424615))) (node (node (node (lf 319495) (lf 810743599364210734) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 8486430111093989425198) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 1022425978070679588) (lf 13893198019) (lf 13893198019)) (node (lf 135256306630834) (lf 7674674287159932289060) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 401425) (lf 8926494784) (lf 401425) (lf 401425)) (node (lf 12550840499) (lf 927843785336537146) (lf 12550840499) (lf 12550840499)) (node (lf 16443285653) (lf 1044959922616074328) (lf 16443285653) (lf 16443285653)) (node (lf 14020088513050675347516) (lf 8560226102284798001212) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 499739) (lf 1144050653720461432) (lf 499739) (lf 499739)) (node (lf 16711622837) (lf 139646433230924) (lf 16711622837) (lf 16711622837)) (node (lf 17114587295) (lf 6936642382528994508814) (lf 17114587295) (lf 17114587295)) (lf 3522869)) (node (node (lf 125906229502117) (lf 1026907583976079390) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1022424876948422668) (lf 12819226783) (lf 12819226783)) (node (lf 892971) (lf 8191201126827155750932) (lf 892971) (lf 892971)) (lf 3252619))) (node (node (node (lf 1384581) (lf 837768495663366196) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 9150620984139798331438) (lf 34637904994347) (lf 34637904994347)) (node (lf 43435743043599) (lf 936845486160740400) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147495) (lf 8560118003799113007142) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 113258623926350) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 125351037075520) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 7674512144379207122956) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061708313116862) (lf 8191291225207982391364) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 4228112399) (lf 9150368773764572102686) (lf 4228112399) (lf 4228112399)) (node (lf 105015911276699) (lf 113258020077646) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 1153011674090078222) (lf 1859747) (lf 1859747)) (lf 3293509)) (node (node (lf 2751782949) (lf 6862999537914772619308) (lf 2751782949) (lf 2751782949)) (node (lf 1597507) (lf 1022424877082640398) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 7010456384819777716246) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 86870344859678) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1144008871808598060) (lf 1400875) (lf 1400875)) (node (lf 127008023044291) (lf 1022439171136667668) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 8560289131788860375062) (lf 8523735119) (lf 8523735119))) (node (node (lf 7453250302387237781643) (lf 102263507484730) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 98963563315252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 1022431477239513148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872496543863466164280) (lf 1153029268558086192) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 204823) (lf 125353251864672) (lf 204823) (lf 204823)) (node (lf 12819308711) (lf 7516979264) (lf 12819308711) (lf 12819308711)) (node (lf 14564384969) (lf 1153012773467504652) (lf 14564384969) (lf 14564384969)) (lf 3260687)) (node (node (lf 999886538786652302) (lf 86869740617758) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389140541) (lf 8322416736) (lf 8389140541) (lf 8389140541)) (node (lf 128108608413863) (lf 1153030365788028942) (lf 128108608413863) (lf 128108608413863)) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 837764097616855084) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1026916379263500334) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 1022424877887946778) (lf 7047094345) (lf 7047094345)) (node (lf 958515) (lf 1153035864151556122) (lf 958515) (lf 958515))) (node (node (lf 6420178585566483398790) (lf 9060483136) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91882494649641645356941328) (lf 963872580610555962) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14027440272) (lf 140752723673156) (lf 14027440272) (lf 14027440272)) (node (lf 9445854497302812360888) (lf 8191291218610912624696) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3959676955) (lf 1117018059967332357) (lf 3959676955) (lf 3959676955)) (node (lf 1107986675349635222) (lf 136347764326464) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701855) (lf 8560136003903971360780) (lf 69825498701855) (lf 69825498701855)) (lf 3162407)) (node (node (lf 12013838499) (lf 8412679154799943008286) (lf 12013838499) (lf 12013838499)) (node (lf 69823350956079) (lf 136347764326512) (lf 69823350956079) (lf 69823350956079)) (node (lf 108807751456828358694338600) (lf 6936723450620822208532) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391851))) (node (node (node (lf 1368199) (lf 95666437718062) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 8412679163596036030510) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 1022435873675477028) (lf 1663115) (lf 1663115)) (node (lf 8121131061) (lf 8560136017098110894116) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 139647037456448) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 1026922976333529146) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 140753059471464) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093884496544902398014) (lf 8560289152679581302844) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172045) (lf 774706003769131038) (lf 172045) (lf 172045)) (node (lf 136901614280857) (lf 963883578277150798) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699514015) (lf 5682272792713718054926) (lf 140202699514015) (lf 140202699514015)) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 9371981904228622581790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196232862) (lf 1022439170599796748) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 109412288176133264657432618) (lf 1153025968144105492) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251))) (node (node (node (lf 1646737) (lf 927840488210939956) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 9372062977818008420398) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1044959919931719728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798679) (lf 8191291208715307974694) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 113258758275150) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 139646433067072) (lf 103915996995733) (lf 103915996995733)) (node (lf 122609976533143) (lf 5682272791614206427148) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249059064) (lf 8191291226307494019142) (lf 17249059064) (lf 17249059064))) (node (node (lf 34636696870927) (lf 810734800788160542) (lf 34636696870927) (lf 34636696870927)) (node (lf 846779546229620890) (lf 1035945568885276758) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 1153012773601722382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 3288670245) (lf 837764092986343468) (lf 3288670245) (lf 3288670245)) (node (lf 1017924579749298371) (lf 1022435872199081998) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 7584194605) (lf 7674584207470803320854) (lf 7584194605) (lf 7584194605)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1035914784640122910) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 7896017207143898185774) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 1022407285433204758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911055) (lf 6936768489915630878746) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 102263507779642) (lf 79174300680324) (lf 79174300680324)) (node (lf 1450033) (lf 9371909858729212428340) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 140750105632828) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905775456473) (lf 8560226095687728234544) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410069) (lf 9060614240) (lf 3825410069) (lf 3825410069)) (node (lf 16577405095) (lf 1035953265466703936) (lf 16577405095) (lf 16577405095)) (node (lf 16711884953) (lf 7969786150348663422988) (lf 16711884953) (lf 16711884953)) (lf 3277077)) (node (node (lf 8191210140077751713934) (lf 86867861667870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 139646433460320) (lf 8389107757) (lf 8389107757)) (node (lf 9076870068535266394278) (lf 1153043559927758862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408225))) (node (node (node (lf 303109) (lf 94566926090284) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 95665833639982) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270279) (lf 1044959918455324698) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059))) (node (node (lf 7600842271574514024582) (lf 7516717061) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318457409704) (lf 102262098100282) (lf 97318457409704) (lf 97318457409704)) (node (lf 2007257) (lf 1044959921408114758) (lf 2007257) (lf 2007257)) (node (lf 9445854496202495295672) (lf 8191210156016643063868) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776331) (lf 1144039658604183652) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524816023605) (lf 1026933971449659468) (lf 66524816023605) (lf 66524816023605)) (node (lf 69825364353055) (lf 1153025967607234572) (lf 69825364353055) (lf 69825364353055)) (lf 3309863)) (node (node (lf 55528894341157) (lf 9371909846634584522782) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 1022399588180606988) (lf 69823216705567) (lf 69823216705567)) (node (lf 1117020816129425576) (lf 6936804515414115024916) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408241))) (node (node (node (lf 598033) (lf 95666437881902) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 95665028595758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 1022424878693253158) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712114405) (lf 7674737337554715590692) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027202705) (lf 125353251864652) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 102262903668794) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 8190993956846249820172) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358953151) (lf 8191291221909447508030) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302559) (lf 783713200876404766) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 113257214640206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338129) (lf 1153003977508569102) (lf 6510338129) (lf 6510338129)) (lf 3522875)) (node (node (lf 10847144904496058220550) (lf 1116979577328959518) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356228145) (lf 1022399588314824718) (lf 35738356228145) (lf 35738356228145)) (node (lf 1941675) (lf 1153030366190682132) (lf 1941675) (lf 1941675)) (lf 3391869))) (node (node (node (lf 7379454317793767374980) (lf 98962489376775) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 837768495059386420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1022420481854636088) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040055) (lf 7010591507102250238000) (lf 2040055) (lf 2040055))) (node (node (lf 10182836929063844724740) (lf 1144027563976278094) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 113257214492736) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917878962077846) (lf 1153003977374351372) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3416479) (lf 1153043564356943952) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431767) (lf 837756398552432670) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362575931) (lf 9150611998930776129622) (lf 4362575931) (lf 4362575931)) (node (lf 9003074085041039229092) (lf 1153022669206519822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408207)) (node (node (lf 7046832169) (lf 927836086473326636) (lf 7046832169) (lf 7046832169)) (node (lf 15369543875) (lf 1022399588717477908) (lf 15369543875) (lf 15369543875)) (node (lf 8389501005) (lf 1153022669743390742) (lf 8389501005) (lf 8389501005)) (lf 810734803271188510)))) (node (node (node (node (lf 1204359) (lf 1116979577932939294) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 7896044228741662457902) (lf 11745452195) (lf 11745452195)) (node (lf 4899528773) (lf 1022425977131155478) (lf 4899528773) (lf 4899528773)) (node (lf 16040714415) (lf 1153022670011826202) (lf 16040714415) (lf 16040714415))) (node (node (lf 43433863667727) (lf 8926101568) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695672361) (lf 1116991671688233012) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 936853182742134846) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303956283577) (lf 1153049059767681072) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5973155865) (lf 9060712544) (lf 5973155865) (lf 5973155865)) (node (lf 12013854871) (lf 1144039658134208576) (lf 12013854871) (lf 12013854871)) (node (lf 1663131) (lf 7010591487311040937996) (lf 1663131) (lf 1663131)) (lf 3277079)) (node (node (lf 6510092319) (lf 927828391100006430) (lf 6510092319) (lf 6510092319)) (node (lf 12685099180) (lf 125352647983204) (lf 12685099180) (lf 12685099180)) (node (lf 62129454243941) (lf 1153003977911222292) (lf 62129454243941) (lf 62129454243941)) (lf 3391845))) (node (node (node (lf 1351813) (lf 94566926385196) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 1026916379263598638) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564335817) (lf 1022418281489170468) (lf 14564335817) (lf 14564335817)) (node (lf 2007219) (lf 7674638258362913259556) (lf 2007219) (lf 2007219))) (node (node (lf 3288473615) (lf 136347495432197) (lf 3288473615) (lf 3288473615)) (node (lf 97318323159184) (lf 927843783054819386) (lf 97318323159184) (lf 97318323159184)) (node (lf 16443449493) (lf 1044959922079203408) (lf 16443449493) (lf 16443449493)) (node (lf 1711436586065756268) (lf 8191246184813662093372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12550627467) (lf 126452763689062) (lf 12550627467) (lf 12550627467)) (node (lf 11511308769138242289688) (lf 125351037239372) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 17114587351) (lf 1153043559793541132) (lf 17114587351) (lf 17114587351)) (lf 3244337)) (node (node (lf 99517413499043) (lf 1116979577060327454) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 1022413881831981068) (lf 17114325179) (lf 17114325179)) (node (lf 1117020815994978472) (lf 7010609506107596963860) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506545))) (node (node (node (lf 1384583) (lf 95666438012974) (lf 1384583) (lf 1384583)) (node (lf 8707709974640019669132) (lf 8486529190285791756334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 1044959919260631078) (lf 44535523139599) (lf 44535523139599)) (node (lf 16443547829) (lf 6789194543922755797030) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 8926494796) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1116994970491748410) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 6789068428839538032652) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 1153049060707205182) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596059) (lf 783713203023888414) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559987) (lf 9150611994532729618510) (lf 105016045559987) (lf 105016045559987)) (node (lf 843875) (lf 8191048001141289992206) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 15503515811) (lf 7895990184446622285868) (lf 15503515811) (lf 15503515811)) (node (lf 4362575929) (lf 1022413881966198798) (lf 4362575929) (lf 4362575929)) (node (lf 1859787) (lf 1153043560330412052) (lf 1859787) (lf 1859787)) (lf 3506557))) (node (node (node (lf 9597722763) (lf 1035926879268028468) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 98962489475124) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1022431476971077688) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577781975) (lf 7010609521500759752752) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517438318590189256710) (lf 117654187327495) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 117654187327552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 8191048000041778364428) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 1153049062854688862) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 86866519392286) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 1117018059967332448) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1153024868229808142) (lf 1892455) (lf 1892455)) (lf 3244369)) (node (node (lf 12416524455) (lf 94566322012204) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 1022413882368851988) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906668716) (lf 1153024868766679062) (lf 15906668716) (lf 15906668716)) (lf 86870478815262))))) (node (node (node (node (node (lf 548869) (lf 963857190602063902) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 94565516967980) (lf 12416589993) (lf 12416589993)) (node (lf 118211393167559) (lf 936830092997951508) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 8191291199919214952470) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 1144013270325116980) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 1144013269854847028) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 1022424880169648188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528305946681) (lf 1153025970023153712) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429708439) (lf 117656670666838) (lf 14429708439) (lf 14429708439)) (node (lf 12819308723) (lf 1144031961552699456) (lf 12819308723) (lf 12819308723)) (node (lf 12691792317210438467608) (lf 8191093036038052151308) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326217)) (node (node (lf 122608365592727) (lf 1035914782559436830) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723839311925) (lf 126452159529056) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777095) (lf 7674728318260832927758) (lf 131407277777095) (lf 131407277777095)) (lf 3227993))) (node (node (node (lf 1597579) (lf 783720902088310828) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 927837185984954414) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 140752723296278) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510795824) (lf 8191210137324945391642) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955787) (lf 6442975237) (lf 113810124955787) (lf 113810124955787)) (node (lf 91880723694654925561987088) (lf 1035926877858742324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027440328) (lf 1022435875822960708) (lf 14027440328) (lf 14027440328)) (node (lf 141303956054201) (lf 1153025970560024632) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 855785096216887446) (lf 136347495825472) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690001951) (lf 7674692288364302270476) (lf 53332690001951) (lf 53332690001951)) (lf 3277089)) (node (node (lf 10625756967207314849808) (lf 927828392979054622) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 35738356244511) (lf 1144040757645934694) (lf 35738356244511) (lf 35738356244511)) (node (lf 66527500754985) (lf 8559982885914686996500) (lf 66527500754985) (lf 66527500754985)) (lf 3457383))) (node (node (node (lf 581639) (lf 837765197128482862) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 927837188266770478) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695947) (lf 936838889090973732) (lf 1695947) (lf 1695947)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 663569) (lf 139646432968709) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 963872581281824826) (lf 12148170915) (lf 12148170915)) (node (lf 134154915709076) (lf 140752723837016) (lf 134154915709076) (lf 134154915709076)) (node (lf 2089087) (lf 1153035866433257532) (lf 2089087) (lf 2089087))) (node (node (lf 1812111373) (lf 139646903238780) (lf 1812111373) (lf 1812111373)) (node (lf 16711622825) (lf 125352647884876) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 7674512145478718750734) (lf 140202699579599) (lf 140202699579599)) (lf 3227961)) (node (node (lf 6641602578041397330052) (lf 9150611968144450551838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 1022425976460066828) (lf 17114325167) (lf 17114325167)) (node (lf 909355) (lf 8560136008302017871892) (lf 909355) (lf 909355)) (lf 3375481))) (node (node (node (lf 1646725) (lf 98960341893125) (lf 1646725) (lf 1646725)) (node (lf 26941189349391) (lf 9371981913024715604014) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 1022431476434206768) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147479) (lf 8191201136722760400934) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 113258758144078) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 126450682921024) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 8191020978444014092300) (lf 119311441649815) (lf 119311441649815)) (node (lf 1148553160883421374) (lf 8560226106682844512324) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596047) (lf 783713204902936606) (lf 6375596047) (lf 6375596047)) (node (lf 855787295844221098) (lf 1144027563506401358) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876069) (lf 6936723447322287325198) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 3288670247) (lf 810742495222071340) (lf 3288670247) (lf 3288670247)) (node (lf 4765294659) (lf 1022425976594284558) (lf 4765294659) (lf 4765294659)) (node (lf 7584194661) (lf 7674539171474529533974) (lf 7584194661) (lf 7584194661)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 86867861291015) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 94566322405420) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 1044959918052671508) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 1153043560464629782) (lf 8523735087) (lf 8523735087))) (node (node (lf 1155085) (lf 102263507648570) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 927840485727911988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 1022435875286089788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496543863466033208) (lf 7674737344151785357360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410071) (lf 126452763508832) (lf 3825410071) (lf 3825410071)) (node (lf 12819308695) (lf 136347495694400) (lf 12819308695) (lf 12819308695)) (node (lf 16711885015) (lf 6936768482219049484300) (lf 16711885015) (lf 16711885015)) (lf 3326223)) (node (node (lf 999903581552459926) (lf 1144001175226941470) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 139646433362016) (lf 4094074925) (lf 4094074925)) (node (lf 135805726941383) (lf 8191291195521168441358) (lf 135805726941383) (lf 135805726941383)) (lf 3277151))) (node (node (node (lf 1089541) (lf 94562295316485) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 1035923578652459054) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 1022425977399590938) (lf 7047159881) (lf 7047159881)) (node (lf 974947) (lf 1153040262198132762) (lf 974947) (lf 974947))) (node (node (lf 7600770206283894702214) (lf 125351036977157) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 102261024358458) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791167120) (lf 1022431477910601798) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302812229816) (lf 1153035866164822072) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3959644179) (lf 1117018060839911524) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974287171734) (lf 1144050653250650176) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418639) (lf 1153024868095590412) (lf 69825364418639) (lf 69825364418639)) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 963857189192777758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823350956063) (lf 139646433460336) (lf 69823350956063) (lf 69823350956063)) (node (lf 136904835916005) (lf 6936768486617095995412) (lf 136904835916005) (lf 136904835916005)) (lf 3457387))) (node (node (node (lf 1630343) (lf 927837189676056622) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 9371909855430677545006) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1044959919126413348) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389566565) (lf 1153024869706203172) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 113258623778892) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 1035930175722487866) (lf 1466515) (lf 1466515)) (node (lf 48934106587159) (lf 5460875833932270125068) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093884496544365527102) (lf 1153043563014766652) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 499733) (lf 9150359766565317345310) (lf 499733) (lf 499733)) (node (lf 1116994424494424216) (lf 9371909873022863589454) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1144036915261587614) (lf 6936651389728249266190) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3391803)) (node (node (lf 1368103) (lf 1116979577060458526) (lf 1368103) (lf 1368103)) (node (lf 35738356260921) (lf 1044959917515800588) (lf 35738356260921) (lf 35738356260921)) (node (lf 1958125) (lf 7674728321559367811092) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 1384601) (lf 963869285229969460) (lf 1384601) (lf 1384601)) (node (lf 34637770743823) (lf 1144009971320455214) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300559) (lf 140749300326448) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114800375) (lf 1153035864956862502) (lf 17114800375) (lf 17114800375))) (node (node (lf 801725406134829203) (lf 1117005966346223694) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 99517816152213) (lf 963883575726948416) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 7010438364923710062604) (lf 135804653068439) (lf 135804653068439)) (node (lf 2105598) (lf 1153035867104346182) (lf 2105598) (lf 2105598))) (node (node (lf 52228882915343) (lf 810734801861902366) (lf 52228882915343) (lf 52228882915343)) (node (lf 855786745484361882) (lf 117655261151318) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134705812644005) (lf 7674638246268285353998) (lf 134705812644005) (lf 134705812644005)) (lf 3342663)) (node (node (lf 3825541157) (lf 837764095133827116) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 1022439170734014478) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 7305658333195195957270) (lf 8389501029) (lf 8389501029)) (lf 8926265351)))) (node (node (node (node (lf 1335429) (lf 1035914784774340638) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 810743596881182766) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 1022418280549646358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040911023) (lf 7674638252865355120666) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567463469188) (lf 102263641997370) (lf 94567463469188) (lf 94567463469188)) (node (lf 35737416622125) (lf 1026919677798645812) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 140752723607612) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905775456441) (lf 1153035865627951152) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893717) (lf 136348368306272) (lf 5972893717) (lf 5972893717)) (node (lf 16577405079) (lf 125351842578496) (lf 16577405079) (lf 16577405079)) (node (lf 1117012018962432152) (lf 8191147079233580695564) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3162391)) (node (node (lf 532511) (lf 86868935409694) (lf 532511) (lf 532511)) (node (lf 103916399665325) (lf 9150621013826612281444) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076843046387410583718) (lf 1153049057485979662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473761))) (node (node (node (lf 565253) (lf 963864887183458348) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 1144009971319963694) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012103) (lf 140752723329050) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395718072385586) (lf 1153012775078117412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 8926396480) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 1116994970222854202) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777813) (lf 140752723689542) (lf 1777813) (lf 1777813)) (node (lf 1024123) (lf 1153025970828460092) (lf 1024123) (lf 1024123))) (node (node (lf 10671579275) (lf 1144039658738401380) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710483300376) (lf 1117005965339246668) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12913153249393488019486) (lf 1153030365653811212) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375405)) (node (node (lf 88253503491431971867082756) (lf 1026907583170740254) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216607263) (lf 1022401787203895308) (lf 69823216607263) (lf 69823216607263)) (node (lf 1049465172316979368) (lf 7674674278363839266836) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441009))) (node (node (node (lf 79791760605869320014184452) (lf 95663954444295) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1116988373153349678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 1022425978204897318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2040053) (lf 8191291207615796346916) (lf 2040053) (lf 2040053))) (node (node (lf 936845489248256140) (lf 126452763508812) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286629) (lf 1144016568389992506) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254343) (lf 1152999579327774732) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304358887647) (lf 1153035866567475262) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2080595991) (lf 783713201681711134) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665754) (lf 1117005965339394126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288977) (lf 6493947546356924235790) (lf 6510288977) (lf 6510288977)) (lf 3350935)) (node (node (lf 10847144907794660253702) (lf 9372062969021915398174) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362592313) (lf 1022401787338113038) (lf 4362592313) (lf 4362592313)) (node (lf 1958115) (lf 8191291198819703324692) (lf 1958115) (lf 1958115)) (lf 3416479))) (node (node (node (lf 1138699) (lf 98965106982964) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 98961147297844) (lf 105015240155307) (lf 105015240155307)) (node (lf 131406606508239) (lf 1022424879901212728) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114783975) (lf 7674674293757002055728) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147925139) (lf 1144027564110495822) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 1117005965339246656) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568621101206) (lf 6493947545257412608012) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3514795) (lf 1153049061915164752) (lf 3514795) (lf 3514795))) (node (node (lf 87421577519247) (lf 837756399626174494) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311931) (lf 1144031961552912470) (lf 68723839311931) (lf 68723839311931)) (node (lf 8707908163813707907236) (lf 7010609502809062080526) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440975)) (node (node (lf 7046897705) (lf 94564442964012) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 1022401787740766228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389500973) (lf 7010609507207108591638) (lf 8389500973) (lf 8389500973)) (lf 810734803405406238)))) (node (node (node (node (lf 1335431) (lf 86870345089054) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 837765194645454894) (lf 12550791339) (lf 12550791339)) (node (lf 5436416071) (lf 1022431474689376278) (lf 5436416071) (lf 5436416071)) (node (lf 1144045712428351662) (lf 7010609509406131847194) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81604190059559036492267526) (lf 113258623778880) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62126769446957) (lf 98964368785460) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 1044959920871243838) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905641238745) (lf 7010609525898806263864) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10268893333) (lf 139646433230853) (lf 10268893333) (lf 10268893333)) (node (lf 12819161239) (lf 126451354222656) (lf 12819161239) (lf 12819161239)) (node (lf 14899822746) (lf 7674674273965792755724) (lf 14899822746) (lf 14899822746)) (lf 3293463)) (node (node (lf 532505) (lf 8412643126002923978782) (lf 532505) (lf 532505)) (node (lf 103916332548268) (lf 1144039658134306916) (lf 103916332548268) (lf 103916332548268)) (node (lf 66527500755045) (lf 6493947549655459119124) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 1613957) (lf 1116987274514333740) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 95665028431918) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638077641) (lf 1022420480512458788) (lf 15638077641) (lf 15638077641)) (node (lf 2023651) (lf 8191147092427720228900) (lf 2023651) (lf 2023651))) (node (node (lf 5435957263) (lf 136348368306240) (lf 5435957263) (lf 5435957263)) (node (lf 1466419) (lf 102261024456762) (lf 1466419) (lf 1466419)) (node (lf 2007237) (lf 140751447810128) (lf 2007237) (lf 2007237)) (node (lf 14020088513050675347516) (lf 1153030368875036732) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 837756402512576650) (lf 8926494832) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94300641436780481642561560) (lf 7516979276) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14967038111) (lf 1153049057351761932) (lf 14967038111) (lf 14967038111)) (lf 3260721)) (node (node (lf 125906229436579) (lf 86869740879902) (lf 125906229436579) (lf 125906229436579)) (node (lf 105015911243935) (lf 1022418279878557708) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 7231970434992514236436) (lf 909421) (lf 909421)) (lf 3359091))) (node (node (node (lf 1646727) (lf 1116988374025961518) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1026916380069101614) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 1022418282294476848) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007221) (lf 8560081975002093977638) (lf 2007221) (lf 2007221))) (node (node (lf 3422740499) (lf 139646903238732) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 1144016568390221882) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 6936642381429482881036) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153061708850118878) (lf 7674737355146901635140) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2080563215) (lf 8412499010814847860766) (lf 2080563215) (lf 2080563215)) (node (lf 105016045559979) (lf 1035941171509903438) (lf 105016045559979) (lf 105016045559979)) (node (lf 1876195) (lf 8559982882616152113166) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 15503581351) (lf 783720899605282860) (lf 15503581351) (lf 15503581351)) (node (lf 4362575921) (lf 1022418280012775438) (lf 4362575921) (lf 4362575921)) (node (lf 1859755) (lf 1153049057888632852) (lf 1859755) (lf 1859755)) (lf 3539325))) (node (node (node (lf 10403029131) (lf 98964972896308) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221927) (lf 1035926877187342388) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1022435875017654328) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023655) (lf 7674692308155511570480) (lf 2023655) (lf 2023655))) (node (node (lf 10256777027746147745798) (lf 117656804655190) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 1035945568885194816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 8559982881516640485388) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 122606218076303) (lf 927828389891932190) (lf 122606218076303) (lf 122606218076303)) (node (lf 4094124077) (lf 125352647884896) (lf 4094124077) (lf 4094124077)) (node (lf 57731273252903) (lf 7674701296663068655630) (lf 57731273252903) (lf 57731273252903)) (lf 3260753)) (node (node (lf 15637749927) (lf 1144008871808335916) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 1022418280415428628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8191210135125922136086) (lf 1957999) (lf 1957999)) (lf 86870344695838))))) (node (node (node (node (node (lf 155659) (lf 963857190736281630) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 1116987273641721900) (lf 15637815465) (lf 15637815465)) (node (lf 118211393151171) (lf 1022431474555158548) (lf 118211393151171) (lf 118211393151171)) (node (lf 8523735143) (lf 1153035863883120662) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 102258876825605) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 927840484519936052) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 1022425979681292348) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66527500640313) (lf 7674728336952530599984) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7895918115861830975622) (lf 1144031962022789206) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416606375) (lf 125351037239360) (lf 12416606375) (lf 12416606375)) (node (lf 103972048137830297584074776) (lf 6936723446222775697420) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162383)) (node (node (lf 122608365592719) (lf 86868935311390) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575917) (lf 1144040757645852768) (lf 4362575917) (lf 4362575917)) (node (lf 131407277777063) (lf 8191237152325639897102) (lf 131407277777063) (lf 131407277777063)) (lf 3277145))) (node (node (node (lf 1335443) (lf 783720902222528556) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 963865983540789294) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028805) (lf 1022418280818081818) (lf 7047028805) (lf 7047028805)) (node (lf 974965) (lf 1153025968546758682) (lf 974965) (lf 974965))) (node (node (lf 113811198697611) (lf 8926265408) (lf 113811198697611) (lf 113811198697611)) (node (lf 91882494582086001678942224) (lf 1144013269855240244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912791167120) (lf 1022439174357893188) (lf 114912791167120) (lf 114912791167120)) (node (lf 136904835801273) (lf 7674728341350577111096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 1107989974287270054) (lf 8322416704) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701903) (lf 7969840193544191967244) (lf 69825498701903) (lf 69825498701903)) (lf 3178789)) (node (node (lf 2617548835) (lf 9371873817837565493278) (lf 2617548835) (lf 2617548835)) (node (lf 69823350956091) (lf 1117019159747559526) (lf 69823350956091) (lf 69823350956091)) (node (lf 66528037642341) (lf 1153006176934510612) (lf 66528037642341) (lf 66528037642341)) (lf 3211625))) (node (node (node (lf 1171591) (lf 95666437619758) (lf 1171591) (lf 1171591)) (node (lf 130304812916909) (lf 9371873826633658515502) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1022431475628900388) (lf 13893197963) (lf 13893197963)) (node (lf 8389599349) (lf 7674692301558441803812) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 139646903238720) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 963872582355566650) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529118) (lf 8191327249606954909756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4093861909) (lf 774706001621647390) (lf 4093861909) (lf 4093861909)) (node (lf 16711622809) (lf 139646433361996) (lf 16711622809) (lf 16711622809)) (node (lf 122609976598687) (lf 8191020979543525720078) (lf 122609976598687) (lf 122609976598687)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 1035914783230836766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1022431474018287628) (lf 17114325151) (lf 17114325151)) (node (lf 811051) (lf 1153024868632461332) (lf 811051) (lf 811051)) (lf 3408249))) (node (node (node (lf 1253521) (lf 98964972503092) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 95665834033198) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 936845487771353136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800679) (lf 1153024869840420902) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1026933971449659397) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 7516815424) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 8559955859918876213260) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249059064) (lf 1153035866970128452) (lf 17249059064) (lf 17249059064))) (node (node (lf 6375858207) (lf 9371729702649489375262) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 1117005965608026190) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731139018789) (lf 7305658328797149446158) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 3825541159) (lf 810742497369554988) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 936826794463068174) (lf 13356277955) (lf 13356277955)) (node (lf 8389533805) (lf 8191048005539336503318) (lf 8389533805) (lf 8389533805)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 86870479077406) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 810743594733699118) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 140752723279892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 1153049058022850582) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167751181) (lf 102263641866298) (lf 5167751181) (lf 5167751181)) (node (lf 8781505959783715618958) (lf 927840486801653812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 999902478013808700) (lf 1712209) (lf 1712209)) (node (lf 141303956299993) (lf 1153030368069730352) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5972893719) (lf 126452897726560) (lf 5972893719) (lf 5972893719)) (node (lf 16577454265) (lf 8322285632) (lf 16577454265) (lf 16577454265)) (node (lf 14564384921) (lf 7010555458514021908492) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 999903581552459918) (lf 927828389892030494) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570810925) (lf 136347764326496) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 1153035863346249742) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 106501) (lf 94566925991980) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 95665028333614) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1022431474957811738) (lf 13490512069) (lf 13490512069)) (node (lf 974899) (lf 1153043560733065242) (lf 974899) (lf 974899))) (node (node (lf 7600842263877932630150) (lf 125353251864640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 1026922976333267002) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027391120) (lf 1022435875957178438) (lf 14027391120) (lf 14027391120)) (node (lf 9187586568371679461560) (lf 1153043562746331192) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 102815008776339) (lf 1117018059967332359) (lf 102815008776339) (lf 102815008776339)) (node (lf 1107989973884518550) (lf 139646433460288) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232641437727) (lf 7674701295563557027852) (lf 52232641437727) (lf 52232641437727)) (lf 3227943)) (node (node (lf 1351717) (lf 9150548917749667250206) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 1022395190134030348) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608659657) (lf 7674638249566820237332) (lf 128108608659657) (lf 128108608659657)) (lf 3285391))) (node (node (node (lf 204817) (lf 963865986695086126) (lf 204817) (lf 204817)) (node (lf 130303739076749) (lf 1026916379263762478) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 140752723410980) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389566517) (lf 7674701308757696561188) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 117656670355532) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 102262098362426) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 6493893502061884063756) (lf 52232775721031) (lf 52232775721031)) (node (lf 115457101795695841518534718) (lf 1153049060572987452) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 499725) (lf 774706005648179230) (lf 499725) (lf 499725)) (node (lf 1531963) (lf 1026933971449806926) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 7010438366023221690382) (lf 53332690018385) (lf 53332690018385)) (lf 3440955)) (node (node (lf 10846892702916925472774) (lf 86869741010974) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 35738356260913) (lf 140752723214348) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941731) (lf 1153029266679037972) (lf 1941731) (lf 1941731)) (lf 3219847))) (node (node (node (lf 1646745) (lf 98962489376773) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 837768491032854580) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 140752723509296) (lf 122609573945543) (lf 122609573945543)) (node (lf 16712130791) (lf 1153049059096592422) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 113258624155726) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 113256140750912) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 7969669056758351577100) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059064) (lf 1153043563685855302) (lf 17249059064) (lf 17249059064))) (node (node (lf 34636696838159) (lf 810734802667208734) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 117656066457686) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 1153018271159943182) (lf 128108474179749) (lf 128108474179749)) (lf 3391821)) (node (node (lf 7046766629) (lf 837764097012875308) (lf 7046766629) (lf 7046766629)) (node (lf 55530505183301) (lf 1044959917650018318) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693645) (lf 7674638250666331865110) (lf 7315693645) (lf 7315693645)) (lf 774706006252159006)))) (node (node (node (node (lf 1597573) (lf 86870344990750) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 837765192497971246) (lf 12550774955) (lf 12550774955)) (node (lf 8486466157489704943750) (lf 1022420479572934678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114718415) (lf 7969786158045244817434) (lf 17114718415) (lf 17114718415))) (node (node (lf 94567664820356) (lf 1116994971095728186) (lf 94567664820356) (lf 94567664820356)) (node (lf 62125695688749) (lf 1035926877187604532) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 140750105829436) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775325369) (lf 1153040263674527792) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 466969) (lf 136348502524000) (lf 466969) (lf 466969)) (node (lf 12819259559) (lf 1117018059967332416) (lf 12819259559) (lf 12819259559)) (node (lf 1827019) (lf 1153018271025725452) (lf 1827019) (lf 1827019)) (lf 3211543)) (node (node (lf 794655) (lf 1116979577060163614) (lf 794655) (lf 794655)) (node (lf 103916332548268) (lf 1035953266943115364) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076870067985174806694) (lf 6789077440436839301140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))) (node (node (node (lf 1155205) (lf 94566926254124) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 927837185985052718) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399365) (lf 1022408385884373028) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 6789194542823244169252) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 7516717063) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409680) (lf 102262903406650) (lf 97318457409680) (lf 97318457409680)) (node (lf 16443449541) (lf 1022435876628267088) (lf 16443449541) (lf 16443449541)) (node (lf 1040507) (lf 1153029269363392572) (lf 1040507) (lf 1040507))) (node (node (lf 12550660251) (lf 126452763590758) (lf 12550660251) (lf 12550660251)) (node (lf 11511308769138242387992) (lf 1144027563506122828) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 105785658228184424395685918) (lf 1153035863212032012) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 1035914782559698974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819325103) (lf 1022407284762116108) (lf 12819325103) (lf 12819325103)) (node (lf 9150634525732254580904) (lf 8560117993903508357140) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457393))) (node (node (node (lf 1187975) (lf 1026916381478387758) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 95665833902126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531337228) (lf 936839988602601510) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712114357) (lf 1153035864822644772) (lf 16712114357) (lf 16712114357))) (node (node (lf 1204243) (lf 8926396492) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 102262903799866) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 5682263784414951669772) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358887615) (lf 8191327250706466537534) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595983) (lf 7600842271570151194654) (lf 2080595983) (lf 2080595983)) (node (lf 94905178124558541550600218) (lf 113258019946574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457315920) (lf 6936669404126758780942) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425)) (node (node (lf 11745419427) (lf 783720897457799212) (lf 11745419427) (lf 11745419427)) (node (lf 4362592305) (lf 1022407284896333838) (lf 4362592305) (lf 4362592305)) (node (lf 1958091) (lf 1153035863748902932) (lf 1958091) (lf 1958091)) (lf 3441021))) (node (node (node (lf 1006739467) (lf 1026919680013271092) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 927840484519837748) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609573945487) (lf 1022425979412856888) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114783959) (lf 8560118009296671146032) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 117654187327493) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 113258019799104) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270018969750) (lf 6936669403027247153164) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3547567) (lf 1153043564893814872) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 837756400431480862) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064504365) (lf 1035953265466703968) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003056068993060733092) (lf 7674692289463813898254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457359)) (node (node (lf 11342766245) (lf 1026915279751872556) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1022407285298987028) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 7674692293861860409366) (lf 7315497005) (lf 7315497005)) (lf 837756401035460638)))) (node (node (node (node (lf 1597575) (lf 86870479306782) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 837765195719196718) (lf 11745452171) (lf 11745452171)) (node (lf 5973286983) (lf 1022435872735952918) (lf 5973286983) (lf 5973286983)) (node (lf 62129454063665) (lf 7674692296060883664922) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370651179753903570950) (lf 113258757996608) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695672337) (lf 1144013269855109172) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 140752723623998) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905641238713) (lf 7674692312553558081592) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393367) (lf 139646903238752) (lf 12416393367) (lf 12416393367)) (node (lf 16577454247) (lf 1117019159478976576) (lf 16577454247) (lf 16577454247)) (node (lf 1826911) (lf 1153022669072302092) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 794649) (lf 8486430102297896402974) (lf 794649) (lf 794649)) (node (lf 12685050028) (lf 1117018060235931748) (lf 12685050028) (lf 12685050028)) (node (lf 66528037642343) (lf 6936669407425293664276) (lf 66528037642343) (lf 66528037642343)) (lf 3457381))) (node (node (node (lf 122887) (lf 94566926483500) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 1144009971320061998) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 1022421580024102948) (lf 15638143177) (lf 15638143177)) (node (lf 2023603) (lf 8560081973902582349860) (lf 2023603) (lf 2023603))) (node (node (lf 139277) (lf 136347495432199) (lf 139277) (lf 139277)) (node (lf 3959857203) (lf 102262098198586) (lf 3959857203) (lf 3959857203)) (node (lf 1613973) (lf 140752723771472) (lf 1613973) (lf 1613973)) (node (lf 1711436586065756220) (lf 7969930291925018607676) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 221205) (lf 139646903238768) (lf 221205) (lf 221205)) (node (lf 12416622761) (lf 136347495694412) (lf 12416622761) (lf 12416622761)) (node (lf 17114587343) (lf 5682263785514463297550) (lf 17114587343) (lf 17114587343)) (lf 3309873)) (node (node (lf 99517413531813) (lf 1144001175227203614) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 1022420478901846028) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 7674692292762348781588) (lf 893027) (lf 893027)) (lf 3424627))) (node (node (node (lf 1187973) (lf 95666438111278) (lf 1187973) (lf 1187973)) (node (lf 1433647) (lf 9150611976940543574062) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 1022420481317765168) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 1153018272770555942) (lf 2023543) (lf 2023543))) (node (node (lf 5570224147) (lf 963883578881130574) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025198314593337364) (lf 113254932774976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 7010429357724455305228) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153061708850118846) (lf 8191246189211708604484) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228112407) (lf 8486285987109820284958) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559963) (lf 9150621001731984375886) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892579) (lf 1153006176531857422) (lf 1892579) (lf 1892579)) (lf 3195205)) (node (node (lf 8486285992611741450374) (lf 9150368781461153497132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4362543153) (lf 1022420479036063758) (lf 4362543153) (lf 4362543153)) (node (lf 1663147) (lf 6493947550754970746902) (lf 1663147) (lf 1663147)) (lf 3359103))) (node (node (node (lf 11476770955) (lf 1116991672560844852) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 98963563216948) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609439662223) (lf 1022439173552586808) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023639) (lf 8191201142220318539824) (lf 2023639) (lf 2023639))) (node (node (lf 10256777031044749778950) (lf 1026938371710943318) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 9002839869819446395028) (lf 117655261069376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 1153006176397639692) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 122608365592731) (lf 963857187447767070) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860077) (lf 1144039658134208608) (lf 68723570860077) (lf 68723570860077)) (node (lf 108203214782563847118798918) (lf 8191210130727875624974) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673)) (node (node (lf 11879653541) (lf 94564443062316) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 1022420479438716948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 1153025968278323222) (lf 7584211047) (lf 7584211047)) (lf 86870478913566))))))
set_option maxRecDepth 524288 in
private def p25276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15742b945778aba15da2cac55f0b29164e2af85928b23157c2c841c5807607120e4c03b0391072e01d81ca87eb00f41fa4f158d6a3c522bac55d0ae915e62ae85789f0b012c7c2477b818e10743bd4a6781560214506c0870bc1278650689e114660a5c4fd49e185320a744f04a0d964e299c14a8a0ca05b104c2b08642a0573b142aa8ec8a05317742ed808b1ef93f8e7f18326a04f3a8c1ef8e80a04b181c2c05023808e012c14550218ac617740e482569fbf19547ef4345868e0d125a5d0210a4e148c5a5502196ae14b45b7501f9c3240760a08d16a03736e409f8e1a8d6719c432a850d0d591ac635886370d650d161a28072a0332c841fd8b028fd71fac4c58197161d1fae0ca81a313791d4e3a9875b0fd51be635a86f88fa708441d890188f271e4c3e950198c1a1f7e35a87dea02f19342f686bd8d6a1af280ac21704ad3e461d68f908e6f1ee439b50138fe2066c429501187f632c2807c19b10e11afe35a86be9e1708447854f59846a17823efc6bd1eb21f7a3bbc7b90eed33de09f814b19ed1d2e32a86aa8df31be43a54f918d6a3e4435e500d8ce60b24805c6550c851fae3f58f8ea01340241648398a00b195c80250098ce6190a182c3050c85401e40e819b1231401601c803b05820d0c17f500383c6316a800c05f00c60ac23abcf250ead3ff601c803d098a13ec2ab47a39ffa230a3bac7a30f961dd27ffc2c9064d3ff60d189189ff71434278479f8f721e7a7fcc6070afd1bfe3e186ff00a91dee251877b00a93fde4a983b112e13f7602a8fdd03693fd63ce87cb0fad3fce08f807284f309e40ef4ff189ba13940c84fef8f021c563e687149fdb0e3c4f5837b13c90e3e1bf838f14dd3f967f287188e231f3c3884f53822e3d4a7f5c0d901f53fa6024804b065d27a61c1838713d13f9e32887bf8f961efc31a47858f861e12383c7cd0e0d3f963e187229fc706141954fe18092012c1954fdf8a261ab27eec7290df93f6e284870180aa1c043c34fd985e20e623bdc77b0dfd3f5e3c2877b8f861dea49ac933126a01ca7eac0cd00e53f4e09380729fa3143427a4fcf865e0c9c073811f020d3e2630c8f889f9b19d430886de8f333b9c2b38e568ef31e643bc4fcb8eb61d4a3d2c7b90f491f7e3ef874b0d931adc364862f06a53f2679287d09f8f188c14982889f8b17347e1c3c71df91e4e3ea87929f83199c30386c69f7f032c0564fbd87f615fa7adc3bd043a3d6a7ddc21705920daa7dcc70100a93ede39187458f861d12540ca8103462a6a7dac1371f3d3ece10185b88e931e3c3a44fb18b1616da3d6c6010d8d172e3d685ca9f5f19dc36e4fad8bbe14727d5c36d05a30b3c1688f839f061472379c6f30fa53ea624986248df31be43e886bc9f4f18fc1b64fa581521222366c6b70d993e8e2068efe8f2f182c36646f58dea1e5a7a8c0551ea20cf27cdcf9b1f430ee42ef8f5a9ef70ee47bd45c9859217220a4c1491a613e7e16483b906cd3e2e2fa8f8b0d8d0ade33f84f885670adc03482b29f3b0eec77e4f9b826e14727ccc1371ef13e5e33f8105065d3e56223844300553e4e35b86bb1f233d9c7c7c6b70cce181c36445838ab6160a7c6c55f0c26103433d85969f173d9c3604f89877e1b7a7c3c3c50dbd3e162af856303bd1ea637c87a90b951b0e36185cb0fa21f843d44f8388963e0a044c08902723e0e224802a9f0309e415c4f7f9eca1f927bec5610ac600aa7bdc2c906d93de629e851c9eef19a429686c68ee31ee43b84f758c463dce3e987d50f653dc678087b09edf18047b6c6b70d913dae6e5814b1a653cee2ae85f91e753da633f810506513d9e7ac87de9eb70b247ad4f658f961e8a3d5c7ab0b953d8e06782b88b930ee41b2446b8b861724312826508d53d8633f853d1ebf041427c46c78d6e1b1a7aec12706993d6e09b836c9eb31f843e847398f721ce27abc0b30162008403381069eab0f4c19a4f53867601547a8c7470e031ebc3804587859a190a13ec04b0b0e09f40ef4303807607dc0d481c885f30be431d8302812300dc12280909e9f03943214f4d85860d927a5c67f020d3d2616083289e8f00e416082cd01ed3bfe33e8efe9e8b18fc2784f4389be190a7a0c1a9038d3cfe32e82fc9e7b07e40fb82549e77085c2f04f39809607ec0394f3781c603da79ac0e3024603da274c4e90c853cce026843500e53cc612282ba9e5f157c33a86429e5b092c3b24f2b86be04f23b2c03701211ca63e787288e9f1f343b245c7887a01ca2dfc5bf0d861f4437c874b0f7a0d4c2e386348b7f16fc2e1863506a61efc3e5874e9e53186c2464f27826204d40154f258fc21d2a791c1a3163912ae3c88556894b129403584aa9e43124422084549e3f041427a4f1d85860c022b8c55d0ae11d6633f86428def1bdc3ac47919e021e4278dc2c90c853c6636085c306a53c5e29c8f029e2b193c2fa838f0d793c4e16483649e1b1adc789474d8d6e3c3437c87d11e0e1d3437987e31e271b2c36686270b7a1af2783c3550c563c1a788c7e31e1f1f543a64f0d8d6e1d2c3ef83550c5e1b2a785c2bf06a53c26164821d06c93c1e1ab85c30d793c1621c85b89e07111428e47ab8faa1eaa346c64b06661a32780c7e10fbd3bfe2af861503ba165a1f4c3e9082d3bf633c86e48b67148422083fb08cd16c62d880710b65) (q (ReplayFast.packedGroup 6 0x44fe351834ca25b10fc896476d8cb615e2245c76d0e3d1216242848a8e7f184437242a78e061cfc1534ef78aaa3bda89ecf87057144ee2dc913980da145289bc679078e1b8289ac0d3095d44ce0338514a18701b4861400d81f200340e751318cf21b82897c43508293cae33c8f2aa25b1a9c2dc4f758bce3dd2895c5e70c9e0e1435e5129858243ea7afc67f1ebd449e33e861503ba164a196c1ed006601040868fb8864b0cb431f8324a24b082421f86a70b75448e08a80d909ae03f225bc4b70c85448623980ae8c6b1e9431a511f81d6190a88ec2c10c85446e0d581c8a23306ac32142f78406009c7a782f70ada072288bc56f0b750c5618a83090c85445618d8642a22719fc27a478d8e161e32888c07d0125443e3958726a21b0b34015510ba1d61c22884c07b019202b2364cf011e4a1b22883c6410c7a0caa882cf6d22073c441a95101888a150428e50ff83fe07227bacf750d7543f610081c6a1f719cc19350f982ba042c87680db0e121c6407d50f78f1e1a2a87acec70aa63afa879c62f06a543c606d80f8a1df048c178834ca1db01e404f50eb8e3203e20eac1e503a943a633e8596a1cf10a465d50e5834e074a871c21104e53c2e2178f0a9fdb1e3c3f241b5834e06d24f1c241038d0e3e7f6838f06ea0e144f150e185921d6286fc21706d143767b386c0a1b7065c86cc1951615430616490c0a1af19cc80550d59ece1afa869c61303b6165a868c7110e2d433e30985e0a19b032404b50cb85920ca2864c1ef1f713e9e1df821d1f4e3e22863c6470d7d42c616483bb216242ca862c2c907760d9a861c067057143061db90bf843a0db285ec60d14a542ee0ee832ea17317cc36050b781ce041a821c343208542d65618491157d42ce33c83bb0dbd42c62ec836ca15f1974852c6732149427e330909ea15b197432150ab8c2619ec20685908ca310fc2dd41b3836619442b450a986f61f02821c2c120853e1e33c86191f0d1efe33187bea14f0b2c0ef50a586861ab2851c5c30d7942861098258951f084c1464a8b95161244547473b86c2190a19ec73b0e8a0cf284fc6bb1ece1b2a84ec67b0c8541b6309906ca13717cc59e50998cda1b8284bc07b005542562fa86baa12719bc2cb50578c9e415a848c1c30ae5423e1118368a11b0e4432786be8e0b1c143e8508b8dfe1c22844c6472061421e2ef8258a10b01ac1fa50838da6190a840c409005541fe03384aea0fb04ac1aa507b85860bf2126c24d0bc141e60e190778bf215e283ac2c30c8541ce2f6864d0d7541c604280b2a0df085c7a6506d881a120a266c4cd0f7d1b7633a86110db941ae2fa83890d7941a62cc83f70b21419e27d8688a0cb3d9c35e506383560712830c3e7081d3f3e81884911f9e1f6a82fc6bd1f920d5282ec6110cea416e2cb859103fa16ea82cc1551bfd415e1c886bca0ab0cc417d5053810602aa828c6550a221ab2827c6f30f8d1b0e22086c2a09b08242da504b8c9216743455049824603da823c083016541167a780f685531c0c39f82a8a087195c17e50418cb215c281fc0831f7d40f604180aca077039c09e50398c3240de33686dca06b18647d750338c321b8a818c5f30d7516ce24885b2a04b08441c086bd1f920d5a810c0cd01613fe630b8fae9fd7137428a4fcf8dea155a361c6b504220e043614fbd82be354a7c5c2070b690aae381873f05553d5e27f86889eab081c2dc4f318cda3cae30b86dc9e33032c05844858bae1212785c3e708251dee022877a88d7183c2354f078d6a3e2a2dfc6b50b7d299e35a8f188fc3011c53347d58aba40823e7cfe91f9d1f3635a8f068cd719ac7de47cb83e23d522d9c6090b651f262ad9024871f0e241c747c3829a33da3e0c6b91e151ef60208fea8f73156c7fc4279809609e23dbc0491ead1ebe03e8f2a8f43033c79843578d720d5a2bfc55b0afd06de01981b6837300cc0dc41b5806606d21f8c03507e103f602080fc81f7010407d40ff808203fa07cc04101f103ce01880f2813b00fc04e409f807e027a050c03f0141074602181d083a7010c0e941cf8086073a0eac04303a90ffe02283fe8803011420043fd808a0ff2201c04508051b2e35b86ca8b03156c2c0476f8faa1dba3cdc7d50f351c163f087048efb1f843d047618f5e1d82398c7af0e611cf63d7873c8e171ebc38547698f5e1df23adc7af0ed11cbe3e1872e8e331f0c38c47438eb61d0a2e5c7b90b951e763dc87b68f1f1f2c3e447418f961d023c4c7cb0f391d563aa87888eff1d543bf476d8eaa1db239fc78f0e7d1cce3c787328ebf1f3c3af478b8f9a1e2a395c7cd0e5518d63e086348e0b1ef431a40558e0a0152381c70300a91bf637e80548df71bec02a47978d6e1e5a1a9c6b906a50d5635c835486b31ae41ac46bb8d6a1aea360c6b50d811b3e35b86ce8ad315642b4456b8ab215aa7dfc0471f7d3d2e0248f4a84fb07e413e4091819e02427bbc60b1eed3d060fb8f409e6b00e479a4f3780723cda817c07d1e59077e02581de882701342094417809a105a208c04d0821103e026840e882b013420a43e9809a0fa20e3c03b038d025601b8094812700dc04941ad8ac606b21f5c56107d503de01c80f6815f011c05740b3808e02ca2cbc55f0b2d041e02481068163011c05840ab808e02aa056c0470159025e01b80968ae7) (ReplayFast.packedGroup 6 0xbf40e44bffa3d22ffc16a8bf6a3d30b5c16c8c3ca3cf1d1c19c51e59916155464651e383de07a461b51e1806a00cc62051df8856109c6514fdd834e3f728eed1dd029a050c5fa51dd97fe04fc61451db817e03145e351d9a352466c21d84c4a3af032c13f82b898b7316c5df814b17fd316e0a68c5aa3ab006402b809297f317542ed848317f2302a8e9c2f31f61474665d85551985473e03d80ae98b7053c5d84c5198a231ac0f28c5a98a307cc0f48c5089bb10cc26e4cc1998232dc2a88cb8998315542a98cc097f730242aa8c0696bb1c6c07d477b88ba00c42af8b5d18a204443bd4bf98abe30346038bfb17f2187c6018b5d88ba15f45ae51cd827e30aa8e5c13f185d2fce60184d717e5472603480670699471e03780710699471607d8fef0a09470e2cd8b1e954b2a8c2ce8aa4a34304748d04fb18aba158c7d851c18aba47042ce859f16f147062ae855f16ee169c5c051b58d0246d28dfc10b01f51d863b0871aa37b01140208c1aa377024c01080f6a373065c0d18986a36f18f4320855f0ac6077c1e28328a36b15742af85b0a3671b643774d898aba157c8268f8b1b1113762af856109ba104a8d8ccc50aaa32fa8d7c43707e946b62cd8cca9fc318f43208fe09ac700e46b151ab8c7a19042af856306520cac1e181dea35310dc8cd51a38fc63c3c1aa475387621d4c3e0519f8f0e14228cdc0d1095d466637f919aa22b0344253509183be0caa808c52d1335364609a8d90921f14cc5a448818c7a17542ed855f0092011c026890f09f2123447e888111c93ec610081c89b2304c47be4d8999060f7c6374d6b9962330426b8c209ac7038c03e8f7c925f15742af806f00da16d2440c52d202121e6586819513751f2e30b854b1df91c0e30086611ed91c0632d90908b1f10d47d8431b80820c6c6a9458b8e021412277c7030e921f2a261c5cd0ba60a3218dc0431ad62fc40228d8b0636163c88a80451b16010c6b5831b0b1636542c7919917e218ec32c8311060635cc6b184c31b2212dc25d8d89233e352218dd199008635ac0228d8b00922fc4191831b062235cc43c84e509de1acc6c88659060622046b184c31b2921e66b980431ad601146c58f0b1b1224bc32a86590606358c4408d950986159c6c888790976468a440c1fd110124be0228d8b1e1635cc0218d6b205a01c4219843520a2364449791a78606465c8d2c5f90ae124be6ca8d891ac615dc4974881886a16da261c6590caa24bc3438d891102130c8d1c2d91a91468607080f6a33319740218d6b17e246627d8c1fd1f6124be3438567125d467e16c856710f14676222848889df13bc321519b8e4606928ccc3232229465e0d481c4a32b033c3b25193859219f41945191859e08841b2518f8af2080c2b84a378936125451b518d8276423a8c5c1251e6d39266948e49045639fa8c4c6910d36190a8c3d1870a66149c4ad518792ae14ac52041938092011c0c95185826e0b4450c51839f5a0daa50cc1371f5a0db23e2ca190f89460628686a8a2ff0b0c856517da0ca1b1a335c55b0cd545ee35d904f0d1145e62bf868907ee13ec27851778c2e3bf28bac77d0fa145ce3ec879d0c4145c67be90e0a2df103433d84f0a2db19cc78d516b8bf209628b4c5990c41459e7cc81370bbe0db28b2c5a70d11458e32a90e0a2c33c047e0515f826e440217dc65d05f51a5e34b8568a2bb07fc158515b8cba43823dac68b0f1e1ed28acc5eb053a188a8abc3fb1eee14b43f3877708cd43de29f84a48eaf1d5c1f050a58cf2447282ac6010bd2126c3104f498b320a4c3114a1188920fd234ac6951422405c1c58a2894971f9c3f2879f0f1e15a434581af20a928465088a2b07160e0450b4a2b8bce1b02508c5e714220dbc3604a118bce1b0435d908d07160e4c3228627141e275c2f38601042e3d341d08f6d0fce1e7450885990c460a4c5158a13838617e412a4a119422070c5154a11a28628aa34ac5e70d2a1b0435d838b0c8e28c23e3d0f70fc91e6e2d385690d161a5e3cd87c68d2b1a5c81885e70d82193c32686450fd20e2c50b838b141e0e4c1c5836f058628ac4eb855d038617e480582fb0d2a15ca3f4c3810d811a5e2f386970d76193c50847918f3a188a34bc6550d2e1b1437690a48d2f1a5c28684fb0fd21e445094a3b8aba402a50dc67306863d2250ccf010d8d284e50c83a71445276e327837b0d791e462f390310d82189c50d86010f211fa634b850d09f6179c4ec87e913b61b023f4c6011426284433485230f231fa43c886c693b70b0c1d0836f1e9a177486b49d98bce415a3f4c49b0aad1a5e4ec86550a1a13ec2f38601096212d436086bb06de189c326864f1eda1f9c3f4879d0dea0e4c34b849b0c42155c2cc85231496284c4ed81c30aed1a5e51d8a110aba0b0c321869705f9276632a850d09f6179c30086c10d76189c326864f1eda1fa437a84b113b2126c2ab8a1b8a460e0450d49d993b228ec83c8a1093b327641bf8a18a12317e48484f719ee21882791cf23170145561e38106a2a7129425780cd0919454634e86930c85453e13781cea29b03a4321514b80f603240494f4b823a03dc32e8f4b1e8e190a8a4c6150511451e09084e5020d451606c80f2a12716d484985ba83a315f40e851438bf215ca395c7150e5603e40e7815304be02aa8a0c43d095d))) (q (q (ReplayFast.packedGroup 6 0x253e1c3894e9f5b08741b44bab9f5a0b441b54ba38c2e3e725cdcbab173616745d14ba78b4e2e9a85fc3bb06da17647ce43bf877e42fa3cdc5e50f354bd60a6814f19cd3a7603f809299b705340a78cda9ce73a741ee8e72a5e7482403e825aa5e3033c04b52ef8c0a188a784c3b71e11384e68681411c254bb6026840b00554bae2eb851c8efb1df43d852e985120a1c30d903ca5cf0484083514983ba452285dc67d21752e662cf8b98a5cb09648a58a8ea5c701240238190a5c3034c15d4fbf85123efc148518fa31e16e42b845738ae63c142bc52df81960aea7d5cfad1f553e9630d8fa4a5bb08741de836ca5b701f404a52d98f521ec22b4c79f0f3a15a41148622a5af047c08352d58c2a0a247a48592a5a7166431152d1843a3d328c1c13723054b3e0708106a59b169c88552cb8436075c0d652c9a02e1f447928f010c9a17b482f83570c5e17147b652c78bda19342b44f83858e3e0a885c605221506ee0dd81aca58b1f1c38152c3841216ea960d0b30bb24aea7e3c615224e07742cc8fc6a56f1f442e292b6a57f3bfc8938435081d1ed63da8622a0cb41947b6529393b63f24854507d857e0de483e522982c648a219cc10d067147a62e791e8800b0114002502d809a40b2947c5e72525442e2f3928e82d305a48854761883e1d8293fc66124fd481e2e792069e9703847a551578c16455a896c209225944ee21f913aa56710dc25347d58b9e1f52950c42d254149ae05e926aa45702f49155197817a465a1ffc42707fd48660879218836b078c0da41d183d20742825c6632095492606792b2a04311dc81042e584020b92916c11d2491445e1019116a42710e491651f98b9e47e2894c17d242519ae1a191288c13182433550d38cfa434a4f1c1ff13c51f2633387c88f7b04243de47b98cce1ee213cc1f904f11e8610287a084ef032c13b431b807e0c6a8e7c0c9239d1f2e1e387ca8e7f19d439f50798cb641e2830c42f20c13d0601d8f40a57b186c05482908eaf0dc414c8756a5770eec7895297858e4a5a6d9c14b1b651d5e1d18757243d4ae67e587dd0d7d4ade7928352a56b19e436f45bd8b7a170c8824fd3840a3f4a959c1ff04820aea958c0d1012d4abe32c857688df10c42378414a55b186c82952ab82ea40f2954c07100d60ae2810c18320414a9e0f48567034e06da506c0cb015e09dc50652a5819a11dc0be903ca547046c37f52a182361a1c2845283819e4a0a94fc0cb20a54a760689110a0bb41742d8529b82ae335a94cc5cd0bb2095239ec73d0e49171e10385c6a52f0b1401552958a3a04e4015504f870a0ccc80b904f20954a4e14e906b25233dcc312528f8532188a946c5610abe18f4278928b88621042914c0b90e461c240d283ab0141442e91480db221544ce3838715013e001c07c428f80d644ca143c28f0bb20a1a139c60504e54a262ad85ff0f514a1e2d691268ad71f643cf856aa50b18dc31f82fca50701f43b252818bce276a93fc64722f92d2e5a58b92a4fb3c047bb527b89d6041a93ccfb90f0e141a93bc63709890ce619c925501f149d616680eca4e7103c91a8412a4e3069c0e7526f806a108c7dc526d886601ca935c07924551a66068809284bb1a64347914c84a7094c2e9825ca4d311cc2565267898e03f2891c48b08011d861f291230ec20fc2911d22307e149968df8fe50349498e21a8412a4c310fc28a525f838a46940e4525d8cee1514910525b841201ca92cc5671369495e08681f5067703e419d92558e921c72929c07724a302dc04f524fa29a041a926c3190642190a925c433081d49260708181020d0c161878304a48f12ec18a48239046208403946e38c2e1b8a922c2090699490e21d8514a483004c00d8072a47f004400c8072a45f05e4917523d81ee19547a7523b8ce219bc20942e585ca072291cc2090b6d48de0b091bea46b184c2c9523385e24122918c2f11e6901fe03f80810bc148be2708478a45b15bc1fa519788c2059404f41f783ee465a915c45f013d48a60b490ec87ff0f942be83fea44f05ec8294479824242da236c46d08f21782912c43b095d488e3af8766a443185c372521f86e20e8c3e0521d8c8e1af27fcc5451ff1486e0bc90b6a433135c07d51178872445a2b6c56d0605485e09084e1020d485639981d2a19300cc0878041085a43220dcc1e3034e06e2909c47f20794846286920f8caa1312002c75b1f7200141fe51998186466213bc08504ee02ba906c69b0699171e06985c6a41700d42128fb899af01e404e47c38f86335c0a18cdc9a37346c1ed83d51a41346e68c83d11a3547b68f6814f02862ed2904c25504b6033c04952078bba15742b191f9012601a406781c904a9481626b8c229e7b3cf413c8328a403480462f83df18e50cde08b8336a4072c1c2cd8b08a4030f6c1ee8c5ca3ff020c7be50f9817243e28fecc310aaa30ba8fcc5dd23f12ffe5ff8c3b18e60b6c5fe477b8baa176c2418c5118ba320463d8c7718fe187c2a9877aa3f702e45f451f984b643fc12c51f786863ec28fac63907da13128f9c10901b203e28f8c55d0abe2c5c58a91e38b3e2c4a8efd1df1952108c65d5003a3c6400c62641b585b606d28f7c0c900f602aa8f6cc2902822efa8f5c03b006e096a8f4c5dd0c8215742b1863904b209546b191e8a1ff15742b190fea3d3) (ReplayFast.packedGroup 6 0x4e7e35c939ea2f3198c8bc541d8b320fdc2c84dbd8c2610349dc81750919348e6de8d22a83716743dc506586ea0e9c83243d38c0219843ec87d70fa21e743c78f010c461a2c1e98702a72b18349ca5419880e120a7dbcfb706693fb633093991fda4592a0bcf670d99434e1d78356a0db10349dc906d21a6040c7ca50f38d9a1b2c2e290f2a82b150c7f45413a2221472a08c38102564194317905ea81f166c4e452c9874e4b22a06c5b11df5502e30086cca813166c30453eda7da40c2840c61303b6122424180a52101428e78786f321460d5aa03d34b0a864baa989c375263a3f2490e45818fae1e3c3ec87a50cc6191431d86370b024c4c3455405826e4be2a01c435040616ea193c63b0c6e0c9a8bdc6630bce167c8bd51758bce4c948ba86baa8033ee43a383348f8f19843e39398973f167c2cd8b9ea7ff195435653fda732126c25553fb8c2e120a9fcc08320754fde30085310cd21b1a9fac48327e710cc20953f1810604f29f7c6710d5d4fb67b993448f2f0eb42998796a4b710f492d53eb9b26057470653e9888a4f229f3c52327cb19a43d653e38ce61aba3c9c4950bce155c3c986baa7c3150c1e386790dc12b3633086c695632b340d18ab0a7bf086c98b53dd878606429edc66d0dc93f760f18fdc801b1c64397800ca7b301dc04e53d7848a4a0a752c3d71d494f5606782baa7a7008403380f69feb4b1c7fa9072a7a31e743a8539d9e92000c2c553978aba4e5a9a7c3c127394c0e1c393028cb7157432d45838cce160a990c677269d04be2ee812e968b179c5a245f18a824c820d9c5f103650b960d582e49497192452553cfa572032c0c844a78876129a2c8c6750b214f361d093689547167c2ce8aa2a797169c9e353c981523ca29e3c603092a18829e2c5ff0c413ea62f48fa8a77319ec9dc53c387ce0fd28d2c65923494f0624d85e90c494cd630086209e93043c8e244538c424cd42294a138e023d24509532f8be64cba8b2c64922c92cce24a849b16652a1e24d8a86a77f186c54753bd89fe155a9ddc59f0c114ee620684f88487084c14542338466090c2f0516b842e45aa9dbc21705614ed62de9064a76704ac82f509d8abe42729d8c53f1e054ebe37c8352a75b4bb42cb53ab8bce1aea382c5590e0a41ca9d4c40707d54e9e300860b16a54e960248047031141a6220862120d2119a9d1cf671eed076610d81d8a74310f4253539f84224e32980c44126014e762a19184a737167c2bf53998cc21eb2788cf110e054e5e2af85b119954cee33e933aa72b0ed47b65393827e3762882c3b10c1a084488251a382560ecc8d18f6ca7230a5c31145eb8bd617a44ff538f857e2a7a6bac1651ae94e3630784410f514e2e2ec8258a713183493f5387a21a4e16224851ca70714c452453818c1614cc36345838c0e160a9bfc21106b12dde2d38b7689df07c427747c186f61f029bec2bf0e0a276a9bdc5e50b954de61d79292a6df2d045ab849317152a269b78a88a6ef19fc082853d09e94dd629d930aa21b0b2c88653739d923b3c3438ea2a6e30334913536f9532124c54642e985d2190a370c6f10dc14db629d851ca6d700ec01c8300a6d314fc91052cf823a4b3a9b3c3ab20213dee04a92db04463dea9b2c387071628229b1c0a9050d4d864ee935f940a0a54529535d87160dcc569535b87160e0c54e5359826e4b7299fd337026e4cfa808c60d1ed9382670481551c59243e48785312021243e48789a8a6af18042f39064943b0eac50e53558c0249fa95cc191031a020c05747c1a5721f029a9c1651af5435630683ab071643547b65351874e0e8c52c534f8a921b829a6c7c114ad4ad61e392b4a67b4cf41b64a198a860f0450c534b8a863f0a9a4c3c70a923bf24eec29d053227722a5c3c90a9648822c8c6110b214bbe14c92ee8f7f19dc30c87bea68f1e743ca534585324d123dfc5490f7d4d163028624a0d700f401d85789fd318643dfc3c90dc9075e1d1896681133efc0eb8088846317d48358295041a08c43ec4743820603b22adc55b0f7d04ce3a187dc825f18f416483b91ef604cc7f4812f1ef94c0e106829526054d0e7c193418bb6190a99fcf9f267b085c1cf4f83858a3e0a99dc6130b214ce694b8642a5ab166499c41d983b24b5232bc6730cae0d0c357436986da0da4161839ea6730cc43575337826e3dea99ac59907da15c2999c21d077a0da2998c66f0b214cbe22085caa65b17cc30786c2a11743b408b908aa65716648935329809601342cb53278bbe095a2bac57510ad1cc60e787310e35438e14c8605263a055c87152f78bfe4bda32dc65b20e942fe09b90bea64b17fc2cf86630b0115d62fc8574a647167c331868aa17f0b2485f52bb842e4aea845c42b21154b2e16592caa64311147d2531f878642ea98ec3a304220d5a98dc10503154c660e68580a62f186c22285e09f2f0e847cb432783ba0c9a6dec14b1b7908c639b8230a62b0e8c73d5313839a0cc419341bb858a06ea988c6110cea164a0ddc21503754c3e2e885df04b54c3601d803704a54c2e30c83c51df94c26012802902792d162f485e516894c1e0ba8324a60b0dbc7845303811e17dc11853018bee172a97fd2fb1bf24bf60b28d4ca5f705840ae8d7892df0e0c4b752f9842e0b0c1ca836aa0df0e548374fa98c063ea297bc59f0c45)) (q (ReplayFast.packedGroup 6 0xd0c34086a70b322e847768b7f12422e1c54f85e50bfe33146278cb503622e4c89587d90f3a188c151811907ae49e464f84d7061a3092607cba11dda15742af81a316fe46b45c34ba197323bb45d08ccb162215742af85b1209a1a9c21e91b0973318f42ae855f0c722e642d886ed0d5a10fc2da82031b12190431c84b505fe2a146278c8305b2303a808c1fd1f093f562ae855f1f4301ac03485b49f33157c2b0941e97531bb43564ba18aba157c58d859b16452e6677686ed0c7a157c31c86ab19962e642d3859b17512e662ae855f17322e82637c61f18dd3e5e2ae8563047e07fc0e34eef863a0a32776cb2903462e326decbc3028230aa68ec0e723fd342621f85b4974b15745d24bad887a16da5d2c65921c12e7621d8fd49703191c86a4b639d2a395c1158d3686cf4cf41b34ad7979e052c6074acd873e3c22561c295053a216a3acd10d0eb11dd62d987750c112afe2f986470b3e45cc8184aa79b1e27362328eec938f191c8bd48959de63bbc22f8d928f6b19dc4e147918882455a0a2cd371c5605146eb46758c162b321e9c6110cea4ca21e6cfa514aa4f22170c6470bce180433082e107a60f341e787b487a70b8432385e70c02198438192c50fce0f643c842e18bce191c1e9921c82670e44846813305c1160e6848d2f06163472202c3890bea0eac86e9010832710142c18193112a2eb24a0cfa11f31225644a813722022e2c2938b62912b273c2958b8a8327160c2028193112a25024e1c049009a13e24b6c8eb11d200aa44ac8950a3e2a9c40c88171372149c4d08f17027204ec7be896d138e45bc25990e092db2a9c40c88951372149c4d08f170276205c09c8f7d0c0e0b24870867f12da1f447808f8f0742270c86b89cc938716042ce865913852a9e44a851f0a5614cc5a98f17122604ec48881391efa456c54c8391088a2cf42f98aa7170241b4309840d22de10ec8a94aa79532193c7c88b0a928310142c18193112a25044d6852b16d925062918531137122565948aa70cba274444a8b75127e25045c6852916ca3c5c09c813b22e12a9e4e8889516ea147c5a3893f12822a9c3278b8d206214a43eb8b650f1e3c5c09c813b1efa0b2486b90e1164a12cc32c833322de2e748258ba4912b14945c641938b06101428f815303260ee485141938b0604dc28f88950326461455f89030592459a55fc51f026e064c8c28523122122561dc8583880a147c56c8893112a2b5c56785230a56149c56389751586111478b81351b7a2ac48698abf0fb21f443d28f011f1e3d841fb84070b0644340e68f96957f1b042f98abea1a72b5c81dc38b1565101686983c721a6147c8a48975159e14942948ac715863c5c30b8ff90cee10148ce8083207649b2202d1b9080a12bc78b91b9080a185c8b08ff90cee01a4881926d89ea451e28686f0a207039c8a3830d06321bc488186550aba16d435751b9888a185c78b8483091a4c2c9b85161a772103418e90e8a2930eec86951038da6402c37850d3a1a643668dc90d892db41cc84689c30cb625b286cd0d91371434e28f90d3159e19e49108ac30a422b1c370850d26ed434e09b8a190c7e508a851cad913a2250449f9184a11f01349364b25964a35fe0d188789723065c43c4b8f8c224d2a5c4c11f24351b2630686c88e9b0ecc095874c97071f8c31590a296f745843e8474d87021d325aac14b1a412cfe0559053211d2b460ab8d7e90f321e45c74a558862104a4ddc2bf0c9e4eba43cc20b10f229543788f8690f321e4568838116f62cfc36087d104161ae41088b9113761f2c9a58b550c2211045c1928917112e465bd887915a20e0409585c11f961f743604b7b8be62cfa586c65d0bb6112c99c4a9ba6821472503c65d0a7619dc9a1936c8fbf15649bd46f98a8a4c2a319c3c7264118c606582b88c5b1be41ac45bf8c6218a431686330b7d170610890d288af03448a0445188ae170422847d3a43e4f4497745b78abe15742db420b97122e4443c8ad10bce18041058a07041e0dfc58683a70d931f7c364862b22051b267b686270fbd082e5c885e710f22b441058a9b25020dec32787d90fa21f4c3ce8f0114aa084c58686010bce21e495b8ad084172e4430085e710f22b449a787d90fa21e747808f2516f61c04586859906ea0e9c97786231eda3e3c3648a55052618bc5c1820b22920d541e1812b13752dee2f38b91269e1f4478087d90f3a180443c8ad116f619341c087d314aa084c58692b7874e3e3ca0892b717054d3e43c87e915a14ade7e383c3137541f61d2907c922f179c35e4915859e08841b64879a86621e41dc8a55122a4adc5038b0d052a4d3c3758e85269e50ac71392b706d2050411191951a65245648b891510f150d66fd815d1af54d3e9a78a5528670b249ac8878a69f2c341d489bb07562e4448b8915922a4d3a852c65d214950c631486bca85f19a48be50578be6415a99bc217266d4ade10b92b7266e26eaa16cf011edd50ae09b8878a76b01f401552b7832a2c322dec3a70b7a4ed495b86bca8530634041819095bb0dcc1c58adc8b2f197401d803905fd164e2cb94030b25509e32e8fc30baa4292768c5531da137ce2d3859d163935ce6b9815d1be53f760218fdca84b068c4bf5423a5d61b92a06c6dd281950861dd86e0a7670e049d94f578cca3d5aa0fc4350821) (ReplayFast.packedGroup 6 0x34747be8be300ea465a0e9cca50232329c0e980ff18310ac66518ca7018230042a782668553036c93c80fa8227030460081130232099a089cca71946044c615815b018a030460081a50e461e14153c1fb04cf12d465241fb9946329c0608c010852141493c80a501c23062052cca70182300401c85d50bb6157c2b084c724f2133c60c8ca100924b3c20b80a51ef9044e06280c11802157425a8ca5023210a40e981a50e461d143c281fb05a6044c63a91ff23a631048f086ff0a1214140f181ef0d02133c6298ca90b1e32820fdc0c11802468460c92790a09074e0608c01007205840b28c1917c6012468e411382320cd40fa8ca9236a0cda060c0c118ea044c15381fb18c2052c5e18267239a0f7c061929d1946074c6538553055232640b38fb70349074e15391cd02962f0c94e81fb18c2030c0608c7504ce044c1588ca5245e306406c81d301e50ac6077863909f61312154c14d190a07ec63080c3018231d41ef91cd02962f0c08982a90f5e146406b80e7194e30640b0927924c90aa60fd8c610186030463a83df239a044c0a9817702fe069460c8ca70e42036493c8715246d07ee0fd91cd029a4f5c64242a7818231d407781f103da318417e8c4084cf030463a855d0ac60b4c16c82d71882321412581ca83a703640208ca3018231d408980310abe158438787130e2a3ee420c841d1942499c20941cf8ac6158401b93b482df07e413d8f84828f044c0f682d9066903068e680c102964a745e140fd84fe489a060c0fd0e5203bc01886410ac6158465181d302de314c02180c1028e31840f2811104ce32640e7825f04d22f8c02382a7055200dc064807b0056440c05542a99b7a0a9e0a38c6102de314c018804301fa1ca406081e50222328c0e982671932073c1348be304be489c06481fa839f328c0e781d30dfe1c24153822505622f0c8668be325364b6c615426783ca010c13383d70552073e0e78caa856315742b18225045643f4620414783f6171c5f1820501fa1ca40b78c530182010c0e980310aba158c4f180cf1882078c0a3824527ae0ac4615825f00f204440ab86ff0e1202720a3c5630aba278c620816f18a603f43948c85036a08948ca807d028e30aa2e3c1fb0122053464241fb82962f0a060cca30aba158c06380bd018231845f18bc30122278c8b88c85188208940da416f83a6328c0fd8f8502de031c05e8c6104f62f8a0e9c41903a505be0b78311183204241858c9923fe00c47dc871b0b8d05be0fd8f8504be0c2c64c8311183215742b186310e361c2c3968c6104f62f8c0b793d901422f0c22c845f13c632846208f9903de32a2396c55d0abe07ac0f98c41195247dc2d840fd8e2e03f4318c3110616306464c85c782be47ca0e9c55d0abe328c21491df194a1a9c91c41cf8aba157c30f91b1195103f6629872d0c7a175407e830d03a61b9465591b9195207a42e381cf034e31048fb86ea8b8f326412f826f04ce2f8c63082050c6107560ba905283a704441868c990e5a00c42ae856303aa40b42e38ca9184a49440e981a7188200ec7d88201038e0bbc8378c85175a2f8c05d80b720992eb6024855f0ac234746158351156215f4650847f09d6105a0e9d14f03a6073c5f1857d04be060c058847f1941171e0ea830d1932047c02480430e5a08245d68c41034e453c0e78be304be099c0c180ab18c2004403d923f178610642e386fc975b08242ae8563007647dc0398bad0832328c37e80c1018e41365e189e318c140b60f491b9195107562ae855f00d607540f4904d1951075605a806b061a3264021872d0aba157c37e8c25195248e48fb86a7188232940d38429229e328c0668be281fb314c021872d0e2e00c431e86410abe18e460c832f021203648f980fd098e49b463081e524f2329c851806b016a44a481686fd17c6328413483f903a9428e851815d17c544a631e86410abe18e403580b5019a40b48d786fca147030c0aa86fd18564a946519129214549e6263855f0ac2134c26d8ca527e63282936c15d17c6032c13f922702aa30aa928c04303d21bf28ffc0430082314c1888c18a37315742af8cab23631a8c2d845c7818202dc6518be3008e171a8d7cca3214710746504c258832428c2108c2519410bf632086391f2e0bf487f4169821a05a28d6c245056545ee12590cca2e301ec8ca409180f6024203bc0770abe15848cb925119461164232928b194145be6408c4d05aa3242777c5d50bba3bbc8084bdb8172030c5ed51678b3a166c592516182aa055c5e9515b8c463dcc48b51498072158c2b0808301c600aa881c18101d9439e0a58bb6a1ab302c0a58bca885b4354216842b196d43568738cc2a1a715742b091ae8ad717b4326856b20e5428e213842d1949424e2af8561082614e4208504f9942159c6214eed840a4b82627cccb1956159c6274add95ba2ae41c08b2e9b13052c0a08bf48b6f081c2db4cc58de6405a65ac1a3123d327e0e382ef04b1320e331904e986f30440ae8bd48f1306cc3c487d71e290e26326902484630e241184c258abe15842728412981f30dc2b38c52974318f4320855f0ac60ca413c9106973310fc84940a5814a12225b0c5ff0c062d825bfcbb3183a113c60c41b18dda2e642ae855f181e16c482686a7087a46c45cc855f0aba303c2d891f7209a10e48f084350832)))) (q (q (ReplayFast.packedGroup 6 0x1c32389c43123351c367e98ba08b1f11cc2c7468380aa0fb4827857d181d163e2af85612515142631e8a9a885b10f438943f587ca0ff217ec73101f1073e06180c517b63004632807780f61a6203ad1cb180d015603b84b100ee15742b0805508720fd202ac55d0ac601d4612805519860bf40f981ef18d2278c3414055984a01d40f0805500ee434c21685d50bba15742e7855f0ac615840e781ef0a120fd4217870d0616077c188858f1f62071c4f182ef25c9163e5fb8c47187e304c621855501b2057c2c7470d8aba158c62889e3200514266128075039e07bc02a81e103e61424341cc5b1f2e439c5fb45098bba15742e785631872327c7d841cf984a01d402a8c0d039e3ec4177814d192103f606580fc839f014403b900314aa3134185825f03d60c4464e8c6b1846057c0b791f317de1c6c09f870b18664f640e78bcc85fb330c0f78c4a80eb01dc25f8075181201dc09f8c3105fa073c5e442fd80ea052c604407580ea155403b90d30aba158417e83f500d604fc8fe814b22222f1a17ec07500ee434c25f8bfa80eb015403b90d3085a1d1449c8119066215742b083f5097e01bc3aa8075175a162c26382fd18062ec45f984cf1816486c6c442fd927204641988bad0b1601bc09f84c705fa052c5e284d7099e2ecc90d8bca85fb36245da407580ee434c21680550e8a15842ae84bf0eaa24ac1fa806f00d624e417e8119066217542ed81cf2296024c243802100ea1424018813f0dfe162c6168bd50e12131c26b922b1822054c0834509823215746018bf517a2117c60d87090e1a1e1437f877f0a0a142401988e709461354341879a925724e408c807721a624ac60380310b152eb60188033005e307c5d8493997860c448de492b898e01dc8698cad099e135c65c8c1d023e486c617813f097e301a3aac07721a602d44e491db00f6024a3a2c0770aba15843a242fd80ee15742b082fd0e8b10bc1fa42fd85fa31045e642fd9966011403b90d3197603148e88119085a12fc60680310e89015603b90d3085a15742b08bad05fa30ac02a8cc319762f348e880c5097e30341fa8031085e32cc02287458b161d140ce813f1865015603b82fd18562eb4869842d0aba158425f805518fa31ec5de8bfd0aaa031401883f5085e31dc022858b09ae305409f819d184d015603b90d3097e24ac17e8c2b0c7a18e43578bad085a015401f89390eaa15545e3914b17d1015603b84bf21a630ec65b8c09179203140e78055027e47f261dc077097e434c34388790aaa2fec5e381cf239524ae31e86390d5e15742af803118121a1c4954939985618f431c86af007e24e43aacbc922962faa02ac07700aa1d549508c09179204fc0e78c3085fb314c0f981f503de317417e8c3a98a732040f881ed18d60bf46264c2b9856310603b814b097e3032615c0771856052c25f8bfc985730ac31e86390d5e01dc0a58939097e3022615c07721a630940a58bfa984b12fc03b49398d0e21e2495c93922ce24aa60fcbb723a62ef2154c0490551128621484a11fae141260dc15724d51cf639e82a4983305543964c01818602fc5dd4be389ae162a5e1c045008631525d6c119022e31f252ac1e11f0a400a4e4c0c523f526762ea85db239e02ac0c384828f1b18f4320855f0ac6077c14283288e8b330c9028cb28e5b036c7a442fd897e0bf238fd1c110f11c4e2ae855f1f1518c620f92a28b8f332c6378cbe8b1f135c7a443378c7a190431c8a9a84cf0ec40d84113822632e422f8cb083f735ac0fd84cf09a6306a0fdccaf09b6307a0e7c55d0ac201f48428092833b012407381ce822711842328cac818314143c0871501fd0296023909680ef02940fd80770182300431e86390a3230ac08984b5028605046428bc301a248cc8a086ae822701dc28c8c2b014a008434c819c814b32ac03b81fb0a3230ac0a18c8504ce05045e18ca3018a1a040608c010072158c2b08113194a046421480a50d4631d419b8c19009203848d0802b05ea01ec2848c4123c22f8c3c381ed007e3ee219bc119066e036c8e2855f0ac2131c26b92631941029665286810182300431e863919521abc05291d318323104864919e8a6b0f7c8cc4267994603041338c008563049492141fb856207ea133c55504cd0ac61588caa866f0304600815502ba30ac1538be2856301dc29d855f018230042a192cf18321b6464c815f056226dc0d18984856301dc29d85430a7e1b6464c80c118024b3c60c815f056250944d442b18abe158420b8ca10562030460092cf1832157426b83fb194a267409285150b3a10fc65442b1939226bc1fd89a2855303847be41fb8dd632aa052c0c118024684089865680ef030460084b500ee329c2a88ca480ef329c0528113194a07ec0608c010c7a190431c8a9b253a2f0c153807717c50a9e023914883f7131c26781d3194101de653855f0ac201dc9468b49082e11946504077994e11640b280770f1a14d20e9c55f0ac22952089c0c1096a3002052cca70182300415880a51856056c0898c1902160aa438f8755054d044e0528c2b0182300401c804901c23df4089807b033b05045e1411381823004070803900923df403a82b10226328c6538be3232e1c2425a819d0f0a07ec65240a58562328c65380c1180200e407184b5194a046405281fb0f021c1c38a81d30092) (q (ReplayFast.packedGroup 6 0x8b61168e3c8553152c15488208a9718dc38687270b1e152c40d8039007a1cac31b87270e1a163c2a5880b098a191432e86590fe6204440e85ed0d761f5c3c786f9100a13fc332868d0ff11cae393870d00c2019437c85148b1f018401c803d00ca163a393c72b0e1a18dc01c803d0e621c9c262881b1002202c32286590ffa40c440885f30fb21e749e588168e63018403293750a291cae386863700c2019440e87bf0a2a1c9e01c803d24ee5052389c5e30bda179c83589288e1b19b431b94150ff2068c4054637832e065445345ab89363ff22c7c6370cee145426244f98c9e0afc82f442f8ca641da216ccdd0282367a1ffc39b039d0aee160859684cf17b42fa8838837306e4039826707fe10b405483c3002e147c9f4841303ba0aec95e442d84ce0ffc05483c30a3e1006082819087ff147c0dc8073002e099c1e1842f020a10041e28f610822157c89383ff085910be21781b900e6122e24588df0a46238a245c5270a5a23e2217c1b900e6147c98588f3085e241c290891e885f06e4039851f261606c413383c30072005c01e81050cfe484420084f90822449c216c3512489100633f832503ba104427c43ffa24e07743538324878b19fc78f42bb850e084c15d4267837201cc28f930b247e49041338823078a111401c803d0a3e1ff4405851d103a148c402813d1f4648441db8ba51026206c40886670c0e4224323859d0fae16041f2c78f20ce13121e2c8010a4e202a1a8c67f056f197488e4267837201cc28f930b04ce0aa60cb891e84cf147c98581b900e6099c01c803d0a6214ac47c8fa32422243443c88d11232191c2f981671f25099e13385330a56238a133c8f30a52247a0e7c65d05824daa0dcc51f2616011c02682670372073c47a41b9809a147c98582670372208c7af89090a42248a13cc04b008e177c2eb829084cf011c024851f04ce09e49ee82a9100e14b440142a98a6214cc4704279809a012428f82b684cf0134023851f039f111479441b9809a012428f852f056e24220ccc0cd033106de39e81a4836b10bc9e14199886249a20b5c16b19ad06060b78a35074a28820b7c3b3075a285a06bc4bb0c85029616c8dc48147028c771845f1dbd028e23284611db9024601b85630ac20292029d1f500a9013e02980b500aa02fc05c81cf009e476c5d7842d02de2f345dc858f178a0f942be80911766028c5da80db02aa035c200848b237d035e2c78bc509b6135c5e58bc908ee129a051c0550b1e2f141f282a7254a2ec45e5816109b6448c3de4091817e013c0e791db085a2f3405c8baf02de2ee42c78bc50afa028c0238d1d0121028e02a855d0abe00ec06b89248123013c05f81cf01722ebc0b78bb923b610b45e6858f178a15f402380550c7a1774320855d0abe2ed40488039023a028c5df836b15620d445e0827f030248b481084f117962e740ad81ff1382035e2b38bb68147024401c82a9009e02fc0e780b9175e05bc5dc91db085a2f342c78bc50afa01542ae855f1f2e2edc2b380a3030227040cc8b1281472ed431e85d50bba19042ae855f17820db40ac8ab11382060c05186e504ce296a048c0bf009e01de5da813f1761013e0e780c500ee2724048804700f605bc6458c59009e06d40dc80d6836b158c2ae89e3188e358c60381b5044a4a0a06bc0c500ee073c02a85630aba278c62381b70ace32ec4e4816f008e00dc03d8f7d016a18f432080ed065e081c03d80370c7a157c2b0827f015626740c392631e66049427a404f818a01dc2b181cf0aba278c62389c902de31640d38047006e01ec7be80d70122013c02880b50e4e06e43958c1c837300dc13c41b7818a158c0e7855d13c601dc62389c902de31640d38047006e01ec7be80d7012206dc39381b9183a09e60ce82a923b906e60278051016a1caa0dbc1a700a206dc112919480ef158c0e7855d13c602e402a863d0abe18e4216807717de2f5c2b3871317ca06e41ff8beb078a012c13c8be10b5606741888bd50d5e2f7438681590d0e2d6c4e283fb020a2dca2d5cbe117d62f9402a863d0aba2f4c27b84d70ec2057c5e889ab1ac606221e2c0b900ee0ffc3898be500aa073c2168bef0ac615744f18bd70ace014c02880b517b215f438683c50b561e9c3948eed044a4a9a1e2c2050baa17743408bf105720a441e286e88e1b2fac5f7863d0aba157c31c86af17ba1a1c5ca43ff817201dc3898be500aa073c2168bef0ac615744f18bd70ace00dc05a855f08760ffc3988bd90afa249c38643ff8876015405c80770e262f941f281cf085a2fbc2b1855d13c62f5c2b3803700a602d4024812100e607e45ec857d07fe1d8c1f843ff834e014490a41b980aa02e403b871317ca0f940e7842d17de158c2ae89e317ae159c01b8053016a11643998049037210ec090807307e207e43ae8bd90e9e0ffa0dcc03700ee158c0e7855d13c602e45eb87130e66067422c8be500aa10b45f785670bba19042af874506221e845ec8bdf06d60ffc2be876715621ca40dc8377254d1d1605c8077039e10b45f7863d0c721abc0d0871e8e67116405c8be500aa073c2168bef0ace18f42ae8bd30e6610ec5f584f709ae06845b4473381722f4c02a83e5039e10b45f7856700a61ccc5f584d724460ff2399c0b900aa073c02880b50e622f641ff857d0ed61ccc87247318096) (ReplayFast.packedGroup 6 0x17c15c84ad10ba1676199859c895b118c89587d11e4a018c030834d005a017c15c921f095a16763788e78895b185c2318333112e1bc48594463841622142ce87cb10fa00b442188670532017c03182b90c0a220c2f386b50416221401c8011002e00f403280af10d621c42568495268a35b474a8c630f661bc4908886d081e14847468e9108c61b643d5826d1d05167631b87f280270184009859c8c6f403c43345ab806e00ec80a459d87763e74164927b0651163e016801500c615ec0ef85798cf20eec7ff4577805a2b0c14c88248ad3052c09f8cf48acb3f34988830b057510be016805f006e00ec03185d9085d152e0168211041e2092052c0a51d420b6c6db40a3814636146c3845d1b05122e3ce803b007a41ac2bb85e325a5113615f91048417082c3d140a585aa0292217c2b904ad0f961d8858e84170f940168039007a082c21787d11e02212c46893e7119e484446c86610e064e541d887fd1282222a217c20b07ca179c30093ab20e6193c21787e70f3a00b401d803d1096234c43492af20f216649c88832885f00f401c820b07ca4eac32388d92422122c9f388ce84170f942f386c500be00dc01d803d00ca12bc105849b0a961b9c72b8d37085e1f6484490310bde1b042bc892d045e41e441e442f80be01941f284af006e082c24d86c50a961b9c69b803d1dce113401d8e57197a180421785e70d6e00b43ce85cb0c4218942cc8567255e24b442b82630e05152e10583e50c0210bc9f3849b0bce00b401c803d2422213c802886d0c9e4fb4450442f8936179c016803b007a1f9c3f1879d0de6188431285ef0d821664149836f255e4c3442b82971071082e1f285e70d8a00e401e842f0416484424587e30de6415c83986c110e2242c1c99079106d122e47c8669005a214c1f287ad1ede122c2d583b10ac910be016885307ca198432393ab0fa23c049b388a687cb0f9443e864f005a216c30688d7122240c43e88f011e4a10bc449854b120619a42b4454b805a216c01c803d242225045928637102d0f968028b250c8e198432e802d10b6183446b803b007a244481883e50fa2166478092af0d8e167449485230a9623a231bc6612729163e10886c88af3191c327887e8ad3148c363442f876242a2154c7ad044f3d9c9d541b9807600f4217402d805a0aa401c803d2422089c482866903721f9c3ce8569123224f430085e50af216642cd858e8af3188424d88da8ad3089c154803d005a00e490889050cd206e43f3879d0caa00ec498893d255e15e430085990bc617e4311883f053a230a0dcc06300c2017c03281b905521b1c300893c844f00b432a803d0072484480282270d9618dc2f385690d761b04327836f105221dc10985f923d51b2e113802d007a00e490885ed20e615a6031806100be01940dc82a90fb21f443ce8f011f8215a4365860127ca502c41a83a104263f1a365c017257e018c030805f00ca06e415489030cd21b2c45a83a1074e0a7c44945698dea0aa2113c02d007a00e4908806300c2017c03281b9055215a41138fc10deb24049f28936844f00f40168039242215a480282a900761f9c3f1879d0de63c5443d8607044e21dc957859910fa456443342278bea00b4802864d202e4c1411345698bea00b4802806300c2017c03281b905524a1c89385990dea1f9c3f186f31e2a21f443b86010c9a15a480b46f58dea1e2443e93e510d91bd649493e511fd18de01d803d125215e42fc883a8bdf193481845ab8a4614c44054565a2be223224cc6010bce45f2113cf150d7a0dfc431402d80c6019401685650b76089c01682a900c2017c03180650372449c46a8fc10932236a14dc59d1ece4222113c5ab0552089c016806100be018c03281b90536018c030805f00ca06e4154802d0aca16ec8938f23127a12647e045ab805a089c32482a90cc2018402f806300ca246481887d11e0206e43d6891089331f8c3799072853f087486082c91f46077433e92bd0f9d0a6e2f786010b4e126c7b89398844f0aa4362802d10f223642b2805f007600f40318065164a16ec25786e709361e6477a402d8c6e0aa436286b700be00dc01d803d00ca00b443c892d11b219642bc86e70bc617e459284af044e20f2016c63705521b1402f8037005a00ec01e80650cc216ac3f6890b11a219642bc86e7123217442fc8911095e191c41b86011eea4254149829b053e1f5c3e88b630f1e3c0424984990d121a2c9cc88e30236162c28f85311f4a202a2d5c2a90cc218dc362805f006e00ec01e80650b5619642bc86e70bc617e425786f511b620cc46b8647212a18047ba87d70fa20a4c3c78f0116c61a242a793988deb1adc01b803b007a1bd41f2893d044f180424d8d371cae3b9c65e8621089a089c96c43e58cc200e401e864721120f943eb46f5907e20ec84486010d1b126c8b946378b3200f401d92af121616ae0d188ae8b3b149c33a458fa24e24ea2a5c5990b4e167448190ab1e450aa62a588dd0a9624fc1548943128a191c030805f00c601949d587db0dea163c32c891f037216aa2c7c943127e017c0318065126616ec2d3891f095e1b9c24d8ef48553152c01e80390caa23744a285f3098a13ec48f82a92422241c030805f0076018c032893f095e126c2f888f30a421e4c3018ffd0c9a1e5449a879d22d24aba2acc5591fcd))) (q (q (ReplayFast.packedGroup 6 0xcc400b83750cba405c3eb878f20963cbc42c405f8f46004c01d803d0bc61db4133403980721e8c009865d0e264014030805f164a4c4c41d801704ca04ac9a5881680bf017c030c013039e0dbc80287a30cba1c4c01c8011007a20ac449889720f2487444887d90f3a4b3202fc29907461e8c1ba82110026197438980370d8100e6112801107fe004a01bc0130fa21f7479286f706a60f8415e83310b2d005e1058cb480231e8c009865d007200ec78e83950416004442085f5118e00b4430836f11ba4c0c39b87d90d810046009802d0cba00e401d8f1d072a4004161805f002219e41dd8061002e211c9b48a19015e22743fc809b006d005e0dc801680c3004c1618a190026197401c803b1e3a0e54115819500c108ae45381b9032e1fe20dcc01305862862051c02d158615dc41d4061805a1fc414a87ee806f00e401b8ccf0296350200bc1a3032a202a00ad0050027005446d80150026233446b889b005a212c2f3846322561f643ce9345092a234200ac013002a2274009802d002a2134474860511de17cc231912b05321f643ce86250936238a00ac22b005a216c301846310be193c2498015104a4a3c4234015805a08ac42d84930c06217c2f9844100be019400984a9095a118c00a803b00c6028c28f801720ae1f643bb879d08ce18841fb859904d616440ef88590afa38ca00bc4ad08c600e401d803d00c601947288dcd05b23a9c130801700c23f342da81b90b7101860308063227d005e256803d08c600ec72880391b9a0b64753826100aa004c030801700c6019477282630b224c447e6840f060e48342744263805a005400b803d00c601940ef841110b239a42be8edc84c300f436c8ee6814700b4115885b0926017c0328013095212b42318061007200ec01e806304c2028c39f82631ca2373416c8ea7069a1a8c185931084c7098c25680a30e7e00b4115885b0926180c42f85f300be019400984a9002202bc231803b20ae1f643ce86210b3209ac9888d61063a0f1c6f581710fe109ae016803b007a16642b3857484c700b4115885b0926180c42f85f308c6193c02f8065002612a40308039007600f40318ee31baa395416c82db0d7a3aac3ec879d04c60d32051c02d0456216c249860310be17cc231864f00be019400984a9002202bc01c8015002e00ec01e806303be104442c80a304d60ad42328dd51caa09b473542b5805a08ac42d84930c06217c2f984630c9e017c0328013095200440578039007635846a28d6904db0b6c35e857d22e509ae016885f0be6193c01c803b1ba2394c16d86bd157e1f6442e879d04c706e4310856710ad0986016822b10b6124c02f8065002612a425680170dba104413089cd1de50986016801100be004c0578d8e84570984136805f005a018c13182b500ca004c2548011015e118c01b82dd052e11a4115826b19a10b762fb820d00be00b40318263056a183c2208065002612a423180390076319c6d78e3b18c60b7416d87ab26021ecc3ec86250d7a24f2130c2631076098441f426d892609b2135c039006e00ec6718d031a220b6413582690b0509962e6842e84c70994131826d89222442131c265127a17cc231864f0d6a183c02f8065002612a42568011005a02bc031826d17ce40c43ec87d1265e4e7c15c88931ada0eec1318d7c84db099449e85f308c6193c35a805f00ca004c254809b102e15e4135826d0b1e4e343e890308b1f00b402f80630572318a2bcc93d0be6017c0328013095212b42318039006e4a4c44983c11a5e052c6e44469927a17cc231864f0d6a183c02f8065002612a42568011005a02bc01d8c451ac2026c40b90310fb21f44997939f04da224c1e08e4e84cb017c0328013095212b4008802d015e00ec249826104ca31146248d610136207423483c71c9d11a62f4826b04da3ea49c687b084cb0994016805f0072018c15c88c3053236ba132c463005a017c03182d904ca0ae446182991ce90996132802d00c2017c03182b911860d3414c81b91d2a24c435185671d250996016805f007a018c15c88c305323a1a130c5e908c61ad432786bb092617a4307844100be019400984a9095a004401680af08c6005403187d90fa21ddc3ce86250c421664132846917ce0fdc9c6859104c2077c6b44265892617a401c803b04d60994134938d18ae326c6028c4506160b6463c4013802612b610588c7127e2514016886108c644ac3ec879d0bce4d1448f820b127e126c46e4013805a004c2c7885d0cda4da4016858f0af2211c2568293006e00ec2bb825307760e622c7c4ad0af20a643e587f9032e229a009c7cb0b3a00b442385790c6e167425682930c2e0a5c340806100c601941a6882f0b5617e433c858f1162004c82d46378b3a15e4231802d0f96230c42388890ff2179c9bc459d8af212b414c87cb005a404a2bcc59d116912b625688b50af218dc23184ad005a211c2f383a125260eec44446378cf24da22bcc8c3095b1f2c803861708c600b400a8063070a12b4336859d0bce44ac3ec87dd0f3a1bdc31b83e106621f2c364819b10a64a4c885857911191b2689587d90f3a179c016801500c61fc4949910b0fee15e62cc8579002616440ef4637895a19b49e6459d92221f2c0cd8816895b118c016805f00c60ae4030834d095a167459244ad80c601841a68463005a) (ReplayFast.packedGroup 6 0x1eb601c90b5159d00e601c8abd092a2aea3d5ce191c56187c71847a78152130a3d1c5530aa23bc23cdc035006600bc68047998a5214945a647958f26269c4df852113651e4e487852b0a4e148c4cc47898a2601ca3bfcde702ba356a3bcc37908991dae5aa8dba8ecf19ac7a0855a8e631cc44fb47638cba0d0c3554761877644c239cc21107620d5a398c1a314051c3622487308def150438145cb8cda50522adc2c1068609aa0d9c59b036515663328f650f1e156c2bf84cb0d110a7e0a78cde8523185410e83b703ba430414f8fbf01060a422abc06f20fd141e101820904d513a62f4849b2789089e11393e688b71bb435443538c0e18aa17ec2bf0ab104060ee8100838b0bbc0e24205840a080412940f987aa06947f280f8852b043c2838fef007909e61bd8352813b14e4139408981120a7414b8a2281132b9c14a8a3c801b087486083b704f20222004c2c105f5001e0f2800d0e120274003800905f910360af80fe8203184c874840901520f0c148821f04361bd40158101263d0f86a1486f484e742ac7c681fd03b6103433e861326521c3427893b9020604842e08011091909c62ab93470c4102f62df82110d6a179c30282990d821f643e887dd0e721e742e58f250dee09cc138934525de4c7427483e1017a116c0f4908a8ebb0fcc07a802a8267193c099475b8bce43749f3475982524402228c8c1114a22cc01980350ad622b444c84510ee21f643ac4451805e00d422847598be61b041b7839107020e4c4328887105a070c10b85f925e64be23aac1bd14211d166798d3909ae34d23a1c07d027918ae1ba83a71eda1f8c78786f30d7e18ac5334577892615da304c6091efe3dda228c49b08a11cf62fc8217072a4be40e192f2802300445ce47338022281a398c01116191cae008908e8e4f00443ac471380223eaa386c01120d91c2e00890808e0b00449d647038022461237cc01117551bd6008910c8d97004479346c980224e1a097c011025d1ade00892ec8c6f00447c1463180224a5a314c011252918960088fd28bef00446c842d180220b422fac0110fa9170e0089028868b00441a245c180223e522dec0111e7116ae0088f32805700440154073802201ca2cec10f17c5165e91f813c8b1f0d7c1cc458d851e48922c1d417122d15e60b18fbc81f3043407c45778be64fb200bc429002d15d602286308adb0dec4dd44a980663f72223c64d0951028e24980a282df0ed40b7441b8c8e45d2131c0cd04c50fd620d83f48077111c01d429f876e0a7a0f1c1e324e115962a093e88a9f02e494d42cd859a1d0a2a5c65d20f50c0632e83008a6b14ec3da44e9875e438a256c65d149512a635a87048917193c3e0447183e214d20b8c65d0ad9002e0b8810901b2136c0058b5c802f153c00b446b88d63b640b18d9288d7059c0b28d8088d30f54751446388c626342948af888c714ac293897c88a70e4c1c5839113c90d4e3798f0f057e276c2e18352885f19a42de4089802204ec2eb844501110ffe09585c086ff3d1c06b431986c604f2185c15d1c0d0c1e02680490a1a19c427b42ff809a01240ae8e0308be381216ec2c121ad0aee18c8642856b120423d85e0805b0044026840f1f2a00b2136c39b073e0d84135c65d05fd099e3bc87ba84cb004492d400b8e161d6c04f800b07f9098e23980ac84c302fc0628d3684b711fc884422b81ce05dc3d7420b8ce23fea0e7c06b00d216e20dcc325214e0ca208ac43b2269029e4bf89870c0625ec22084930bd2029c4c686b70a5a455c7bb89850fce1ddc3ce86e90cde03ec30a8953039e11ac3ef81b91305029e4c3897f022a029c4c041158fb204544c185ef131504564bf89810f2a14844c384930aba19641058971022a08aa105c97f0416261a115d3bd1311082e2f489811316029c3ec87e8814f14842f480a6839f254c4b882110d72261c4bd85e9092611043018459131a0f2c7bb83b10fce172c2528c9a837317a424984410ca615743018115131a1adc29691571eee26143f387e30cde03ec3b887770f3a1bcc2e685d91f5211ac2298293052e172c04689470c5209641b78917131504562f4866d1302262c290907512d2193c81887d9014f1ddc05385b3130903ee301879d0eee124c83440a789361ddc3ce93c7283a028e220860308cd026e063858a811719c432a918080cb371c0a58d2c80c70f7c75240618876138c2c684710829017e0669120807b043c07d403b843e029c04540398936124c5604037802201cc7e982070d5500b62079273082616142444017822a134c0b885051fde1ef200ac01100923fca009c5cd0bb2096a008c0130576004c0e7836f0f46004432685ed0d7a1f5c3c780150026073c1718331002e22f410588c7002219748258f2f1161004600b80111112005c009803d005a41e4457402d802e20bc02f8013200a1e8c1bf802d002e1e8c009865d115e22f432388b50d7a181414b848b0fb100b60168847002f1e8c008802d007221141ba80130582165c198900510ba00dc42b90170fae1e3c8258859002e018c03285bb0de2159201bc7a300c200440168039108a0dd4009803b007a1db483c85e30146152c01b921c80c300440168039108a005c009803b007a0e943f8900500c2215c3b685cd0de24ad2030c7a3007200b40098011108a401442e82c10b2e)) (q (ReplayFast.packedGroup 6 0x2364488c6f107321a3c369c6d30c82175454d835f27b51b4e32186d306c24bac9ed48d991b2146436884b3096a447403bcd8900ed236637885190db212cc1cc83670c8223fa06bc8d901ad22262b085db1111243e2fc918e91b30bac46c490d840e1f6a485c5610abe176c20986838c2e454c9fd44dd8c820bec4b48983130a1a0c8b7409f89ba027a483c37907222ada47fd0a5201120ae13588fe816f20ac7488daf1ada344474680b71bdd241608b8f509207126c57249019e6e23fe1b3839891f306540d1880e91e72ccc5a78b3309262cea477c5cf0bba0962471c8e3112523a68d09427259d239e6df813f1c3d238e0ca889691bf174484348dd8b9a4e2a219cfc308f109362198414847308e412648db81ee19e47a748538242214a46cc1252089235e86192a90a2923561e3813c91a70b04135483ba14a0e62387c83b0e1d20c610392de8d2f1794324869722c90a5e418829d052d20c641889f8871f18045b0421b850e0a3402585df0436087c40043778cb2450a052c89900720ddc05288d086ef0e3c1b8837713f5234671c8e7105b236b2467c3bb2195227e44f8495115523362e89326884336fc75c8ec31bee3b046bb8d25084202da0dcd30b078e06e245acaa30b4e2a82052c61f014920be41788788afb0a641b8931488a3114445a88cd1ea635c47548e610afa09a451648cd884e108476e42dba0322bda16bcdaf027e385216ac2d505b636fc16c8e4685ab0b6c16b82d51b5102960528e4a918f179c8b988bc91872e7c5d38b9691832ba424d8b0e917b193c48b42db9c8636d416d8e9e916b0114021803f1acd22c611f82b2915f10fc7d948ad806200d40178ce0910b497c88d8884914f21ac4c948a5808a010470048999512125454345bb887e16ec82e806d1131224e44991e3162d228606587db055a02ac0588025010e222620993fa845f21fc117486d818621b2044c2990111211e98883171e5d10464108411108e187c444489d890a10cc445456780aa094c5dd8c5f18d6159c61c489b892a126c56f4897912e27142cf89c0913310cc7f548978b4e503a0dcc6790371224e2d391c2908f211c6ae484d819201ec4269108911322240aa815b1c0907de0fb91a506052246053829912ae124c4aa488d82ca352a43ec87d1d3e0f7473a488b8c2e122424284430825222671481611bc921ee020887a90c7030c4314805818a2012443c15502be05847124869822221a2369c6d311070d6c321487f83e607ac0f888371c8920ae441882a845f20dc43f41cb845e072c442c5630c8520de0f091a7106d220e211842b1d1121fe0f681f51c7d21f61ed83df1cf921ee02280431bd921de87f81ff2232497a438c04b03f201ca432cd6f02ba37c23ddc1551be115e62bc8d8102ba37fa3d1c7a30f751ade35b8849909221e2208c4110db221923edc0470fb520ae74984271d0d20a635086f0893f20a4415816302be352a24bc49f093a125c598486d817e0314688486b893612544c74813817e031405c8cd082d3204c0b447638ce61d8a185c30b1b1d21a608b810b1b2d219e02380c900e5219641087ee8b0f041c33c858690c702e40628d6c9093167c5bb46b7905e169c599443983de3f6a053c0a712f9104641487ee87cf179c323915a836b10e41f381b50b5a1042163c2c5058e18c435b83ea90630a644ef4297852e28c2413c82710920a5c41848619ae607c408b82a490bf0a4c1ee902690bb1854994485b9c560554703485987be3ab242bc85709360cf62498aee854b0cf415247b5946e1ed451c4089811227c424989f281130a5c04484931449215e5748ff515c5214e8aa86d32299213e35286f090832774420484d9fd202ba2cec0410b39212e707815d1b29211e0b2815d1c1521160b2815d1b31210e0ae8cf0904f0a7414c8826908327d414b8a2884bb0974083483f8bf2194c2b8483d88661394090851490771c548f942ed8cba0bb432148398482465241bc837107207cc0f28e62907320dc72d81e91ced20de0f381f503e2397241ac1210e5520ce08491f324aa0cd23e1c08f129910b6216814f0f8520be592849b092a2cd2416c67b09ed10b667b842c9057378c0ae8d58905305640ab81551a9d001e1348006904b050409f8ce89043055c0aa815b1aa11fb63f68e2e903b20740ca81a312d520764b4819714f5206e4a581a3128d002e20e845d001502de23280b6902f2254230845d1b15204e6a4845f1ba520460f681f11c8105a66dc8d491b4e05a46cd480b886e12ba402c0b91aed20061f5802a8ffb0b9c79a472d8cba157c33e911c8adf084c243c55d0bf21782174c65d05d100460238010816f02dc00542839e321534141827f0dbd09f6214872c813f176c2ea848680030104899809f00021bea119c0d3274106a60d4827d087215bc7a08a1104651fe607392d68fef036491b47f38d6a4df2217c2bf06e2193c21747f18892112c37a47ef9aaa05746ef47ed8aa638aa3efc5551c551ece24d87b28fb7032c03947d59b4e050467447cf8c26121a3e0c04b03fa01ca3b5c13f1bb511c608b8470845f06ac0e5422d8c0a180c2ff8a42845339241168229045e3452116c22d1a090a7e3b5814d053d1eee77b8ef28f6b294c2498a408f67124c50047b19a52052c6e1429589ae0a522b3c22f0ace1cc23d7c6711fa1) (ReplayFast.packedGroup 6 0x442405880ad1f4e186404280a70b76121c1cd449f9bba187c6eb4037896a00da24bc24525e10a2e1458d5f02ba37a2228cf870f6d10ce2af855d1a12171a210c013242e04840d59241087e171a1f0c01322790a2e0ab81551aa500de9d8803700260a2c33682b31f120e6a145c013094a00dc288866d073e0e6c32d917f0586157c21042839b62187c6ee40b78f76386201bd3b10a860f8436d85110caa19b40098037242e06ac18680e92166157c2ae86ab05160e6201bc0130a8612941f086db074219b421982131f1200dc8848283016e0292210c5c70517141c2da40b787320dbc2ad803900ee04ac80582e9057a095c1aa85f91f9623cc3ee90170fd500de1cc82d3094a144c28886550842402c17186ab006e02dc1228144816f084c811828b016e094403f85e1089218c201bc25f044a1a0424b855b007204ac22887ef055e00dc47c889e88a306544304433894a10cc21080b11e323f542e34421894a32fc210855a886719b4805835b107510868b08c3487c3195433680130dbe17540d583e088231eac09f8dd687c319b436f86170c320f848848f19123e42c41cc43e1894a127c1e4c55b06d3375c09f8e2a863304fc6d8431786d20e6a0e5cdb1005b04fc70c402388121bd2009c4b5079212cc18c843b08420f840118617002620a442786f10d1e4f6c044802d26121114485868320160c5c939402d86c6152c3218a3b039600b218cc3c908420f8401186170de21a3c32a851127b61044041843301d60c62219c6431e5e2222210c3e11e06008a208c61723390f8629f802287931f2c011438786aa3f243f442d785ae33640a78dac85f3043400342d782960534686429d8da60e6a06ac17708f102de3e0828501a9029e05b80a50c3e029a10dc37307160e1c4f740a78ef6029c6d240b7879215a40a08cd8814f052c67e40a5814a338c0a08da0814b04fc0a58cf88047008c378402d97fe2072011c5130d1e1a9435086550026129401692db012e433404a92f100d2009401180212496029425c80f7016e23a40c584110ab6029c452887d01ae0bd48ef8c7b18ca068c8f08470816f12e435085910db21b5410d81df0cd502963508013005a025401092f1219a4b6c2528513016e02948aa818b0822156c053881b053a0b5a052c0b7002600b404a802125e2433496d84a50a261a3c35286a10b0e063c0838411014902de009802d012a008497890cd25b6129434786a50db2161c2a19217093e02962ad887d014d00b625a802c81130d7c1cd402d894a1a3c35285110d421954009883f096e1d9c05284b10a3602249858c5b00261b5c219864306c602dc8239309249600b205bc17b026a02dc4238414816f0acc1f580b708422784413863108a5022698582b30f6a0224228836307c21eb4460837305f1114679f86431476072c2b343e186c61eb41c082f99a1a052c6d640a58ece12dc41f84a50d1e1a94350865500264f6c39f85cd0bae175430c824d09620fac3219041014a0be40248479026a1bd217cc2f9208e00b6016842085f34b8c1f040a585660a7c22884c3113e06bc17c80a5232246343144767885a12de009839b0776004c1cf839b05861a3c41f86a127b617342ea84b720821d9a41fc5190db21a3c00985870859165e1608f3e8b0f0e6c2c385dd06d1161e1cd917f073d156e43588a70926266a261c8f310ae480c2cd890287074c2c848424f848e3d62117c22f10fe38dc0f78e7684770ba4442401380261bc20d5c1210b0d004e009824f00fa08ec2ad84b10d1e1a9425991d5222201a4067851b23d2190c88f81ab06c623520d5c73f27b64884126929903562002127c013096612c4350868f107e156c11d824e84bb0e441c18379156d093e8ea851d153617442ef80810c6e48240498069110908ee28c86d50db2156c28984b3096a004c8ec85430a7e145c8ee914b0d4a097424f80a70476178412782490986165a11dd14b093e029c11d82370426165e17c887d103a1fac448839111a1156e34786a5096612d4009824b0b2e156a415c5d50b1e1b922cbc24b04a208f436c86d50b2e1904135882b073248bc46745978a2e1782228cd1b07a20f546d9401380261bc21e4c5691b39004e25980131e5e12d4350931107920c5c46c873e8827104c1b9838b12ed104e4b8838113150f2625980130abe23fa16ac2d5034606544b942d592e2065c556422da5ea34ac0a58dc4805b05340a78ce280271bc420984b5208612cc20991f9122212c43478919005a21dc00993db261e190c28986a50a22469425a81150a3a04a407e8363223e222c11683c9055e0ab42cb422d968a0e847e1881d0fd60b543278924805b12cc20988ef122223749ed885304a61a3c32188df096224648d284b50a3a447c82186a506c604a45a283a103561a3c2888681123222140fb883700d24c2c1e39225244e4c24436888b005a08b440e87eb13b2193c3ec879d124a21f405b84510c4124963da902500712466350913a9223104c25a88d98a3210b2456c0712271104e46c8413047e1bc425a84b30ab7156c488477b827e0504673441391b212c425a88ad0966246416986f11052213c34085110d1e247c49285610c82242c209826b153612940df843310da477c8de91b710d231445fc8fb923ce1dea492d0a51231247e2e685d90baa0ba412b49198966))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5432e84fb096a12c428d828720ee093c13a884b0c3a159c2e386b7107650342308d948e2b04dc1cc471191060e6236bc981066625aa364cf19055a0c5a163c2c70752125459b45c7867a159a2c3c5e707c915c628684b5096212cc04e8539233a212c2e685710dad144e235855b087f12d42b3433d8aa60a066ed814b1a7509d613a82810bc1045608a80368617179c9488a2a81e718042ff89ca806f451c07980370b8e10ec25a919b15ad00de07984b10c72173c2af850d006d0b6616c8e40858f126c1d441099cf237c44198db081e70424079850d096a12cc25882c70cf6161a163c43f225a16c4457890f04d90a1e33d85190732270c28d8135058e4272084d147061612cc8a5810901e60c2c14384b5087e466c78b83c8821304241454287861604148a58286861712d424f42e98aa61dac3f642878a7a062a117c44b0d9105a6410877f02c22232003c169027e37a46af80071c210606143861c81e703cc0c084b1094a110c91280570966440409a87268303451c28680f3087612d48cd84a5030242ac36b4181894a12c4259843b20824abc11785cd0ba20ba429c8180845f1294855922500d210ec82092af121e17342e890631e86190c0c0c4e322a5042627084e710ad03ce0c081050302054c25a84b1096614342639147014e0cf406c81090f7a1c5c38880f305a621948a58153098e029c19e87bd0e2a1c6c0848031050644440348863067a01047ae822f10c2144a0c0c4b509660c2c273914710ee060414145878e760d441cc430b896a12c4259850d0de221dc8a5828325b6161c8d281811e86138c33d8485061521de28686f110cb12d4369486190c21bea32dc65b1b61218693784271de9217e7f884848ea72e4c5698a9d0ea62e1242dc6590b611a7634e93ea90af0aec235485386a2163a2c1c6010b05213e0fc8f808f3314ac3cc440d82161032426c5e7278d20de1ba92c8904f04248a2458781d6161a04fc09f0d1d206e33c88ce838b08040e247338a6a1cca40bc543217d110e22193a88fdf0d8c841410f821e4e723bdc5ff157d1c1633d870487532d642498b428303190c88f858682df06040b783af07522ae23b2c5491f5d130e2a3848509ca062a162c2c50359018e03184c31d091b8e06684a68d1f176c2ea8488845f20dc11745139dd2144c74541c784963cb403481c68c3f15842af85db0baa4fd21bbc72d23410abe2e685d3051107060e08376855b0abc156807287c339fc765861f1d810de62f39354810b226c04241ab8cd21132090cf47065103560669052807303540aa815b1c1900de21f918f0b61004e25a8013006e3cac0098f870072235c00980370dba0f841bc81212262455401080390d1e12942e3877b03551a3e0e788170ec90de6347877b002600dc36e83791e621b8c2c6882686f30f8434780cf22221dec009803710360de43f7484b887e3d523f7c77b0d1e212c2528013006e206c36e824d09f61fba425c037002640dc2eb83e10d1e033ca09469d82ca05846a9468f87c21a74425858d002600dc36e868f019244448668487102f12c440b468f802600dc36e828b0d1e01f40e7809290971a741f08013006e1b74425914b0b1a2272425c3e1094a1dec8848013006e1b74126884a8fdf211c3f74817915e16c425990768d3b004c01b8f3107c219b442690370baa42643bd84a5102e1a74347884e8d3b1a7488f874306c64542427c3e10ef600dc0098f31094a004c01b86dd1e620934336884d1097211c4254817802600dc79883e10cda213436e824d20721dec145881712fa255c14c81ca902f205c1b4484b92fa068c4cd4847902e2a9c44a483f87360e64125826a907721e45ab89c716a120a632787d4904f227413f82b32552430c450481b897240cc78c43e1903600e41f0481b9036004c01b8f2a9037129401c8013006e1b7489d86d2835712cc0d547ef934a268c4e3899e8fd333cc0a58d9a8fbb07b40f38e348fab179c94889168f7705ec82347b78f6e053c0a6884519991ede97d92fd0f6115a60a7814d19d10de641080d59bd205847174039806e004c81b85d5214a00dc00990990f6e03543bd90391e62411c3368655206e175484c864306c6163c25285690ab600e444c837928691ede01b801325d640da3bdc037002644da3b3c37d07020dcc4fd46db8c620c02185c6db112e1adc18546db9096156c77a46d791c634f40a58ddc8da710cc0a580a6806f146401b468f9096219430f830a8d0702e405f8cd48cb7052c68b45bb859e00aa2c3c07d06c204f22b4cec5029a375a2b3cd370296375a289c61f1dcd104609f814d1c450a0e3d58411027e0a0a261c3d51cf112ee8b08c36893f1f5409f814b19fd0cf67078df10c3e381a17cce951cda3ab47038d8f017702ec17c4085867a2b8201bc49f0a8612d4147858d006e004c216914b01260084973853f010912e613f8f18896f217c81383db1cf1127e2a18655006e12d429f84a5002610b48ee910903560212243c7ab02aa216c05b861f1c1d021614583c8806f021401b83e081af12ec06b44339a2e34f430f8d36810b021400980370b1a22b421984bb0cf2035a210c4211c4e057c6f4442182b24162042c037010a0f86456828f07c102b602e80590a29029e24f8db0810b00dc25988ad051e163400985430a7e145c21083c90516) (q (ReplayFast.packedGroup 6 0x210426f42ad81520ab2221c56d045e150425286ed092616fc2708567088617da2dfc541274e147c1d086cd0fc61bcc3f3879d0dda12943d583b907321b045878b8b16ae2d049b78fa906d20bc442c4493845e147c2df886509260dbc86f84e090cb4dbc65f900c89274e9c4328b6d15f62d2459c84931daa0f5c18545bf90ee21c4432935d0b7d21c65878ad326de21c243bcb6d15f62d2459c8ac5092621c61d38ed490cb19a438b88618fc61bcc36047518c0242f2152c1f105491b0641086c08713294c52b8389149117de9ae8b0f0b7f0e0455642ad8c360ab4547456d8a3208ba288c6a70ec50e2652c8a4127461a52117c22f0712004c32a8b0b17160e2c35a866d1fd2294c489881710fa21c48808acf07421f4459e882116a608442df938c871308bc009835797162c2c1c58655025219b47f48a531226205c3818135159e402c59e8821074608441ab856d07121d4454c8b790e6e18c498183f320f22812167c4b5050108be2fb82cf0a22440428e91350dda21942ed822e8bef1bb425a82cf10c217dc09b90d705820e642b380648f632c445878b0b08e22ab42f385f107020f94514476b8ed638ba381c63d10ed1a4e1d0870288e32bec588852d15dd112643f87b0859f1bb42389101094a219425a84490f56220c37c82ce889311c488086ed096a12941b4936f1042219428e84492496176c2eb865506de1b043e88f0111021a4c43e870d0e212196023886491034cc41418f23171a217c7e04471826e1bb444084b5096219542fb90430ace371c0a58d2d253a452c23848839d9a05346ed44718636054c2b38e811b8e3adc7628031084611c47518315060a0642440c39905ba17de0d888810bed21fe0a7814d19c9218606780808f57104425a8dc6871320841c444338f56050421942cf96960e04110cac510c22b520d6c221059e06b21d4c7ad07520f943da487da5c621dc1174081a222024c040851c90ef19042fb8a9a90e3147459e870d20ae2a62117c6730a3a08bc80541d38baa074c246486b955a2c441d88a2890cb013442388e490c314b456047f18a3a1fc454d485f971a2db42968b5290af296458883a315a91f069d3927e8e9741443e0874a90a717442eb8e9c909f1f147164503810a2bcc2488ae689fb140c27e8b009097224c58a8df3164915ae593856b16292126018802f19b9081e10386ae908b22fc27f88a290873eb459f411590d60452102c20504a60bcc1a6483b8aaa34da41bc6390c7a1aba419c483255a121213ac275079509a673f8d7904d23992412c82502b22b42412ce2502c6356a3f6c7ed110e379c0b38de29043179c84d47fb8d221a6c08f924e84ef145c2a082770bc11fb60ac81551bf91f6e0ab81551a991f160a08d388a1f143c582852115f11ece364919a8eff3b640af8e0c8ecf21146a347659086334a3a9c6e71d991cee26487f28e4f1e4c5b889bf0a5e2d62256c5a709591c5e9d386c68def1bdc1c8839313cd0df61be8393070227b21beca0906fa2b4a38ac9ff0f662812332c66516e11bde504838d1539000e32782bf0c59000689980010df61c2400190ea8adf186c2b74287858e0a1a0a2c1dd064902be0a280ae8d9310dc21883ea8d6f191c84f46258cc21f1434546119e823f8a17ec6b905f9171e7d091408b2b0b1c5c645718bda45f22b3d35b06972c3c1c88a7a80e70d2c039454788a627ec1c68a828437086c3b389eb07262ada289c17f02f2286a287c5270a462bb2285c31527c513869b28b0f072627d226fd35f1615130e326917c88874be40bf906e86e30dc41c58aad06f629ea1b8cad3153a0dc458741b98a924d24082861103710a1e5a3849116c9051614383b30289101e9a68a9c879325ac4c089bd136a320c4db43bd959e2c2c1d38b8c86930ebc24542e98bb617dc7bc42c5832e1fea15dc047009a1212143c97507622582136c3a707562542039c34900e507fe41b8b7883831d4c52b4145876a287a08ac99509222682057cad913a20ebc5344037806e02bc2af8f970a1a212c08a85d50aba157c378876511c64e5a08ac05507da15742af86ef272e313c8f881a3109102be01b850f0a1602bc3ed81ff008e032c312814503824a7c15684b504d902be057850d0de2051408a8037092e15c20fcc407005505160578115006e151c0a2885f25c6032c05482b911620acc0fc8235038212c422186f70d960b141cc41c19e2e02ba0a2c037015e151c08a82870576032c05480fd23ae213c15982071f1a14340e086f1096a05141748825109238c215dc0af022a214c26140af806e142c28783bd05760ef405784df09c200dc28686f1022a144c2bc85190de20f22289c853077a02bc26f84e1006e1434378811505160f2624b855b01ae05121dec53d015d0a1e12291ad077a0e6a057c50f0a1600dc05782870577011c25c8277207e1b22143c0af006e14343788115050e4f5c4298512850f02bc01b850d0de20454143846b092e156c25a80a4850f02bc08a850d0de212d425982870d3a0f22143c4e7057502be01b850f0a160a1c02380cb015e03f495593cf055a04dc1cd40af806e143c2858287008e032c438890d04ee143437880af2642063418b84e709ca091c15685950c3a2832057c0cb04fe02bc200c0870a390a1e20080372636022411f824706be045428686f127ae) (ReplayFast.packedGroup 6 0x2c2404287908137157c3d393df0aca1504204844280470234011809b17262b541c080a9170e0f0c5c685ff1726179c1d08a5925262a7c1de8b1110f20a64063c59f07cd02a61e18b93171a179c56a83a114b24a4c0e0409b80460e8404d8acf158a223c56986010bce19a47b687e70fc61e7437989d914e228ac839836f06fa2b2c50990790386085410c83f30eba1b6a04dc5f700460e8404d8b8b16de19a47b787e31e1e1f9c3d2808d018e2e141e18a5701521ce443c8129277644045ab40c780460e8404d8b8b16de19a47b787e31e1e0f0c396840681530e841de84068137008c1d08381013602a40638f231f1e1f8c78786f30eb21f32063c09b025e2db2054cb6d0cd2008c1d093a710be2184367409b8702008c1d085e707ca0f0c52486950cd250b43e84023815221e4117802316e224744908ad517262e3435c86470bce0e0435e87d90fae1e943ce878f01362e1c2cf85ff27764c9497b93230ab215fc310868916b207340f2829302360afc1fc80c726c650048858a588137008c5c98ad5070202a45c6809b036604045c988790c8e179c35e87d916b2185433e80fb168506ce04d802317262b5405488790c8e08bc373808d020206cc0e0c72d153d0406491810083672e342f38b710b2a129465e873b1de1026e0118b9315aa0e0405488790c8e2e342f386e714b21814108872d059e04a488084a516b20ea45a18cbd0d85008e0548879045e008c04d8b8b159e3c8c323860710424194585409b804602a443c809b15a62ac42cf82e1155905162f386470c02245c8be87d90fae1e943c781448137008c054887901362dbc5c285f70b3e18245ab9101168204a42f481ab14ae15942f883f7091e1ee43be933483570ec478887388137008c0548879045e191c2f383810d7a1f643eb87a50f3a1e3c0d588f711f62dac2cf9323264a4bdc3dc93350d12079c08d841f013506ae1c086470bce1af43eb878f0fb21e94300917d20ca2c240a2c59f0f72133c3444131888a44042b285f1079a01342ab84310f663cdc156839d00c9008e0118b6d171604be3968acf153210bc5854023815221e40118ad30bee19f42f38647111e18042af822f24fe245c28f82210fae184c22291010f1e0adc09881db14e21664463868b091e0cc4244870b260d008e0548879004617dc396891b045e023454e864b089a295c8938eff020216648308b4b0f8e0cc4193814523421312011c0a910f20e0432385e70c0208bc832872d15f6179c300927f0a5a19f428f83e5045e191c832855f036606ac09786132652440432c8445026a076c32180230dea16bc16341b3942a21d40808a8c835719f432389170fae1e3c2f383e50c0208bc832927f025e184c9948101149e459426482fc825f179c300847124fd02a609780a916e22b5422a81ab153e06c416e41ab970e2e4c1c08b8d0a3e22f43ec87770a822d641fd80a3168502a6097851f011a06ac26f80a9159e2b145698ab10c024f943f387e30f4a1bcc4ec81b314e102a60d5812f0a3e02a45c58f23070221847e040a98356137c097851f011a180436387e70f4a0d1c5c280a9036719740d9866b0b324c62054c1ab025e0d1c5c28b6f09be147c30086c70fce1e743d2879f011a0dc454e81c101522df4329843f0b3206ca21fc6090a822d5a0d9c67308b502a62cd94090bca06cc3118b5714120a4c05493be868f137c28f86010d8e1f8c3798381145506ae097851f011a06ac5678ac515a64f943f186f313b20ef453841ab825e147c046834716da2e2c33483810356195c33585ad03ba2de43a885ed098506ae3348913153206ac327928702022de49d38570868f04bc0468347077b1bb485743478c02147c1b8834716de246c54e8669089a1b1c52b87e71dfe04043bb83f716ae028c5a043478c02179c1f28347250e10fc2c1917d074e19a457d4347942a2924327942e825f1bb42fb8455011a42bc1cc8ecd1d6a3b2464983bd025e2dc456a8b93153e132426885e70ad904be2fb808d215e0e6475a812f19263b2464a8ecd0ce6137c2418347247a19941d38b0f0bce18b2332c2210aca3c2c907462d874e2bec53d858d899215b632787f28907023433993fe88ab17dc37684550cde157c0468343068e0e6475a812f247a449c77f885d02021a7c83084c488ab1bb4337808d0d5a19741cc8eb5064e04ba221c6cb1e0510fe327864d152906ae5c68acf14a606ac54c41dba46a4cec0ed84090d950b3e2f383e5271e18b2163c40922a502b6160832e811b02b404693e0845f198433241ff843a4eda097c6cd10ad02b60468879015a0a3c373812f026e440425384b506d24dbc2ca8647104219849d386bb0fa23c0438b8f6d0a3e1a4a097c08d0dce21e4147812f0a82129c2fb851f0a3212d41b4936f10421f042ca412f811a1b9c1478081059e02342c6828f01021b9c43c88ad0f624d7409791010be204a425a84b1057201941cd839920f219443698b8d171607fc567412f90be2d2c110843f058e19849d3862a804719f430986430046120a046c22f0a860232052c12f2019023632a8443036245b425a84430ada08bc0468b8d0a82129416380a4811b110c5c98ad5070202342218b93171a179c1178b430a822d64163844108aa1dc43ec86c08d9b21ac9a88a1c8b7f371c09f8e2289bf19a43338b6a8927))) (q (q (ReplayFast.packedGroup 6 0x11c409483e902a604c47518e8103e2045c061844f16162c445568b0f10f229ec0d585e70006083c0db444f8ea6113c2a884551d9111c604d838907d2026c1d481b9013616fc8d0845b896a444a22ac4b508a74a74032c56900c9113e3a985531d8911360a58dd8888720ec0a087de887f050c6d342c78aaa4e4c716410982120b1c6d8442f9bd205046794417883e1094770400790c621a40e5800706d110260a7814319d5101e06181b6880b1a1c92b43f9889e1282117ccdb045d0fce111880087d314f404d42e99ef20ba4429407f80a601fa1f3cd11028238521f0c5551c2e050468942dba1ea154416d43cd9a0e052c6d543bd9ef2176c42941b9813606e428683aa837306e437343aba6ee026a15dc23d04a2178214bc297164907e615d81f909090ea64a08130821f010408743a38f5a09741d38084840f09143d0820727a904d609a88e6873b041404d438d808200fc6a6438992820e621bec54708a627a21acc043007e359213ec55504f90a1e6e0814b1a4d09761438594826b050c0a68da08263097409a813086af167c2d38a5a868f12d427a40858a06021458543298852162a193cd43027e355a16cc2d9151106e604d87cb078e04143df85492572041433b854900d213d40dc86a51eb90bf6387882685b32264545424d954a2c92118d1c92342048c7a38230842301fc34c41c18346008a09ac373071629ca04dc0230346070453c81c11506008c108852103820b6453e83fb038204d404d80230a86205c1cc8a6f07023aec1268417082a0fa476386c905b7155476042d9971e04d2108c09b14ee07060e093e1026907060e08b03072204d440b85cb1556289c57f82110bce000c094940683830b6404d81c1026a205c1cc8907164e008c29084950a86129476042d9826a0704011852105b20e6416d93e10722193c2a185cb191e2acc517932d15cd0b6e16c83990382026c011908d0fb21e741c88521026a180c24a884d06160a4c2cc83910a8612941f042d9902e04d20e0c09b15ee0e4404d813515be17cc2a1881707322aa45798013010a129475f8ec1191213442c64135826a29e409a8a830136008c09a8a8514ee29d47bb85f30fce1f8c3b886f31e42053c85c41358136008c28782d90dd604d417e933f0732241c19383290fc61bcc8468b2b05b613fc75e824d1d9104d616c809b0046143c99f8907064e07045768b03026a2c020e0c34715ee2cac0e08f770c961f943c791270b323d5a1a3c6690c9e42343eb87d10f1e3c047bb86c715ea18347ab932b14490c9e2878af9165a2c14597864b09fe3f3c57542d98136008c16c850f05fa0c9c19487e70fc61ddc379908d15ee2c842d98ae886533f047bb8af0864f143c17e8af9165e2c8c84687d90eee16cc57542d98652241c16c809b00460c9c5768b051606182c8938aff0b321254463432781360b6430a80230a1e0d1c1938af71eee1f9c574866f01f62c9a1a3c09b0cde0b6430a80230a1e2be4597908d0fb22bac07d8b2886533d6c16c43278c9e423411387d124fa2bca17ecb0516062bf45bd908c85b3026c011933f05fa2c145138aab07620b6217ec399120e070484687d11e021bb417e8f770eb62bca17ecaf9165212542528ec483832cbc51981c1156d026e3e5809a85b32c0c555848b144d0aa6330864705510b3e323822684331834783413194de0e04541409b8a82026c880813700461bb41cc813114de29e4541852307023b32098c399120e04c204dc09b13fa2a141c688cb0a820e7c597821915723c5415f820f0fa23c943ac835881374cdc04d42c785b239e2098cecd0aa2154c7648ec5096a4a74032409b8a822ae454282bf00462cbc4658add0dda2ca484687d11e4a44040948aeb26fe0d541ac849b146a0e842e2830b02620a4c04d42ad812a4f4c04b42a38286053c67a4231865e0ca48e385bc845f36cc68c422187164d9c20287e3198a1cc2047c08f0461086609b82d1230508562d38696841b34b40a08e2283b7230c5cd41c18cd21de209ac67502033d9c863408d8702179c7b783e50fc61bcc34a40238046205c046802301e3150ca13408d811a008c9f0854301e217f47e140f18b960dc40788a71153221cc4378a9d14f6285405ec3a3017903c61cc85cb0caa19b41b887cb280e03c425281c1042a17ac9b082b3041a39f408087b481e3150c1cc85cb0d020dc41e387cb1f8a3bf4a03873f094a17642ea813525e6435c0d782bd038208540ed885510a2295c52887b50266193c46387d51d7e03c42d185a105463f6a10ac54306ad076e1b8839903820a640ed820d95a61eb441441db8afa0e8c41c90c31e6e0a7a0e0c4a5155a2c3c585808515c228a4577864f19124cb2097c63f0d5902a61648366804702a4011812f16222e4c5058393168617cc35a813722022d6422081c105864d6452c820d2606183c39a87370f521f64a1841c19622282c5c98a9f073e415c99987d914b21cdc98140a9804604bc0ed80a916da0704161813726b2440437682b3092612941c48e9526de021420287148153076c097802307720b0c09b872d26b2440437682b3092602a41c483ab1d09076e09781db159a008a0edc12f0dee1bb41cf82b309263a020e0c661014a21e20d9cec91bf6134c766412fa66e008a080c75725aa1f4a07dc5e901f502a65858ae115de) (ReplayFast.packedGroup 6 0xec1cd82c3096a3d2c321854d0a3e0d7404680bb056a11fc2f183a1032e026c0d1898d0d6e262a05dc0070cba0b0c32190c1063e0acc05d408d87421e6c2a6800705a6147c43c81810516382423b847f082e1a1c0dc82611062407c08b831f0fba0f7c0464181932626fc4de85f30d6d021601d8519093e4ac4866836f012a025c0108084822b04541d4413392fe26344bd89811312261c27f93fc825b434441340a9835610cc0dc80a9164902ee14580ba815f21b427783e107cd023618f867f2802153423f887a810b0da4033851f051e041c14582c7025900f62ec85d304ee062201dc00700764294375403b807a001c01d823d04a2091428c808d010a0bac003865d0a2e15042f08643015e452c0c4837706460602057c5170bc2150400383c30e5a1872042c08d0a32001c01d8251072a19742a0808505c6190c187825d08e20e8c1b44085800e00ec1ca8084811b1464003803b047a09441228395015e3f6417580070cba190c32f83510a9a4c5c04640af800e0d4428c8007007608f4128824b048a0e542a68471262e0fa41e5825d015e0b04141883f0a0e44ec1084085858220fa01dc03b007b4294003403b807608d41238007072a0dbc01e85190266021429e84b5004603bc22187c4826702147a5851f0a2e12d413a884f0842110c0964085a26a129498b92a8807b146422a403b800e14641ca836f08aa3f6417582f5026600ec22a853d0046150425a803d00c602142218ef0807b001c32e8187007900ee22a8f4b000e1974321865f011a084c12b85cd0bf212fc07a803b0842018c144898708b610ca01dc21304ae173481188cd041a4b2c1a8854d007611fc400408d9e960232099c13308a902361e5842100c60e344c6897112a6262c1d8808c8267001c32e851f094a150423a8f1708ee190c7a5820d051604cc031897f131a261c3ad898a841b0f2c18f824281531a1c3e2403d830a054c321831f0175001e3788007007a08342ea90b2800f146401e8007218a001c28c8231007a130c7dd82ac800f08c41cf80070a3200f428b82bb0daa42c2003c6eb0a3200f4054803d04620e7c12884710496000c24b836f0a32452c28f835b000e468425a839d097e130414590ef20ee190c09690c10cfa0c7c1c685b105f2238c2aa8ef8800f00f4118839f04a211c400184970a32452c00391c7061a0c14860828b0cb20e349618282800f000c01e8231073e0944238851906d2145c15d8217092e452c80d82d907d24c5c23e8007249a19642d8828321b60e32003c0030516001c1c6831f0506216c388412d825a21e2118c03d0a3208c432085dd06da0eec3758bcf028230d2118c2310a3202a401e42318a3246cc0db803d0a3208c41928003236642c41c490c1073e0e34217839687130c3c0918388885f000c86192a9071212fc260867d121e3d542494397800608c401e8519218246cc858838d073e0d74192839709823c6a1cbc003046246cc28c803d21620c948d0867f0cfa0c7c2a68517072e16c42fc82b50177407c05d81aa872f06e4219889708ea3cea1c6cb25139e27444c3896106f319845c0432587761152151c2a31c2508c619291a106f200f41c686ef0da208c440d438d8a320c948d0842106f314648d981b70a320c94001803d2182436c8d0828b073e02c423b848108f6093c79d8487098216c433e8710864b1464378849e85bf26cc27f89be8433258c4ea894d0432274a05dc42f089e02ec70881411a1508362ae855f0b621bbc66581df8e3e068c42541c9864a464c0ef413390f215e4096c9b9137a0de44df403d807a04b41cb85190de20ab4208412d8a3200f41cb86f1036d03de245848281df1f7c716403d87321464001813101ee131c29d86eb098606dc71187ab1d9203bc8d0914b02321fac16a881d0fb637ec1c68d7b0c9e1afc15f812d007a02e43eb8133097e1c6c3a08eb7241607b416f40f7873214640988003041a158c2af85cf0aba19042ee85d50c7a47e48ee8c29240e452c1ce91a1096a1f6c010807f039203dc639825500de10fc2db8f3d2126068c26e420d873213448d0820d0de2137c250853f073204c42528ea305b23b12106c1310a32000c375854d041a37ec6498c971c461eac22c914b0fd60b5440e8ec91af6193c35f82bf21f21f5c26c84cc89bf1304268c3990a321326378841089871bac20844a18246236a249c89703710b6641782d9010910fe36b8878882316fc208843e88e3034425284751d3909766e5813f1c4d08468f7821106d216649cb825d0b6219642b9425d8a2e17842fe85990662147c1f4858508e20c54322825d0c4a20ba108c0d1094a489423a80530421122e0af81591bc1120e6fa81551c3902c605993d3016111c641687cf0a99116e2c485b088ab1b9c24f444f9abe050466a43e98abe111486743a98ab626e21cec06900da46ea009c037002506e669e81411c61026e04d8745135d06de0db820c81371f0c4cb407f8042412403f400381360eac286809b000625041d581b923920fa425a8081073906d690881b504150e761cc80648713130482242d986660b62107c031006a373a0dbc143029e33fa0d5ce1b0282347a001c39d01360e240d580030372026c03280cf0752019488885be8357026c1f4845a800706e404d86b30372026c319809b0712026c4a081b9096e)) (q (ReplayFast.packedGroup 6 0x1fba0c3c00105b90606216914b064d05760ae838b129d05764a38393131504ce160832a81eb271c26780f48227191c9d587d70f1e1f643ce85e7138e106c3bd92f72646010c0f2849d022503d633180f4825f167c090c67f22f1044e08d8328816300047a580b1051503e6000900c81eb17fc9cd40e1870240ea05ec0010a15027e0ad81611bc1026e3f6815b110e378a048c09102ce2092048c82502b605946ac408f80024932046c00121c1022e000916c80ff0b4431b839880ef18ec097407580ea25bc4c5407587220e2c4b440739fbe1d2a02fc10b02be03e202ac3750179014e20f859c8003000404d404f91f20b14455400180a612d4000804f18b64a748ee404f80be014c28680010bb618e40278703008e015c0e984a6809f014c03986a500aa017c86a80770abe1434000863d0c82158c31c847900ea09ac03f804f053901fe2af856100a614349f985d50bb606c43c9848d008e03340ef805308760e6c0df878880eb157c2b080530a1a4fcc2ea85db00ea06c43c9848d008e077c1cc40758c7a20aa039c05500be435403b80010baa40dc0d880530a1a176c31c807300461c0c2918527008e074c47040738baa40dc0d8855f0ac2014c28693f3087618f42ed86410c7211e43c9848d008e03340ef839900e61aac28381fc80bf023c02ac053000210ec8cd40018122014c286805f0002014c31c80550d4a3f84381405580aa017c86a80530c3e000401185d5206e068c28740558002000c02986410aba158c03f807d00ea015203fc33700bf023c28c805e80eb1a9479f81c704d5017e0008053000618f4320855d23ba0154352826b0496184202ac001000601fc3b1400180a6143403a80530c7a1754320855f0ac6187c0008c5b00ee435423c8793036240dc37286a50b1e0224135804f837e0e0a000c05300ea187c2af856127e601fc884808b0d4a02340ce80010362013c0348080809f190431e855f0ac60e0a000d1bd00be013c02a83ed23be1e4c65c8c7f1962331c5f68c2108be07d40ae8000811b01d419b408b80ea014c2ea903701c206c203ac08f0a32477402980750d4a07fc376407580fe022c047863d0c7201fc35580530a32175431e80752296027c2a686df061a12ec08a407f80a612d402986410aba157c04680530d42175403f903703621434070c61f0f26332203fc053096a01fa048c4b500a501fe02986410aba157c03f808d8006141c684407f811e014c8a5809f1faa444404980750042045490b84ba80a7014c2ae855f00fe038404882a7011a20dc2e3805507da18f4660868f1f3213c401192cf03f626a45a48b3902262dfc0b08bec811b014c046809081c301fc029863d0baa176c04882a71ac6067402e804d138607ec24688fd222a3302048c6410c72142403fc51900fd02361a18f3480ff014c31e863900fe1ab40468091009203842e18183259e468439986ec812301fc31c863d0d5a20dc029863d125e1bb436c8120811b18f403f883708ae014c34086410aba158c0c0813307560bec4f180f5012202347778fe282671774320836b0b3215742b1821902660bec0d789e32402061c0958ab71fea2aba0c3c41323ca2602099c055234204c46468c1723ca109406d8155026610d4849418180fe20dc31c863d0d5a014c2ea85dd0c82060407a8091030e1b64103828d202243ea0c3c07f0c7218f45d441818c7218f403f86ad0bba19041cc818106d901fe03f818721ee1bb20c3c21100fe1a8c2ee864100a6061c1b591d304320d0c02a855d234204c460b8c3d23ca32440aa9258830f048c32082f11202060636c86ec80ff014c03f91ed0c7a18e4354820905e207147ec90c1030d01fe31e86390d52014c8e9820d0302033c03f42198bba19041b58c2905aa0e043f5407f80a617748e985d50b9e025c90490af00fd08362ea85cf05e201fc10680928427148c29388e084230d0c1d5420d8c7a18e47ea86a883ff177432086d906da20fa0fec78d220d077e2ed85630ac204ec31441c58bea0e7a0dcc2ef04ad06ae12581c4830f3f5415c41818bba173c12a8fd5012d04ce2098c8d182e0a5464340ef80ba015c25740bb81ce1d0a057c24122b902a60778143205500ee01d809b8aba157c37881df272d023e28c8076811b18f432091ab03fa0caa02fc10b022e305201ec185259d00ee01e800700be00ec1cd4085937e25cc1d3898080bf1bac368917e807b00ec0038519010a026c0c390cd007a127c17882eb1ed100f6042809b0a32001c01d90cd093e0bc40c18187096a213c08c82f5097e1e6c0d580f505d6023c011804705a60e6c18b803d25ba177c1118063011a211427e805f015d026e042809b020a026c01d839b009202140c28519062e177c00380231ef6127c17884b501ea12fc1bb808d0a8211bc20a80ef00d601c421a81ff0151026e0428519031200ec1dc839a810b001c8528084811f389c0a08d32810b001c1a88084811b0e6c18b891507e50216003803b07360b0c0428f4b0a32147c04690cd012a0a2c111836d0742023c0d18132811f060443c408d810a12fc003865d00760e6c16184b51e960bd417886430cbe14641b7851f0356023418b8421109e174c10e821905be1a143b6809b09fe25244bf89b112b2023c4c8409b937a2604110895a811b001c04282f5097e146417881ab0cba) (ReplayFast.packedGroup 6 0x196c064835706b901ce25a81ca80db12d40058d6f007f05f40e54031806236c425a8e97001635bc0c18e990aa200ca018c00b1ade05d4016400b8062386405c803f02a6000c0058df102ee05e47428e9900da3a5c08c85510046131c0388e95253a345c32d8375029e39e40318e81097e069417a8e8b0e4a204490540718aa2046423084290a0a1e043c2878b245214da036c0311c32002c6f881791d3212d432d929d1d2a154c019c1050045002e001865d0062386405c80331cf20dd494e8e9500da3a5c25a8db1029a3a0417180711d32002c2a981d31d1e138c01140718006144401d406d806238640198e7906ea4a740218e948067042c00182d30062386405c803f02a600cc25a8e9700863a5494e8d17029e3a0417a881100da1d1c38d833501fe068c263802280db482c1ad40438216054c2aa84290046131c060403380060b4c0a982fd1b6100c604c815302520c640188df10316036c00182d3028600cc0368e811c8239e401d81ed0d020ce2018c031063213040474031863200c409480991d0a06241378e5f06460c4400180330982002417581d28063054c2a787090e32010c0188df080db000c0a182f11d01010e021831d0632010c0948099031e0c8c18881431d0200ec25a84c10d59010e72f854f0e121cbc0f18e41006704a400181cb02860bd47404031821643c2017c07100da36c40178e9700863864019833103c2054c03180311d3205e46f8810901b2080c2028e9a8063010c70c802f00e200cc198806300da36c40188e970236078403481530aa222a403981751ade02e40d287230e4a1bfc90584291d16202c74a4073805e3a5c2a8851f00e200cc19880631be2134c1e28afa80e301b46d8802f1d2e010c70c817702fe05ec6f88e991ade005c03c406d805e3a5c0218e1903c2054c036817702fe05ec6f88e991ade134c2a884bf01723a2c212810e80db00cc0178e970236010c70c833103c201b403184bf1e6e3a2c1698035084a09142a885551d323a540be929d06360be2017c06d00e2054c25a8db1005e37c40398515098e000c169812c80e700cc25a8db1005e37c406c81e102a61a04039850d008638640bf8e99096a008c2a980799d2a4a7432d40738662018c03c402f808638640178033066201a40bb883d0ce601cc335800280f337c4086833a808b3a5c25a8318808704a4017803300e2054c021831b1ade01148cd901e808b02e408b812903c201a40388e95008a407c03c845921da1c2437f8031006a0d6c6d840799d2a045c03c80970126009420784c7040237c427584e51d323a5c3d18351232d080605c80db237e1c6c0a1832d1d02092c7204045884610a474584b11d2d010e8a5901c805f00bc80f8033022e00bc70c8e8f008a0784034805b00e2054c8cd914b05d23a546b788630046107493585550e123a5c37f84b50962083a017c2011d1e01a48888d171be200bc74c817f0412135c74b84b50cb500be05f802f1be200cc0f0815309b608240bd8d6f08ca494c38487190aea1fdc0214209806637c4086833103c23a14031840d0e3a000c3a482d306690806747803303c201a40a9817502f235bc74c80b908ca444468b802f24a61c2432d8575096a3a5a019ce7906ee0e0c1a28e8f1d2a08241bf82011c8201a4038806d0b7a397c0f0806922223864088803280870da474b4033818a00cc02186fb0e0e306c19b43459cf20e0c74a80c504120ddc1bf82011c8200cc034807100da16f472f804303c20d1437e8729222238641c484bf06310e2674d8e411d164a9c1128096868b01a402d8071021604646f88e97068a20f21c1c37700e2466a1bfce9b0856109c74a91a91d150dde73c83759a2e196c80f814f24623a021b4c4b51b610d461a8870886bb1cac747435b897e3a2a16ac02326120b54925435780160cda1a8c7850a0907de17981f6866f452c6b743258cba0952122c247004502de1228df1016e058428c8e98848b054c1228e9902ca35bc18fc25d2296196a122c15304ba14640e541118232045c08581111d2e39e46f882451b610c5e10485aa862b34ec2a88d388613091c0014305861213d2057c0cf015d0be63419400825b04b43de42f782ee09720dac03b0a3902f605e825d0369031e2ff80c685df191c3309356810f41c404380b285db3f0479142df8ce207f2130c2e704c10b760c3800285b30b648b38a610b4e298a16cca5f06ae29720abc2d91a8e055c6d142d982ca056c69f42d5a33a121430993f2858b0b1401c42b99db205846ff409b8fda059c04d42ad85720ab20efc5c1283200aa043c08703bd0b462298410858f027c71042c5a0a61a7215dd30927090ae6298853315d90ade17181d2856b035434e42ad960a14bc57c42a7811e11aa14ec25d093d0a56066903c851b091c1cc400180020aea144c00106fd0a0e00087fa84ef0004176427580020ada130c0012311035e00080d6849f00041274239800208e211dc001047506a600081a884bb00047a5425580020c52123c00106a1091600092468487000486b423d80024c5a11ac00122fd08c6000846c8447000488f422180020c1210cc00121590846000914c841b0004852420780020bda0ffc0010fc107f6000900a83f700047a741df800217820e9c0010c85071e2f39334838b00048b141b18d8e189c9d5419d8002)))) (q (q (ReplayFast.packedGroup 6 0x7c41528407096a40ac22b937281b33a8c0f381f103ea399c74081a91d9d034e767831302e2088c103821124e902ee2738218816b14142638072802b10dc069801480ff2bec2988b108027004c7fc807f0de1004e33b801b00fe14ec06e887901b2097c00784c70dc2004c05d842d208e0eec123837125fe2124186808f063a08bc25984bd079a0d6408b82871a46079c3438425045a162c05a93a11025004e00980bb851a01fc29d86772841004e03f853b0cee1b841dd801b00fe14ec04080cf229619dc37080dd01b2003c123837125fe02ec18e8013064e05b413440dd84ba0d1a03fc07f0036011206cd3750036003c0ca8a28817b068c007404b8a4e012c3138fce815b180c05687d90fce06c2056c6710c061ddc3ce8467038e0fdc2cc80ac816f07ec82440ada7de095427b40a9818a1174002409981da007a04bc1150269021632384ff0109025625286f11de502162908fce80ff49742a28655011e1eba02dc34f02de075c02d40778612008a036c16f04da016a02fc8b51501017616c82991095016e0b78ff71319010e291800e80330064021402f803200ba02cc01903bd015e00c807e809f0064132404d80321c32024c0190e25011e00c86f880570064318401f803200aa00ec01d1dae1554769401d8aa23b4200dc20d0005006600c807700e6007c00d801f008e0134077801d090a01dc0368802803f012400c807700b2015c02d805d003e000c3fa8807103e208c3278226803f013c023804d01de0074242808500be007a042c01d01de01340238095108d013e023804d01de0074242801900ee0214484852111e90126023804d01de00742428077103223ac0018847012a01dc00d8818803b013c024817f003a000c00c807700e603bc02c805d00be145401d80a88093013c28c93a4803b0074027809500050076027801b8092000a00cc3070a6a1bbc12380ef00ee013400d8019003a011c001800703f2211c401401f8036006400e801f11e225b447a82a911d9025602f86ee81270b241954085842601ca03cc76502961d9a03bc15311f2065c45540738046003a038c52327ce0bb2025c4ab0d8d012602580490cf20f1c056406d87a6013403688150a6a201c29083fb1dd612443ff406d808e14a417f8d8d092a066c45c405f8096012433983430265015614e803880a3213413380a2808b14ec2868655017a1eba021c0eb0b7604f201fd3531d9900c6018838107162ad2018cb2b06e62b6a017c65d0c62074a014c297005100b604192fe80530acc000402782aa37e2012c16904ba055a010ce21029a053c6d18cfb04ba452c0b44017a61628a2009c2c71c4209740b28180801f26044de800f12e60b241c582430025003e4de8381002619cc008851f1372061c4b5800f137e14ec29f89a91336260489587d90fa21ddc792921f12b6005c4db83fb0146264a00bc619002214fc4cd851f137203ec4c9400f8c9e0e044dc85e70022147c407860122fa0f942c192810cd2199c4ad83a10fb226a44db879d001d004e4dc85e70022147c43c80070e5a0834079927f137d00464c080111336005c16489b9048621e44c98115137a191c2bb877b0026256a008c017174626fc01089a90cd226e4164824310f226f41c582e1028a0de42cc80108043005c13981c5174a091c1e48878802f26e400b89bf0c0202144b98373101e26f42f382ef0c5621e4313862f0cbe195482f81290fe1005e4b989b9101a2024985895b00aa26f2009c291136d00464ad9127136d003e33f8fc703ba3bfc30a81d9043e102c38286f5020642ea005d14b036d00060078e1900023a5c0058111016e12d46d8865b029a146494e914b1d023a6474a8d6f08c2154c4cd8485137200dc009847905aa26fc6f8835f1d0a48a438c91f2801f0114000c00f0002146480f4001801e13ec0058111016e452c6b780b90a3238640e5814304ba3a046f8803b00223a542aa827d1012131c26b8e8f09f6004474a84290d02452c18d80010052009c07280171d361ac40d584391c81005e21a80168003145c91986b100ee00840128001012900962c2847d225d008621a8025002f48ec0fe40118d32466c010843d24661ac2007c0b700163a642a8800f098e134c6f892cf1b62072c32d814d0ff23a0411580631301003e74c855109f6002c05b89a9001e0044279400f87ee02dc74c8551001626a427d811118e231b40088df1002e1ebc43c84bf09ea3a2c32f86770cf610944df89b70a0a3d243c1800f01ba037c3af83f12836192431a40179b62072c32d914b253a35bc00b8e94802302dc005831f04ba35bc6d881cb0cb60534073929d0e863a0474a835f00e23a12005c00b1ade00bc74a819900223a5c018800b1ade00b470c817d1d3215442798022805b00b480e402f80223a5c01880431be100b60058336802312d40058d6f005a004474a8553007e3a62008c0311be2002c6b7802f02a6004409281271b6239e4028806323e61c743a48147029a052c7208e8122f6345a028c00b1ade05ec0e5402d801635bc017806d1d2a004409281271b6239e40058d6f019a0534740805f00a202fc68b802d0062002c6b7815302f640bc031810880bf00c46f880d9001635bc02f813f1d0a05ec70c406d806237c40058d6f005e031425a8db101b201b474c807302f63a1402f8e79024e) (q (ReplayFast.packedGroup 6 0x14628c87a280970c3c13a404587360012005c00b051500d64c3897b001e00d402f897d0096147c2908051008a25fa02fc98b12f617cc01a86170a7e3c0c09480510cda4f6c0fe83a106c60af44b88413070d0146007849b13162624378877b00d9012e007897b0936262c01a897d0096262404a80850a7625fa025c97d12f6003c4c5805f0146180c24d85f3006a19b402281fd12fe0af40288599009609c202fc5f30ee61dbc3798f21029e28aa028c3f707f616444c2404b8b321dd4028898509aa132c2d68447130500d64c689870c02017c4be898b001e25ec2ad8463006a0a6c220804b12fe262427d8655015900d601a898a80bf017c0078987131a1bb44c5807b12fe00d6113875b0c9a104c01a815c80f7143416f86710a720c14359405f930e003c4c689891316017c4bd897f09361dec04e898480eb08d415d802e806b00d439e898280db1b744c2405f801e26243238227130d016e1be8011026100960b7805b12f1004600884b525761bb4032401180be004495d80250dda1ac2012c0252576094c0d7916b0b321bb425b87a3161e3fd458340258022009402f86b125761bb202fd16b04a600441728242804b004495d916b04a6080c21e85b50cde1bb49ff82e503f9004695d821700be009400882590bc6094c0d7916b0dd20004374800507b207c411280c3022e01b44598ae7162a22dc15583ef0ad501b608b82d3042e18fc1b283a10cbe01b47b78b2d118a232458d82150cfe50042808b0480db1f8c379806d16322b8c8448b1680db1f9c3cf82d3095a22fc59588bb120a16a496340118022009495d916b0e5a1ba42d88eb1096e212a012c25322d60c0c02f88dd00da0094101911728062e6493b4025a5761ba4000800500be00448b5834f00ea00941ec8eaf1e1219f402e819280eb45ac02f92bb0dd201b433e884b00e901b695d82170dd20014008805f0c7e0dac25b918b1e6e01bc03384af0f460d2a02fc01104a645ac02f823506064684049405f80224aec46e916b04a6152c18185930b621ba403a81db00be01b44254075800a34f40a88ddc80db0e140274011a5760044374806480bf017c126402580020f64758402182a6008409f802480a7032c7849052809f1b9c00240418dda0e640988004807f1b140364035800601d2019c125051100560ba93f88023048c1024009a3223c240e440058012371c0028dfb0022054c0194011802a3b340088ec5000a37ec0b08553001d00ce00182d305f900560048dc7027e1464711401185a200260648009097e3ada004c4fb01ba00440028dfb07da109400a8e81019e00240198ea3024600d418b804f1d7a40ac26b8c192222388a01acecf03de07a472681f71ccd00ce00881ed2492393200ac0c3001207c400a8ea2801313ec0088009000a37ec085804124161c6c019902b253a388c8cd80db02aa10c490c8ebc806700146fd810b0082482c3c38425006a014c05a8ebd02a6096ca1a401583e607ac0f28e4d1cce0bcc06990488023002428c81b680133b3406884b5000a06cc7648dfb1d9a058408584bf1d6e10940604005800a00cc0048023259d0026019800500121044072803f00e5001606f8ec90232131c0048ecd0aa2004475b84250a0a1e1439187870ed21e04383803501b2001400a8ec5018a128c8a5831b1af600fc19480a1034a0784150825f1ec63a02002c0091d9a037c76485510232131c0088eb7084a14143c08707000a3af406c8d2d017e0fe4762807b08e6033495581b680f703640048d7b007e494a008c011229612fc0324015800a3af40cc801180123b3406f8ec90aa20042002c0df1d920024766855107ee00141058878800b02a476284c701be3b2420f80d90232002476685510a0a1e043a783fd07c60fd475b84030f0e005400280c3017e02e47408d2d00f635ea00ac1e10b4a02bc00a8ecf0002484c0f58e4c8153131c06c80df1d92107c08c80091d9a154428287810e9e100c2bd83f51d6e1e1c3b483f71e8a031405484a303c2168c76782df1e09037e0048ecd01be3b142a987ab01ca004601f8105002103960ba825d2296019206fc4b505a1036606c80df004600ce019800901ca3b3206fc0d9006611640048ecd01be03962a982d11d89037e0048ecd001e1c9c228935281b311640048ecd020a03647648551001e4d4c0b3815b0a663ad471184b90f760c3481a84b71621036622c80091d9a139475e845d08ca3b143718d7a8067097406c803281bb02fc05c8d2d229635ea06cc0091d9a03462a880c9896a3b22057cea303da03647264009807a09748d0817903061eac32e81b7063635ec76480b9023212fc06e8eb7006a002406884ed0f0e09dc0e98fb91c9a0b9c0f68ea2801300f412e8179097e3adc01a8185234206dc3d58ec901ba04640c18d7b01720c6c75a82d30192002475184ef000100f628c84108013032412e811d007a46847a3817900120bec05781b681932e242088325234101ee866822500f6032441c82370492393411891cf0466097c13d8ecf256606647338eb71d7a069c953910f03a103462638ec901ba141481582d1253a03441de825c81bb1064214919b1d8900261698eb508d2097c75181171c4605640048411036e037495890cd1af620140b587070e4206943d5902a81bb05642348ea3022e089412080010186) (ReplayFast.packedGroup 6 0x4c8c0468a9306662c12008c011017e1baa008d2f9004214640084021872a085c97c8f4d01fa172405780210a321a72010c30d05ee152a008c217072a3d340088f090b92091c8f780af01a21a7200ec00303461bc40228b03165e2cac29193e709fe1f9c7f6879d16321c042cc905515d1005e04d818d015d004e14081610fd1003e00180af032e1fac00180af007e04ac1b880190bce003c1d084f90039003e010802506e20e6400180af007e04ac00b80131c424f6c759805f075e003a009c519004a0dc41cc8003015e00fc095801301ee38749678163030100861b88399004100fe0018074804b000c00b803f0c9e02bc03a82bf004a01c41d28b1080e34ecc2f98b42807f02bc538874d153d005e1b88003015e005c009803f14e22a7c095853307662a3404e8a970cce181c7c78b83234500fe00b801306e2000c057908d007e1f4456a8f010a662b0404e8ab11f1e0eb4556403f815e04ac009908d0fa23c9483e80bd1621005e28f8371000602bc00b803f211a1f44792807b00e22b1203dd08d0fa23c942988ad520fa2c4200bc01d000602bc00b8075815e06545564017a11a1f44792851f069241f400b4071825602f41ff8b712616292202dc37d01bd00a601484988087191c3278a8080530064021805b005225942958a568053461c28f8273098e00a44288a3914a2044c07c887880531a543ec879d0c0214ac4af8955016e13a49e0895d0b32167c01486590ce2143404f405b8086014c00c896700e229642948a47013a016a038c1c50087014c0218967149a149452c404381ca010c4ac405b94da29ac52c8a65147e179c32385ff0b3e036a029c3bb00e20374029400f8c32003c5198391141d014e96080f90de1003e00281530c2e1b54823800e80830e2c7c8401d8006207200dc1530589006600d8309048e02bc00e853b00be4c2c00c8a7f00a628bc57386f10be61954045805a803b00741238040803b02bc123801d032a29fa00ec0190722023432281c5164a0d3c0c98ba50032017c5948b150cc217b48be93890c16181c00e8b1c80e319e4164823506cd006e00d8b6d00e2065c4d6407195fe006401a8ac700060834396827516ea3c8c32f8352806b04dc0388f9e8037006486c801b102e457c376803507160014038cf9b014a00ea01ac01915ce2c2c57980a50069006e0e0801b16520064001802301c21cb40c3807102022c9202dd3791565014e7c38a2f041a29fc00c876106922aca01ac085164900961d980c8803b02741488a4480332c9c0d18b8a801f003c6bc81631d65003e0b38d74800309748a5836f0002003c04d803501360dbc06588430825003e000800f019609fc20080aa801f452c1b78001008e02a2000c36f2296020c071813d0a36000406a829504c612fc10e823107d6006400f836501fa0a1402d8011035a06f42fd40018106038c09e84b5001e0dbc8a5802500ea0074029801102ba016c0b992d10001014e04180e306de014c09e40758106038c09e836f00ea4a7c968856680eb020c071836f00ea04f2012d14b01fa0dbc04180e3027a00440ae819709c1003e1b7825d22961024012808301c604f40a784b519de1544007816719da03f403ac01109c1019e07e8010804b053c6784009a50a01d2000d1ef004a2cfc0348067019a032c03d80d3208e000478980090bb2039a000d17701a6004407d8f4d0bb2039c00082f30891000607980010452275c4fe83b5029e34c207dc0f9069901ee59f80cb23de00d60008034804b47bc07d80d300f647bc01a8025000245dc78c40fba3de4fc4071844881e737e40af8eb281cf020c07381752322016485b80671e120752062c315018a0a02077cef90aa23bea076c0c3088a20ca072c52b2705030e06187948153086c46f851c80431bc40024001800202a400280210de1000607680a9079e000415182d71e6a1ff413084c101c903b6076814f07ba343a076c1a3032a0a7c0548d210282001470e807300263cd413086ea81d71bc400040e583a619e437540ad815a0ae206fc39f0009037633c835f06c214640fe86e081b71a3481840c984f21f8c1bd90f31f923c32014c029172202ba014c0291afe28c2014c0db0052032401886f1000a00ec89b40db800600a4a028299156a00c459685871655036615a803880531bc401440c9878241bc0014097812e411c1b640b78b3613a47b985ee813f1abc01086a8812f0874838402d81920e2c1b98ac8804f027c0138e2080430d0c34d808b07321bb406c8131016e025c34d86a5005a008204bc6910d3643dc2528221244100b616d85190db214fc2a1825501ee025a010c6910d36004c00d828300e600b4216809f01ee452c36c8020805b088c09e8519005902de348869b016d036634d808a81a702440a9914b0136097421640d1861a4b3c2cb40cf890a139434e40c995560e0458140c58aa21132054c0a907b60f541ef8e7a81871e64393403f953e14c45484025807e0092060c9d503362cb205fc65d20de067497c40bd857e0ecc1aa407f80fe14942958b048173065c05740b585920dac2e985d90bbe07fc24440af817a00d2022c21b008902b60b3877e815339cc1e883d71ce1028e161825d04d502862ec85cd0372096204ac1270d4e4982049c65d056d01ee71281491d6501b69c2851d0896007a02fc1950179))) (q (q (ReplayFast.packedGroup 5 0xa3c9f9808101da20cc81e8078804f004428c84b50076130a012c83f093d007e3698018801302bc004807d01061eda005c00b015d005e00b800e802308340084017800e016a006c51d001a007c22285d70ba24e14057801702d2452c25c8087050a009402b8027077e1bb2013c44b0bbe1744007839b04ae06ec17a8098804b009c02390a104350086123800e803f02bc01c800d801a03a4121801f001e011c003839e803f111422585d70bbe4e14057865d005e023c1918fbf01660242006c25d08964e1400f800d001e091c08392e700de047c010400da70a112c00f82cb00920c840268047001a0e7a010c44b0cba00ac13587550989006e106800e8023014c007400d8486001e0299337015e0044003804f032e159a003c011000e4cdc378801b001a0edc02980af0b1e02c402a80390ed6092c18e80c3035a0b34036401b804a008402986eb266e00341db80af00221114014803f0f460a3c456801b106a20cc0da80b4807f159c002858f036900a60088006804b00440039337015e014c375800d076e036401084450a3a155c85b40218a723c5c02986eb266e0034057801106be013c010869d0ace4684012929d019e1e8a012c00d00a61bac1af806480430d7c8a58066801b014c99b80af0592004410b836d001a097c01280070dd60084056914b01aa414c94f91a1050201ac03491c90032018c369807f013a16e2012c00d04be0b2402993370022025c010c0af000e00fa006c021266e02bc00680250042003410b8f1306de4cdc0088043008228c400c86610051010699b805e804b0654519400d842e3c4c1b78053266e00440128071001a010c14880af0032245c1c787d90fae1f443d2878f1e02010402c866127324e04156812f15e1016658f8af50a663f02020c9170fa23c042f383ad00821e5c1778b5e801b01c4008802500864cdc14882c9042e0db4789836f015e186c09c813b0032003411e89170ade08e412782af0fb21f4496581cd0f4a1e7478093f7032a224c0e387c9091e016457e4071842e00ec7894025842e3c4c01d8025266e0a4405780190de200342b788c30b623b6c0b38efa804b014c99b801100320a4405786f1004a2cac5b383ad0a663b62012c38f015e017c5418af71642192c29986750b3e1f9c3f286090f4a1e3c0908b0280434cdc0108053004900fe375846a804b017c51a402180a64cdc0578021032a2cba010d33700a6008406088788043004410b8f13266e014c01d80431e260dbc00c85e70d7a1f643d286f105220b241b68025018e4c942cf80210526073477d81cf25d1009602f8b2280431f5c3c787d90f4a17fc2cf858101ea) (ReplayFast.packedGroup 4 0x8400280030cba1944258801f04761cb42478061094a18849e4805c802f00840028003004a00640108023000a0e6c001800b002e009c25f907903461cb42d8889301dd009e01b82b0804b19cc06b90ae804700840028003058200ec3398343215e144c06b80248043000c07886ec800b0014001802120863ed4378800b05a20144208400580060b0401083011e7e410c00c8fb50de20114168800500ca070c1209125029a029a010c0030042008c10686ec804719cc01990ae804300647da80030de2002c0028309041a2b74018802d059e007200ac003143600ec0c840138172002e005802100e5002e0a9800b04ba004c00a803b0079005600981530016003c32e800d002a0a9a009c01b0dd5002e00d86eb02a6002c006869d27e2452c07180128017054c00d803b0dde14640054017896a1e8a008c6ed05150026004802700221bac00b84b50679005e0118027002200a400886eb2222005c123828e80531bac28e914b002e02040c5804d09ce0a3a011c0b90013009c008848f096a008c03b800d005211e414788ad01021124076872b024e00243788016805312cc123808d001d008e0138029001a008c01b8018805300440138077015e00a41af83610dd6005c05680bb08f100a6057851b091e004401384b5001e0aec123872d08f2)) (q (ReplayFast.packedGroup 3 0x6a000c0050a321bc4001825d015e013c000869c800f00140038003002500160c380f9001d000e01a8003048e000c00282dd0016002400b82c1107e00740d181a1033e197402582550006005c1608005107e0cfc1a0839b04a2092c16e80190042089432e82d3065e005433e88670ae6224c20c85b11cb212a4737401d8626024a004c00506de0b740058021004644dc00c801d002e0e6c001849f0a36009446983410012093c06280952486007a004c5fd01420a4c185848f00121e8a012c019004200141cd8023226e0b740058017093e146c1b7801d14561f643ce85e7000608fc0df81c3047203142fe801901d6) (ReplayFast.packedGroup 2 0x280030002132437880030002001c96d8064800700040018007015e001401d800d0de2022423590cd0502059c7b54001800e00041cf8187000e00041cf82f10736000c17a80a3103602bc01d86eb001a022405640018006001c057800500021bc40db8045219a431412e80108003001437880012582))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25276 : (runProg 6 (evenMask 217) (s25276,get4 s25276 0) p25276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h110 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u110 Z2348 110)
  have u102 := (R u110 (R u109 (R u106 Z2379 106) 109) 110)
  have u126 := (R u110 (R u109 (R u106 Z2380 106) 109) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s25276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4078,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R Z5141 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z6138,Z1789,Z1789⟩,⟨(R u53 Z2808 53),Z7272,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4303,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R Z5349 u96 96),Z1164,Z1164⟩,⟨Z2023,Z6526,Z2023,Z2023⟩,⟨Z3052,(R Z7651 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z531 91),Z4602,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1339,(R Z5622 u96 96),Z1339,Z1339⟩,⟨Z2250,Z6798,Z2250,Z2250⟩,Z3355⟩,⟨⟨Z748,(R (R Z4984 u96 96) u112 112),Z748,Z748⟩,⟨(R u14 Z1510 14),(R (R Z5843 u112 112) u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2635,(R Z7008 u64 64),Z2635,Z2635⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),Z5234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),Z6222,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2880 u64 64),Z7359,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z306,(R Z4434 u96 96),Z306,Z306⟩,⟨Z1200,Z5403,Z1200,Z1200⟩,⟨Z2052,Z6602,Z2052,Z2052⟩,⟨Z3095,Z7695,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z581 68),(R Z4671 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1386 91),(R (R Z5645 u96 96) u126 126),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2406,Z6839,Z2406,Z2406⟩,Z3469⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z5008 u120 120),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1553,Z5861,Z1553,Z1553⟩,⟨Z2672,Z7062,Z2672,Z2672⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4186,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R Z5261 u112 112),Z1114,Z1114⟩,⟨(R u53 Z1874 53),Z6370,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2943 121),(R Z7511 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4461 u96 96) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5535 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6678,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7756,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4720 u120 120),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u91 Z1423 91),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u109 Z2442 109),Z6889,(R u109 Z2442 109),(R u109 Z2442 109)⟩,Z3566⟩,⟨⟨Z903,Z5042,Z903,Z903⟩,⟨Z1595,Z5994,Z1595,Z1595⟩,⟨(R u53 Z2724 53),Z7132,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1130,(R Z5303 u120 120),Z1130,Z1130⟩,⟨Z1986,Z6462,Z1986,Z1986⟩,⟨(R u57 Z3000 57),Z7582,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4520,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,(R (R (R Z5591 u96 96) u102 102) u112 112),Z1313,Z1313⟩,⟨Z2222,Z6740,Z2222,Z2222⟩,⟨(R Z3260 u125 125),(R Z7802 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u16 Z712 16),(R Z4933 u120 120),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1479,Z5746,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6953,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3637⟩,⟨⟨Z970,(R Z5071 u126 126),Z970,Z970⟩,⟨(R Z1628 u64 64),Z6066,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7178,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4093 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1016 68),(R (R Z5176 u112 112) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1803,Z6150,Z1803,Z1803⟩,⟨(R u53 Z2818 53),(R Z7286 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4370 u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R Z5356 u102 102) u112 112),Z1177,Z1177⟩,⟨Z2027,Z6545,Z2027,Z2027⟩,⟨(R Z3073 u64 64),Z7665,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4620,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1370 91),(R (R Z5633 u96 96) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2268 u42 42),Z6812,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3385⟩,⟨⟨(R Z752 u80 80),(R Z4988 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1515,(R (R Z5847 u112 112) u120 120),Z1515,Z1515⟩,⟨Z2648,(R Z7015 u64 64),Z2648,Z2648⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R (R Z5240 u96 96) u112 112),Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z6254,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2916 57),Z7385,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z327,(R (R Z4443 u96 96) u112 112),Z327,Z327⟩,⟨Z1207,(R Z5510 u96 96),Z1207,Z1207⟩,⟨(R (R Z2079 u102 102) u120 120),Z6622,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3099,Z7712,Z3099,Z3099⟩⟩,⟨⟨Z599,(R Z4678 u120 120),Z599,Z599⟩,⟨(R u91 Z1390 91),(R (R Z5649 u96 96) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2410,Z6845,Z2410,Z2410⟩,Z3489⟩,⟨⟨(R u65 Z840 65),(R Z5022 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1561,Z5867,Z1561,Z1561⟩,⟨Z2678,Z7089,Z2678,Z2678⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4204 u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R Z5278 u112 112),Z1118,Z1118⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6379,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2948 57),Z7528,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4467 u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5557 u126 126),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2190,(R Z6706 u64 64),Z2190,Z2190⟩,⟨(R Z3233 u64 64),(R Z7762 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4912,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1435,(R Z5718 u112 112),Z1435,Z1435⟩,⟨Z2446,(R Z6900 u64 64),Z2446,Z2446⟩,Z3586⟩,⟨⟨Z914,Z5048,Z914,Z914⟩,⟨Z1599,Z6010,Z1599,Z1599⟩,⟨(R u53 Z2735 53),Z7139,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4266 u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R Z5309 u120 120),Z1135,Z1135⟩,⟨Z2000,Z6474,Z2000,Z2000⟩,⟨(R u57 Z3011 57),Z7606,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4538 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R (R Z5596 u96 96) u102 102) u126 126),Z1319,Z1319⟩,⟨Z2232,(R Z6747 u64 64),Z2232,Z2232⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(R Z7817 u64 64),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨Z716,(R Z4939 u96 96),Z716,Z716⟩,⟨(R Z1497 u125 125),(R Z5796 u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2582,Z6965,Z2582,Z2582⟩,Z3647⟩,⟨⟨(R u4 Z980 4),(R Z5086 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1698 65),Z6078,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2756 53),(R Z7187 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R Z5196 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,Z6170,Z1814,Z1814⟩,⟨(R u117 Z2843 117),(R Z7331 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4398,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1181,(R Z5383 u112 112),Z1181,Z1181⟩,⟨Z2032,Z6562,Z2032,Z2032⟩,⟨Z3085,Z7675,Z3085,Z3085⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4658 u112 112) u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1375 91),(R (R Z5637 u96 96) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2282 106),Z6823,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3413⟩,⟨⟨(R Z756 u80 80),(R Z4993 u102 102),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u14 Z1519 14),(R Z5851 u112 112),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2660,(R Z7030 u64 64),Z2660,Z2660⟩,Z3758⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4140 u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,(R Z5244 u96 96),Z1100,Z1100⟩,⟨(R u68 Z1851 68),Z6274,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2926 57),(R Z7397 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z332,(R Z4450 u96 96),Z332,Z332⟩,⟨(R Z1229 u96 96),(R Z5516 u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6642,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3103,(R Z7732 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u109 Z638 109),(R Z4686 u126 126),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1394,(R (R Z5656 u102 102) u112 112),Z1394,Z1394⟩,⟨Z2420,Z6853,Z2420,Z2420⟩,Z3503⟩,⟨⟨Z879,(R Z5027 u126 126),Z879,Z879⟩,⟨Z1568,Z5958,Z1568,Z1568⟩,⟨(R Z2713 u120 120),(R Z7117 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4225 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1122,(R Z5293 u112 112),Z1122,Z1122⟩,⟨(R Z1946 u46 46),Z6402,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2955 57),Z7540,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4486 u102 102) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R Z5569 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2195,Z6725,Z2195,Z2195⟩,⟨Z3243,Z7782,Z3243,Z3243⟩⟩,⟨⟨(R u14 Z669 14),Z4923,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1450,(R Z5733 u112 112),Z1450,Z1450⟩,⟨(R u16 Z2461 16),Z6914,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3594⟩,⟨⟨Z940,(R Z5053 u120 120),Z940,Z940⟩,⟨(R u16 Z1609 16),Z6030,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u117 Z2740 117),Z7152,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4286 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R Z5333 u112 112),Z1151,Z1151⟩,⟨Z2009,(R Z6491 u64 64),Z2009,Z2009⟩,⟨(R u121 Z3028 121),Z7633,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4548 u126 126),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1326,(R Z5603 u96 96),Z1326,Z1326⟩,⟨(R Z2236 u105 105),Z6761,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R Z7836 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z723,(R Z4966 u96 96),Z723,Z723⟩,⟨Z1501,(R Z5801 u112 112),Z1501,Z1501⟩,⟨Z2607,Z6986,Z2607,Z2607⟩,Z3675⟩,⟨⟨(R u4 Z987 4),(R (R Z5115 u96 96) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1736 u42 42),(R Z6098 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2760 53),(R Z7237 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4108 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),(R Z5223 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1818,Z6202,Z1818,Z1818⟩,⟨(R u117 Z2847 117),(R Z7342 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z281,(R (R Z4421 u96 96) u102 102),Z281,Z281⟩,⟨Z1191,(R (R Z5399 u112 112) u120 120),Z1191,Z1191⟩,⟨Z2042,Z6570,Z2042,Z2042⟩,⟨Z3090,(R Z7686 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4666 u112 112) u126 126),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1379 91),(R (R Z5641 u96 96) u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 (R u109 Z2325 109) 110),Z6829,(R u110 (R u109 Z2325 109) 110),(R u110 (R u109 Z2325 109) 110)⟩,Z3425⟩,⟨⟨(R u16 Z766 16),Z5003,(R u16 Z766 16),(R u16 Z766 16)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5856,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2666,Z7050,Z2666,Z2666⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4166,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1107,(R (R Z5251 u102 102) u112 112),Z1107,Z1107⟩,⟨(R u68 Z1860 68),Z6354,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2932 121),Z7502,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4456 u96 96) u120 120),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5520 u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2177 106),Z6662,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7748,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4697,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1418 u27 27),(R (R Z5673 u102 102) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u109 Z2438 109),(R Z6877 u64 64),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3540⟩,⟨⟨Z888,(R (R Z5038 u112 112) u120 120),Z888,Z888⟩,⟨(R u91 Z1591 91),Z5978,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2717 u120 120),(R Z7127 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4234,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1126,(R Z5297 u112 112),Z1126,Z1126⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7566 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4502 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R Z5583 u120 120),Z1302,Z1302⟩,⟨Z2199,Z6736,Z2199,Z2199⟩,⟨Z3247,(R Z7795 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u16 Z708 16),Z4928,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1472,(R Z5737 u112 112),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6923,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3619⟩,⟨⟨Z956,(R Z5061 u102 102),Z956,Z956⟩,⟨Z1617,Z6050,Z1617,Z1617⟩,⟨(R u117 Z2745 117),(R Z7166 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4291,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R Z5343 u96 96),Z1160,Z1160⟩,⟨Z2013,Z6509,Z2013,Z2013⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7642 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4594 u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1335,(R Z5607 u96 96),Z1335,Z1335⟩,⟨(R Z2241 u105 105),Z6773,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3341,(R Z7848 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z744,Z4978,Z744,Z744⟩,⟨(R u14 Z1506 14),(R (R Z5839 u112 112) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2611,Z6998,Z2611,Z2611⟩,Z3686⟩,⟨⟨(R u68 Z1002 68),(R Z5124 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1773,Z6118,Z1773,Z1773⟩,⟨(R u117 Z2786 117),Z7254,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4070 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1012 68),(R Z5172 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1790,Z6142,Z1790,Z1790⟩,⟨(R u53 Z2809 53),Z7275,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4306 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,(R (R Z5350 u96 96) u126 126),Z1165,Z1165⟩,⟨Z2024,(R Z6530 u64 64),Z2024,Z2024⟩,⟨Z3066,Z7654,Z3066,Z3066⟩⟩,⟨⟨(R u91 Z535 91),(R Z4606 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1340,(R (R Z5623 u96 96) u126 126),Z1340,Z1340⟩,⟨Z2259,Z6800,Z2259,Z2259⟩,Z3357⟩,⟨⟨Z749,(R Z4985 u96 96),Z749,Z749⟩,⟨(R u14 Z1512 14),(R Z5844 u112 112),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2639,Z7009,Z2639,Z2639⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5235 u96 96) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2881 u64 64),(R Z7361 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z321,(R Z4435 u96 96),Z321,Z321⟩,⟨Z1202,(R Z5404 u120 120),Z1202,Z1202⟩,⟨Z2055,Z6606,Z2055,Z2055⟩,⟨Z3096,(R Z7696 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z586 68),(R Z4672 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),(R Z5646 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2407,Z6840,Z2407,Z2407⟩,Z3471⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5009,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1555,(R (R Z5864 u120 120) u126 126),Z1555,Z1555⟩,⟨Z2673,Z7065,Z2673,Z2673⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4190,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,Z5263,Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z6374,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7516,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4462 u96 96) u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u121 Z1268 121),(R Z5538 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2182 106),Z6682,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3183 u46 46),Z7757,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z4726,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u91 Z1424 91),(R (R Z5692 u102 102) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u109 Z2443 109),Z6891,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3570⟩,⟨⟨Z908,(R Z5043 u120 120),Z908,Z908⟩,⟨(R u91 Z1596 91),Z5998,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u53 Z2725 53),Z7134,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4258,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,Z5304,Z1131,Z1131⟩,⟨Z1990,Z6469,Z1990,Z1990⟩,⟨(R u57 Z3001 57),Z7586,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4526 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,(R (R Z5592 u96 96) u102 102),Z1315,Z1315⟩,⟨Z2223,Z6742,Z2223,Z2223⟩,⟨(R Z3261 u125 125),Z7805,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u16 Z713 16),Z4934,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1485,(R (R Z5748 u120 120) u126 126),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3639⟩,⟨⟨(R u4 Z973 4),Z5074,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1659,Z6070,Z1659,Z1659⟩,⟨Z2753,Z7179,Z2753,Z2753⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4094 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5177 u112 112),Z1023,Z1023⟩,⟨Z1805,Z6158,Z1805,Z1805⟩,⟨(R u53 Z2820 53),Z7290,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z225,(R Z4374 u102 102),Z225,Z225⟩,⟨Z1178,(R (R Z5359 u102 102) u120 120),Z1178,Z1178⟩,⟨Z2028,Z6546,Z2028,Z2028⟩,⟨(R Z3074 u64 64),(R Z7666 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4650 u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u91 Z1372 91),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2270 106),(R Z6817 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3386⟩,⟨⟨(R Z753 u80 80),(R (R Z4989 u96 96) u126 126),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u14 Z1516 14),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2649,(R Z7021 u64 64),Z2649,Z2649⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5241 u96 96),Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z6262,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2918 57),(R Z7387 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z328,(R (R Z4444 u96 96) u112 112),Z328,Z328⟩,⟨Z1208,(R Z5512 u96 96),Z1208,Z1208⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6626 u64 64),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨Z3100,Z7720,Z3100,Z3100⟩⟩,⟨⟨(R u14 Z602 14),Z4681,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1391 91),(R (R Z5650 u96 96) u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2411,Z6846,Z2411,Z2411⟩,Z3498⟩,⟨⟨(R u65 Z845 65),Z5023,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1562,(R (R Z5869 u120 120) u126 126),Z1562,Z1562⟩,⟨Z2690,Z7097,Z2690,Z2690⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,Z5279,Z1119,Z1119⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6382,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2950 57),Z7529,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4468 u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5566 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2191,(R Z6710 u64 64),Z2191,Z2191⟩,⟨(R Z3234 u64 64),Z7766,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4914 u112 112),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1436,(R Z5723 u126 126),Z1436,Z1436⟩,⟨Z2447,Z6901,Z2447,Z2447⟩,Z3589⟩,⟨⟨Z915,Z5050,Z915,Z915⟩,⟨(R Z1603 u96 96),Z6018,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2736 53),(R Z7144 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4270,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,Z5311,Z1137,Z1137⟩,⟨Z2001,Z6486,Z2001,Z2001⟩,⟨(R u57 Z3013 57),Z7620,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4540 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5597 u96 96) u102 102),Z1320,Z1320⟩,⟨Z2233,Z6748,Z2233,Z2233⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7820,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z719,(R Z4945 u112 112),Z719,Z719⟩,⟨(R Z1498 u125 125),(R Z5797 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,(R Z6970 u64 64),Z2585,Z2585⟩,Z3649⟩,⟨⟨(R u4 Z982 4),(R Z5102 u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1706 u105 105),Z6082,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2757 53),Z7209,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z5199,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1815,Z6178,Z1815,Z1815⟩,⟨(R u117 Z2844 117),Z7333,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4406 u120 120),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1182,Z5389,Z1182,Z1182⟩,⟨Z2033,(R Z6565 u64 64),Z2033,Z2033⟩,⟨Z3086,Z7676,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4660 u112 112) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1376 91),(R Z5638 u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2284 106),Z6824,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3417⟩,⟨⟨Z757,(R (R Z4995 u102 102) u112 112),Z757,Z757⟩,⟨(R u14 Z1520 14),(R (R Z5852 u112 112) u126 126),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2661,(R Z7035 u64 64),Z2661,Z2661⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4142 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R Z5245 u96 96) u126 126),Z1103,Z1103⟩,⟨(R u68 Z1853 68),Z6286,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2927 57),Z7495,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z333,(R (R Z4453 u96 96) u120 120),Z333,Z333⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5517 u96 96) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6646,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3104,Z7738,Z3104,Z3104⟩⟩,⟨⟨Z639,Z4690,Z639,Z639⟩,⟨Z1407,(R Z5657 u102 102),Z1407,Z1407⟩,⟨Z2421,(R Z6855 u64 64),Z2421,Z2421⟩,Z3505⟩,⟨⟨Z882,Z5028,Z882,Z882⟩,⟨Z1569,Z5962,Z1569,Z1569⟩,⟨(R Z2714 u120 120),Z7118,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4226 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,(R (R Z5294 u112 112) u120 120),Z1123,Z1123⟩,⟨Z1947,Z6418,Z1947,Z1947⟩,⟨(R u121 Z2974 121),Z7546,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4490 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R (R Z5570 u112 112) u126 126),Z1288,Z1288⟩,⟨Z2196,Z6728,Z2196,Z2196⟩,⟨Z3244,Z7784,Z3244,Z3244⟩⟩,⟨⟨Z705,(R Z4924 u96 96),Z705,Z705⟩,⟨Z1469,(R (R Z5734 u112 112) u120 120),Z1469,Z1469⟩,⟨(R u16 Z2463 16),(R Z6916 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3596⟩,⟨⟨(R Z941 u27 27),(R Z5054 u126 126),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1611,Z6034,Z1611,Z1611⟩,⟨(R u117 Z2741 117),(R Z7157 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4287 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R Z5338 u126 126),Z1153,Z1153⟩,⟨Z2010,Z6494,Z2010,Z2010⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7634,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4550,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,(R (R Z5604 u96 96) u120 120),Z1328,Z1328⟩,⟨(R Z2237 u105 105),(R Z6763 u64 64),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3331,(R Z7841 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z724,(R Z4972 u112 112),Z724,Z724⟩,⟨(R u14 Z1503 14),Z5804,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2608,(R Z6991 u64 64),Z2608,Z2608⟩,Z3682⟩,⟨⟨(R u4 Z989 4),(R Z5116 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1746 106),Z6102,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2761 53),(R Z7247 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),Z5226,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1822 4),Z6206,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2848 117),(R Z7352 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z301,(R (R Z4422 u96 96) u102 102),Z301,Z301⟩,⟨Z1195,(R Z5400 u112 112),Z1195,Z1195⟩,⟨Z2044,Z6577,Z2044,Z2044⟩,⟨Z3091,(R Z7687 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4668 u112 112) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1381 91),(R Z5642 u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u110 (R u109 Z2330 109) 110),Z6830,(R u110 (R u109 Z2330 109) 110),(R u110 (R u109 Z2330 109) 110)⟩,Z3427⟩,⟨⟨(R u16 Z768 16),(R Z5005 u112 112),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z5858 u120 120) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2667,(R Z7052 u64 64),Z2667,Z2667⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,(R Z5252 u102 102),Z1108,Z1108⟩,⟨(R u68 Z1862 68),Z6358,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2934 121),Z7506,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4457 u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5521 u102 102),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2178 106),Z6666,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7751,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4702 u126 126),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R Z1419 u27 27),(R (R Z5687 u102 102) u112 112),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u109 Z2439 109),(R Z6882 u64 64),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3547⟩,⟨⟨Z895,(R Z5039 u112 112),Z895,Z895⟩,⟨(R u91 Z1592 91),Z5982,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2718 u120 120),Z7128,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4238 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1127,Z5298,Z1127,Z1127⟩,⟨Z1981,Z6442,Z1981,Z1981⟩,⟨(R u121 Z2981 121),Z7567,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4506 u102 102) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R Z5584 u126 126),Z1305,Z1305⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨Z3257,(R Z7796 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z709 16),(R Z4930 u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1474,Z5740,Z1474,Z1474⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6929,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨(R u91 Z958 91),Z5064,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u16 Z1618 16),Z6054,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u117 Z2747 117),(R Z7171 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4294,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z5345 u96 96) u112 112),Z1161,Z1161⟩,⟨Z2018,Z6510,Z2018,Z2018⟩,⟨(R u121 Z3039 121),Z7643,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z515,(R Z4595 u112 112),Z515,Z515⟩,⟨Z1336,(R (R Z5618 u96 96) u112 112),Z1336,Z1336⟩,⟨Z2242,Z6776,Z2242,Z2242⟩,⟨Z3351,(R Z7852 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z745,(R (R Z4979 u96 96) u102 102),Z745,Z745⟩,⟨Z1507,(R Z5840 u112 112),Z1507,Z1507⟩,⟨Z2613,(R Z7000 u64 64),Z2613,Z2613⟩,Z3691⟩,⟨⟨(R u68 Z1004 68),(R (R Z5125 u96 96) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,Z6122,Z1782,Z1782⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z7256 u64 64),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4086,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1013 68),(R (R Z5174 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1796,Z6145,Z1796,Z1796⟩,⟨(R u53 Z2810 53),Z7280,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4310,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5351 u96 96),Z1172,Z1172⟩,⟨Z2025,Z6538,Z2025,Z2025⟩,⟨Z3068,(R Z7659 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u91 Z538 91),(R Z4614 u126 126),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1368 91),(R Z5624 u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2264 u42 42),Z6803,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3359⟩,⟨⟨Z750,(R Z4986 u96 96),Z750,Z750⟩,⟨Z1513,(R (R Z5845 u112 112) u126 126),Z1513,Z1513⟩,⟨Z2645,Z7010,Z2645,Z2645⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z5236 u96 96),Z1076,Z1076⟩,⟨(R u4 Z1833 4),(R Z6230 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2883 u64 64),Z7367,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z322,(R (R Z4441 u96 96) u112 112),Z322,Z322⟩,⟨Z1203,(R Z5408 u120 120),Z1203,Z1203⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6610,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3097,(R Z7704 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1388 91),(R (R Z5647 u96 96) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2408,Z6842,Z2408,Z2408⟩,Z3472⟩,⟨⟨(R u16 Z783 16),(R Z5010 u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1556,(R Z5865 u120 120),Z1556,Z1556⟩,⟨Z2675,Z7066,Z2675,Z2675⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4198,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,(R Z5264 u120 120),Z1116,Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6377,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2946,Z7520,Z2946,Z2946⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4465 u96 96),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u121 Z1270 121),(R Z5552 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6686 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3211,(R Z7758 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z657 14),(R Z4730 u126 126),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u91 Z1429 91),(R (R Z5696 u102 102) u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2444,Z6895,Z2444,Z2444⟩,Z3583⟩,⟨⟨Z911,Z5044,Z911,Z911⟩,⟨(R u91 Z1597 91),Z6002,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2729 53),Z7135,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4261 u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1132,Z5306,Z1132,Z1132⟩,⟨Z1995,Z6470,Z1995,Z1995⟩,⟨(R u57 Z3002 57),Z7594,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4528 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R (R Z5593 u96 96) u102 102),Z1316,Z1316⟩,⟨Z2224,Z6745,Z2224,Z2224⟩,⟨(R Z3263 u125 125),Z7806,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4935 u126 126),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R Z1495 u125 125),(R Z5749 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2560,Z6961,Z2560,Z2560⟩,Z3642⟩,⟨⟨(R u4 Z976 4),(R Z5075 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u1 Z1663 1),Z6074,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2754 53),Z7182,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4095 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),(R (R Z5188 u120 120) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,Z6162,Z1808,Z1808⟩,⟨(R u53 Z2821 53),(R Z7291 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z228,(R Z4394 u112 112),Z228,Z228⟩,⟨Z1179,(R Z5366 u112 112),Z1179,Z1179⟩,⟨Z2029,Z6550,Z2029,Z2029⟩,⟨(R Z3075 u64 64),Z7667,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4654 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1373 91),(R (R Z5635 u96 96) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2271 106),Z6819,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3390⟩,⟨⟨(R Z754 u80 80),(R Z4990 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u14 Z1517 14),(R (R Z5849 u112 112) u120 120),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2656,Z7024,Z2656,Z2656⟩,Z3754⟩⟩,⟨⟨⟨Z35,(R Z4137 u96 96),Z35,Z35⟩,⟨Z1090,(R Z5242 u96 96),Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z6266,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2920 57),(R Z7391 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z329,(R Z4445 u96 96),Z329,Z329⟩,⟨Z1209,(R (R Z5514 u96 96) u112 112),Z1209,Z1209⟩,⟨(R (R Z2081 u112 112) u120 120),Z6630,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3101,(R Z7722 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u14 Z605 14),Z4682,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u91 Z1392 91),(R Z5651 u96 96),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z6847 u64 64),Z2418,Z2418⟩,Z3500⟩,⟨⟨Z859,(R Z5025 u120 120),Z859,Z859⟩,⟨Z1563,(R (R Z5871 u120 120) u126 126),Z1563,Z1563⟩,⟨Z2694,Z7108,Z2694,Z2694⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4210,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1120,Z5284,Z1120,Z1120⟩,⟨Z1931,Z6394,Z1931,Z1931⟩,⟨(R u57 Z2951 57),(R Z7530 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4470 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5567 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2193,Z6713,Z2193,Z2193⟩,⟨(R Z3235 u64 64),(R Z7767 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z4918,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨(R Z1446 u96 96),Z5724,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2452 u112 112),Z6907,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3591⟩,⟨⟨Z917,(R Z5051 u120 120),Z917,Z917⟩,⟨Z1607,Z6022,Z1607,Z1607⟩,⟨(R u117 Z2737 117),Z7146,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4278,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1143,(R Z5312 u126 126),Z1143,Z1143⟩,⟨Z2007,(R Z6489 u64 64),Z2007,Z2007⟩,⟨(R u121 Z3026 121),(R Z7622 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z436 u105 105),Z4544,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1322,(R Z5599 u96 96),Z1322,Z1322⟩,⟨Z2234,Z6755,Z2234,Z2234⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R Z7822 u64 64),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z720,(R Z4948 u120 120),Z720,Z720⟩,⟨(R Z1499 u125 125),(R (R Z5798 u112 112) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2601,Z6976,Z2601,Z2601⟩,Z3651⟩,⟨⟨(R u4 Z984 4),(R Z5108 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R u53 Z2758 53),Z7220,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4104,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),(R Z5201 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1816,Z6190,Z1816,Z1816⟩,⟨(R u117 Z2845 117),Z7337,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4408 u120 120),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1184,(R Z5397 u112 112),Z1184,Z1184⟩,⟨Z2038,(R Z6566 u64 64),Z2038,Z2038⟩,⟨Z3087,(R Z7677 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z561 4),(R Z4662 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),(R (R Z5639 u96 96) u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2293 u112 112),Z6826,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3422⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z4998 u102 102) u120 120),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1531,Z5854,Z1531,Z1531⟩,⟨Z2663,(R Z7036 u64 64),Z2663,Z2663⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4154,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,(R Z5246 u96 96),Z1104,Z1104⟩,⟨(R u68 Z1854 68),(R Z6290 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2929 57),(R Z7500 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z334,(R (R Z4454 u96 96) u120 120),Z334,Z334⟩,⟨(R Z1231 u120 120),(R Z5518 u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6650 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7740 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u109 Z640 109),Z4692,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R Z1415 u27 27),(R Z5660 u102 102),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨(R Z2423 u45 45),(R Z6868 u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3527⟩,⟨⟨Z885,(R Z5036 u112 112),Z885,Z885⟩,⟨Z1573,Z5966,Z1573,Z1573⟩,⟨(R Z2715 u120 120),Z7122,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4227 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1124,(R Z5295 u112 112),Z1124,Z1124⟩,⟨(R Z1948 u46 46),Z6422,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7554,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4494 u102 102),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1299,(R Z5571 u112 112),Z1299,Z1299⟩,⟨Z2197,(R Z6730 u64 64),Z2197,Z2197⟩,⟨Z3245,(R Z7786 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z706 16),(R Z4925 u102 102),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1470,(R Z5735 u112 112),Z1470,Z1470⟩,⟨(R u16 Z2472 16),Z6920,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3613⟩,⟨⟨(R Z942 u27 27),Z5055,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u16 Z1612 16),Z6038,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u117 Z2742 117),Z7160,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩⟩,⟨⟨⟨Z175,(R Z4288 u112 112),Z175,Z175⟩,⟨Z1157,(R (R Z5340 u96 96) u102 102),Z1157,Z1157⟩,⟨Z2011,Z6502,Z2011,Z2011⟩,⟨(R u121 Z3036 121),Z7637,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4552,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,(R Z5605 u96 96),Z1331,Z1331⟩,⟨(R Z2238 u105 105),Z6767,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3337,(R Z7842 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z742,(R Z4975 u120 120),Z742,Z742⟩,⟨Z1504,(R Z5813 u120 120),Z1504,Z1504⟩,⟨Z2609,Z6992,Z2609,Z2609⟩,Z3683⟩,⟨⟨(R u4 Z990 4),(R (R Z5120 u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1761 u102 102),Z6106,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2762 53),Z7248,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z5228 u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1825 4),Z6210,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2857 u120 120),Z7353,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z302,(R Z4426 u96 96),Z302,Z302⟩,⟨Z1197,(R (R Z5401 u112 112) u126 126),Z1197,Z1197⟩,⟨Z2046,Z6594,Z2046,Z2046⟩,⟨Z3092,Z7688,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z574 68),(R Z4669 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),(R (R Z5643 u96 96) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6833,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3428⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5006,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5859 u120 120),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2668,Z7056,Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4178,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,(R (R Z5254 u102 102) u120 120),Z1110,Z1110⟩,⟨(R u68 Z1863 68),Z6362,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2936 121),Z7509,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4458 u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5525 u102 102) u112 112),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6669 u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3180 u64 64),(R Z7753 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4714 u120 120) u126 126),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1420,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1420,Z1420⟩,⟨(R u109 Z2440 109),(R Z6883 u64 64),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3548⟩,⟨⟨Z899,(R (R Z5040 u112 112) u126 126),Z899,Z899⟩,⟨Z1593,Z5986,Z1593,Z1593⟩,⟨(R u53 Z2721 53),Z7129,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4242,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1128,(R Z5299 u120 120),Z1128,Z1128⟩,⟨Z1982,Z6450,Z1982,Z1982⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7576,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4510 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1308,(R Z5586 u126 126),Z1308,Z1308⟩,⟨Z2220,Z6738,Z2220,Z2220⟩,⟨(R Z3258 u125 125),Z7797,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u16 Z710 16),Z4931,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1475,(R Z5743 u120 120),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6930,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨(R u91 Z961 91),(R Z5066 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u16 Z1620 16),Z6058,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u117 Z2748 117),(R Z7172 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4298 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1162,(R Z5347 u96 96),Z1162,Z1162⟩,⟨Z2020,Z6514,Z2020,Z2020⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7646,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4596 u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1337,(R Z5620 u96 96),Z1337,Z1337⟩,⟨Z2247,Z6777,Z2247,Z2247⟩,Z3352⟩,⟨⟨Z746,(R Z4980 u96 96),Z746,Z746⟩,⟨(R u14 Z1508 14),(R (R Z5841 u112 112) u126 126),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2623,Z7003,Z2623,Z2623⟩,Z3692⟩,⟨⟨(R u68 Z1006 68),(R Z5126 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z6126,Z1787,Z1787⟩,⟨Z2806,Z7262,Z2806,Z2806⟩,(R Z4074 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4088,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z5175 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1802,Z6146,Z1802,Z1802⟩,⟨(R u53 Z2817 53),(R Z7282 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4369 u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1176,(R Z5352 u102 102),Z1176,Z1176⟩,⟨Z2026,Z6542,Z2026,Z2026⟩,⟨Z3072,Z7661,Z3072,Z3072⟩⟩,⟨⟨Z541,Z4618,Z541,Z541⟩,⟨(R u91 Z1369 91),(R (R Z5632 u96 96) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2267,Z6808,Z2267,Z2267⟩,Z3382⟩,⟨⟨Z751,(R (R Z4987 u96 96) u120 120),Z751,Z751⟩,⟨(R u14 Z1514 14),(R Z5846 u112 112),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2646,Z7013,Z2646,Z2646⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R Z5238 u96 96),Z1082,Z1082⟩,⟨(R u4 Z1834 4),Z6250,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2914 57),(R Z7369 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z323,(R (R Z4442 u96 96) u112 112),Z323,Z323⟩,⟨Z1205,(R Z5414 u120 120),Z1205,Z1205⟩,⟨(R (R Z2078 u102 102) u112 112),Z6618,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3098,Z7706,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1389 91),(R (R (R Z5648 u96 96) u120 120) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,Z6843,Z2409,Z2409⟩,Z3488⟩,⟨⟨(R u1 Z814 1),Z5011,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1557,(R Z5866 u126 126),Z1557,Z1557⟩,⟨Z2677,(R Z7067 u64 64),Z2677,Z2677⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4202 u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1117,Z5267,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6378,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2947 57),Z7525,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4466 u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R Z5555 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨(R Z3232 u64 64),Z7760,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4908 u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u91 Z1430 91),(R (R Z5704 u102 102) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,Z6898,Z2445,Z2445⟩,Z3585⟩,⟨⟨Z913,(R Z5047 u120 120),Z913,Z913⟩,⟨(R u91 Z1598 91),Z6006,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2732 53),(R Z7136 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4262 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5308 u120 120) u126 126),Z1134,Z1134⟩,⟨Z1998,Z6471,Z1998,Z1998⟩,⟨(R u57 Z3010 57),(R Z7596 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4529,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R (R (R Z5594 u96 96) u102 102) u120 120),Z1317,Z1317⟩,⟨Z2225,Z6746,Z2225,Z2225⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z7807 u64 64),(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z715 16),Z4936,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1496 u125 125),(R Z5750 u126 126),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2576,Z6964,Z2576,Z2576⟩,Z3644⟩,⟨⟨(R u4 Z978 4),(R Z5081 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z6077,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2755 53),Z7185,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4096 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),(R Z5195 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R Z6166 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2822 53),(R Z7292 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z248 14),(R Z4396 u112 112),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1180,(R Z5369 u120 120),Z1180,Z1180⟩,⟨Z2030,Z6557,Z2030,Z2030⟩,⟨Z3084,(R Z7672 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z555 4),(R Z4656 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1374 91),(R (R (R Z5636 u96 96) u112 112) u126 126),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2272 106),Z6820,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3412⟩,⟨⟨(R Z755 u80 80),(R Z4991 u102 102),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1518,(R (R Z5850 u112 112) u126 126),Z1518,Z1518⟩,⟨Z2659,(R Z7026 u64 64),Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4138 u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z5243 u96 96) u120 120),Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z6270,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2922 57),(R Z7396 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z330,(R Z4446 u96 96),Z330,Z330⟩,⟨Z1211,(R Z5515 u96 96),Z1211,Z1211⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6634,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨Z3102,(R Z7731 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z637,Z4683,Z637,Z637⟩,⟨(R u91 Z1393 91),(R (R Z5652 u96 96) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2419,Z6850,Z2419,Z2419⟩,Z3501⟩,⟨⟨Z864,Z5026,Z864,Z864⟩,⟨Z1567,Z5954,Z1567,Z1567⟩,⟨Z2695,Z7112,Z2695,Z2695⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4218,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1121,(R Z5292 u112 112),Z1121,Z1121⟩,⟨Z1937,(R Z6398 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2953 57),Z7533,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4478 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5568 u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,⟨Z3237,(R Z7768 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u14 Z666 14) 16),(R Z4919 u126 126),(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1447,(R Z5732 u112 112),Z1447,Z1447⟩,⟨Z2459,Z6908,Z2459,Z2459⟩,Z3593⟩,⟨⟨(R Z938 u27 27),(R (R Z5052 u120 120) u126 126),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1608,(R Z6026 u64 64),Z1608,Z1608⟩,⟨(R u117 Z2738 117),(R Z7151 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4285 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R Z5327 u96 96),Z1146,Z1146⟩,⟨Z2008,(R Z6490 u64 64),Z2008,Z2008⟩,⟨(R u121 Z3027 121),(R Z7632 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z440,(R Z4546 u126 126),Z440,Z440⟩,⟨Z1325,(R (R Z5601 u96 96) u112 112),Z1325,Z1325⟩,⟨Z2235,Z6759,Z2235,Z2235⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7831 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z722,(R Z4950 u126 126),Z722,Z722⟩,⟨Z1500,(R (R Z5800 u112 112) u126 126),Z1500,Z1500⟩,⟨Z2602,(R Z6981 u64 64),Z2602,Z2602⟩,Z3672⟩,⟨⟨(R u4 Z986 4),(R Z5113 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1724,Z6094,Z1724,Z1724⟩,⟨(R u53 Z2759 53),Z7232,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4106 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),(R Z5222 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1817,Z6194,Z1817,Z1817⟩,⟨(R u117 Z2846 117),Z7338,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4410,(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1186,(R Z5398 u112 112),Z1186,Z1186⟩,⟨Z2040,(R Z6567 u64 64),Z2040,Z2040⟩,⟨Z3088,(R Z7681 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4664 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1378 91),(R Z5640 u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 (R u109 Z2323 109) 110),(R Z6828 u64 64),(R u110 (R u109 Z2323 109) 110),(R u110 (R u109 Z2323 109) 110)⟩,Z3424⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4999 u102 102),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5855 u126 126),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2665,Z7042,Z2665,Z2665⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4162 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R Z5247 u102 102),Z1105,Z1105⟩,⟨(R u68 Z1857 68),Z6350,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2930 121),Z7501,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4455 u96 96) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5519 u96 96) u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2176 106),Z6654,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7747 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4694 u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1417 u27 27),(R Z5662 u102 102),(R Z1417 u27 27),(R Z1417 u27 27)⟩,⟨Z2426,(R Z6873 u64 64),Z2426,Z2426⟩,Z3531⟩,⟨⟨Z887,(R Z5037 u112 112),Z887,Z887⟩,⟨(R u91 Z1590 91),Z5974,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2716,Z7126,Z2716,Z2716⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4230,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1125,(R (R Z5296 u112 112) u126 126),Z1125,Z1125⟩,⟨(R Z1950 u46 46),Z6425,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2976 121),(R Z7556 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z387,(R (R Z4498 u102 102) u120 120),Z387,Z387⟩,⟨Z1300,(R (R Z5582 u120 120) u126 126),Z1300,Z1300⟩,⟨Z2198,Z6732,Z2198,Z2198⟩,⟨Z3246,Z7788,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z707 16),Z4926,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1471,(R (R Z5736 u112 112) u126 126),Z1471,Z1471⟩,⟨(R (R Z2475 u46 46) u64 64),Z6922,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3614⟩,⟨⟨(R u91 Z954 91),(R Z5060 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u16 Z1614 16),Z6046,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u117 Z2744 117),(R Z7162 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4290,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z5341 u96 96),Z1158,Z1158⟩,⟨Z2012,Z6506,Z2012,Z2012⟩,⟨(R u121 Z3037 121),Z7641,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4593 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1334,(R (R Z5606 u96 96) u126 126),Z1334,Z1334⟩,⟨(R Z2239 u105 105),Z6769,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3339,(R Z7847 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z743,(R Z4977 u126 126),Z743,Z743⟩,⟨Z1505,(R Z5838 u112 112),Z1505,Z1505⟩,⟨Z2610,Z6995,Z2610,Z2610⟩,Z3684⟩,⟨⟨(R u68 Z999 68),(R Z5121 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u53 Z2763 53),Z7251,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4116 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R Z5231 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1827 4),Z6214,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2878,Z7356,Z2878,Z2878⟩⟩,⟨⟨Z303,(R Z4428 u96 96),Z303,Z303⟩,⟨Z1198,(R Z5402 u112 112),Z1198,Z1198⟩,⟨Z2050,(R Z6598 u64 64),Z2050,Z2050⟩,⟨Z3093,Z7691,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z580 68),(R Z4670 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1385 91),(R Z5644 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z6838 u64 64),Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5007,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z5860 u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2671,Z7058,Z2671,Z2671⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4182 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,(R Z5257 u102 102),Z1113,Z1113⟩,⟨(R u68 Z1864 68),Z6366,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2938 121),Z7510,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4459 u96 96),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u57 Z1242 57),(R (R Z5528 u102 102) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6670 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7754,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4718 u120 120),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u91 Z1422 91),(R (R Z5690 u102 102) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u109 Z2441 109),Z6885,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3550⟩,⟨⟨Z901,(R Z5041 u112 112),Z901,Z901⟩,⟨Z1594,Z5990,Z1594,Z1594⟩,⟨(R u53 Z2722 53),Z7131,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4246 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1129,Z5300,Z1129,Z1129⟩,⟨Z1984,Z6454,Z1984,Z1984⟩,⟨Z2999,(R Z7577 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z402 1),Z4518,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1311,(R (R Z5587 u96 96) u102 102),Z1311,Z1311⟩,⟨Z2221,Z6739,Z2221,Z2221⟩,⟨(R Z3259 u125 125),Z7800,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u16 Z711 16),Z4932,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1476,Z5744,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩,⟨⟨Z966,Z5070,Z966,Z966⟩,⟨(R u16 Z1623 16),Z6062,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u117 Z2751 117),Z7176,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4302,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R Z5348 u96 96) u120 120),Z1163,Z1163⟩,⟨Z2021,Z6522,Z2021,Z2021⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7649,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4598,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1338,(R (R Z5621 u96 96) u120 120),Z1338,Z1338⟩,⟨Z2248,(R Z6778 u64 64),Z2248,Z2248⟩,Z3353⟩,⟨⟨Z747,(R Z4982 u96 96),Z747,Z747⟩,⟨Z1509,(R Z5842 u112 112),Z1509,Z1509⟩,⟨Z2634,Z7006,Z2634,Z2634⟩,Z3696⟩,⟨⟨(R u68 Z1008 68),(R (R Z5131 u102 102) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,Z6130,Z1788,Z1788⟩,⟨(R u53 Z2807 53),(R Z7264 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4076 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25276 ok25276)
