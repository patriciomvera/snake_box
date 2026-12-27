import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s13569 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16846094424) (lf 90119) (lf 90119)) (lf 127008023044291) (lf 17114783975) (lf 131948912148524)) (node (node (lf 11879456911) (lf 11140382746) (lf 11879456911) (lf 11879456911)) (lf 122610110881991) (lf 3309873) (lf 12214599734)) (node (lf 1384489) (lf 1908841) (lf 3391869) (lf 15301836900)) (node (lf 12282388643) (lf 17114734831) (lf 1089632) (lf 124807320944652))) (node (node (node (lf 172037) (lf 936845484885409804) (lf 172037) (lf 172037)) (lf 15638012101) (lf 1121531563521933496) (lf 11677958190)) (node (node (lf 963870386017198214) (lf 11140382752) (lf 963870386017198214) (lf 963870386017198214)) (lf 12691792317210438467608) (lf 3490127) (lf 1026920777310224438)) (node (lf 12416524453) (lf 9150666052579048063144) (lf 8926117932) (lf 1026938369496236108)) (node (lf 101717107957911) (lf 1085498367919390896) (lf 8926265422) (lf 1022408384944848918))) (node (node (node (lf 1187973) (lf 127552879132686) (lf 1187973) (lf 1187973)) (lf 12322920481182758518798) (lf 14093884496544902529086) (lf 6040420404)) (node (node (lf 2214780943) (lf 114360215797796) (lf 2214780943) (lf 2214780943)) (lf 17047478486) (lf 3408225) (lf 14362001486)) (node (lf 1433647) (lf 1941707) (lf 95666437881902) (lf 6443188302)) (node (lf 66524279119913) (lf 2023603) (lf 8926494810) (lf 1044959919126413348))) (node (node (node (lf 9887652990688889487364) (lf 7231979443291280621590) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 6107619411) (lf 3260681) (lf 131948912263220)) (node (node (lf 88253503491431971867082756) (lf 127556100358206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130307766132933) (lf 3408241) (lf 139652339056726)) (node (lf 8781505959783715618958) (lf 8389501005) (lf 100064484245558) (lf 1144031961553010774)) (node (lf 17114325167) (lf 2007269) (lf 136348368339064) (lf 1044959920871243838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936826793187459084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4899528773) (lf 16577781943) (lf 136347764326444)) (node (node (lf 1543675923) (lf 936849882931986458) (lf 1543675923) (lf 1543675923)) (lf 122609976631495) (lf 3522871) (lf 12214829110)) (node (lf 7046766631) (lf 66528037642341) (lf 3506557) (lf 15436054630)) (node (lf 31339638464533) (lf 17114718383) (lf 16107217008) (lf 1859596))) (node (node (node (lf 1613957) (lf 9529671694) (lf 1613957) (lf 1613957)) (lf 5302231115) (lf 1121530463204868280) (lf 1080959575597465646)) (node (node (lf 2214797333) (lf 12348489760) (lf 2214797333) (lf 2214797333)) (lf 136903762043081) (lf 3490135) (lf 1144014369366736950)) (node (lf 3154485291) (lf 9150666052578913616040) (lf 125353251864620) (lf 117656066375756)) (node (lf 101717107859607) (lf 974931) (lf 131950321729614) (lf 124805710135322))) (node (node (node (lf 1253521) (lf 13288128532) (lf 1253521) (lf 1253521)) (lf 62127843434573) (lf 140203773386943) (lf 136347495530548)) (node (node (lf 4228079639) (lf 101166881374256) (lf 4228079639) (lf 4228079639)) (lf 193520556703776) (lf 3391845) (lf 15435874382)) (node (lf 91277957943850287122169870) (lf 1958059) (lf 1089588) (lf 131949717749838)) (node (lf 12416639129) (lf 1859763) (lf 8926494816) (lf 1022425978204897318))) (node (node (node (lf 783705509597364358) (lf 114359276273686) (lf 783705509597364358) (lf 783705509597364358)) (lf 14430134419) (lf 3195149) (lf 125351037239348)) (node (lf 125355399856260) (lf 9003056068993060733092) (lf 3391859) (lf 16643981402)) (node (lf 62125695688749) (lf 1957999) (lf 1080963975053443126) (lf 131949717749850)) (node (lf 1564849) (lf 8121147479) (lf 95663954444332) (lf 1022435875957178438)))) (node (node (node (node (lf 1335431) (lf 855766396733407244) (lf 1335431) (lf 1335431)) (lf 7047028805) (lf 66527500640313) (lf 11677564974)) (node (node (lf 115460667523219) (lf 122058541875226) (lf 115460667523219) (lf 115460667523219)) (lf 135804653068439) (lf 3195205) (lf 100062001217590)) (node (lf 3825606697) (lf 136905372803303) (lf 3408255) (lf 139654083887216)) (node (lf 1499191) (lf 13577312605488510992432) (lf 17046683655) (lf 124807320944660))) (node (node (node (lf 581639) (lf 96766553096206) (lf 581639) (lf 581639)) (lf 44535388872717) (lf 2089211) (lf 737332)) (node (node (lf 5972959257) (lf 12751192096) (lf 5972959257) (lf 5972959257)) (lf 1558312547387064394) (lf 3359067) (lf 737356)) (node (lf 26941055131661) (lf 909411) (lf 8926494764) (lf 131948912263244)) (node (lf 105015642742935) (lf 2023669) (lf 117656670437462) (lf 2056218))) (node (node (node (lf 1646745) (lf 10066542614) (lf 1646745) (lf 1646745)) (lf 53331750395921) (lf 1148555359906676926) (lf 117654187327540)) (node (node (lf 6509830161) (lf 114361021104176) (lf 6509830161) (lf 6509830161)) (lf 1892579) (lf 3424615) (lf 17046683726)) (node (lf 105015105904783) (lf 1941613) (lf 8926265396) (lf 1035945568885227606)) (node (lf 16711622809) (lf 8389599349) (lf 1117018060839911524) (lf 1044959919931719728))) (node (node (node (lf 2214731791) (lf 96760244731930) (lf 2214731791) (lf 2214731791)) (lf 2007257) (lf 3293461) (lf 1035953265466703924)) (node (lf 88859811120685952419553286) (lf 108203214782563847118798918) (lf 3252619) (lf 15435874400)) (node (lf 16174686383) (lf 7584210991) (lf 638981) (lf 131949717749856)) (node (lf 13356277955) (lf 8523800631) (lf 639020) (lf 1022435876628267088)))) (node (node (node (node (lf 1597587) (lf 96760244731916) (lf 1597587) (lf 1597587)) (lf 13490512069) (lf 136905775456473) (lf 125356003328046)) (node (node (lf 5838921751) (lf 14496235546) (lf 5838921751) (lf 5838921751)) (lf 1777753) (lf 3359055) (lf 963870381855916086)) (node (lf 11879653543) (lf 136904835899561) (lf 95666437472300) (lf 117653516173388)) (node (lf 34638307581975) (lf 132506789224625) (lf 131950321729612) (lf 127558583386132))) (node (node (node (lf 1630343) (lf 7674728318260832927758) (lf 1630343) (lf 1630343)) (lf 12249124496039062568972) (lf 208915598884972) (lf 16643981364)) (node (node (lf 14564139161) (lf 15570108448) (lf 14564139161) (lf 14564139161)) (lf 17047478486) (lf 3490139) (lf 16107044940)) (node (lf 11068532859376786292772) (lf 109412288176133264657432618) (lf 11677319173) (lf 131949717749836)) (node (lf 9076653869361651826838) (lf 2007219) (lf 117656670666838) (lf 1022408385884373028))) (node (node (node (lf 11476787339) (lf 10066591766) (lf 11476787339) (lf 11476787339)) (lf 16107839632) (lf 3514795) (lf 1144031961552699444)) (node (node (lf 11476967587) (lf 104465953177656) (lf 11476967587) (lf 11476967587)) (lf 57731139018789) (lf 3391851) (lf 126458199326806)) (node (lf 7010555477762724118670) (lf 7584194605) (lf 8926494772) (lf 117656066457686)) (node (lf 8523341879) (lf 8389566517) (lf 126452763689062) (lf 1022431476971077688))) (node (node (node (lf 5435957261) (lf 14898429978) (lf 5435957261) (lf 5435957261)) (lf 12618104419557713788998) (lf 3309861) (lf 12214435894)) (node (lf 6715398561535624495238) (lf 128108608413863) (lf 3449251) (lf 17046683744)) (node (lf 1466419) (lf 8523735119) (lf 14362386518) (lf 15233974284)) (node (lf 11953940561512800755716) (lf 17114800375) (lf 16107044908) (lf 15235416144))))) (node (node (node (node (node (lf 155655) (lf 1859806) (lf 155655) (lf 155655)) (lf 963880284776317062) (lf 17114783959) (lf 6443089964)) (node (node (lf 14026940559) (lf 936845484885409818) (lf 14026940559) (lf 14026940559)) (lf 122610110881943) (lf 3424565) (lf 126456051843126)) (node (lf 2751782949) (lf 62129454243941) (lf 3416479) (lf 139653278580836)) (node (lf 12282388627) (lf 16175194287) (lf 15301910628) (lf 124808529051660))) (node (node (node (lf 303109) (lf 13959299084) (lf 303109) (lf 303109)) (lf 14564335817) (lf 1121531563521802424) (lf 139649654702126)) (node (node (lf 963870385950048390) (lf 936845484885409824) (lf 963870385950048390) (lf 963870385950048390)) (lf 14564384969) (lf 3359063) (lf 1080963973643976758)) (node (lf 15637749925) (lf 8855486620552901755048) (lf 117656670355500) (lf 1035945568885194828)) (node (lf 105015777091751) (lf 974965) (lf 6443089927) (lf 1022425977131155478))) (node (node (node (lf 1253509) (lf 213012) (lf 1253509) (lf 1253509)) (lf 12322920480632667160590) (lf 1720444884832141374) (lf 6443073588)) (node (node (lf 4228128791) (lf 96768163708966) (lf 4228128791) (lf 4228128791)) (lf 53332287299617) (lf 3490145) (lf 737358)) (node (lf 34637904994347) (lf 1941675) (lf 1026916381478387758) (lf 8322236494)) (node (lf 11511025036863824265240) (lf 2056419) (lf 139646903238746) (lf 15235055652))) (node (node (node (lf 9887797105876965343236) (lf 7674701301061115166742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 6107586627) (lf 3293449) (lf 136347495645236)) (node (node (lf 92370051022980) (lf 114362363281476) (lf 92370051022980) (lf 92370051022980)) (lf 9003074085041039229124) (lf 3457393) (lf 786522)) (node (lf 8781505959233624260750) (lf 8389500973) (lf 963870384741597238) (lf 8322285658)) (node (lf 140200551833775) (lf 2023543) (lf 1144050653720461432) (lf 15235268670)))) (node (node (node (node (lf 1138821) (lf 163852) (lf 1138821) (lf 1138821)) (lf 5973286983) (lf 16577650871) (lf 11677368366)) (node (node (lf 1812111379) (lf 12348489754) (lf 1812111379) (lf 1812111379)) (lf 122609976631447) (lf 3309881) (lf 139650191573046)) (node (lf 3288670245) (lf 62129454227497) (lf 3539325) (lf 139653412798566)) (node (lf 64324987297813) (lf 1974385) (lf 16644087928) (lf 1022425976594284558))) (node (node (node (lf 122887) (lf 9529720846) (lf 122887) (lf 122887)) (lf 6107537483) (lf 1024123) (lf 100062001020980)) (node (node (lf 3825410069) (lf 882809985133166624) (lf 3825410069) (lf 3825410069)) (lf 16711885001) (lf 3211609) (lf 1080963974449463350)) (node (lf 3020251147) (lf 909421) (lf 126452763508780) (lf 1144031961552699468)) (node (lf 135802102669463) (lf 811091) (lf 136348368306254) (lf 124808529051674))) (node (node (node (lf 1384593) (lf 882787994900316182) (lf 1384593) (lf 1384593)) (lf 62128917192783) (lf 1148555360443678942) (lf 8322121780)) (node (node (lf 4228079631) (lf 7969849220534656024624) (lf 4228079631) (lf 4228079631)) (lf 827491) (lf 3424613) (lf 16107044942)) (node (lf 91277957943849737030778894) (lf 1859787) (lf 8926101556) (lf 136347764326478)) (node (lf 16711622839) (lf 1728691) (lf 8322285575) (lf 1044959919260631078))) (node (node (node (lf 79174434898054) (lf 118757322850326) (lf 79174434898054) (lf 79174434898054)) (lf 1777875) (lf 3244301) (lf 126450683084852)) (node (lf 125355601207428) (lf 9003074083391570215076) (lf 3424627) (lf 1015898)) (node (lf 11216124826914795094032) (lf 7584211047) (lf 100064484622390) (lf 136347764326490)) (node (lf 1515697) (lf 8121147447) (lf 426028) (lf 1044959921408114758)))) (node (node (node (node (lf 1204363) (lf 2147696652) (lf 1204363) (lf 1204363)) (lf 5973352521) (lf 13872496543863466164312) (lf 11677581358)) (node (node (lf 1243006692703223812) (lf 12751192090) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 9076798002144061571270) (lf 3227973) (lf 1035927976699084854)) (node (lf 7046832169) (lf 136904835915977) (lf 3441023) (lf 16644014200)) (node (lf 34638441930791) (lf 13577312605488510795824) (lf 117656670355532) (lf 124807857881108))) (node (node (node (lf 1171591) (lf 101164599672846) (lf 1171591) (lf 1171591)) (lf 59928551661581) (lf 1711436586065756268) (lf 786484)) (node (node (lf 5973155865) (lf 13959299104) (lf 5973155865) (lf 5973155865)) (lf 1558312547387064346) (lf 3391835) (lf 786508)) (node (lf 24741897609229) (lf 909387) (lf 139646903238700) (lf 8322236492)) (node (lf 7010591510958326464662) (lf 2056437) (lf 1026938371710943318) (lf 124806381305888))) (node (node (node (lf 1646761) (lf 882787994900365334) (lf 1646761) (lf 1646761)) (lf 16107839688) (lf 9408965512754617893054) (lf 1026938369496236084)) (node (node (lf 1297089471455625232) (lf 118759067680816) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 1859779) (lf 3457383) (lf 14362034262)) (node (lf 105015105872015) (lf 7584194661) (lf 125353251864628) (lf 1080981565830021206)) (node (lf 1116994424628641944) (lf 8121131109) (lf 125353252061284) (lf 15235153968))) (node (node (node (lf 3288473615) (lf 101158828113946) (lf 3288473615) (lf 3288473615)) (lf 134154915823812) (lf 3178785) (lf 1080989262411497524)) (node (lf 100617059360931) (lf 108203214782563847118798886) (lf 3375481) (lf 16107044960)) (node (lf 16174686377) (lf 8523735143) (lf 1089614) (lf 8855473108646722584676)) (node (lf 1613893) (lf 7986798679) (lf 786476) (lf 124809469624400)))) (node (node (node (node (lf 1597603) (lf 104457765650444) (lf 1597603) (lf 1597603)) (lf 14564270279) (lf 136905641238745) (lf 126455514972206)) (node (node (lf 118209782145171) (lf 1818650) (lf 118209782145171) (lf 118209782145171)) (lf 66526963769431) (lf 3408207) (lf 963870382258569270)) (node (lf 12416524455) (lf 136905372803273) (lf 100064484048940) (lf 8322138188)) (node (lf 93696104730989123407855654) (lf 1085498367919587536) (lf 136348368306252) (lf 1859604))) (node (node (node (lf 79791760605869320014184452) (lf 114358739402766) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12322920481182758551622) (lf 1711436586065756268) (lf 1015860)) (node (node (lf 2214813719) (lf 96768029491236) (lf 2214813719) (lf 2214813719)) (lf 1827030) (lf 3539291) (lf 16643981388)) (node (lf 11068532859376786292748) (lf 1958125) (lf 11678031918) (lf 136347764326476)) (node (lf 9076653868811560468630) (lf 2056439) (lf 8926265434) (lf 1022418281489170468))) (node (node (node (lf 13624270987) (lf 91269531746326) (lf 13624270987) (lf 13624270987)) (lf 131955422724240) (lf 3383707) (lf 6443188276)) (node (node (lf 12013854883) (lf 114361960628286) (lf 12013854883) (lf 12013854883)) (lf 107598678076773038304280644) (lf 3457387) (lf 131955757547606)) (node (lf 8781505959783715651750) (lf 8389501029) (lf 139646903238708) (lf 1035945570361720918)) (node (lf 8523341871) (lf 7852564533) (lf 1144040758115811430) (lf 1022435875017654328))) (node (node (node (lf 3288604689) (lf 262170) (lf 3288604689) (lf 3288604689)) (lf 12618104419557713788950) (lf 3162407) (lf 12214452278)) (node (lf 8486285992611741450374) (lf 9076870068535266394310) (lf 3187075) (lf 126459138850916)) (node (lf 3691421747) (lf 8523735087) (lf 14362001415) (lf 124805575901196)) (node (lf 1026930679425286276) (lf 16712130791) (lf 16643981356) (lf 124809469689944))))) (node (node (node (node (node (lf 548871) (lf 2056414) (lf 548871) (lf 548871)) (lf 1035937878814244998) (lf 17114783927) (lf 117654187327532)) (node (node (lf 14027202705) (lf 972874282441244698) (lf 14027202705) (lf 14027202705)) (lf 119311441649815) (lf 3522869) (lf 131953610063926)) (node (lf 3288670247) (lf 66527500755045) (lf 3441021) (lf 131956831289446)) (node (lf 100067571941522) (lf 17114718439) (lf 15435874309) (lf 124809065988108))) (node (node (node (lf 565253) (lf 936826793187508238) (lf 565253) (lf 565253)) (lf 15638077641) (lf 9187586568371679461560) (lf 95665833754670)) (node (node (lf 1677910037) (lf 972874282441244704) (lf 1677910037) (lf 1677910037)) (lf 16711885015) (lf 3408215) (lf 100063880364086)) (node (lf 15637815465) (lf 9150634525732254580904) (lf 8926216236) (lf 1080981565829988428)) (node (lf 105015777091735) (lf 958563) (lf 125353251864654) (lf 1022435872735952918))) (node (node (node (lf 1384581) (lf 262164) (lf 1384581) (lf 1384581)) (lf 1712209) (lf 1720444884832075838) (lf 125351037075508)) (node (node (lf 4228128783) (lf 101166210285606) (lf 4228128783) (lf 4228128783)) (lf 193520556769360) (lf 3514795) (lf 786510)) (node (lf 26941189349391) (lf 1958115) (lf 1080959577006932014) (lf 8322285646)) (node (lf 11511308765289616048152) (lf 2056403) (lf 125353251864672) (lf 16845668388))) (node (node (node (lf 1171471) (lf 999903580947726358) (lf 1171471) (lf 1171471)) (lf 1761491) (lf 3326217) (lf 8322236468)) (node (node (lf 1026913085091496068) (lf 14899871824) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 9003074085041039229092) (lf 3482023) (lf 15435874394)) (node (lf 1450033) (lf 7315497005) (lf 100064484343862) (lf 1080989262411497562)) (node (lf 139650796011694) (lf 8523817079) (lf 139646903238780) (lf 15235317828)))) (node (node (node (node (lf 1335429) (lf 82465117093900) (lf 1335429) (lf 1335429)) (lf 5436416069) (lf 2039929) (lf 95663954493486)) (node (node (lf 12013723795) (lf 882809985133166618) (lf 12013723795) (lf 12013723795)) (lf 135804653068487) (lf 3350935) (lf 963870381587398710)) (node (lf 3825541157) (lf 132506789404901) (lf 3359103) (lf 136355548954736)) (node (lf 11363716797751741530148) (lf 62129454063665) (lf 1089660) (lf 124804636262420))) (node (node (node (lf 188423) (lf 7674584203072756809742) (lf 188423) (lf 188423)) (lf 6107553867) (lf 1040507) (lf 622644)) (node (node (lf 5972893717) (lf 936853181466918944) (lf 5972893717) (lf 5972893717)) (lf 16711884953) (lf 3227993) (lf 639052)) (node (lf 11745452195) (lf 893003) (lf 131950321729580) (lf 6443188300)) (node (lf 105015642841239) (lf 679987) (lf 8926494798) (lf 124809065988122))) (node (node (node (lf 1646737) (lf 936831191234068502) (lf 1646737) (lf 1646737)) (lf 53331750395977) (lf 1148555360443678910) (lf 6443089972)) (node (node (lf 4228046863) (lf 104465416306736) (lf 4228046863) (lf 4228046863)) (lf 843875) (lf 3457381) (lf 16643981390)) (node (lf 97318524477583) (lf 1859755) (lf 8926117940) (lf 117654187360342)) (node (lf 136901614297257) (lf 9224480056518695862450) (lf 1035953267681312868) (lf 15235072038))) (node (node (node (lf 95667176464518) (lf 14899396630) (lf 95667176464518) (lf 95667176464518)) (lf 1728709) (lf 3195157) (lf 131948912312372)) (node (lf 1368103) (lf 1892455) (lf 3506547) (lf 17046683738)) (node (lf 11879702697) (lf 8523751535) (lf 1144014369836744758) (lf 139646433460314)) (node (lf 12752191664) (lf 8523800679) (lf 12214255660) (lf 15235334214)))) (node (node (node (node (lf 1335435) (lf 104457765601292) (lf 1335435) (lf 1335435)) (lf 7047094345) (lf 13872496543863466164280) (lf 11677679662)) (node (node (lf 10182836929063844724740) (lf 936857579513495578) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 9076770979996205891734) (lf 3342661) (lf 1116992771199713334)) (node (lf 7046897705) (lf 136904835915945) (lf 3473791) (lf 139654620758136)) (node (lf 34638441930775) (lf 132507192074417) (lf 8926265420) (lf 124808529051668))) (node (node (node (lf 1237127) (lf 7674701296663068655630) (lf 1237127) (lf 1237127)) (lf 12249124497688531386436) (lf 1711436586065756268) (lf 15435874356)) (node (node (lf 12416393367) (lf 14496235552) (lf 12416393367) (lf 12416393367)) (lf 1558312547386998810) (lf 3440987) (lf 15301640268)) (node (lf 26941055082509) (lf 909355) (lf 95666437521454) (lf 8322285644)) (node (lf 9076653869361651925158) (lf 2007267) (lf 1035945570965700694) (lf 1859616))) (node (node (node (lf 7379454317793767374980) (lf 936831191234117654) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 14027391120) (lf 3162371) (lf 1080981565829988404)) (node (node (lf 2617548835) (lf 14899609648) (lf 2617548835) (lf 2617548835)) (lf 1859747) (lf 3506535) (lf 14362083414)) (node (lf 131403384938639) (lf 8389533805) (lf 126452763508788) (lf 117656066408534)) (node (lf 1564735) (lf 8121131061) (lf 1144039658604183652) (lf 16845766704))) (node (node (node (lf 2214731789) (lf 107756703186970) (lf 2214731789) (lf 2214731789)) (lf 1761367) (lf 3211553) (lf 1117018059967332404)) (node (lf 127005338427555) (lf 108203214782563297027211302) (lf 3408249) (lf 16643981408)) (node (lf 16174686353) (lf 7449927759) (lf 638983) (lf 124804099325964)) (node (lf 11953832472922519257092) (lf 7986798647) (lf 15301640236) (lf 1044959922079203408)))) (node (node (node (node (lf 7158066364012550996100) (lf 114354578259980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 15638012103) (lf 136904835801273) (lf 131953073193006)) (node (node (lf 819738705199775878) (lf 15570108442) (lf 819738705199775878) (lf 819738705199775878)) (lf 66526963769417) (lf 3440975) (lf 8486466144289054965814)) (node (lf 15637749927) (lf 136905372803241) (lf 1089580) (lf 117653784674380)) (node (lf 93696104730989123407855638) (lf 1085498367919587504) (lf 8926494796) (lf 2056212))) (node (node (node (lf 1384583) (lf 118756785979406) (lf 1384583) (lf 1384583)) (lf 12322785372643846045710) (lf 2089087) (lf 17046683700)) (node (node (lf 2214813711) (lf 7674674287159932289060) (lf 2214813711) (lf 2214813711)) (lf 17047478486) (lf 3318163) (lf 1015884)) (node (lf 11068532857727317475340) (lf 1941731) (lf 11677319175) (lf 117654187327566)) (node (lf 1515577) (lf 2023651) (lf 6443188231) (lf 1022421580024102948))) (node (node (node (lf 111062084075659) (lf 96767089967126) (lf 111062084075659) (lf 111062084075659)) (lf 131955422724240) (lf 3211529) (lf 125351037190196)) (node (node (lf 1351717) (lf 118760007204926) (lf 1351717) (lf 1351717)) (lf 107598678076773038304280612) (lf 3285391) (lf 136353804124246)) (node (lf 8781442908838841073806) (lf 7315693645) (lf 12214902838) (lf 1080981566635507798)) (node (lf 12819292335) (lf 16712114405) (lf 131950321827952) (lf 1044959920468590648))) (node (node (node (lf 5436088337) (lf 11006148634) (lf 5436088337) (lf 5436088337)) (lf 12618104419007622332438) (lf 3457325) (lf 117659958689846)) (node (lf 8486322021408760414342) (lf 9076870068535266394278) (lf 3219847) (lf 131956697071716)) (node (lf 3557187619) (lf 7449731119) (lf 1089626) (lf 124806381305868)) (node (lf 1630279) (lf 16712130775) (lf 1015852) (lf 1044959922616074328))))) (node (node (node (node (node (lf 548875) (lf 15571116136) (lf 548875) (lf 548875)) (lf 8486466154191170060422) (lf 16577781975) (lf 126450683084844)) (node (node (lf 1204243) (lf 11811553306) (lf 1204243) (lf 1204243)) (lf 135804250415255) (lf 3424567) (lf 136351656640566)) (node (lf 3825541159) (lf 66528037642343) (lf 3473789) (lf 136354877866086)) (node (lf 29140480991253) (lf 16040911023) (lf 15435874311) (lf 127558583386124))) (node (node (node (lf 1351813) (lf 82472901722126) (lf 1351813) (lf 1351813)) (lf 15638143177) (lf 1121531562716496056) (lf 1026916379263713326)) (node (node (lf 2214797335) (lf 11811553312) (lf 2214797335) (lf 2214797335)) (lf 14564384921) (lf 3424599) (lf 1035927976699232310)) (node (lf 15637881001) (lf 9150666052579047833768) (lf 8926265388) (lf 1117010363385823308)) (node (lf 135802505339063) (lf 958547) (lf 126452763508814) (lf 1044959918186889238))) (node (node (node (lf 1646725) (lf 11811553300) (lf 1646725) (lf 1646725)) (lf 53331750412365) (lf 14093884496544902529086) (lf 131948912148532)) (node (node (lf 1812127759) (lf 104464745218086) (lf 1812127759) (lf 1812127759)) (lf 193520556769312) (lf 3375461) (lf 15301640270)) (node (lf 34637904994343) (lf 2056431) (lf 1144009971790233646) (lf 126452159529038)) (node (lf 12416639145) (lf 1859795) (lf 131950321729632) (lf 1022413883576811558))) (node (node (node (lf 5301985295) (lf 104463671476246) (lf 5301985295) (lf 5301985295)) (lf 1728707) (lf 3178765) (lf 139646433181748)) (node (node (lf 1026913085091496068) (lf 14899937368) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8707908163813707907236) (lf 3359091) (lf 16107044954)) (node (lf 26941189365801) (lf 16175177957) (lf 1026920779524898870) (lf 126452159529050)) (node (lf 1564857) (lf 8121147495) (lf 11677319212) (lf 1022431477910601798)))) (node (node (node (node (lf 1597573) (lf 82465519747084) (lf 1597573) (lf 1597573)) (lf 5973286981) (lf 66528305946681) (lf 100067235512366)) (node (node (lf 14161207443) (lf 936853181466918938) (lf 14161207443) (lf 14161207443)) (lf 122609976533143) (lf 3547567) (lf 100063880249398)) (node (lf 7046766629) (lf 136904835916005) (lf 3383707) (lf 16107143280)) (node (lf 11363716797751741530132) (lf 13577312605488510992464) (lf 17046741118) (lf 15233925140))) (node (node (node (lf 319495) (lf 7674638246268285353998) (lf 319495) (lf 319495)) (lf 42336231399437) (lf 1007707) (lf 639028)) (node (node (lf 3825475609) (lf 122058541875232) (lf 3825475609) (lf 3825475609)) (lf 1117012018962432152) (lf 3277145) (lf 14362001484)) (node (lf 11745452171) (lf 892971) (lf 136348368306220) (lf 125351037190220)) (node (lf 100617327796375) (lf 111830139851395718072385586) (lf 117656670388310) (lf 1859610))) (node (node (node (lf 1384601) (lf 122055857225750) (lf 1384601) (lf 1384601)) (lf 62128917192781) (lf 1148555360443547838) (lf 117653784674356)) (node (node (lf 6509830169) (lf 108863462883376) (lf 6509830169) (lf 6509830169)) (lf 1876195) (lf 3408231) (lf 1015886)) (node (lf 105015240155279) (lf 9224444023323630321834) (lf 117656670355508) (lf 1026938369496268886)) (node (lf 16711622825) (lf 2007157) (lf 1080989263820882020) (lf 16845684774))) (node (node (node (lf 95667109314694) (lf 127553416003606) (lf 95667109314694) (lf 95667109314694)) (lf 1777861) (lf 3277077) (lf 139646433230900)) (node (lf 56628540203047) (lf 57731273252903) (lf 3539315) (lf 15301640288)) (node (lf 11879702673) (lf 7584211023) (lf 1089612) (lf 126452159529056)) (node (lf 4765294659) (lf 8523800663) (lf 622636) (lf 16845946950)))) (node (node (node (node (lf 1335443) (lf 114354578210828) (lf 1335443) (lf 1335443)) (lf 7047159881) (lf 13872496543863466033208) (lf 11677728814)) (node (node (lf 1243022086067363844) (lf 13959299098) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 9076798001593970114710) (lf 3457357) (lf 100063880265782)) (node (lf 11342766245) (lf 136905372803301) (lf 3506559) (lf 17046683772)) (node (lf 31339772698647) (lf 132507057856689) (lf 125353251864652) (lf 124809065988116))) (node (node (node (lf 1368199) (lf 104463134605326) (lf 1368199) (lf 1368199)) (lf 12249124497688531386380) (lf 208915598884980) (lf 16107044916)) (node (node (lf 14563877015) (lf 1818656) (lf 14563877015) (lf 14563877015)) (lf 12765696388194831515674) (lf 3473755) (lf 15435874380)) (node (lf 11068262641749675245580) (lf 614443) (lf 819750798618968110) (lf 125352647884876)) (node (lf 9076653869361651925142) (lf 2007251) (lf 1080981567239487574) (lf 2056224))) (node (node (node (lf 1812045835) (lf 122055857274902) (lf 1812045835) (lf 1812045835)) (lf 131955422724240) (lf 3416479) (lf 1117010363385823284)) (node (node (lf 11208532131) (lf 127555160834096) (lf 11208532131) (lf 11208532131)) (lf 1876069) (lf 3359083) (lf 125358687682646)) (node (lf 131404458745999) (lf 7584194637) (lf 131950321729588) (lf 1144031961552732246)) (node (lf 69823216672815) (lf 8389566565) (lf 1144039658738401380) (lf 1022425979412856888))) (node (node (node (lf 3288473613) (lf 114354578259994) (lf 3288473613) (lf 3288473613)) (lf 48934106488855) (lf 3244321) (lf 1117019159478976564)) (node (lf 127005875364007) (lf 131407277777063) (lf 3424633) (lf 1015904)) (node (lf 1080961229026295952) (lf 7449927727) (lf 14362001413) (lf 15233925132)) (node (lf 11953940559313576148996) (lf 7986667575) (lf 15435874348) (lf 13959454800)))) (node (node (node (node (lf 106501) (lf 262156) (lf 106501) (lf 106501)) (lf 14027399365) (lf 1121531563521933528) (lf 136351119769646)) (node (node (lf 963853893275631750) (lf 11006148640) (lf 963853893275631750) (lf 963853893275631750)) (lf 66526963769369) (lf 3457359) (lf 963870384137617462)) (node (lf 11879653541) (lf 9150666052579048063176) (lf 8926101548) (lf 117654187327564)) (node (lf 105015777091763) (lf 8892402629997261095088) (lf 139646903238732) (lf 1022407285433204758))) (node (node (node (lf 1646727) (lf 14899331086) (lf 1646727) (lf 1646727)) (lf 12322920481182758551566) (lf 1720444884832141422) (lf 117653516156980)) (node (node (lf 4228128795) (lf 101166076067876) (lf 4228128795) (lf 4228128795)) (lf 2080991) (lf 3375457) (lf 17046683724)) (node (lf 11068532859376786243596) (lf 2056429) (lf 95666437718062) (lf 117656066375758)) (node (lf 66524279136309) (lf 2023635) (lf 136348368306266) (lf 1022435873675477028))) (node (node (node (lf 42334217707533) (lf 101165136543766) (lf 42334217707533) (lf 42334217707533)) (lf 1728595) (lf 3227913) (lf 126450683035700)) (node (node (lf 55528894341157) (lf 14899724350) (lf 55528894341157) (lf 55528894341157)) (lf 107598678076771388835266596) (lf 3375473) (lf 14362312790)) (node (lf 8781505959783715651726) (lf 7315693613) (lf 100064484229174) (lf 1117010363654537302)) (node (lf 17114325175) (lf 2040053) (lf 1144046255673950320) (lf 15235219512))) (node (node (node (lf 5436219409) (lf 936839987327189018) (lf 5436219409) (lf 5436219409)) (lf 119311441748119) (lf 3457327) (lf 12214550582)) (node (lf 8486322024707362447494) (lf 9076870067985174806694) (lf 3375485) (lf 136354743648356)) (node (lf 3557187603) (lf 16175194343) (lf 786437) (lf 124806918242316)) (node (lf 56630687948871) (lf 16712130743) (lf 17046683692) (lf 15235481688))))))
set_option maxRecDepth 524288 in
private def p13569 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3aa092c1250645140e11682b089fb0a6c20944fb823e038a27cc125064d13de040806c89e304a426d41f183e2081a18dc42d063505161be814489df0fcc49744ed86aa249a190c375064113ae166895c89cb10c449944e3885a13aa264c42f1295131601a891888b710b422d42db85960b6a178c2cd05e1038601180e083eb00940fa41f7804a07da030c01f00c1018e00f8062812b008404a40978042025a0fcc02503f103c601780f0812700840494443885a110a179c2cd05e5128e28184c888cb143c23244938a1e128a247c4f1092512262478488890b123c24244a9898a12a226dc4e509b5132e27284e2897b13e427b448389f2120a24ac4f9099512362468494890312f42404479897a11e2248c4fd0921002627d800888f713ec23d43af89de0eba273c4ed075d119627383ae8077119401d446388c600ea22ec45d0075130e21684c2887310ac21c42b5885e0ad215bc42f056d0ac621782b0856710bc15942dd85960b7216fc2cb05bd247e01a891e8f8b10c43e244dd8862137249dc0331285134616884d0896710c4259492d886224ea488c0351221244e01c891292070de449548fb8862240a07cc03701f103ee01b80fa81fb00dc07e42078072081a102c0390409080e01c8202889f10c4227444d88621132228c43108a1112e218844a88a710c422948e9886223a2037c03300dd0bfe16882fe813f00d404f40a3806a028a050c035014101b6019806c80d300cc034406b806601aa04ec03501390b9616782e485d30b3c17442fd85a20bf217dc2d105f5038e01380e281d7009c07540e7804e039a074c02701d107ee01481fa91f310ac47c42e7859e0b9a175c2cf05d51db6019895a89b310ac4ac445588561db2008c02700210b8e1b382e2869700dc47d433989b20ce2004c4550011016e02d834e8123210405e889c80bb0f34048834d06960174496495d86e60bca4adc08300b601aa3d8c2d101ee1ec24acc42f0dd5255e1ee8317083d25561af80df02711db6217842d0ed9254e1148247047d25261ef82ad084524561fe83df117f0a94211442984ca09ca213c427076210a218ec0b7016a108a0e6c3ff063a07342104011807a0044073480187be0aac20f44c791da131a280c9490a011fbe1eb835b086b10ac21a47cf85a21ec23e2c3f909b911f6272847c8f6f037c45f4437885610da3d8c31107f613423cec31106fe0e72275c2610565127e272849e89d306141e6410382061f2a15cc2b9007513761c0844c89a30dfc17e44cd870605c41ce44ad83960ffc21042e3859e0b8a24ec4d109f21272171c3dd062e0b8a255c4e50999117e278845f0075121e26584f90a0911be28184e9075d1186230803a88db12ac234c4fd08d90ae615c845c888f11dc06943bb89f2121a1d9c4f909d60eba1a3c4f109590c6e1f68373052a07f4223892105e10ae627e84688217042c1d983bb084610c440282a50571042e4a9831b021607ac3ea410b820a042c3e780e50f890c6e1a3841d10020c6c4a981eb0f6e1f54058807b0f3a008440083c5076609cc01481fb03e21fbc018820b0f6200ec045846188c2024c26e846e895f00ec48a84ae868f0d1c0f5839c8baf17542eb805492a70eec1a383b3062e0e740f5842092a307a41d0417382ea05cc02a494f886210041c2844c894f13e425344a1898a1282269c4e509a51436287850d087d25361c8816502b5252e13082b09293140c260494789fe1266287849885eb0b3417a494587da0dcc21f492f83fe0bc221dc43b125d250e040806a89b31364281849a891712f4245494184c209ea49fc36d087d24f61c183a089b7136c19c493b8702112a49cc38302b5115e22b8500926f09241c94925885e08ac1b089248963143c258492f885e0ad41598333125d1116216844489870de422244b38702114222dc3f1088510ee215850d0a22116c22b84ff096610ea22cc459098524d61b68900888310b41f68373088124ce0f1844c91f70b4416a80fa89af116c26b83388973116425c443386c209662168259086613fc22d84b10a1a23ea12cc22d06f210b41d183a7087e096415849318a0612ca12cc259096524864908512925f0ea421f492d85a60b5400e492b87de10fa24bc4e5092d24a61c884e18a02140c2704927845610b4492c51108ae12cc286845b09fe10cc1d382b0924710b4220491b92361432490c4f909a123be477833885eb07fc17a4145865e0cdc1c98145047d247e05b809c887f10b421f491d8962246e28784fe88ff139423f491980de01b40098049013d245e1ff81cb0849245626e8460922707c410240e5804e045c0724911813a102c04f48eb881223aa487c3c107960a4a072c0d701c9243601b811b00a9242e01c821d00a9242645c838d1165241e168843108020f3207fc037023203fa482c43107f2240a21dc2b3056a0e9c196843a92070e240f0844c839f073c0e88054920310b41f881d9088d096622b851084a7094c026825891ff091c114823691ef0b2c1ed835f11ed23f616782e291f710b41bc822d087e0ea415848f987b20d8c21a48f781be0b7a47ac247058923ce21684b10966116c22b84ff0a2210cc195843e91e310b41bd812908820ce428888ef8a061362476c50f0a1923ae168838701ee0bfa474c40508a50c8611481ff04750c7e18f80530641) (ReplayFast.packedGroup 6 0x134620484d094130db44e442e584960dbc1724a07870a0bea149c4030525119e18681b88013002423349d78602281a07ac0f513ad281e0de8424936b0fdc4da4a0387f60bea274c37d09b5135e18081b880370dac50140198032006c274418386ea135a00ec183003906d607b81b4940b0144027832891d303b40de81b483c70e240f188e885fb03b417e4239845208e249bc36f126d280e183839085cb132c1c940dd86020374172499f8072080400e493b816e027a487c0f7133d06ee20481ba82c7056c49d8162852f243c48f829693d30bac4f480e2891b24ac130848d0a2127fe26b84de93af0e1c0ad89d705f90b761ad83d705b925361c381b901ee0c044a649d1886a246c4d749cf91f2246c4d5497792ee248a4e6c1bf07d61052001c0a900050c6e166831a866f0d5419b41c38156070a4e4c3e513fd029e05389d0934b089c4e6445f870a117a04bc0ab012d0256055809481c304340704127824e2722250c3e7094113d61ff89a486a70d4c27a44ef86ea13ba4e0c0b5138118061aa860089d70fb4275492d8802273a085c33f0215244e10c891288bf1004400433792ee143218bc3f91259090e18b83dd0959052e033837d03b6248c28a847f093e052c19b824285d30f841744155825e055402d41f58166117a002c025091e117c00281f4812f062404b49eb87c227aa1a4c08304a908d620184dc82c308a411a415982c20d240ac437186e20522500c30f037120ee1258067107527561aa89d493ff0f444bd49fd86fe0bea0d2c0b5034a02724f5c36705c9242e01884468ff70e2c12942b980ae01e415c87b88feb004c03547f3810601aa3e8c21d040d1ee603c823100c511d618b83670739069e4e9809e833f069c0cf83cc88e3048c4854461880a113a049c471012d000e01080d308ea11dc234845f0006024a08bc11713d50cbe0108460812b022c0c48094827f013c02882f9064d04de09b832f027d11b605b8283013d0a2e04580ad815a024c23682a0811f0a2c047809e8f5b099415283df04e51eae3d682c30f55040e3dc81030f81018602b8060823f0b3c16a811e8f73043c08487b88f9701d403e87828f8f1fd416187fc8f2b1e543e881050f951e5608981090f8d0a0610d82808f271fcc16187fa8f1b1e5c161879484ef1e4c13b878c82430b3c16a81208f4700c401687a293f70b3c16a812301cd0ace13082b285030b441698281040d27e63ff87f905861ed24fbc21f03f527d61ed82d9031927ce16782d113e30144027832293df0db41f28922895f12bc15049ed93a6028a4e2c11b01f9244648889c5013927ae06b80e290030bfc40082fa93d30bac09188fc89eb0f4c27a450d87e2248a279c50d09e5279e1ff81b693cb0fbc130898489df0b34277491d886a247428144cf886a133c2094933849608b41b78355086a141c27f8509093e12c422c823f12660ad24b1c4b906aa258a4f1c50709960e3a223c45f088d278618884ac93bf23b44a249dd81f606d24edc40705f5276625c85090871275e1808165072113d618482da8947128c27a44ed86da13b421f49d587b210d220cc41b016e027c48f827f035a106220dc08d011e106620d8419079903860c480e093a7023c04683cc933f0e1c0ad448b8646267c19441c3812a070c238c48b08e1274603a801f005a022423049cf870a114a473c2c311cd2736193804f055d272e1ef84209393107419349c786aa24a20dcc409070e03dc17e41b383720f040d941ab835606841e649c5835e0f3223cc47908e1047e08f80e6925324a421a41218242039a078c10501e1270e10987f49383069405049bf865610d20f8c21903e126f648d843893770f9422141bb81ee06ea4dcc361087106760bd819c936f0e8c21a49b5813206724d9c3e5134526c606f83db05b926be0ec845a935b076c22149ab83b60dec22244e5880a0e2427249a9830203ea4d3c0df031918061b08600934b0f7c0e58422934710d448d844293430fe4227498d871226324cfc3fb05fd26761b089588c030d8c30044f186fa13c2240c3eb0132098414d8927090209ea232c46509fd266e033837d12a526661e88960932f02644a0499581320fdc4a04993845a019c1be823e932302dc050498f809209724c6c1e108a5262e1bc84c3048e254c06282c89313036c0c2498787ca0f444c2444b88020e14225498591e60ac4196833312f5260e26084bf08ae23b44c0c435065610fa4bfc8ed056225f6199843e92f725dc21f49798532104a4bbc91b086925d6041815e92e72584123892f0a1125c605d827a9067019c41948b58176219a420c1e1129d20f64198841082220f2400c11d01f1123649882b0807707d4246803a89cf115c25242a987fa0aa41ef82651002088413944d58972139a155c3df0556108a267c45709e912861e9830508290ade1168261099e135449884a109520adc12180c704f9120625384b488c722e445a8411115105ae231848102d525be1b1843492db030c163496b87c223f24b4c38912cf0fe4225496588ae10d20b6c16f02da01524b1c509086911460f0838908a125861b0843492bf100c47d4321848e0c824aec3d112b70d844938959923a10d24a5c08300d9250e24f84b6926702f4164492f88b20b12493c261123308ac158486d913602ec436450f9056030c41340eb823e)) (q (ReplayFast.packedGroup 6 0xd5421c41098b1a15f4020800b008e1604084856f03c223a408c84c1059201ac12a80bf017a20d2084c11b097214244dc89050212166a08dc2b5045615ba08cc56f048e15ca084c3d10211043e482858e821326644b7851e81f715842d581bf0a9903a62b58559037e1782070c97904e502060a68119010205da053c0e108f20252052c7b500e301d43bb80750efa01c43ba87cb014a02fc3c040a5829e252a04bc2250731000e3f2826f0fca088400180a50212025c3da80a7000602940878097020225643f681a30f6a270c3de80c30f3d029e05387a101761ea2053c9590242040a052c003012e04843da81030fda068c0d487e101861e9a001c7ff0fca27144fc80970fca271410b80a501ce1ed405881bd014e03a42578275000609dc3c780bf13821e42074c023003e1dea073c7c912b21e8a053c7e5138a1f2c3da40a5814e1f9204bc0a5012e1e1c05280970efe1f940528097077a0ed421287b5138a1e1420886f505861e0a045c08b065d029616782d50202029408a810f01ce1eea052c101059e0b543ee810d01ce1f0204bc0a50f6a01d43f289c5042e025c0018798812f1f944e28097014a1ed403a801f0fce085c053890b0fad025e05283bd076a109404b80e90f2d025e05287b5077a0ed421287e70fca271410b80a7012e03a620886f4812f025c3f440a7859e0b4c10c81fa814b1ed43f387e5138a085c16887930f8e1e3405287db022a025c3f481f1051e029c3d24097822a1ed403a801f059e0b54018845d08d2025c07487be814b1ed43f289c50f8e1e343f3821705861f6408a87b50fca271403a82d10f5602940458031065d02161a2834d05a20b5408d80fb01fa24340d1808512e91dee3bd81210efd1df603d80750ef91f26018802f0f91270e16782d501cd1f9e05880af0fb5029648987e6811302940444399859e0b441cc41f5841607d21ccc399024925660d487ec84430b3c169822103f51ff640389590ff10b6e1eb835b05b50d2e08c814d06951fc60e587ec842f1ff410b82150fe11ff64e187fc938b0b3c16989f685df0bbc40347ed85a20b544e242ef8f9a0bbc3f649af900e1f9416c87c2932f0d7c24ac4950a0a23e24c9c1f304e5122e2ed83050bc5070e1ec89e3086906260c481c288e3048c238822709150b6e51482da92ff1f0c3e981350f1125de3e187df03121e6a191c2cf05a20134025832292b30e343e94925823207b2488c227064507060e0845c903f227c40f8135114d23d646888c1026a208a479c2a5083d23be1808162858b091c16288e99262115c48c83a712c122e61bc8a328123024445c470b8622280a30dc3630c3511c60138470852f0f0414b470989620eac281470786c625da1f9c3ef12f50bd61f982f48df705a449b432585a20b3c19246f18a0e12ac1af42f586ea0bd2372c3ef13091b6611682b486bb04740d9433985960d7419c895289fb0fa427e413b8db20b2403d807502751b6603f807902751ade258897e8d0723d4399414b81da07f40a546359236111230dc12911dd17de1b6844486e304a40b4837087cf141425e850709a60f9c1e783b907620bcc47484148b0f078426e41b587720ec40da4397872e0d3a2c2c1d90d0d12061ef8422887723b4491424d86aa25ea103c21b040d09161bc897a83931b9437885870b0a1adc240870b12b21c1c1f28709124a26641e8895d130e13b44d789ab087e110c282898311e61b6412f87050d06186c1b481d5097a10ec2058171017e032416482c7048a0944126829f022617dc0e4885d127a1f543e989d3068624440ad45f78b0a161c4ac87070de2120438583e50e120f4435b84ed124a26ac4cc8505097a260c22188f3087602fc1648251049a0b1c14f81130a0e11f421f833507c21bec31a89550bed044e0b58111022610524acc4810e161adc3848925135e26ac341861b0396077436484ed0e0a05c40f646c986c20ea41d18959123112064cb87070d6e1bc4240840311f61b2430d82471326126c22b89990e11120637886d909021a0c508c1df1421265e38489970e0a1bc4364863507b224ca4cbc7c503aa0f7c35b81810d06265c36c81e71229265e1fc892707ee026425a83bb094e265c14c84230c6a06f40ce4a37854a0aea230c1df08c128d60e583ff084528ce1f2843e9463028404e83fd13a528be217892704c21352516c29b12e5287647c80df143a1412243c2610a050b7616e84870fdd0226044832e936308ac26d492387de248a1afc35f1361049e113812689470d7c18289b109461282503c401140d0b9e18682e682c3091c0b042c589820b12515c36f04960e3a19cc229067124de1ab89369453121c21a4a2784960e4a512c24f06ae0e4a511c36d071d27361ea89cc9443244c139492386f2248a312c37b06f2189250fc1bf0339276e1c389da906706fc419439d86fe0e7219bc36d066d0bf61c2840105f92876241818c933f267c17f4a1b86aa10d250cc04902ed119616584650fdd285e476874192061d023f9c2490d8905660ac812f0fe528560ec868081eb04b407a439d86ce0e72509c3e5127d24ae1b6892a927b05c449e439d861a0e720e4c1c903d913a611684e89423101447ec2bb089d058e1b388fc81e703cc0b14a0f8d8a28361bc843e83070b340c14181880a077c26e401d83020072505c4030799) (q (ReplayFast.packedGroup 6 0x6ac04e80a10522274a08dc00b039d03a6106802500fa02bc22e4047809a012c193404587d20dbc0ff830705e2127411d4043836626a40db4041897a0eec1f581bf139a066c18082fc807708a41b7823a80530ff41ef88f2804f0d6409481690271003e12787f2801b0094118820d0075002e2b785730082011c0068257001e009c022800b0a8a09240bb88f50a31002e0148067001500a60068249048e171a005c041001a003c022817706fa08a40238257001601a40218027005220e4404882d104a20bc11f8233026a062c24d89650a61010e2a8800d0aae003c29a80410016011c034825b10761532006c0e9008601040148045008e152408d82e3001a06440c081f10bca14cc2eb859f085604a409e837707be27842ed400d8236152401487ad008a003c00680f90f9e0b8c0a781430ad6174c2ec859d0b7217040bd83db03a5053e022800f001a03e43e7802905c60f640a7853b0ade04a426c8583027a0ddc0e4414f808a003c00680f90716146c0a7851f0a4614940bd82cd03a70fd4517411b83a6046c2c141d383a6080c0c0855c840703a42c741f181d2003c2a381810a6d074e02280430322074c2a4858b037e009c3db851c83530f6c4d3414385960b342e981a90bb103a62c680e9001e00a40a1820309fe23b429f892b0b261eb40f8859a8407050c0748a1b07b2152a0a1c0e906aa050c28384388287010402380e907160974101824f044a208c01488e3045e009c46087f706da085c1aa842d001e132c26d838f07260c0416c82e90ba2150c0a189ee844b03a410b892b00521eb42bc421786aa26f2101c0e906da00a410186f50f5a16c408485ba8407003c2a080e907ca0f4450d821709fd03a60748588827b0d8416580df092a23dc47c850708fa04f426d40e98236080c2b780e90a3a160c165837b06c210b409484350a0e1524255847d09b6037c47b813d845e04f2110c3e5082d080e1eb83d9040508661bf870a842f23b44d642038236154a0d4c367035107c61f289ac8353009c01482e681d3003c29d40e19236286a044c36d0721003e07480e10052003c3d683df011216e41f781a903e214c428a84ab01d215641af81fb860212b20f8c08901c200a407487ad0b720fbc0d485150996134c1ef80270ba607c417482eb061e0db4180833b06860d442ec839103f613aa0d4c0e901c2251421f85d906da1ec42ee4089842e02240d48355005203a43d68089040610e210bc08901d200a43d687ef0407038427f88ed128a14ac101892b0a45080e07487b10a59022607480290f5a03840448203128a16d448185a6840700a407487ad01120d8c1ef80e1004e145428884d30996115c47c854f0aaa0fbc1b987ef0aa60ba417182eb0602155c19d834305e60e440fdc0ed02ca07740ad408981d203843d88a0103720c04044851108ae23e43f78552811302244cb85571256153a044c5cf125616ca007c00f011203a401487ad01c2159c2b182e30abe15a41b681090ac907c601485d305c61772044c58d001e02240d480e106da03a401487ad0a46147c0848524835303a4014852905c614b2044c00f011206a428880e103f60de401480e9004e07c42d2830f05d107ee48080e0835303a4014845711f216241718552811306a42a4402d805a02220d4c0e106da0d8c1f883d912f5068e1fd818d8622107a007c18d001e1fbc2b5400f801e14443f785c1005203a43d685b91262249c2ce400f83e20e1c07083f101d200a43d6800f008e24fc0d18588831b03840c683f101d200a43d684ff11da07c40d4893f01c213fc47685b7120616a20f8c0e107e210fc4a283790b4d06a60148047001e03a43d683830347080c385418d81d200a43d684ff11da03842b189030ac1053e29687cf0a5504ce1b6824c821308ac24640e981d215ba07dc1bf02f60632074c133029e04242c08041008e0954182830101c2010c0138045034603ec29885d90b5a037c0dc824703a603a445e40fb860a0c0407089990a0e141427f84ab090623b445c85210b4e23dc0dc856101f605ec4fa41a38a9a1564087c8b912362662084c0e1029e04cc08488b90a4216b408782dc8213068c08485308347144422b87ee829f03842f0859b0b7e10cc2d54133834603842168041004e00a4023814f0dea17442cd83e105d6046c1a8870d04ba04cc297414f834603840208027008e053c2e28595023617242e3825d07a2149c1b689c702ca23d412485a0829f03840d18041004e00a4023814f07c20bac08d835104ba06a42ce851f0b320f444b784ff11da284a0d4c42d004e00a40d481f10bba04ce1b6824f1046230447187f7071e08bc09989fe83e30f9401483d11332141427f84bd0962104c27e829904e6097c13289190b5d06a6298852d13320db412789e283470c04014802705d217440a7c5970ba6266427f88ed01c222e42d2410f81be1532084c51509560d7c2ac40e18212167c084855b0212053c2ef810f0bc617941e881a3008a011c2e1822b12c2141427f84bd09622734070856d07c20ca40dc85db06d607741f341a3808601040138029008a011c180830905d2175a070c109021e178c1e880290562097c1d480e0829f04242ad85e50212043c2f1811b0baa0f4c29988f90a0e12ac1af8301091606e42b6817b037e287208dc02700520f841b382ea8233) (ReplayFast.packedGroup 6 0x24a2049c111012502ae44b82671165024e05580930389016e097805b02b9099e05d886880e701ec039882a81d311a4074421b84360a1412ec0b7055d096e10682b884af10c415e40d581aa0272082c8c5020a2322126c29b1329035613f80d48477043408888ba84330d8c094842b045a0df410c84db096e141c28183a712dd08661d583a5123907be125836f045a08ec4a38a1a81b3036407141d7809e28620c2c015030906ae1618896833b2234447823110290636156841b013d0616009818482ef05ec340411d806e047402a405391ce2392026c04d00a605da007c00f0d66092c3564187910e225c1c6889c82ff093c388417d8df2185c0eb868082a3188c0ec860e8237079c21141098d1605ec31e40f982a21db41a740e184560ad204cc32d074e0ac2042c22f09722462025c06f00da005402580f880c3044422340578592140421c402386060d7a006c11b12290026028898e800f001c35f80230012001c00683d912b61bb2006c0230012001c00686668047001c38b400d86c227644934009800e099412f872b0eae1d8432c83d9133a2462003c2650132002400383ef0c7e1b24327400780120264003826d04ca097c1db800d00ae193c32080610cba0f5c3f780230a0a13fc33084a711da251410c865e80c30d8417180850cc1015e1db825f04ca09b40038099001200344c283d700c213b402b865505c6194a030c25f0d6e13fc136864505c60464323405784be02644c283d7076e099413680070012003408484ed11d20dcc25280570ce60864338405785c618da006c6570cc619240c6810909da0f5c1b9870d0cea093433b40098132001c132825f07b200240c686e88013026422a826b04da099412f83b7001200341f883ed07de0184364868d0e46015c39040618d321d443a78057861e245a006c3d9130a0034011805712c2141427f88ed128a10fc198837b076605ec0e480610eca18a450086a280c30b8c18886a10372189a02bc72f05c61cc2011c0e1125500361ec89850e3a1d3c4b082e309fe1d4c476893e801302641ec826504be1fbc27f88ed001224ac00689850da500360ce80990fde13fc4768009125612c428384cb06b609ac132825f076e0fc4006802304ba1c72011c25f04ca02643f784ff096223b4004892b06b6246412c8718801b1a6448c868c801302643f784ff096209ac1328267077e097c1db800907e20fb41f7800d083e0c4427a869c801b1d4c48c872480130f644c280090da61fbc27f88ed128a0d6c1ec89a30a0a129c1f9836903920bec0fe827d0192030c15e8878801300340bf817d0fde141c255802306020b7416d835f030e1b9c18887d11092202c4228843006207bc03a806100ae00220cec099000e09b4132825f0dea06740d5865b0c861b9408483d706da19a4171866c83570f64372872d12c2285c27f419d8e3e1d34219873c831b26144f286c90e4d0266132825f04d61154003826d01321cec39483ef031a0b8c12d87370a2213d432581ab0d1d063613280990e661ca439c836d091a08b438d4099876e097c1df826504d6001c12b818d0132246425b84b90996145c117819d04ee09bc3af42779256240c3a4426f8eba0d5c12ec24f14460c0448b419d833a24d4495869e833b076435540998eaa1dac3b483ef06ae093c49f85150a26132c1dd8a23060210940de81cb0cca1a9404c81d90339063612f8007031a12e448c86ea831b09ac13283bf076e145c0c6825b87de25f412d418d8a2e25143af818d0eb5096e4a2826b077e0edc12d876b031a1d9a12dc3ef128a097c1db84c9096a129c12d82190391096e481874a84af1bd43ac87630e6a0fbc115825d096a12e42538517091a25141b6876f04321dc2126c30d02c5001e126825f04ca095c12d85130a22145c253893108b2097414d8007090e1a0a003c25d05360b1c3a1800709c509763b189190e69096e481874512061d0c1f2843f0666110c14d86b7056212fc25a82c7094e030c13d425787ca1d5439489190972145c506873e849b099412686d304da0edc12b83d10a26144425e84570fde258450d872d0e5e1cc447784fc84af0f441f2825f0e82095c21f84ff137d095e24983d107ca0a6c13d898312da110a126c25f130d08fe15286f484730fec18783dd084108ce22283790e9508be28b89bb045e14242618443088a0e8c19584350e9508be28b85f70a1208cc11c84c3088611141d1832b086a08bc3a442398a2e116a10cc3fb04320c440fe841f053209e2119c517088a145c284832b046626dc22142338a2e11041bc8746845f18943d88696844b1bfc31c835f0bf5085e21789b084070d54042c9bd1255008e011802506b602120fac3f9084503be0eb80ee83e326644a3899a83a7007c0128238810b0f5c16f400b801602120dbc00b133d0076005801c82db002c0b6405d801601720b9c00b02e50156005805481df03bc0db41cf8862282a0dbc2f51242248a0d5c2cb07b605ec237419b878e0efc1e283b713d9064631a8a1a819b143c06680c510b1062e01881f4829f10ac30d414387960a5a031c3d9143900361eb800c8077092401d400d88561192003c3ef12e1001621784e8800308c4002846b00c60004003800c827b22dc46f80c5107d04e64938943064103560d683cc814f0354053413585062642047c0b5011e)))) (q (q (ReplayFast.packedGroup 6 0x23441a48831017a221a010c02102ba2332010c18d11a6084c16180ad013e02d405180a90362230c082802f00fa008442340ad910e02f44188847010e004c0c688d300d601bc024808311a20b0c109817304ea02b20b9c1730141063646a846d050604d44438013017a20c4037817389ca0b020aec0bf110d02a60548846806b00d4060415987f207a426e41578026028a0aac097123d019e03385f082a30aec225414392920aac0b940e9863a03a209fc42b05e504961ee81fb0721048e1b5815c81270ff41ef8265012504860b8893d03ba243c07b8158823f12e422c84a905660b1c05d89408233135c0e4410d87a2133a066c0cd113501361ee804d0249040e1f58a1e81f3099414940e79296055c073400380060662074c003034d016e001805a81cf000c07c40e580060632047c003011d035600181ce8197000c51840b980060552052c003033d025e00189d2812b000c20c409380060f3203bc0a30142004c024806a80e30ba447c405d83b6187a01fc36d0c6a046201ec87510ee08c4409403992c61b6201bc80f10aa08c4429402b909608c4406402583720722008c43d02a1002e0ea80ca800308340004003804a002c01e8039006e0b3c0088002804b200c01281e90f6a1ebc05f87e2804b00ac09f80710502050c167802501ca1e543e480768057002c09f83bd068a0f1c1e483c3059e0cf416883b5063e00fc02e81a10741000e00181f3059e0b444d780d480170ef41da800b0056024c04b84208127002c1de83b5084227ec049402b80560ef41da800b084100ae09f802b068a0b3c19e82d1023e048c1d089108057002c09f80a505a20b4c15282070056000c3da87f90f861e6c3d787df021a03a404a40a58016024e20683bd078e0f241da82670f361f7c4bb8092804b000c0f982cf0411002e09f841d024202e416882d3004a088c00582a50206081c0738143014a01de3da879b01161eba012c13f083a048416882d3054a081c073807704f6040c00180250f6a1fe43cd87af0f1202a412d4077827e10741a2833d0736000c16782d10ffa1f0c40382d90ee61fc4177402b80560d2c3e4407180e21ecc03b8778805700c4015878a84f70ef41e180370696256415c4209935e25fc2fa403f868a0cf4104403d807e00f4192425d87a20bea0ccc395072d065614b8195033108261418208820b09ec08240cb8196031405f88288413082412e41ab83562262156c8c7055a219a053c0a700110bae15d8235057d0a361d882ea8513027c0508017011a27720ccc199118900661468289003105ae088816a823b047417c804680ab0c4c02a40e38246038a10ec26514420a4a00cc21d00310bee1838a1b09c20b7217ac30103fa281c0e4413387ca0f440994217859a0ddc10b42f386c613c2178c38714050bae1df827285d310ec27f416387c2058a020c17b008107161f089e881db05c417a84ef01da0c040e284cc85cf0e0c0b8847485c71fbc21a83630be90576183815c855f0f0421042a7855e2332136c2a704da22ba13dc1070222230a09fc3b5078e264c001411d843a04fc08e4205840a09ea0d5c1ab10f5014e02988b6819b033445b42a7854e09b6171826d109d032e43d882b019622c20d6c08d035a028a171c0bf017621920d9c64d0ca203bc335414d829a06ca16fca150df10a9e43c80c910ad0a8e1ff804284ff03dc0d9427783b21a22138c3d11365089e1f284f30829086e49384b9045d08460ef894f04ee24940d94209844e088c1cf41a184460d220a1c003042208243f5412786c2091c02b40998872026421b40d585de1732053c2a3014d033605f88de814f0334053803309ee0a9c0b640cd81aa0a0c06680a681ab029c0f4813c814f035405387fb0ff9029e1c580d505a227cc1138323023a0b3c1a28471024e1f7c3e687c30f5e1e6c4bf80a681ab03543fd827e81ab0a1c13882a504360a0c1538265100a274c06a83cd028606840f640d593a603520c8c36d03210b761aa8a2a836f101c0db415183b60542157c2af11b509be1ee8319084109ae1e88a1a838b0cec1a1815a830b0d544e440ab90da22da004c2bb001211844c84009830a00241c582bb08a209ba004c1850576112c1c589a5030a0e2c05582230011061621882bb12ce0d141fc83df04d60f344b481c514220612066c1e901990b6e4a7835d04ed065e4548859032e228216ac1e708990ae61da83c9078e0172157c38d11c10ab60cc819711b10a5e433885b0326217a055c27d030e02ec05581f9071a21ba142c28510f6216406488b0830b061403780c084ef139413b4285850a224c0618850850b02fc45a400980120aba063c0bd106d03060638285105203044284285817a02ec413427f801e02aa02ac31500a909f648488a684f722b442a80c910ed0086010844681b70bfc22f80db120d071605b8431013e264420289d281fb06c407e41c386aa070a045c0a9011501fe0e2807e84f302ec4464205840a213405f8862840b030c05d888e838b01ec0e2407f838a01fc03b881c803300641024277880a010a00cc2d3003109be02681d7055d09b605d80c3112107e644388a701762172066c0cd106e22c40608866800308c43dc800108d60c2c24781f884cf1f543e983cc838b071403a807d1041071640c80791145031e43d882b018e21620aec35507a2) (q (ReplayFast.packedGroup 6 0x7a40054017819a01340f4894f03d605940b8895f09ca01a4206800b0102045409a80a10146014400b808709f213ec2318105017e041a034c6850bda1a2409181890d4d01360f581e902ca0344026817102de257c27289050dea1c341aa800b010218e44ea8507099602a434a800b022a1fd4051404d83d2013411a818102ea002c03481570509013602681a30e1901360f4894f019a07ac02680a701ae084407f815281af039409a40d181a2241438940d181ae034438940d783d2253c0f5819f009a029c06b404d83ea0134213419f8e1a067c304418986b20f444b781230a0e0b9434941079102222c421889310fa041c0c98188819b07a406640998976142c04c41a3833e17ea0d0c1e90041067e00881690dea0d6431c871313aa141c26580a90d9906360b48010806b0d5401a414b9262115c04c400386860d0419f81b90006243a04dc0050d7e1af404d867903321ae404a86bb07a20f940c681c90d5a0de40a5897b061a0d6c35a418d800a1afc1b980050d7e1af404d867903321ae404a86bb07a20f940c6414b881206e426889fd029600420ccc0050d7e1af431683d906da0d5404d8679086a0fcc4bd81910a0e1abc1f681d5023205fe265817e832b034423a409b8d5a1af404d862c831b06544bd409b87b2001435f83f1032a0912002c6b30d7a001435d818d0d5e1ac40cc809b0d71066600286bb031a1abc35e86b107a2060433c85ef049a139c4b7418d831a1aec002c00500321ae20c6c18d0d5906561b185ee831b1ac40c686b90d7a100c2c38011043217ba0c6c6bd07a21ac435989330d59001635986b1120a004435e862d07b20014356417f803a07220b9c99b008505b612286ca81bb1b441b7871706aa0e2c1e8842b1436141c24b84cb0df2092c05486bf04a608a411b87f701ba136a0b1c38112a1057e0b884f6828b1314136413f845a23e428384ff0e1204fa006c2a90019026e1e883e90536026c50d40059436141c265849f06aa092c48e81450756001204bc097127502b61b281c9015a010a0aec17f0d7d016e1c4805a82b3010c35940e583be10c40e583ff09ea272c07282da804f037c255847d06be009c18081b9002105561f68023098e24fa012c301060a009206ec1310bfd01e625e8483139a037403c4153822a1a12021c043002104be00b880081170d94478400b8016022a06ac26501a902e628285131301016e097805b0172057a0a8c3e1120d053e06881ec828722ac13c8860812b13d415283ff01a2042c0e581ed012a006416080aa812b02544e541398452266c1be814f093503460ac817502e2034409c82c103ca01b409e40fb87720aba04fc385013d01e61ea80fa800301e400040e5854a039209cc1eb122903460e583ff01a1047e05486d08233076c0084115832a0ab2046c08d1311041646c88dd0822238202ec05d0e29040604e80a104d2023406a40fd87fa22fa07bc3df011e245207ac311005103b6065831a8037006c08c40e992aa04a400840db86fa0ce206bc70f00330c5c1fc84dd0862006203ac6cd0dd201144994043920a010a02bc2bb08a1010e02b804300ea1bac36186e3014b0f4451640438086015c4ae80758d9a1ba402b82750dea04e40a881c880af257c36f805712be1b7202bc3d103c2257c47d86d507c62664283850509fe142424f84bd0962116403a894f0392029402b86d2814b02f4360837512a501d62bd857702820b1c164829f053a093c12881130db605c4010404587b20f4431c404392be1bac38986df07d21b3c021870f03c2253c0e4837503fe0adc07640438dd608ac124804510820722008c6210c2e010c30e835500220f4430a84350a0e13fc26588ed1426188c30983d103de097417a82dc8087185c30a80430fde142422c84ff0962141425e8507093e0294311801107a201d430982c9048e184203ac01100ea060430781bf0c1501d600884a10392184c116850307520ad420b841505860c0450381fd017a08f2021c0110c32010c28284bd0a12116430880d7053a0a7c1b084ff0962141c24b83d10a7a14e43098161048e140c47f81f305920ea4131807502c607dc180860b0922070420a40d7858a184a052c0a50a22115c02140a5802222e430940438c1623e42f340118c3e004430e80a50c4618841aa861304b21852008c61f0216029431180d703aa00441ff81cb07be245407489e1039a010a06bc6130c42029431184c30a22115c06b81e504861fbc30c40d7814a0afc46f40a58c26185c1fc843101ae1f1418b801987be0aec13282a50052245405281a3011e006414a40d78c3a092c1b783f900620f7c20f86210c160c040e1403387aa0f94383401d80660072068c03302850036019800c80ab00cc02a40c7806605b205ac86b10b20b0c434405785660ad411586ae806b092c02b4033806600d2056c129042d02a61b78a26813f100406d409b823e142203dc9610a0e13fc284849f11da11644c5406180f60182045c8b1018e224a03ec155050e2642018c2a500110076205894d01ee23ac1c380f5025e08040db801d013606ea010c8a703f22354443818d00420a3c467829104ea02b405e80bf106223340d2807d108e234c1058031013e0344045409f91a6082c145407d9192040408281150476035c07e81530362235c17b8800804302b404f80510042) (ReplayFast.packedGroup 6 0x5c004800b013626642828507002600440f881d501ae026c2f8867b015a010431740178012002c00a80e70136023400980190e26004436685fb0dfe0b2c09c40158026002400c80150c721c4c37486cd002204fc2fd40158016079c009800901ae005436180110cfe20cc31840158016079c009800901ae005431d86cf002220cc344401580160754009800901ae00041e880210132052c0088073090a122424d80150be219ec317836302ce06fc0bd810307d6063c02a802c802b05cc04d400b8012002a009c95f00ad002e07b80ea8013000400480a70026002c00b8015125a010c20180f9131a114c03689130676011c4b5401787f2005c1ee811a8017002c053801b0dea00ac14681f3003d00ae0098015089d004e00d8012803f007c13586f6803f141c25583530ddd006e01880168027002c0538001002a004c00d801f02d2056200fc885119602fc452401b801617ca00ac00b03c206840c685f280271fec009801b000210c40f38285129e023c1f0808b054e02fc13e401380260e1420082d500161fec0008009002a077c0f081a1112e15fc43d888b0096084c0588061005e220200ac00b0026005417686f50ff6000403f802b10ee21cc438881304260444059840f003e0aec13a84af0b9616f401c85a28057000403f80b101a611cc23b847b068e00f444488171106223c088801f03162254072887f0326051c07840158ff600040c340138ff600040c387fb00020024023808b07c201b403582bb0712078402c805b01aa056c170809b010e00aa005c0a7000200240058017120a079c0ef894b00da01bc213804b0356012400a801301c600da021c04305760004004814503c60412021c0010012077c03b82bb015500de04e80fb017602d2005c001001201940868355020e141c24f800b06de254c04d400b80ea00dc36140098016010c00481e1004206340f381e1009a068c053883d00ce0042004c04303c2079c00484270042068c04883070392013c135862102d217f2027c1e103be0754282801102d217b402085ea808700c40f081df014e013c201826501820144224828f00860f84079808b025e0272021c1e103be040404f804280a3112c10e83e10115013e06081df014206b40cd80f302a2010e028804f014500c60f38030807b084c15d8275054100de04d810d07a22584284845909fe12c4283847f049e038449982c9017e02f402183710be100ae015803d023a032401b402b840a030c08f80bf0055047e0a182311021030e06180bb03390476455881b046222b208bc42b04c20fdc26a8926822b0d5449589c90db9043604d804301361bdc367899b0932137c37d85fc800b0c04002410b843e09ca083c045086901d637a80750e2504161368077027903ee0cb881f0bd9039e21880e7020900c61fc80310901036606c811701f500164f580048007000c002410582c6001207ac0f50009025604a80048033006400240ff85ce001207ec121000903ee49c800481ef0bac00240f387162812075c4b3000903a60ca800481cb0e2c08e40478716011a06fc5870009035e0c0800481a30e7400240cd88ce0012063c7b1000902de4ab8004815f1e7400240a982160012051c38b064d025e1c18004811b0d9c002408b87160c7a044c1790772018c4eb899680d304b4034405b8862016a043c1af01190206115837b088a144449882b107560ea40454069802a03ca002c0690e22026c00280810a0e127c02186f313361b2a040c4390e1d00163878361000901a6373870f00d2096436540698c021c3a02ac3d1053a10d40868509042a24ba00bc3f911fa005c142401b800207b200bc9a1086203da000c01b002e07a40008715001617fc38b83d112de141c26583630df205940af811f0e21000600d801703d607a40b2814f0e2e1c442ff863d06aa27542838505095611f4265848300aa042403480eb0e06255406f835f035223dc19a812b026e227c0578001072501a638b871106aa1be40b2823903920dac0ae839280ab005c00d87170c7a07a40f5814f0e222754283847d02ca01540eb8069010d015606681eb03d20ffc02a83dd01fa28d412b800b012e053202ac1e903d605bc02a814f010227c421380fb016e279a040c3ff03d60aac063406987fe08e41ee826f054603f4144401b83d207ac00d814f002e03340b280a301021c3c2fc863700d2273c008816f011102061b685f70a2a132c04080d10ded028e0f481eb0036053c00b80cd02ca04640ec816f01120db404085fd0c7609dc1ac8055039225140aa85150e02132c092408181020b02044c70f0bf218dc34288f900aa13fc4ef8704803707a40b28089023205c400d870d0e1e17e41f283d106c605b200dc11906da006c38986390b0a0d541ec89d507e625ec28386dd07da05fa00dc36d14261454265818506da17f413b835900360e42044c1e902ca022405485150a22132c22b80a30dee1c3c1b680d1944a0662054c5f713761c32051c045032225bc2fc408982e200441bd89ab0a2a11fc0448171002226ac28884571372026a044c1650bfa04a40a480650015021e2ff863d01d21c0a040c355054a03f421383cf0602286c270808880d30fc42fc863706c623e41ec850712f611f419a837312aa1c1411c86fc80ab0ffc0dc827f036a0c7402a404d854a109a00bc01709ee))) (q (ReplayFast.packedGroup 5 0x644dd8232804b002c04d87fb049e006c472400980120172003c009000d008e00486d0803f002438a401d80120af200dc009057d00660048716802f002431e401384aa0f7c085400f8016004c0078016802b23e427f88ed128a072428384cb09560d8c00a400f91f213fc47689450392141c26584ab07b20d8c4e8800f002b005400c867b11721a1a00cc1b9019a0c041af822511721b1a00ac945039200fc099836d022a075400e8686801f23e427f88ed128a072428484590a0e132c24f83d906c6274400a8203007e0db40ea8019001e007450086d6803319ec33e803504960b740628241060207f44ed4015802a026a00bc0090da2026c004800b002623e42838363000213fc258849709560f6412388ff12e6049c0b08299019e07cc10780170e2a029437080dd003600641d689190dd9006e0048097037e1044345835f03ba1c0c034808d03890066004806308520f84381401780be08a447c8507092e0d8c0e984cb093e13fc215801700760dbc0e1893703fa0c0409882f10306072200bc0090b22050404a80ff02121c0c010816b00c500561ec89d1128a262c0e480c70cf5004e004800b0be20f6404d807b0bfd002e00486f9002a002c37b83d700261b8c165840d012a02a4319868102ee026c08b86d507fa08fc04980890be5004e00480170d021be400586f707ae004a00bc63300121bdc37c801900220dec00b86f5023200cc2f94019802e002c37b83d705ae1bd401282e30de217ca00bc6f7001602542f9800f91f2141c255802700460722005c6f70016006404a8355002e18cc1ec843509fe23b437785f3001e28040e483ed141d003e04a835507b210d428384cb06da00440b4800f0725006600486f9002b1bdc2f983630dea0f4421a84ff11da0f94507400b8dde1bdc0058633002a02341f086f507a21a0403c850512de17ca00ac015002f002437c401586aa282437a400b8dee1bbc00486f900121a04005863307b2004e16f83368017000404680e901fe02bc1b4800b001205f400986a90bda1a4434d80710c55004e00480130cde06cc306401380121be400988f909fe23b428640138c0e180c2f480ef0c09002e1fe82a5016d0026004800b0026006437a401380161b8c00480010016004c16582cd0dde03440e44013802e002c00480150c6605ec0df826100260f4426c83e904ea0ebc24489b50576075407540178012035c0058680802b00540058632802b005400586d4802b100c009800b0012037c36286e3002204fc2f940138dee002e00b801300220024005801501ce026c046806509b217f4380812901b61b3a00bc0130022005c04d81f10d86) (q (ReplayFast.packedGroup 3 0x7c404d400d853a0a7c0894007803e0016012800507be0254054800700fa02aa003ca37000b009404a800b000a001c00d8052800f00941ef80a90092032c04180c0800b001c005800d003a004c0294003804a1bac00183df012a02a400c82770136021410d825f0dbe0ff415280f5122a00a40e481d1060203b2001c6eb000618ec38985fd004e144c1dd800503ce026c00c80810056004445481dd037e1a22015c019045e12e407080810176004408181dd0d11001600d88de8007000400c81d5023209dc2fe863b0e26000c0e481ed004a00641b983d5000206f40e380d90946089c00287008007009400180fc804f) (ReplayFast.packedGroup 2 0x38005000600043668379008a18e42fd836312de091427f83f111da005400484448003002c0018007013600941f283d1000200841b08961021e02e44c182710a0e13fc25e81d508fa23b40f685710aea10fc2f881bd066a0dec110813b0019001e0018007002e008c005800f0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13569 : (runProg 6 (evenMask 217) (s13569,get4 s13569 0) p13569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h110 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u77 := (R u110 (R u94 (R u78 Z688 78) 94) 110)
  have u80 := (R u110 (R u94 (R u78 Z694 78) 94) 110)
  have u74 := (R u110 (R u94 (R u78 Z697 78) 94) 110)
  have u70 := (R u110 (R u94 (R u78 Z698 78) 94) 110)
  have u79 := (R u15 Z705 15)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13569 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6688 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1805,(R u121 Z3036 121),(R (R Z5134 u86 86) u102 102)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z7331 u64 64) u77 77) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z2220,Z3550,(R (R (R Z5424 u29 29) u93 93) u112 112)⟩,⟨Z970,Z2666,Z3874,(R (R (R Z5575 u29 29) u93 93) u126 126)⟩,⟨(R u121 Z1276 121),(R u117 Z2834 117),(R (R (R Z4394 u29 29) u93 93) u112 112),(R Z5994 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z6823 u70 70),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u68 Z1860 68),(R Z3100 u128 128),(R (R (R Z5233 u29 29) u93 93) u126 126)⟩,⟨⟨(R Z544 u79 79),(R (R (R Z7422 u64 64) u80 80) u128 128),(R Z544 u79 79),(R Z544 u79 79)⟩,(R Z2264 u42 42),Z3686,(R Z5482 u109 109)⟩,⟨(R u68 Z1010 68),Z2714,(R (R Z4146 u86 86) u103 103),(R Z5674 u102 102)⟩,⟨Z1370,(R Z2909 u128 128),(R (R Z4526 u103 103) u112 112),Z6182⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7036 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R Z2002 u47 47),(R Z3233 u64 64),(R (R (R Z5355 u90 90) u102 102) u109 109)⟩,⟨⟨(R u15 Z710 15),(R (R Z7556 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R (R (R Z2452 u79 79) u103 103) u112 112),Z3759,(R (R (R Z5533 u29 29) u93 93) u103 103)⟩,⟨Z1129,(R u117 Z2740 117),(R Z4226 u112 112),(R (R (R Z5725 u103 103) u109 109) u112 112)⟩,⟨Z1409,(R u121 Z2938 121),(R (R Z4642 u109 109) u126 126),Z6394⟩⟩,⟨⟨⟨(R Z249 u14 14),Z7257,(R Z249 u14 14),(R Z249 u14 14)⟩,(R u57 Z2095 57),Z3355,(R (R Z5393 u90 90) u109 109)⟩,⟨⟨Z885,(R (R Z7796 u64 64) u128 128),Z885,Z885⟩,Z2598,Z3827,(R (R Z5558 u29 29) u93 93)⟩,⟨Z1180,(R u53 Z2761 53),(R Z4326 u103 103),(R Z5816 u126 126)⟩,⟨(R u96 Z1588 96),(R u121 (R u106 Z2980 106) 121),(R Z4722 u126 126),Z6594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6725 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u4 Z1822 4),(R u121 Z3040 121),(R (R Z5190 u86 86) u126 126)⟩,⟨⟨(R u1 Z389 1),(R Z7347 u77 77),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2226,Z3579,(R (R (R Z5429 u29 29) u93 93) u126 126)⟩,⟨(R u4 Z980 4),Z2677,Z3878,(R (R (R Z5579 u29 29) u93 93) u126 126)⟩,⟨Z1302,(R u117 Z2847 117),(R (R Z4406 u29 29) u93 93),(R (R (R Z6026 u64 64) u70 70) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z6931 u64 64) u77 77) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u53 Z1874 53),(R Z3104 u128 128),(R Z5288 u109 109)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z2276,Z3722,(R Z5493 u112 112)⟩,⟨(R u53 Z1027 53),Z2718,(R Z4166 u86 86),(R (R Z5678 u102 102) u126 126)⟩,⟨Z1375,(R u57 Z2921 57),(R Z4538 u103 103),(R Z6242 u77 77)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z2033,Z3257,(R (R Z5360 u90 90) u102 102)⟩,⟨⟨(R u15 Z717 15),(R (R Z7642 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3776,(R (R (R Z5537 u29 29) u93 93) u103 103)⟩,⟨Z1153,(R u117 Z2745 117),(R (R (R Z4258 u29 29) u90 90) u93 93),(R (R Z5748 u103 103) u126 126)⟩,⟨(R u96 Z1426 96),(R u121 Z2943 121),(R (R Z4666 u112 112) u126 126),Z6422⟩⟩,⟨⟨⟨(R Z328 u79 79),(R (R Z7282 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u121 Z2125 121),Z3373,(R (R Z5397 u90 90) u112 112)⟩,⟨(R (R Z915 u86 86) u90 90),Z2610,Z3835,(R (R (R Z5563 u29 29) u93 93) u109 109)⟩,⟨Z1186,Z2806,Z4354,(R (R Z5833 u109 109) u126 126)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R u57 Z3002 57),(R (R Z5066 u86 86) u112 112),Z6634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6755 u70 70),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u4 Z1834 4),Z3072,(R (R (R Z5223 u29 29) u93 93) u102 102)⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z7367 u47 47) u77 77),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,Z2234,Z3633,(R (R Z5457 u103 103) u112 112)⟩,⟨(R u4 Z987 4),Z2697,Z3882,(R (R Z5583 u29 29) u93 93)⟩,⟨Z1341,(R Z2881 u64 64),(R (R Z4419 u29 29) u93 93),(R Z6134 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6981 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1937,(R u121 (R u117 Z3142 117) 121),(R (R (R (R Z5332 u29 29) u90 90) u93 93) u109 109)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z2316 u46 46) u47 47),Z3733,(R (R (R (R Z5524 u29 29) u93 93) u102 102) u109 109)⟩,⟨Z1079,(R u53 Z2726 53),(R (R Z4182 u86 86) u126 126),(R (R Z5683 u102 102) u109 109)⟩,⟨Z1384,(R u121 Z2930 121),(R Z4594 u112 112),(R (R (R Z6292 u64 64) u77 77) u128 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z7187 u64 64) u77 77) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,Z2045,(R Z3261 u128 128),(R (R Z5383 u90 90) u112 112)⟩,⟨⟨(R u15 Z767 15),(R (R Z7677 u64 64) u128 128),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u121 (R u117 Z2544 117) 121),Z3787,(R (R (R Z5541 u29 29) u93 93) u103 103)⟩,⟨Z1169,Z2753,(R (R Z4286 u90 90) u112 112),(R Z5791 u109 109)⟩,⟨(R u96 Z1439 96),(R u57 Z2947 57),Z4682,Z6486⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z7295 u77 77) u80 80),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u110 (R u106 Z2174 106) 110),Z3418,(R Z5403 u90 90)⟩,⟨Z942,Z2634,Z3854,(R (R (R Z5567 u29 29) u93 93) u112 112)⟩,⟨(R u96 Z1217 96),(R u53 Z2810 53),(R (R (R Z4377 u29 29) u93 93) u103 103),(R (R Z5848 u112 112) u126 126)⟩,⟨(R u65 Z1689 65),(R u57 Z3012 57),(R (R (R (R Z5104 u29 29) u86 86) u93 93) u103 103),Z6654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6781 u70 70) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u68 Z1848 68),Z3086,(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R u15 Z512 15),(R (R (R Z7391 u64 64) u77 77) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,Z2242,Z3680,(R Z5473 u109 109)⟩,⟨(R u68 Z1002 68),Z2707,(R Z4122 u86 86),(R (R Z5654 u102 102) u103 103)⟩,⟨Z1358,Z2904,(R Z4498 u102 102),(R Z6162 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7010,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1949 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z5337 u29 29) u90 90) u93 93)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R (R Z2448 u103 103) u109 109) u112 112),Z3739,(R (R (R Z5528 u29 29) u93 93) u102 102)⟩,⟨(R Z1098 u30 30),(R u53 Z2736 53),(R (R Z4197 u29 29) u93 93),(R (R Z5703 u102 102) u126 126)⟩,⟨Z1392,(R u121 Z2934 121),(R Z4614 u126 126),Z6350⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,(R (R (R Z2080 u102 102) u103 103) u112 112),Z3337,(R Z5389 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z7704 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2576,Z3803,(R (R Z5554 u29 29) u93 93)⟩,⟨Z1176,(R u53 Z2757 53),(R (R Z4306 u90 90) u126 126),(R (R Z5800 u112 112) u126 126)⟩,⟨(R u15 Z1572 15),(R u57 Z2953 57),(R Z4702 u126 126),Z6510⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R (R Z7304 u47 47) u77 77) u80 80),(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z2210 u47 47),Z3495,(R (R (R Z5419 u29 29) u93 93) u102 102)⟩,⟨Z964,Z2649,Z3861,(R (R (R Z5571 u29 29) u93 93) u112 112)⟩,⟨Z1235,(R u53 Z2820 53),(R (R Z4386 u29 29) u93 93),(R (R Z5970 u70 70) u80 80)⟩,⟨(R Z1738 u42 42),(R u121 Z3026 121),(R (R (R Z5111 u29 29) u86 86) u93 93),(R (R Z6670 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1813 u103 103),(R u121 Z3037 121),(R (R (R Z5141 u86 86) u103 103) u112 112)⟩,⟨⟨(R u68 Z367 68),(R Z7337 u77 77),(R u68 Z367 68),(R u68 Z367 68)⟩,Z2222,Z3566,(R (R Z5426 u29 29) u93 93)⟩,⟨(R u4 Z973 4),Z2667,Z3875,(R (R Z5576 u29 29) u93 93)⟩,⟨(R u121 Z1277 121),(R u117 Z2836 117),(R (R Z4398 u29 29) u93 93),(R Z6006 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z6873 u64 64) u70 70) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u68 Z1862 68),(R Z3101 u128 128),(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R Z545 u79 79),(R Z7428 u80 80),(R Z545 u79 79),(R Z545 u79 79)⟩,(R u106 Z2270 106),Z3716,(R Z5484 u109 109)⟩,⟨(R u68 Z1012 68),Z2715,(R Z4154 u86 86),(R Z5675 u102 102)⟩,⟨Z1372,(R u57 Z2914 57),(R (R Z4527 u103 103) u112 112),Z6206⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z7067 u64 64) u74 74) u77 77) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z2003 u47 47),(R (R Z3234 u47 47) u64 64),(R (R (R Z5356 u90 90) u102 102) u112 112)⟩,⟨⟨(R u15 Z711 15),(R (R Z7577 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,Z2472,Z3762,(R (R (R (R Z5534 u29 29) u93 93) u103 103) u109 109)⟩,⟨Z1131,(R u117 Z2741 117),Z4230,(R (R (R Z5730 u103 103) u109 109) u126 126)⟩,⟨(R Z1415 u32 32),(R u121 Z2939 121),(R Z4646 u109 109),(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z7259,(R Z250 u14 14),(R Z250 u14 14)⟩,(R u57 Z2100 57),Z3357,(R (R Z5394 u90 90) u109 109)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z7807 u64 64) u128 128),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2607,Z3829,(R (R (R (R Z5559 u29 29) u93 93) u109 109) u112 112)⟩,⟨Z1181,(R u53 Z2762 53),Z4334,(R (R (R Z5821 u109 109) u112 112) u126 126)⟩,⟨Z1597,Z2999,Z4726,(R (R Z6598 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z6747 u64 64) u70 70) u74 74) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u4 Z1827 4),(R u121 Z3041 121),(R (R (R Z5194 u29 29) u90 90) u93 93)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7352 u64 64) u77 77) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z2228,Z3586,(R (R Z5430 u29 29) u93 93)⟩,⟨(R u4 Z982 4),Z2679,Z3879,(R (R Z5580 u29 29) u93 93)⟩,⟨Z1308,Z2859,(R (R Z4410 u29 29) u93 93),Z6074⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u53 Z1879 53),(R u57 (R u53 Z3110 53) 57),(R (R Z5320 u90 90) u112 112)⟩,⟨⟨(R u4 Z560 4),(R Z7453 u80 80),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u106 Z2282 106),Z3726,(R Z5504 u126 126)⟩,⟨(R u53 Z1033 53),(R u53 Z2721 53),(R Z4170 u86 86),(R Z5679 u102 102)⟩,⟨Z1377,(R u57 Z2926 57),(R Z4542 u103 103),(R Z6270 u77 77)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7180 u77 77),(R u68 Z169 68),(R u68 Z169 68)⟩,Z2038,(R Z3258 u128 128),(R (R (R Z5361 u90 90) u102 102) u126 126)⟩,⟨⟨(R u15 Z719 15),Z7655,(R u15 Z719 15),(R u15 Z719 15)⟩,(R u57 (R u53 Z2512 53) 57),Z3778,(R (R (R Z5538 u29 29) u93 93) u103 103)⟩,⟨Z1155,(R u117 Z2747 117),(R (R Z4266 u90 90) u102 102),(R (R Z5750 u103 103) u126 126)⟩,⟨(R u96 Z1427 96),(R u121 Z2944 121),(R (R Z4667 u112 112) u126 126),Z6442⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z7286 u64 64) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R u110 (R u106 Z2163 106) 110),Z3375,(R (R Z5398 u90 90) u112 112)⟩,⟨(R (R Z916 u86 86) u90 90),Z2611,Z3837,(R (R (R (R Z5564 u29 29) u93 93) u109 109) u126 126)⟩,⟨(R Z1207 u32 32),(R u53 Z2807 53),(R Z4362 u126 126),(R (R Z5835 u109 109) u126 126)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R u57 Z3003 57),(R (R (R (R Z5074 u29 29) u86 86) u90 90) u93 93),Z6646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z6764 u70 70) u77 77) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u4 Z1836 4),(R Z3073 u64 64),(R (R (R Z5224 u29 29) u93 93) u103 103)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z7369 u64 64) u77 77) u128 128),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z2236,Z3635,(R Z5459 u103 103)⟩,⟨(R u4 Z989 4),Z2700,Z3883,(R (R (R Z5584 u29 29) u93 93) u126 126)⟩,⟨Z1346,(R Z2883 u64 64),(R Z4478 u102 102),(R Z6142 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z6991 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1943,(R (R Z3179 u46 46) u64 64),(R (R (R (R Z5333 u29 29) u90 90) u93 93) u112 112)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z2318 u46 46) u47 47),Z3735,(R (R (R (R Z5525 u29 29) u93 93) u102 102) u112 112)⟩,⟨Z1082,(R u53 Z2728 53),(R Z4186 u86 86),(R (R (R Z5685 u102 102) u109 109) u126 126)⟩,⟨Z1388,(R u121 Z2931 121),Z4598,(R Z6302 u80 80)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7194 u80 80),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R (R Z2077 u102 102) u103 103) u112 112),Z3263,(R Z5384 u90 90)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7681 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3789,(R (R (R Z5551 u29 29) u93 93) u109 109)⟩,⟨Z1172,(R u53 Z2754 53),(R Z4290 u90 90),(R Z5792 u109 109)⟩,⟨(R Z1444 u90 90),(R u57 Z2948 57),(R Z4686 u126 126),(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z7296 u77 77) u80 80),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u106 (R Z2186 u74 74) 106),Z3469,(R Z5404 u90 90)⟩,⟨Z954,Z2635,Z3858,(R (R (R Z5568 u29 29) u93 93) u112 112)⟩,⟨(R u96 Z1226 96),(R u53 Z2817 53),(R (R (R Z4378 u29 29) u93 93) u103 103),Z5853⟩,⟨Z1712,(R u57 Z3013 57),(R (R (R (R Z5108 u29 29) u86 86) u93 93) u112 112),(R Z6662 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6784 u70 70) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u68 Z1853 68),Z3092,(R (R Z5230 u29 29) u93 93)⟩,⟨⟨Z535,(R (R (R (R Z7396 u47 47) u64 64) u77 77) u128 128),Z535,Z535⟩,Z2248,Z3682,(R Z5474 u112 112)⟩,⟨(R u68 Z1004 68),Z2709,(R Z4130 u86 86),(R (R (R Z5661 u102 102) u103 103) u126 126)⟩,⟨Z1363,(R Z2906 u128 128),(R Z4502 u102 102),(R (R (R Z6166 u64 64) u74 74) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z7026 u64 64) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1998 u47 47),(R (R Z3183 u30 30) u46 46),(R (R (R (R Z5338 u29 29) u90 90) u93 93) u126 126)⟩,⟨⟨(R u15 Z706 15),(R (R Z7511 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R (R (R (R Z2449 u79 79) u103 103) u109 109) u112 112),Z3741,(R (R (R Z5529 u29 29) u93 93) u102 102)⟩,⟨(R Z1100 u30 30),(R u117 Z2737 117),(R (R Z4198 u29 29) u93 93),(R (R Z5705 u102 102) u126 126)⟩,⟨Z1393,(R u121 Z2935 121),(R (R Z4622 u109 109) u112 112),Z6358⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z7226 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,(R (R Z2081 u103 103) u112 112),Z3341,(R (R (R Z5390 u90 90) u109 109) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R Z7786 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2581,Z3806,(R (R Z5555 u29 29) u93 93)⟩,⟨Z1177,(R u53 Z2758 53),(R Z4310 u90 90),(R Z5809 u126 126)⟩,⟨(R u15 Z1573 15),(R u57 Z2955 57),Z4706,Z6514⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R (R (R Z7306 u64 64) u77 77) u80 80) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R Z2212 u47 47),Z3498,(R (R (R Z5420 u29 29) u93 93) u103 103)⟩,⟨Z966,Z2660,Z3866,(R (R Z5572 u29 29) u93 93)⟩,⟨(R u57 Z1239 57),(R u53 Z2821 53),(R (R Z4387 u29 29) u93 93),(R Z5974 u70 70)⟩,⟨(R Z1761 u102 102),(R u121 Z3027 121),(R (R (R Z5112 u29 29) u86 86) u93 93),(R Z6678 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1814 u103 103),(R u121 Z3038 121),(R (R Z5158 u86 86) u112 112)⟩,⟨⟨(R u68 Z379 68),(R Z7338 u77 77),(R u68 Z379 68),(R u68 Z379 68)⟩,Z2224,Z3570,(R (R Z5427 u29 29) u93 93)⟩,⟨(R u4 Z976 4),Z2668,Z3876,(R (R Z5577 u29 29) u93 93)⟩,⟨(R (R Z1282 u90 90) u93 93),(R u117 Z2843 117),(R (R Z4401 u29 29) u93 93),(R Z6010 u70 70)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z6895 u74 74),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u68 Z1863 68),Z3102,(R (R Z5266 u103 103) u126 126)⟩,⟨⟨(R u4 Z548 4),(R Z7429 u80 80),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u106 Z2271 106),Z3718,(R (R Z5486 u109 109) u126 126)⟩,⟨(R u68 Z1015 68),Z2716,(R (R Z4158 u86 86) u109 109),(R Z5676 u102 102)⟩,⟨Z1373,(R u57 Z2916 57),(R Z4530 u103 103),Z6214⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z7081 u64 64) u74 74) u80 80) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,Z2030,(R (R Z3235 u47 47) u64 64),(R (R Z5357 u90 90) u102 102)⟩,⟨⟨(R u15 Z713 15),(R (R Z7587 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3763,(R (R (R (R Z5535 u29 29) u93 93) u103 103) u112 112)⟩,⟨Z1132,(R u117 Z2742 117),Z4238,(R (R (R Z5736 u103 103) u112 112) u126 126)⟩,⟨(R Z1420 u32 32),(R u121 Z2940 121),(R Z4650 u112 112),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨⟨Z281,(R Z7262 u47 47),Z281,Z281⟩,(R u121 (R u106 Z2112 106) 121),Z3359,(R (R (R Z5395 u90 90) u109 109) u126 126)⟩,⟨⟨(R Z913 u86 86),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2608,Z3830,(R (R (R Z5561 u29 29) u93 93) u109 109)⟩,⟨Z1182,(R u53 Z2763 53),(R Z4338 u109 109),(R Z5824 u109 109)⟩,⟨(R (R Z1605 u79 79) u93 93),(R u57 Z3000 57),(R Z4730 u126 126),(R (R Z6626 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6748 u70 70) u77 77),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u4 Z1831 4),Z3052,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z7362 u77 77),(R u65 Z427 65),(R u65 Z427 65)⟩,Z2232,Z3613,(R Z5445 u102 102)⟩,⟨(R u4 Z984 4),Z2693,Z3880,(R (R Z5581 u29 29) u93 93)⟩,⟨(R Z1310 u30 30),Z2878,(R (R (R Z4414 u29 29) u93 93) u126 126),(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6953,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u53 Z1885 53),(R u57 (R u53 Z3116 53) 57),(R (R (R (R Z5328 u29 29) u90 90) u93 93) u102 102)⟩,⟨⟨(R u4 Z561 4),(R Z7455 u80 80),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u106 Z2284 106),Z3727,(R (R (R (R Z5521 u29 29) u93 93) u102 102) u103 103)⟩,⟨(R u117 Z1062 117),(R u53 Z2724 53),(R Z4174 u86 86),(R (R (R Z5680 u102 102) u109 109) u112 112)⟩,⟨Z1379,(R u57 Z2928 57),(R (R Z4546 u103 103) u126 126),(R Z6274 u77 77)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7182 u77 77),(R u68 Z170 68),(R u68 Z170 68)⟩,Z2041,(R Z3259 u128 128),(R (R (R Z5366 u90 90) u103 103) u112 112)⟩,⟨⟨(R u15 Z722 15),(R (R Z7659 u64 64) u128 128),(R u15 Z722 15),(R u15 Z722 15)⟩,(R u57 (R u53 Z2518 53) 57),Z3780,(R (R (R Z5539 u29 29) u93 93) u103 103)⟩,⟨Z1161,(R u117 Z2748 117),(R (R Z4270 u90 90) u103 103),(R (R Z5789 u109 109) u112 112)⟩,⟨Z1429,(R u121 Z2945 121),Z4676,(R (R Z6446 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,(R u110 (R u106 Z2167 106) 110),Z3413,(R (R Z5399 u90 90) u112 112)⟩,⟨Z917,Z2613,Z3840,(R (R (R Z5565 u29 29) u93 93) u109 109)⟩,⟨(R u96 Z1213 96),(R u53 Z2808 53),Z4366,(R (R Z5837 u109 109) u126 126)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u57 Z3010 57),(R (R (R Z5088 u29 29) u86 86) u93 93),(R (R Z6650 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6770 u70 70) u77 77),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u4 Z1837 4),(R Z3074 u64 64),(R (R (R Z5227 u29 29) u93 93) u109 109)⟩,⟨⟨(R Z464 u42 42),(R Z7377 u77 77),(R Z464 u42 42),(R Z464 u42 42)⟩,Z2239,Z3641,(R Z5461 u103 103)⟩,⟨(R u4 Z990 4),Z2701,Z3884,(R (R Z5585 u29 29) u93 93)⟩,⟨Z1347,Z2892,(R (R Z4486 u102 102) u112 112),(R Z6146 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7003,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1945 u46 46),(R (R Z3180 u30 30) u64 64),(R (R (R Z5335 u29 29) u90 90) u93 93)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R Z2319 u46 46) u47 47),Z3737,(R (R (R Z5526 u29 29) u93 93) u102 102)⟩,⟨Z1088,(R u53 Z2729 53),(R Z4190 u90 90),(R (R (R Z5691 u102 102) u112 112) u126 126)⟩,⟨Z1389,(R u121 Z2932 121),Z4602,(R (R (R Z6346 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7196 u80 80),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R (R Z2078 u102 102) u103 103) u112 112),Z3317,(R Z5386 u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 (R u117 Z2551 117) 121),Z3791,(R (R (R Z5552 u29 29) u93 93) u112 112)⟩,⟨Z1174,(R u53 Z2755 53),(R Z4294 u90 90),(R (R Z5794 u109 109) u126 126)⟩,⟨Z1553,(R u57 Z2950 57),Z4690,(R (R Z6492 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z7299 u77 77) u80 80),(R u4 Z345 4),(R u4 Z345 4)⟩,Z2189,Z3470,(R Z5405 u90 90)⟩,⟨Z956,Z2639,Z3859,(R (R (R Z5569 u29 29) u93 93) u112 112)⟩,⟨(R u96 Z1228 96),(R u53 Z2818 53),(R (R (R Z4379 u29 29) u93 93) u103 103),(R Z5954 u70 70)⟩,⟨(R Z1734 u42 42),(R u57 Z3014 57),(R (R (R Z5109 u29 29) u86 86) u93 93),Z6666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6787 u70 70) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u68 Z1854 68),Z3098,(R (R Z5231 u29 29) u93 93)⟩,⟨⟨(R Z540 u79 79),(R (R (R Z7397 u64 64) u77 77) u128 128),(R Z540 u79 79),(R Z540 u79 79)⟩,Z2259,Z3683,Z5476⟩,⟨(R u68 Z1006 68),Z2710,(R (R (R Z4134 u29 29) u86 86) u93 93),(R (R Z5672 u102 102) u109 109)⟩,⟨Z1364,(R Z2907 u128 128),(R (R Z4506 u102 102) u126 126),(R (R (R Z6168 u64 64) u74 74) u128 128)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7030 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,(R Z1999 u47 47),Z3211,(R (R (R Z5339 u29 29) u90 90) u93 93)⟩,⟨⟨(R u15 Z707 15),Z7516,(R u15 Z707 15),(R u15 Z707 15)⟩,(R (R (R Z2450 u79 79) u109 109) u112 112),Z3756,(R (R (R (R Z5530 u29 29) u93 93) u102 102) u126 126)⟩,⟨(R Z1101 u30 30),(R u117 Z2738 117),(R (R Z4199 u29 29) u93 93),(R (R Z5718 u103 103) u112 112)⟩,⟨Z1394,(R u121 Z2936 121),(R (R Z4623 u109 109) u112 112),Z6366⟩⟩,⟨⟨⟨(R (R Z225 u70 70) u77 77),(R (R Z7237 u64 64) u128 128),(R (R Z225 u70 70) u77 77),(R (R Z225 u70 70) u77 77)⟩,(R (R Z2082 u102 102) u112 112),Z3352,(R (R Z5391 u90 90) u109 109)⟩,⟨⟨Z864,(R (R Z7790 u64 64) u128 128),Z864,Z864⟩,Z2582,Z3823,(R (R Z5556 u29 29) u93 93)⟩,⟨Z1178,(R u53 Z2759 53),(R (R Z4314 u29 29) u93 93),(R Z5812 u126 126)⟩,⟨(R u96 Z1584 96),(R u121 Z2974 121),(R Z4714 u126 126),Z6526⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R (R Z7319 u64 64) u77 77) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z2215 u47 47),Z3531,(R (R Z5422 u29 29) u93 93)⟩,⟨Z967,Z2661,Z3868,(R (R Z5573 u29 29) u93 93)⟩,⟨(R u57 Z1244 57),(R u53 Z2822 53),(R (R (R Z4390 u29 29) u93 93) u109 109),(R Z5982 u70 70)⟩,⟨Z1765,(R u121 Z3028 121),(R (R (R (R Z5113 u29 29) u86 86) u93 93) u126 126),Z6682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6710 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1815,(R u121 Z3039 121),(R (R Z5173 u86 86) u112 112)⟩,⟨⟨Z387,(R (R (R Z7342 u64 64) u77 77) u128 128),Z387,Z387⟩,Z2225,Z3575,(R (R Z5428 u29 29) u93 93)⟩,⟨(R u4 Z978 4),Z2671,Z3877,(R (R Z5578 u29 29) u93 93)⟩,⟨Z1296,(R u117 Z2845 117),(R (R Z4403 u29 29) u93 93),(R Z6022 u70 70)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z6916 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u68 Z1864 68),(R Z3103 u128 128),(R Z5286 u109 109)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u106 Z2272 106),Z3719,(R Z5489 u112 112)⟩,⟨(R u68 Z1016 68),Z2717,(R (R Z4162 u86 86) u112 112),(R Z5677 u102 102)⟩,⟨Z1374,(R u57 Z2917 57),(R Z4534 u103 103),Z6226⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,Z2032,(R Z3237 u47 47),(R (R Z5359 u90 90) u102 102)⟩,⟨⟨(R u15 Z716 15),(R (R Z7604 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3775,(R (R (R Z5536 u29 29) u93 93) u103 103)⟩,⟨Z1134,(R u117 Z2743 117),Z4250,(R (R Z5745 u103 103) u126 126)⟩,⟨(R u96 Z1425 96),(R u121 Z2942 121),(R Z4658 u112 112),Z6402⟩⟩,⟨⟨⟨(R u15 Z301 15),(R (R Z7264 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R u121 (R u106 Z2117 106) 121),Z3372,(R (R Z5396 u90 90) u109 109)⟩,⟨⟨(R Z914 u90 90),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2609,Z3833,(R (R (R Z5562 u29 29) u93 93) u109 109)⟩,⟨Z1183,(R u117 Z2780 117),Z4346,(R (R Z5830 u109 109) u126 126)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R u57 Z3001 57),(R (R (R Z5059 u29 29) u86 86) u93 93),Z6630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6749 u70 70) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u4 Z1833 4),Z3068,(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R u65 Z428 65),(R Z7364 u77 77),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2233,Z3620,(R (R Z5452 u102 102) u126 126)⟩,⟨(R u4 Z986 4),Z2694,Z3881,(R (R (R Z5582 u29 29) u93 93) u126 126)⟩,⟨(R Z1311 u30 30),(R Z2880 u64 64),(R (R Z4418 u29 29) u93 93),(R (R Z6106 u74 74) u77 77)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6976,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1931,(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z5329 u29 29) u90 90) u93 93) u103 103)⟩,⟨⟨(R u4 Z563 4),(R (R Z7458 u47 47) u80 80),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z2293 u112 112),Z3729,(R (R (R Z5523 u29 29) u93 93) u102 102)⟩,⟨(R u117 Z1065 117),(R u53 Z2725 53),(R Z4178 u86 86),(R (R Z5681 u102 102) u109 109)⟩,⟨Z1381,(R u57 Z2929 57),(R Z4590 u109 109),(R (R (R Z6290 u64 64) u77 77) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7185 u47 47) u77 77),(R u68 Z171 68),(R u68 Z171 68)⟩,Z2044,(R Z3260 u128 128),(R (R Z5382 u90 90) u109 109)⟩,⟨⟨(R u15 Z765 15),(R (R Z7672 u64 64) u128 128),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u121 (R u117 Z2538 117) 121),Z3786,(R (R (R (R Z5540 u29 29) u93 93) u103 103) u126 126)⟩,⟨Z1163,(R u117 Z2752 117),(R Z4278 u90 90),(R Z5790 u109 109)⟩,⟨(R u96 Z1438 96),Z2946,Z4678,(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z7292 u64 64) u128 128),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R u110 (R u106 Z2173 106) 110),Z3417,(R (R Z5402 u90 90) u112 112)⟩,⟨Z935,Z2623,Z3841,(R (R (R Z5566 u29 29) u93 93) u112 112)⟩,⟨(R u96 Z1216 96),(R u53 Z2809 53),(R (R (R Z4374 u29 29) u93 93) u102 102),(R (R Z5845 u112 112) u126 126)⟩,⟨(R u1 Z1663 1),(R u57 Z3011 57),(R (R (R (R Z5103 u29 29) u86 86) u93 93) u102 102),(R (R Z6652 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6773 u70 70) u77 77),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u4 Z1838 4),(R Z3075 u64 64),(R (R (R Z5228 u29 29) u93 93) u112 112)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z7387 u64 64) u77 77) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,Z2241,Z3675,(R (R Z5462 u103 103) u126 126)⟩,⟨(R u68 Z999 68),Z2703,Z3885,(R (R (R Z5586 u29 29) u93 93) u126 126)⟩,⟨Z1349,Z2898,(R Z4490 u102 102),(R Z6150 u74 74)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7008 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1948 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z5336 u29 29) u90 90) u93 93)⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z2321 u47 47),Z3738,(R (R (R Z5527 u29 29) u93 93) u102 102)⟩,⟨(R Z1097 u30 30),(R u53 Z2735 53),Z4194,(R (R Z5696 u102 102) u126 126)⟩,⟨Z1390,(R u121 Z2933 121),Z4606,(R (R (R Z6348 u64 64) u80 80) u128 128)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7199 u47 47) u80 80),(R u1 Z180 1),(R u1 Z180 1)⟩,(R (R Z2079 u102 102) u103 103),Z3331,(R Z5387 u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z7687 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2560,Z3801,(R (R Z5553 u29 29) u93 93)⟩,⟨Z1175,(R u53 Z2756 53),(R Z4298 u90 90),(R Z5795 u109 109)⟩,⟨Z1571,(R u57 Z2951 57),Z4692,Z6506⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z7301 u77 77) u80 80),(R u4 Z346 4),(R u4 Z346 4)⟩,Z2198,Z3471,(R Z5409 u90 90)⟩,⟨Z961,Z2646,Z3860,(R (R (R (R Z5570 u29 29) u93 93) u112 112) u126 126)⟩,⟨(R Z1231 u86 86),(R u53 Z2819 53),(R (R Z4385 u29 29) u93 93),(R (R Z5966 u70 70) u77 77)⟩,⟨(R Z1736 u42 42),(R u57 Z3015 57),(R (R (R Z5110 u29 29) u86 86) u93 93),(R (R Z6669 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z6792 u64 64) u70 70) u80 80) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u68 Z1857 68),(R Z3099 u128 128),(R (R Z5232 u29 29) u93 93)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z7410 u64 64) u80 80) u128 128),(R Z541 u79 79),(R Z541 u79 79)⟩,Z2261,Z3684,(R Z5479 u126 126)⟩,⟨(R u68 Z1008 68),Z2713,(R (R Z4142 u86 86) u102 102),(R (R Z5673 u102 102) u112 112)⟩,⟨Z1368,Z2908,(R Z4510 u102 102),Z6178⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z2001 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z5354 u90 90) u102 102)⟩,⟨⟨(R u15 Z708 15),(R (R Z7521 u64 64) u128 128),(R u15 Z708 15),(R u15 Z708 15)⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u112 112),Z3758,(R (R (R Z5531 u29 29) u93 93) u102 102)⟩,⟨(R Z1102 u30 30),(R u117 Z2739 117),(R Z4206 u102 102),(R (R Z5723 u103 103) u126 126)⟩,⟨Z1398,(R u121 Z2937 121),(R Z4638 u109 109),Z6382⟩⟩,⟨⟨⟨Z244,(R (R Z7247 u64 64) u128 128),Z244,Z244⟩,Z2083,Z3353,(R (R Z5392 u90 90) u109 109)⟩,⟨⟨Z882,(R (R (R Z7795 u47 47) u64 64) u128 128),Z882,Z882⟩,Z2585,Z3826,(R (R (R Z5557 u29 29) u93 93) u126 126)⟩,⟨Z1179,(R u53 Z2760 53),(R Z4322 u102 102),(R Z5814 u126 126)⟩,⟨(R u96 Z1586 96),(R u121 (R u106 Z2975 106) 121),Z4718,(R (R Z6530 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R Z7326 u77 77),(R u4 Z353 4),(R u4 Z353 4)⟩,Z2219,Z3540,(R (R (R Z5423 u29 29) u93 93) u109 109)⟩,⟨Z968,Z2665,Z3873,(R (R Z5574 u29 29) u93 93)⟩,⟨(R u57 Z1245 57),(R u117 Z2833 117),(R (R (R Z4393 u29 29) u93 93) u112 112),(R Z5986 u70 70)⟩,⟨Z1782,(R u121 Z3029 121),(R (R (R Z5114 u29 29) u86 86) u93 93),(R (R Z6686 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13569 ok13569)
