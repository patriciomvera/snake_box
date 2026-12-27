import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 8117504237917893689392) (lf 155653)) (node (lf 91277957880799342247591950) (lf 1135024765519183918) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134467) (lf 1135039062928654438) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 6789122473134578204686) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 1026916381612605486) (lf 8560289168072744091736) (lf 13758505101)) (node (lf 66524279136309) (lf 1035953265466703924) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350227) (lf 1022435873004388378) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 2214780943) (lf 1035953265466703879) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 1135019268766269498) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321433) (lf 124809468690492) (lf 15101321433) (lf 15101321433)) (node (lf 2072801) (lf 8191147086930162090010) (lf 2072801) (lf 2072801))) (node (node (lf 3288670245) (lf 8043744281021662281772) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 8265123247394833252438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835916005) (lf 8560009903114404757516) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473719) (lf 8560181050895361425440) (lf 3473719) (lf 3473719)))) (node (node (node (lf 565253) (lf 3285391) (lf 8560226100085774745656) (lf 565253)) (node (lf 8781442908838841073806) (lf 1135039059170557998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 1022418279878557708) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957261) (lf 139646432870405) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276699) (lf 1026922976333217846) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 1022438072430329888) (lf 14832853197) (lf 14832853197)) (node (lf 16577781975) (lf 7969786155846221561878) (lf 16577781975) (lf 16577781975))) (node (node (lf 15100813457) (lf 1144040758250029158) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 9150593969139103825978) (lf 7047028807) (lf 7047028807)) (node (lf 1859747) (lf 1022435875957178438) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 6493992592248802672672) (lf 3178761) (lf 3178761))) (node (node (lf 8560118009301034123428) (lf 8855446056262632734764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027415695) (lf 1135039061854912598) (lf 14027415695) (lf 14027415695)) (node (lf 909411) (lf 855785093665849356) (lf 909411) (lf 909411)) (node (lf 3350935) (lf 828752495416639524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187975) (lf 3449251) (lf 999920069864292412) (lf 1187975)) (node (lf 11879702697) (lf 1008908577555300404) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571270) (lf 124804099702798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 990896381156360206) (lf 958547) (lf 958547))) (node (node (lf 3691192343) (lf 1026932871938015239) (lf 3691192343) (lf 3691192343)) (node (lf 12819308705) (lf 1117010363385823286) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701911) (lf 1022418281623388198) (lf 69825498701911) (lf 69825498701911)) (node (lf 16711884985) (lf 972881983183716374) (lf 16711884985) (lf 16711884985))) (node (node (lf 88255274414891845003001860) (lf 918828887084269612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638143177) (lf 9372062984415078187066) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 1130525567025397852) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440927) (lf 7231916398394055458848) (lf 3440927) (lf 3440927))) (node (node (lf 12550758539) (lf 1135043457082916908) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770662473870) (lf 1135033564565127258) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958059) (lf 8117504218126684389388) (lf 1958059) (lf 1958059)) (node (lf 3490125) (lf 8560226089090658467876) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11476770955) (lf 918828887084204039) (lf 8560181070686570725444) (lf 11476770955)) (node (lf 33538930286643) (lf 1080981565829988404) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272279) (lf 1022424877619511318) (lf 15101272279) (lf 15101272279)) (node (lf 2023603) (lf 6789095455934860443670) (lf 2023603) (lf 2023603))) (node (node (lf 12550627467) (lf 1080983766396960858) (lf 12550627467) (lf 12550627467)) (node (lf 13624713411) (lf 1144039658134208566) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1022438073504071728) (lf 1843297) (lf 1843297)) (node (lf 1720444884832075870) (lf 8191345243114743496726) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 88859811084653856798556166) (lf 1144008871808253996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 1135030265090670668) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 7674521151578461880332) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457325) (lf 936836688792485920) (lf 3457325) (lf 3457325))) (node (node (lf 97318390243469) (lf 1144009971319881774) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079633) (lf 1135039062526001248) (lf 16175079633) (lf 16175079633)) (node (lf 16175177933) (lf 7969669057857863204878) (lf 16175177933) (lf 16175177933)) (node (lf 3359067) (lf 8191183127821809025072) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 8191345257408394657840) (lf 548871)) (node (lf 97318524510351) (lf 8412724199592309817390) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810643) (lf 1144052859253276774) (lf 1810643) (lf 1810643)) (node (lf 1958119) (lf 7305631307199385174030) (lf 1958119) (lf 1958119))) (node (node (lf 3154255887) (lf 138550142418949) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119897) (lf 1144039658134208564) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 1044959918455324698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 855774099220496406) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375563287) (lf 1117018059967332357) (lf 6375563287) (lf 6375563287)) (node (lf 13490512067) (lf 8486466146488078221370) (lf 13490512067) (lf 13490512067)) (node (lf 15101305041) (lf 138002669486160) (lf 15101305041) (lf 15101305041)) (node (lf 1144052860462170336) (lf 104463939895322) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 7046832169) (lf 9150548925446248644652) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 9371927891819419615318) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388457) (lf 7305649320498383061004) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277113) (lf 8560226086891635212320) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3457393) (lf 107764890763324) (lf 319495)) (node (lf 1450033) (lf 1144052855495180334) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856721) (lf 855785093800067086) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956877) (lf 16911876101) (lf 9731956877) (lf 9731956877)) (node (lf 1126004372998078618) (lf 1144016568389681206) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353243) (lf 1022408385884373028) (lf 16980353243) (lf 16980353243)) (node (lf 66527500640313) (lf 855785094336938006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 138554572333168) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 8855464078357723643962) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076773038304280612) (lf 1022435876628267088) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 8117306070738196004896) (lf 3293449) (lf 3293449))) (node (node (lf 3154468899) (lf 8486529189186280128556) (lf 3154468899) (lf 3154468899)) (node (lf 14966988943) (lf 1144052858179534934) (lf 14966988943) (lf 14966988943)) (node (lf 811083) (lf 104463000371212) (lf 811083) (lf 811083)) (node (lf 3227973) (lf 104464610983972) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 3187075) (lf 1044943977952641094) (lf 1646737)) (node (lf 11879686289) (lf 138550947823668) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 1022435872199081998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974899) (lf 8191237152325639897102) (lf 974899) (lf 974899))) (node (node (lf 1237126) (lf 1080976068271767557) (lf 1237126) (lf 1237126)) (node (lf 1564833) (lf 1117012562409111606) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1022425978204897318) (lf 6376087639) (lf 6376087639)) (node (lf 1007675) (lf 7674728322658879438870) (lf 1007675) (lf 1007675))) (node (node (lf 94569275629730) (lf 1116987273641361452) (lf 94569275629730) (lf 94569275629730)) (node (lf 6107537483) (lf 8855401037858544992332) (lf 6107537483) (lf 6107537483)) (node (lf 135805324288199) (lf 5903597691702104670220) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211553) (lf 8191147090228696973344) (lf 3211553) (lf 3211553))) (node (node (lf 26941055131661) (lf 1035923578652360750) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418129) (lf 1135043460169924698) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056363) (lf 8191327223218675843084) (lf 2056363) (lf 2056363)) (node (lf 3342673) (lf 6789194543922755797030) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13624270987) (lf 1008900883591462956) (lf 8191345268403510935620) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 1008926169741606964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272265) (lf 1022438071759241238) (lf 15101272265) (lf 15101272265)) (node (lf 1728691) (lf 7674539171474529533974) (lf 1728691) (lf 1728691))) (node (node (lf 1319067) (lf 1026943867054456839) (lf 1319067) (lf 1319067)) (node (lf 11953832472922519257092) (lf 1144040757645852726) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 124806918275128) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114718431) (lf 6493974574551758274586) (lf 17114718431) (lf 17114718431))) (node (node (lf 127005338443943) (lf 8486340038001930223660) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132727140427) (lf 9150611993433217990732) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243881) (lf 5903651734897633214476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 1044923081459990560) (lf 3457327) (lf 3457327))) (node (node (lf 792728653582860428) (lf 8264979110216524578862) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8855446076609772716176) (lf 1144052858850623584) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 15906676909) (lf 5903651735997144842254) (lf 15906676909) (lf 15906676909)) (node (lf 3490139) (lf 972874282441343024) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 990896383974932536) (lf 1138823)) (node (lf 131403519221903) (lf 8855464071760653877294) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777861) (lf 1144052860461236344) (lf 1777861) (lf 1777861)) (node (lf 1958063) (lf 8560009904213916385294) (lf 1958063) (lf 1958063))) (node (node (lf 783705509597364358) (lf 117653515960325) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16644513960) (lf 1144040757645852724) (lf 16644513960) (lf 16644513960)) (node (lf 9224371956382669815962) (lf 1022413883174158368) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798679) (lf 7305658333195195957270) (lf 7986798679) (lf 7986798679))) (node (node (lf 1288081172622163982) (lf 1080990361923141637) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 15503777987) (lf 8265123232001670463546) (lf 15503777987) (lf 15503777987)) (node (lf 15101272225) (lf 138003609010270) (lf 15101272225) (lf 15101272225)) (node (lf 3293443) (lf 999903581216423962) (lf 3293443) (lf 3293443))) (node (node (lf 12416524455) (lf 8412697176895033917484) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 1135030265761759318) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063144) (lf 8191093036038052151308) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473723) (lf 8191345248612301635616) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3424627) (lf 127556100358204) (lf 1368199)) (node (lf 62125695672337) (lf 123151745204276) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110882003) (lf 1044959917515800588) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057660081) (lf 8560117990604973473806) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 963872580610506757) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504365) (lf 1026932871938015286) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 1022424878559035428) (lf 16980353229) (lf 16980353229)) (node (lf 16712130793) (lf 8191183113528157863958) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013854883) (lf 1144050653250650117) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 1022439175163199568) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 747685503100567584) (lf 3244301) (lf 3244301))) (node (node (lf 3959775243) (lf 9371972904725949218860) (lf 3959775243) (lf 3959775243)) (node (lf 14966907023) (lf 1135030266030194778) (lf 14966907023) (lf 14966907023)) (node (lf 1958125) (lf 999876089398919180) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 891817190830424100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1044949475510779984) (lf 1006739467)) (node (lf 8855234388183685070992) (lf 1008918473160097844) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332287348761) (lf 1022401787874983958) (lf 53332287348761) (lf 53332287348761)) (node (lf 111830139851395718072385586) (lf 8191327224318187470862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 138552155930631) (lf 5972893719) (lf 5972893719)) (node (lf 1450145) (lf 1035951066443415606) (lf 1450145) (lf 1450145)) (node (lf 15101321435) (lf 1044959919260631078) (lf 15101321435) (lf 15101321435)) (node (lf 2056379) (lf 7969885235038023893014) (lf 2056379) (lf 2056379))) (node (node (lf 125355869667493) (lf 918828887084285996) (lf 125355869667493) (lf 125355869667493)) (node (lf 12175256454401242972170) (lf 8412697194487219961932) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 135805189808295) (lf 7674485122781442850828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 7305739403486046912544) (lf 3195173) (lf 3195173))) (node (node (lf 33538393350157) (lf 1144009971319865390) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226405969936) (lf 8855464099248444571744) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194661) (lf 5903633721598635327502) (lf 7584194661) (lf 7584194661)) (node (lf 3424599) (lf 8560118003799113007142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 1080958476085460999) (lf 8117540284307098763344) (lf 1155085)) (node (lf 31339772698647) (lf 138553095569460) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 1022405086678351898) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121131061) (lf 6051252714582900473878) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832328845) (lf 1035951068658057312) (lf 14832328845) (lf 14832328845)) (node (lf 125907840311491) (lf 138555109081142) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800609) (lf 1022438074040942648) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114833121) (lf 7674566195271317061658) (lf 17114833121) (lf 17114833121))) (node (node (lf 1035920284480454790) (lf 9371783753541599313964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132727140421) (lf 9150621000632472748108) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 720652910220017676) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260721) (lf 990896382364319776) (lf 3260721) (lf 3260721))) (node (node (lf 1062944631225090188) (lf 9150422825756193669166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 9371981942711529554020) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007367613317292) (lf 693632411967373326) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277149) (lf 990896383438061616) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 8117450199120411656248) (lf 1597603)) (node (lf 105015105872015) (lf 8855473078959908634670) (lf 105015105872015) (lf 105015105872015)) (node (lf 1098999269854691524) (lf 1022405085738827788) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 13577312605488510992464) (lf 8560027918612425900046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 136348502523956) (lf 3288473615) (lf 3288473615)) (node (lf 11585104750433446281242) (lf 138555109081140) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 191321466445900) (lf 1022424878290599968) (lf 191321466445900) (lf 191321466445900)) (node (lf 16712130791) (lf 855780696290361366) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830169) (lf 1117019160485757030) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 1135026965347778618) (lf 1646665) (lf 1646665)) (node (lf 811043) (lf 1022438074846249028) (lf 811043) (lf 811043)) (node (lf 3482023) (lf 8560226083593100328986) (lf 3482023) (lf 3482023))) (node (node (lf 15637749925) (lf 1135026964408254508) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 9371972927815693402198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052578913616040) (lf 7674638245168773726220) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244349) (lf 855780697229885476) (lf 3244349) (lf 3244349)))) (node (node (node (lf 335889) (lf 3252619) (lf 990906273405468732) (lf 335889)) (node (lf 11216124826914660876304) (lf 136347495350324) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110881943) (lf 1022407284896333838) (lf 122610110881943) (lf 122610110881943)) (node (lf 16174948529) (lf 999877188910546958) (lf 16174948529) (lf 16174948529))) (node (node (lf 14027202705) (lf 138550947823623) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 1144026463994478646) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 1022438072698765348) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 990874387568099350) (lf 16712114409) (lf 16712114409))) (node (node (lf 55528894308389) (lf 8412499018511429255212) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270277) (lf 9150666026733141884986) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229092) (lf 1022439175700070488) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 8117315077937450762272) (lf 3211535) (lf 3211535))) (node (node (lf 11611234443) (lf 9371981911925203976236) (lf 11611234443) (lf 11611234443)) (node (lf 999913480043151502) (lf 9150612001129799385178) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941675) (lf 999903580276899852) (lf 1941675) (lf 1941675)) (node (lf 3195211) (lf 999903581887512612) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1812062219) (lf 3506559) (lf 999920076306759772) (lf 1812062219)) (node (lf 3959873587) (lf 138552155930676) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498008) (lf 1022413882503069718) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007219) (lf 8560289127390813863950) (lf 2007219) (lf 2007219))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 1144037459110920246) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612375) (lf 1022424879364341808) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089087) (lf 8191291199919214952470) (lf 2089087) (lf 2089087))) (node (node (lf 30239724199971) (lf 1035922479140749356) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980235) (lf 8412724216084984234060) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 6051207673089068548108) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260711) (lf 8191183119025716002848) (lf 3260711) (lf 3260711))) (node (node (lf 90673421238057828838834188) (lf 1026916379263418414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948557) (lf 8855473106447699329120) (lf 16174948557) (lf 16174948557)) (node (lf 7315693613) (lf 675618013457858574) (lf 7315693613) (lf 7315693613)) (node (lf 3227993) (lf 8191237165519779430438) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9887797121270329483268) (lf 138550008184839) (lf 8560280156475442823248) (lf 9887797121270329483268)) (node (lf 11437512780695877238806) (lf 1080987063388209204) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 124807321698330) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040053) (lf 720658407778156566) (lf 2040053) (lf 2040053))) (node (node (lf 120957017735308) (lf 1117015860944044039) (lf 120957017735308) (lf 120957017735308)) (node (lf 15369576645) (lf 8412634134196832010298) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738600452128) (lf 124807857881148) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2089201) (lf 6789140494130157486106) (lf 2089201) (lf 2089201))) (node (node (lf 2751782949) (lf 8855355984270085161004) (lf 2751782949) (lf 2751782949)) (node (lf 59929625468941) (lf 9372026965513663807564) (lf 59929625468941) (lf 59929625468941)) (node (lf 108807751456828358694338600) (lf 7674566187574735667212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 8117450185926272122912) (lf 3473717) (lf 3473717))) (node (node (lf 26941189349391) (lf 8265060175009817395246) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 1135043460841013348) (lf 1761491) (lf 1761491)) (node (lf 7584210991) (lf 8191048001141289992206) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 8117450194722365145136) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 8191291214212866113584) (lf 548869)) (node (lf 11142328842871013457934) (lf 8265123225404600696878) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14698569923) (lf 9372026979807314968678) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 720654009731645454) (lf 1974511) (lf 1974511))) (node (node (lf 13758734477) (lf 1035923580867362862) (lf 8560289170271767347292) (lf 13758734477)) (node (lf 66524279136297) (lf 1080989262411497524) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350171) (lf 1022438072027676698) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523817079) (lf 8117288050842128351254) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612439) (lf 1035953267681312868) (lf 6375612439) (lf 6375612439)) (node (lf 12027664485213765386246) (lf 9371864826031473524794) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321425) (lf 127558583386172) (lf 15101321425) (lf 15101321425)) (node (lf 2040049) (lf 855785094605373466) (lf 2040049) (lf 2040049))) (node (node (lf 3825541157) (lf 8265105209906579554348) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 8412697199984778100822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803303) (lf 738667308729532428) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506487) (lf 7969930276531855818784) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3375473) (lf 8191345261806441168952) (lf 1105927)) (node (lf 8781505959783715651726) (lf 9372026949020989390894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 124803965485068) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194321) (lf 7969786151448175050766) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288604689) (lf 125353386082358) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 1080966172666970166) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980353243) (lf 1022439171941974048) (lf 16980353243) (lf 16980353243)) (node (lf 1144050661371723990) (lf 8117360108436166410262) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1843361) (lf 1117024658043895920) (lf 1843361) (lf 1843361)) (node (lf 5436416069) (lf 1135030263882711098) (lf 5436416069) (lf 5436416069)) (node (lf 1876069) (lf 1022438074980466758) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 6789140497428692369440) (lf 3211529) (lf 3211529))) (node (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 14966988999) (lf 9372026971011221946454) (lf 14966988999) (lf 14966988999)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3473785) (lf 1044956066809086012) (lf 1384583)) (node (lf 11879702673) (lf 1026922976333217844) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 1022424877082640398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958515) (lf 999903580411117582) (lf 958515) (lf 958515))) (node (node (lf 47832447000599) (lf 1026932874287022156) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564857) (lf 138552827101238) (lf 1564857) (lf 1564857)) (node (lf 6510338135) (lf 124805710315558) (lf 6510338135) (lf 6510338135)) (node (lf 9187586568371679461560) (lf 990896381693231126) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125905424130211) (lf 963864884029063212) (lf 125905424130211) (lf 125905424130211)) (node (lf 8560262142083443769540) (lf 1144052856300486714) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563847118798918) (lf 1044959922884509788) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 7674638256163890004000) (lf 3490079) (lf 3490079))) (node (node (lf 6862972516324592599178) (lf 9372062976718496792620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9150666044325327929434) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 8191291194421656813580) (lf 1859787) (lf 1859787)) (node (lf 3211601) (lf 8191327236412815376420) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13624254603) (lf 963864884028997637) (lf 7969930296323065118788) (lf 13624254603)) (node (lf 33538661834789) (lf 1117010363385823284) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384969) (lf 1022425977131155478) (lf 14564384969) (lf 14564384969)) (node (lf 2056419) (lf 693636810013884438) (lf 2056419) (lf 2056419))) (node (node (lf 14698111115) (lf 138553095569413) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1080990361923141686) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 999895880944042032) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529118) (lf 8560280124589605617686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 7527109346167288709164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 9371954907919625748556) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498697) (lf 7969669056758351577100) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359023) (lf 972865486348320800) (lf 3359023) (lf 3359023))) (node (node (lf 130304007577765) (lf 7527109347266800336942) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 9372026976508780085344) (lf 16174948497) (lf 16174948497)) (node (lf 16175177901) (lf 8117243010447808053262) (lf 16175177901) (lf 16175177901)) (node (lf 3391835) (lf 8560118009296671146032) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3359079) (lf 104465953161272) (lf 548875)) (node (lf 105015240155303) (lf 8486511175887282241582) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728709) (lf 1135043461646319728) (lf 1728709) (lf 1728709)) (node (lf 16040911023) (lf 7674566188674247294990) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 138550142418951) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11511308765289750265880) (lf 1080990361923141684) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 1022407286104293408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800679) (lf 8191093041535610290198) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375563279) (lf 1117018059967332359) (lf 6375563279) (lf 6375563279)) (node (lf 14430052551) (lf 8855401027962940342330) (lf 14430052551) (lf 14430052551)) (node (lf 15101304993) (lf 124809066823768) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 999883785980313626) (lf 3162371) (lf 3162371))) (node (node (lf 7046897705) (lf 1135024765384966188) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 8412724221582542372950) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 7674584201973245181964) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 8117540257918819696672) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3482023) (lf 114361960628284) (lf 581639)) (node (lf 62125695688749) (lf 102258474139700) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511405016791359471638) (lf 1022435872064864268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507057856689) (lf 7969822180245194080270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715087) (lf 16911876103) (lf 10805715087) (lf 10805715087)) (node (lf 1126004372998013082) (lf 963882476215304246) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 1022413883442593828) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 7674674279463350894614) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 138555109081093) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 9150611983537613340730) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076771388835266596) (lf 1130522267685158992) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 8191093047033168429088) (lf 3326217) (lf 3326217))) (node (node (lf 3959808043) (lf 8855464070661142249516) (lf 3959808043) (lf 3959808043)) (node (lf 16040730767) (lf 8412724223781565628506) (lf 16040730767) (lf 16040730767)) (node (lf 811051) (lf 936825693676208140) (lf 811051) (lf 811051)) (node (lf 3293509) (lf 936838887815741476) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646761) (lf 3219847) (lf 972891881472720976) (lf 1646761)) (node (lf 16174686381) (lf 1144016568389681204) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 1022438071222370318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 8117459183229922230286) (lf 811091) (lf 811091))) (node (node (lf 14362534022) (lf 1080976068271767559) (lf 14362534022) (lf 14362534022)) (node (lf 12416589985) (lf 138553095569462) (lf 12416589985) (lf 12416589985)) (node (lf 8523604059) (lf 1022431475763118118) (lf 8523604059) (lf 8523604059)) (node (lf 2072827) (lf 8117450180428713984022) (lf 2072827) (lf 2072827))) (node (node (lf 1026915284316102818) (lf 138550008250412) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5167996939) (lf 9150548943038434689100) (lf 5167996939) (lf 5167996939)) (node (lf 135805324288167) (lf 6051171644292049518604) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244321) (lf 8560081971703559094304) (lf 3244321) (lf 3244321))) (node (node (lf 33538124898341) (lf 1080959575597154350) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 9372063002007264231514) (lf 62128917192777) (lf 62128917192777)) (node (lf 1663147) (lf 8191345237617185357836) (lf 1663147) (lf 1663147)) (node (lf 3227987) (lf 8191147093527231856678) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11476885643) (lf 1026915279751708679) (lf 7969930297422576746566) (lf 11476885643)) (node (lf 11363716799950966136882) (lf 1026940568519524404) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711885001) (lf 1022439171270885398) (lf 16711885001) (lf 16711885001)) (node (lf 9224480056518695862450) (lf 8117261029244364079126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797005) (lf 1026943869403299936) (lf 10805797005) (lf 10805797005)) (node (lf 11953940559313576148996) (lf 1117024657037197366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332690018337) (lf 124807321944120) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114718399) (lf 6789122479731647971354) (lf 17114718399) (lf 17114718399))) (node (node (lf 127005338427555) (lf 8855274919476792344620) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132458688581) (lf 1135032464113958988) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642341) (lf 8191048000041778364428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 882809991307231264) (lf 3522863) (lf 3522863))) (node (node (lf 1062946280693907620) (lf 8412553062806469427246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 8855473108646722584676) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 6125012664882062114830) (lf 16980484301) (lf 16980484301)) (node (lf 3539291) (lf 990888681219260464) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3539303) (lf 999903583229689912) (lf 1335431)) (node (lf 105015105904807) (lf 9150611976940543574062) (lf 105015105904807) (lf 105015105904807)) (node (lf 2007257) (lf 1022395190134030348) (lf 2007257) (lf 2007257)) (node (lf 1974385) (lf 6789140487533087719438) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 123151745187847) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1117024657037197364) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1022418281220735008) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 8191102048734865047574) (lf 7986798647) (lf 7986798647))) (node (node (lf 1288081172622131214) (lf 1080990363466727526) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 127008023044291) (lf 8486484160886587736122) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 127558584090728) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326211) (lf 1044939577490210842) (lf 3326211) (lf 3326211))) (node (node (lf 15637749927) (lf 8486484153190006341676) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 9371954913417183887446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 8117315066942334484492) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506491) (lf 8560280130087163756576) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3473779) (lf 936856480001851452) (lf 1630343)) (node (lf 11215841098488869093392) (lf 125351036895284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748167) (lf 1022399588314824718) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175145169) (lf 104463134588942) (lf 16175145169) (lf 16175145169))) (node (node (lf 11879456909) (lf 1080966174210916410) (lf 11879456909) (lf 11879456909)) (node (lf 173726931304492) (lf 1080976068271767606) (lf 173726931304492) (lf 173726931304492)) (node (lf 1810637) (lf 1022425978070679588) (lf 1810637) (lf 1810637)) (node (lf 16712130777) (lf 8560117995003019984918) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013887651) (lf 139654889193477) (lf 12013887651) (lf 12013887651)) (node (lf 14564270279) (lf 9150620990736868098106) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 1130525566220091472) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 855775199403229216) (lf 3293453) (lf 3293453))) (node (node (lf 11745468587) (lf 8855473077860397006892) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 9371954915616207143002) (lf 16040648847) (lf 16040648847)) (node (lf 1941731) (lf 1044912086343712780) (lf 1941731) (lf 1941731)) (node (lf 3260743) (lf 936853187104210980) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1812045835) (lf 3408255) (lf 990910678028746840) (lf 1812045835)) (node (lf 1466419) (lf 1026932871938015284) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1022405086409916438) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023669) (lf 8560262105793049591822) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 138552156414028) (lf 3825475609) (lf 3825475609)) (node (lf 104465954111648) (lf 1080987063388209206) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321431) (lf 1022418282294476848) (lf 15101321431) (lf 15101321431)) (node (lf 16980549869) (lf 8117459187627968741398) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368103) (lf 981879282806997036) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 9150566957436944203852) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394310) (lf 8190993956846249820172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 7674674284960909033504) (lf 3227941) (lf 3227941))) (node (node (lf 33538124849165) (lf 837765192095285294) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553901350691461164236816) (lf 9150612004428334268512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584194637) (lf 6124994650483552600078) (lf 7584194637) (lf 7584194637)) (node (lf 3490135) (lf 936853187238428710) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9887652990688889487364) (lf 1116987273641295877) (lf 8191327260602071187536) (lf 9887652990688889487364)) (node (lf 11437512781245968695334) (lf 1144034160575987764) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133398278219) (lf 1022407285701640218) (lf 51133398278219) (lf 51133398278219)) (node (lf 7852564533) (lf 6125039690877872898070) (lf 7852564533) (lf 7852564533))) (node (node (lf 1319053) (lf 1080987063388209159) (lf 1319053) (lf 1319053)) (node (lf 15369543875) (lf 1144050653250650166) (lf 15369543875) (lf 15369543875)) (node (lf 53332555735073) (lf 1044959920468590648) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089213) (lf 8117288053041151606810) (lf 2089213) (lf 2089213))) (node (node (lf 1035923583082487942) (lf 8043699245025388494892) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 1135033563625603148) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 855771899526119436) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309873) (lf 999903581619077152) (lf 3309873) (lf 3309873))) (node (node (lf 1062946280693858444) (lf 1135009372356165678) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107586627) (lf 9150666049822886068324) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 855768601125404686) (lf 1957999) (lf 1957999)) (node (lf 3293533) (lf 999903582692818992) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 106663500660870) (lf 3391851) (lf 8560172056890246201400) (lf 106663500660870)) (node (lf 131404458745999) (lf 1135033561612337198) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 855775198195269646) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 16911859717) (lf 5435957263) (lf 5435957263)) (node (lf 11585104750433446215706) (lf 1144050653250650164) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305051) (lf 1022425977802244128) (lf 15101305051) (lf 15101305051)) (node (lf 16712130775) (lf 7231916392896497319958) (lf 16712130775) (lf 16712130775))) (node (node (lf 6509830161) (lf 138553900974085) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 8412724206189379584058) (lf 4899528773) (lf 4899528773)) (node (lf 1876195) (lf 1022439174357893188) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8191327230915257237530) (lf 3514795) (lf 3514795))) (node (node (lf 12416589993) (lf 9371927868729675431980) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 8855473100950141190230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 7969786150348663422988) (lf 909421) (lf 909421)) (node (lf 3277117) (lf 7969786163542802956324) (lf 3277117) (lf 3277117)))) (node (node (node (lf 598033) (lf 3375481) (lf 1044949469739221052) (lf 598033)) (node (lf 11879702701) (lf 16911876148) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 1022408384407977998) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 891817189354029070) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 138550948454458) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 1008923970718318646) (lf 17114325167) (lf 17114325167)) (node (lf 53332690034775) (lf 1022439172210409508) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712114393) (lf 999881586957058070) (lf 16712114393) (lf 16712114393))) (node (node (lf 55528894341157) (lf 8855220876281263800364) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012101) (lf 1135039059975864378) (lf 15638012101) (lf 15638012101)) (node (lf 9003056068993060733092) (lf 1130525566756962392) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244303) (lf 6789194540624220913696) (lf 3244303) (lf 3244303))) (node (node (lf 11745452195) (lf 9150666019036560490540) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074081079438) (lf 1135032465053483098) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958115) (lf 8191237151226128269324) (lf 1958115) (lf 1958115)) (node (lf 3375437) (lf 1044939578161299492) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2885804043) (lf 3539327) (lf 1044956072580546652) (lf 2885804043)) (node (lf 3959840803) (lf 1144026463994478644) (lf 3959840803) (lf 3959840803)) (node (lf 12691900403601495359512) (lf 1022418280549646358) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056439) (lf 5903651740395191353366) (lf 2056439) (lf 2056439))) (node (node (lf 3959644171) (lf 138552827502678) (lf 3959644171) (lf 3959644171)) (node (lf 5033746499) (lf 1080989262411497526) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 1022425978875985968) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544902529118) (lf 8560226081394077073430) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540137507) (lf 1080958476085542956) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663171) (lf 8486511192379956658252) (lf 1663171) (lf 1663171)) (node (lf 9076870067985174806694) (lf 6493929530858903093260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 8560118000500578123808) (lf 3309863) (lf 3309863))) (node (node (lf 97318390292645) (lf 1080959575597170734) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432081) (lf 9150621011627589025888) (lf 14027432081) (lf 14027432081)) (node (lf 7315497005) (lf 855766402102116366) (lf 7315497005) (lf 7315497005)) (node (lf 3277145) (lf 8560280133385698639910) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11610988683) (lf 138550008930348) (lf 8560289163674697580624) (lf 11610988683)) (node (lf 1515577) (lf 1117015860944044084) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1022424877887946778) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980549861) (lf 855771900197208086) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214813719) (lf 1117015861950873696) (lf 2214813719) (lf 2214813719)) (node (lf 15369609413) (lf 8486421110491804434490) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738332016672) (lf 124808529051708) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2089185) (lf 855775199000576026) (lf 2089185) (lf 2089185))) (node (node (lf 3288670247) (lf 9150503889449974857772) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 1135043459230400588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 7969714092754625363980) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359031) (lf 8191237162221244547104) (lf 3359031) (lf 3359031))) (node (node (lf 26941189316623) (lf 9150503890549486485550) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 9372063007504822370404) (lf 1794259) (lf 1794259)) (node (lf 8523735143) (lf 8559982882616152113166) (lf 8523735143) (lf 8523735143)) (node (lf 3408225) (lf 7674737344151785357360) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3424613) (lf 8117540266714912718896) (lf 90119)) (node (lf 11142328842871013425166) (lf 9150566940944269787182) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14564352197) (lf 1135043460975231078) (lf 14564352197) (lf 14564352197)) (node (lf 16175194287) (lf 855771899660337166) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891648401546) (lf 1080959577141149742) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524279136281) (lf 1117018059967332404) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066907) (lf 1022439171539320858) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147495) (lf 8191075027137100775446) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375612431) (lf 1080989262411497479) (lf 6375612431) (lf 6375612431)) (node (lf 12027736542807803314182) (lf 8043744288718243676218) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15101321377) (lf 124807724646468) (lf 15101321377) (lf 15101321377)) (node (lf 2040033) (lf 8191183115727181119514) (lf 2040033) (lf 2040033))) (node (node (lf 7046766629) (lf 8412679162496524402732) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 8855419057754612645974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 855774098549407756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 8117504229121800667168) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3408241) (lf 8560280143281303289912) (lf 122887)) (node (lf 8781505959783715618958) (lf 1135043457217134638) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641372183) (lf 1022424876948422668) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175194289) (lf 8117360104038119899150) (lf 16175194289) (lf 16175194289))) (node (node (lf 5436088337) (lf 126452897726518) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 1116994970222805046) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810651) (lf 1130525562998865952) (lf 1810651) (lf 1810651)) (node (lf 2039929) (lf 8191147084731138834454) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 138554572144645) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 9371954898024021098554) (lf 5973286981) (lf 5973286981)) (node (lf 57731139018789) (lf 1022439174492110918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 855774099891585056) (lf 3227913) (lf 3227913))) (node (node (lf 3154485291) (lf 1135030262943186988) (lf 3154485291) (lf 3154485291)) (node (lf 14027382927) (lf 1135043459901489238) (lf 14027382927) (lf 14027382927)) (node (lf 909387) (lf 7674674273965792755724) (lf 909387) (lf 909387)) (node (lf 3178821) (lf 8117396144929766834212) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1646727) (lf 3506553) (lf 936856487383924804) (lf 1646727)) (node (lf 16174686383) (lf 1080966172666970164) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 1022425976594284558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 1044939576684904462) (lf 974947) (lf 974947))) (node (node (lf 5838921751) (lf 1035940071326973957) (lf 5838921751) (lf 5838921751)) (node (lf 12819243169) (lf 1026940568519524406) (lf 12819243169) (lf 12819243169)) (node (lf 8523620447) (lf 124807321796646) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 999903580947988502) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565667) (lf 1026915279751774252) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 8265105227498765598796) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 1044959923018727518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522847) (lf 7969786161343779700768) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 1144052855360962604) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1135039062123348058) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859755) (lf 8560226075896518934540) (lf 1859755) (lf 1859755)) (node (lf 3244369) (lf 8191345250811324891172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10403045515) (lf 981879282806915079) (lf 8191291225207982391364) (lf 10403045515)) (node (lf 33538930286629) (lf 138552827101236) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 1022431474689376278) (lf 16711885015) (lf 16711885015)) (node (lf 1859795) (lf 855768601662275606) (lf 1859795) (lf 1859795))) (node (node (lf 14698373275) (lf 138553095569415) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1117019159478976566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051153) (lf 1022439173015715888) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114783967) (lf 8560289131788860375062) (lf 17114783967) (lf 17114783967))) (node (node (lf 96218610196643) (lf 8264979109117012951084) (lf 96218610196643) (lf 96218610196643)) (node (lf 1679437) (lf 8486529206778466173004) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 8117243009348296425484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 990879885126238240) (lf 3408175) (lf 3408175))) (node (node (lf 130304007577741) (lf 7896044228741662457902) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579145) (lf 1135043460572577888) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980484325) (lf 8191029986742780477454) (lf 16980484325) (lf 16980484325)) (node (lf 3440987) (lf 104465416290352) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 936849882932019256) (lf 548883)) (node (lf 97318524477583) (lf 9150593962542034059310) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810649) (lf 9372063014101892137072) (lf 1810649) (lf 1810649)) (node (lf 2089199) (lf 8117288046444081840142) (lf 2089199) (lf 2089199))) (node (node (lf 11745239183) (lf 138550143148078) (lf 11745239183) (lf 11745239183)) (node (lf 11511308765289616048152) (lf 1117019159478976564) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 1022408385615937568) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800663) (lf 8560027923010472411158) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375530511) (lf 1117018060974129252) (lf 6375530511) (lf 6375530511)) (node (lf 15503794375) (lf 9150548933142830039098) (lf 15503794375) (lf 15503794375)) (node (lf 15101272273) (lf 138003474792540) (lf 15101272273) (lf 15101272273)) (node (lf 3195139) (lf 972881983452151834) (lf 3195139) (lf 3195139))) (node (node (lf 11342766245) (lf 9371909854331165917228) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 8855446079352376918102) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899561) (lf 7969732107153134878732) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 8191327234213792120864) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3359091) (lf 118760007204924) (lf 1171591)) (node (lf 62125695688721) (lf 112155286749236) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215052822) (lf 1022438071088152588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175177937) (lf 8117396132835138928654) (lf 16175177937) (lf 16175177937))) (node (node (lf 11879456911) (lf 16912539702) (lf 11879456911) (lf 11879456911)) (node (lf 1126002723126591642) (lf 981896874993221686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 1022418281489170468) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164280) (lf 7969822184643240591382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013838499) (lf 138555109081095) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1135032462905999418) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132933) (lf 1022438075651555408) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178765) (lf 8560027928508030550048) (lf 3178765) (lf 3178765))) (node (node (lf 3154468875) (lf 9150611975841031946284) (lf 3154468875) (lf 3154468875)) (node (lf 13624729743) (lf 8855446081551400173658) (lf 13624729743) (lf 13624729743)) (node (lf 614443) (lf 972854491232043020) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 972867685371576356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109962438246534) (lf 3416479) (lf 990906279982235728) (lf 109962438246534)) (node (lf 16174686377) (lf 963882476215304244) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1022439170734014478) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 8117504219226196017166) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 1117004866834595916) (lf 2214797335) (lf 2214797335)) (node (lf 1515697) (lf 1144034160575987766) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1022435873809694758) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 8191237156723686408214) (lf 2089211) (lf 2089211))) (node (node (lf 125355601207458) (lf 1144008871808237612) (lf 125355601207458) (lf 125355601207458)) (node (lf 6107521091) (lf 1135024767532449868) (lf 6107521091) (lf 6107521091)) (node (lf 128108608413863) (lf 6493893502061884063756) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277089) (lf 828750296393383968) (lf 3277089) (lf 3277089))) (node (node (lf 33538393350181) (lf 1116988373152989230) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 1144052858447970394) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224444023323630321834) (lf 8560280119092047478796) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359063) (lf 8560081975002093977638) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624369291) (lf 1026915282100977708) (lf 8191345269503022563398) (lf 13624369291)) (node (lf 11363716797751741530148) (lf 1080983764853276724) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867454570696) (lf 1130525562327777302) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007157) (lf 8191048005539336503318) (lf 2007157) (lf 2007157))) (node (node (lf 1269901) (lf 1035951066443415557) (lf 1269901) (lf 1269901)) (node (lf 11953940561512800755716) (lf 138554572144694) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332689952801) (lf 1022431476971077688) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114587327) (lf 720660606801412122) (lf 17114587327) (lf 17114587327))) (node (node (lf 783718705347707014) (lf 9150422824656682041388) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 42336231399437) (lf 9371972922318135263308) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 6051252709085342334988) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211569) (lf 936853186835775520) (lf 3211569) (lf 3211569))) (node (node (lf 8707655931444491223180) (lf 8486340039101441851438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 16980484269) (lf 6493947546356924235790) (lf 16980484269) (lf 16980484269)) (node (lf 3195229) (lf 999895880608219184) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1044939579503476792) (lf 1335435)) (node (lf 96218744414351) (lf 1135032462100693038) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810629) (lf 1022399588180606988) (lf 1810629) (lf 1810629)) (node (lf 62129856913457) (lf 855774098683625486) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973581) (lf 126450682724357) (lf 1140973581) (lf 1140973581)) (node (lf 33539064422427) (lf 138554572144692) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817037) (lf 124805307662368) (lf 53332555817037) (lf 53332555817037)) (node (lf 7986667575) (lf 6789194535126662774806) (lf 7986667575) (lf 7986667575))) (node (node (lf 1288081172219478030) (lf 1117019159478976517) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 15503909063) (lf 8855419042361449857082) (lf 15503909063) (lf 15503909063)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 8191237158922709663770) (lf 3416479) (lf 3416479))) (node (node (lf 11879653541) (lf 8855419034664868462636) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 8486529212276024311894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 855780695619272716) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522875) (lf 8560289137286418513952) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139271) (lf 3506547) (lf 1044942872669356092) (lf 139271)) (node (lf 91882494582086001678942224) (lf 126450682740788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 1022401787338113038) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145137) (lf 972855590743670798) (lf 16175145137) (lf 16175145137))) (node (node (lf 14026940557) (lf 1116994970222804997) (lf 14026940557) (lf 14026940557)) (node (lf 173726931255340) (lf 1117004865827602486) (lf 173726931255340) (lf 173726931255340)) (node (lf 2072797) (lf 1022431475628900388) (lf 2072797) (lf 2072797)) (node (lf 16712130745) (lf 104463671459862) (lf 16712130745) (lf 16712130745))) (node (node (lf 8338730055520019054755) (lf 139654889193479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1135033562417643578) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 1044959922079203408) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326221) (lf 7674593220167616217120) (lf 3326221) (lf 3326221))) (node (node (lf 11611234467) (lf 9150620983040286703660) (lf 11611234467) (lf 11611234467)) (node (lf 16040845455) (lf 8486529214475047567450) (lf 16040845455) (lf 16040845455)) (node (lf 2056429) (lf 936853185493598220) (lf 2056429) (lf 2056429)) (node (lf 3293511) (lf 972881984123240484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885787659) (lf 3441023) (lf 999917877283504216) (lf 2885787659)) (node (lf 3691421747) (lf 1080976068271767604) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987498056) (lf 1022407285433204758) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2007267) (lf 8191345238716696985614) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 981902375571374166) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1117015860944044086) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 124806381404208) (lf 17114603743) (lf 17114603743)) (node (lf 16980484317) (lf 8191246163922941165590) (lf 16980484317) (lf 16980484317))) (node (node (lf 30239724216359) (lf 1008900880973873196) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980291) (lf 1135026966555738188) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 5682272791614206427148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 7969822190140798730272) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238059478307651620) (lf 963865983540707374) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432137) (lf 1135032465456136288) (lf 14027432137) (lf 14027432137)) (node (lf 7584194605) (lf 6493929531958414721038) (lf 7584194605) (lf 7584194605)) (node (lf 3539287) (lf 990896382766972966) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9887797105876965343236) (lf 1116987273641295879) (lf 8560262142076933308496) (lf 9887797105876965343236)) (node (lf 11437512781245968695318) (lf 1026943867054456884) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398278171) (lf 1022413882771505178) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980582645) (lf 6493974572352735019030) (lf 16980582645) (lf 16980582645))) (node (node (lf 1810593) (lf 1080987064931844192) (lf 1810593) (lf 1810593)) (node (lf 13758963909) (lf 139654889193526) (lf 13758963909) (lf 13758963909)) (node (lf 53332287299617) (lf 15235268668) (lf 53332287299617) (lf 53332287299617)) (node (lf 17114800369) (lf 8191075029336124031002) (lf 17114800369) (lf 17114800369))) (node (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 9150666036628746534988) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642281) (lf 7231844329804901122060) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 1044939577892864032) (lf 3375413) (lf 3375413))) (node (node (lf 1433647) (lf 9371783754641110941742) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 1135039062794436708) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 7231817309306648477710) (lf 7584211047) (lf 7584211047)) (node (lf 3342685) (lf 1044939578966605872) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 106501) (lf 3457387) (lf 8117504242315940200504) (lf 106501)) (node (lf 7010555477762724118670) (lf 9371981913024715604014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 1022408384273760268) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510795824) (lf 8191102044336818536462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731789) (lf 16911859719) (lf 2214731789) (lf 2214731789)) (node (lf 94905178115550791936065562) (lf 139654889193524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218715) (lf 1022431475360464928) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114783975) (lf 7305703369191469744150) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455625232) (lf 138553901244518) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 8486511182484352008250) (lf 5436416071) (lf 5436416071)) (node (lf 1892579) (lf 1044959921273897028) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 8191345245313766752282) (lf 3547567) (lf 3547567))) (node (node (lf 15637815465) (lf 8412724198492798189612) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1135033564296691798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 8117360102938608271372) (lf 893003) (lf 893003)) (node (lf 3309885) (lf 8191147092427720228900) (lf 3309885) (lf 3309885)))) (node (node (node (lf 598041) (lf 3408249) (lf 990910671452045372) (lf 598041)) (node (lf 97318524526737) (lf 139646432886836) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 936853185627815950) (lf 974965) (lf 974965))) (node (node (lf 5570256915) (lf 1008918473160097799) (lf 5570256915) (lf 5570256915)) (node (lf 140200551866543) (lf 1035945568885194806) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701915) (lf 1044959919126413348) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712016089) (lf 882809990636142614) (lf 16712016089) (lf 16712016089))) (node (node (lf 88253503491431971867082756) (lf 1135002775152082988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564335817) (lf 9372026955618059157562) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 1044959922616074328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 792721499374354464) (lf 3277079) (lf 3277079))) (node (node (lf 12550791339) (lf 1135039059036340268) (lf 12550791339) (lf 12550791339)) (node (lf 1071978771065159822) (lf 9371972930014716657754) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056431) (lf 8117459182130410602508) (lf 2056431) (lf 2056431)) (node (lf 3440973) (lf 8117450188125295378468) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9597722763) (lf 94561490010119) (lf 1044957172092174430) (lf 9597722763)) (node (lf 12550824099) (lf 981902372551442484) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 124804636573718) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023651) (lf 6125012669280108625942) (lf 2023651) (lf 2023651))) (node (node (lf 6107127819) (lf 1008926172358901850) (lf 6107127819) (lf 6107127819)) (node (lf 5570650179) (lf 1117018059967332406) (lf 5570650179) (lf 5570650179)) (node (lf 17114587351) (lf 1022431476434206768) (lf 17114587351) (lf 17114587351)) (node (lf 1720444884832141422) (lf 8191327228716233981974) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 56628540203047) (lf 1116987273641377836) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794251) (lf 8855446073854818779212) (lf 1794251) (lf 1794251)) (node (lf 1908841) (lf 855766401967898636) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 104464342548512) (lf 3326247) (lf 3326247))) (node (node (lf 97318390292621) (lf 1116988373153005614) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 1135033564967780448) (lf 15101206729) (lf 15101206729)) (node (lf 16175177957) (lf 7231799294908138962958) (lf 16175177957) (lf 16175177957)) (node (lf 3293529) (lf 828759092486406192) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13758472331) (lf 1144008872412823596) (lf 8191345279398627213400) (lf 13758472331)) (node (lf 31339772813353) (lf 138553498271796) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584816600607743361050) (lf 1022425977399590938) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072821) (lf 7231844335302459260950) (lf 2072821) (lf 2072821))) (node (node (lf 2214813711) (lf 138553498591328) (lf 2214813711) (lf 2214813711)) (node (lf 1026932878649893058) (lf 8855355991966666555450) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321437) (lf 124809065988156) (lf 15101321437) (lf 15101321437)) (node (lf 2072825) (lf 8191102050933888303130) (lf 2072825) (lf 2072825))) (node (node (lf 3825541159) (lf 1135019267826745388) (lf 3825541159) (lf 3825541159)) (node (lf 100344237589254090412032012) (lf 9372062994310682837068) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205353373736) (lf 8117288045344570212364) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408183) (lf 8560172043696106668064) (lf 3408183) (lf 3408183))) (node (node (lf 61026184060943) (lf 1135019267960963118) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 1144052859119059044) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 6125039686479826386958) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 7969885249331675054128) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286727) (lf 3457381) (lf 8191327243009885143088) (lf 286727)) (node (lf 11142328842320922066958) (lf 1135026964542472238) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1777875) (lf 9372063008604333998182) (lf 1777875) (lf 1777875)) (node (lf 17114718439) (lf 7231844330904412749838) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171471) (lf 1116988374160179246) (lf 1171471) (lf 1171471)) (node (lf 66524279119913) (lf 138553766740020) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147479) (lf 8560009908611962896406) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127759) (lf 1080989263955099748) (lf 1812127759) (lf 1812127759)) (node (lf 98531217821732469624815622) (lf 8265105217603160948794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 124808529952848) (lf 15101305049) (lf 15101305049)) (node (lf 1974497) (lf 8560117997202043240474) (lf 1974497) (lf 1974497))) (node (node (lf 3825606697) (lf 8855401020266358947884) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 1135026967226826838) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 7231862344203410636812) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227961) (lf 8191291205416773091360) (lf 3227961) (lf 3227961)))) (node (node (node (lf 188423) (lf 3441009) (lf 8560289150480558047288) (lf 188423)) (node (lf 8781505959233624260750) (lf 9372062977818008420398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 1022425976460066828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175177961) (lf 8191147080333092323342) (lf 16175177961) (lf 16175177961))) (node (node (lf 5436219409) (lf 131950455947318) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998078634) (lf 138550947823670) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832853197) (lf 1044959918857977888) (lf 14832853197) (lf 14832853197)) (node (lf 66528305946681) (lf 8560081966206000955414) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87650737709102135901454371) (lf 138554572144647) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047028805) (lf 8486529196882861523002) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280644) (lf 1044959921408114758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 7674584212968361459744) (lf 3260681) (lf 3260681))) (node (node (lf 3959791659) (lf 9371954890327439704108) (lf 3959791659) (lf 3959791659)) (node (lf 16040845521) (lf 9372062999808240975958) (lf 16040845521) (lf 16040845521)) (node (lf 909355) (lf 8117396131735627300876) (lf 909355) (lf 909355)) (node (lf 3195205) (lf 8560118002699601379364) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 3539321) (lf 999907981678854214) (lf 1384593)) (node (lf 11879686313) (lf 1116994970222805044) (lf 11879686313) (lf 11879686313)) (node (lf 9076770979996205891734) (lf 1022431474152505358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974931) (lf 7674728318260832927758) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 1035940073541779532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564849) (lf 1080983764853276726) (lf 1564849) (lf 1564849)) (node (lf 69825364451415) (lf 1022424878693253158) (lf 69825364451415) (lf 69825364451415)) (node (lf 1007707) (lf 1044939577221775382) (lf 1007707) (lf 1007707))) (node (node (lf 125905692598437) (lf 1080958476085526572) (lf 125905692598437) (lf 125905692598437)) (node (lf 5167996995) (lf 8412679180088710447180) (lf 5167996995) (lf 5167996995)) (node (lf 108203214782563297027211302) (lf 5534662810227242549260) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 8117360113933724549152) (lf 3178785) (lf 3178785))) (node (node (lf 26941055131685) (lf 837765192095268910) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9372026973210245202010) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056395) (lf 8117540246923703418892) (lf 2056395) (lf 2056395)) (node (lf 3260753) (lf 8560280132286187012132) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11476787339) (lf 1008900880973791239) (lf 8191327254005001420868) (lf 11476787339)) (node (lf 64325524332597) (lf 1144031961552699444) (lf 64325524332597) (lf 64325524332597)) (node (lf 136903762043081) (lf 1022435872735952918) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859763) (lf 7231817313704694988822) (lf 1859763) (lf 1859763))) (node (node (lf 119859250946186) (lf 138553095938138) (lf 119859250946186) (lf 119859250946186)) (node (lf 1613893) (lf 138553900974134) (lf 1613893) (lf 1613893)) (node (lf 53332690051105) (lf 1044959919931719728) (lf 53332690051105) (lf 53332690051105)) (node (lf 17114783935) (lf 6125039693076896153626) (lf 17114783935) (lf 17114783935))) (node (node (lf 127004935774371) (lf 8412553061706957799468) (lf 127004935774371) (lf 127004935774371)) (node (lf 44535388921925) (lf 8855464088253328293964) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243913) (lf 8191029985643268849676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440943) (lf 999887084515196960) (lf 3440943) (lf 3440943))) (node (node (lf 130303739076749) (lf 8043618181331607306286) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 9372063005305799114848) (lf 132505178579089) (lf 132505178579089)) (node (lf 15906676941) (lf 8559964868217642598414) (lf 15906676941) (lf 15906676941)) (node (lf 3473755) (lf 936845484885508144) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 936853188446388280) (lf 77978150488493595035746308)) (node (lf 105015240155279) (lf 1135030263077404718) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443449541) (lf 1144052859924365424) (lf 16443449541) (lf 16443449541)) (node (lf 17114718383) (lf 8191075022739054264334) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 1144009971924451374) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 138553900974132) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 792721501991600160) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800631) (lf 855775198732140566) (lf 8523800631) (lf 8523800631))) (node (node (lf 1288081172622163990) (lf 138553767026788) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14430036163) (lf 1135024766324490298) (lf 14430036163) (lf 14430036163)) (node (lf 123709622460577) (lf 124809469476958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 990896381961666586) (lf 3227907) (lf 3227907))) (node (node (lf 11879653543) (lf 8265123224305089069100) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 9150593984532266614870) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063176) (lf 8117306059743079727116) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440955) (lf 8560262115688654241824) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3391859) (lf 122058542137404) (lf 1237127)) (node (lf 62125695672361) (lf 119852807667764) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038389123694614) (lf 1022439170599796748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177905) (lf 8191183109130111352846) (lf 16175177905) (lf 16175177905))) (node (node (lf 14026940559) (lf 918836587625283642) (lf 14026940559) (lf 14026940559)) (node (lf 9224227823600260169882) (lf 1008918473160097846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 124805576097828) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466033208) (lf 8117396137233185439766) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476983971) (lf 138555109204088) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 130307766132901) (lf 1130524466708447312) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 6494001599448057430048) (lf 3195149) (lf 3195149))) (node (node (lf 3959775267) (lf 1135032461966475308) (lf 3959775267) (lf 3959775267)) (node (lf 14966939791) (lf 9150593986731289870426) (lf 14966939791) (lf 14966939791)) (node (lf 109412288176133264657432618) (lf 990868890009960460) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 999889283538452516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3359103) (lf 999913479236993104) (lf 1138699)) (node (lf 16174686353) (lf 981896874993221684) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 1044959917650018318) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 8191291195521168441358) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 138552155930629) (lf 3825410071) (lf 3825410071)) (node (lf 1515681) (lf 1026943867054456886) (lf 1515681) (lf 1515681)) (node (lf 123710025195735) (lf 1022438072832983078) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056411) (lf 7674737329858134196246) (lf 2056411) (lf 2056411))) (node (node (lf 125355869642914) (lf 837764092583657516) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107521035) (lf 9371909871923351961676) (lf 6107521035) (lf 6107521035)) (node (lf 131407143297191) (lf 855762003921321996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522851) (lf 855785095008026656) (lf 3522851) (lf 3522851))) (node (node (lf 26941055082509) (lf 138550142468142) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632368042000) (lf 8486529217773582450784) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941613) (lf 5682272792713718054926) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 7674674288259443916838) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7453250302387237781643) (lf 1035922479140667399) (lf 8560280150977884684358) (lf 7453250302387237781643)) (node (lf 11363716799950764785700) (lf 1117012562409111604) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1794139) (lf 1044959918186889238) (lf 1794139) (lf 1794139)) (node (lf 8121131109) (lf 8559982887014198624278) (lf 8121131109) (lf 8121131109))) (node (node (lf 1810587) (lf 1035951066443415559) (lf 1810587) (lf 1810587)) (node (lf 13758931139) (lf 1144046255204073526) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800657) (lf 1022435875017654328) (lf 53332555800657) (lf 53332555800657)) (node (lf 9408965512754617893054) (lf 855771900465643546) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486285992611741450374) (lf 1135009372221947948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458688525) (lf 8855473095452583051340) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454227497) (lf 6493974566855176880140) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244337) (lf 972881983854805024) (lf 3244337) (lf 3244337))) (node (node (lf 1062946280693907596) (lf 8855274920576303972398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 1135033565236215908) (lf 5839151171) (lf 5839151171)) (node (lf 15906480301) (lf 6789095451536813932558) (lf 15906480301) (lf 15906480301)) (node (lf 3244381) (lf 936853187909517360) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 7674728341350577111096) (lf 1597579)) (node (lf 105015105904783) (lf 9371972905825460846638) (lf 105015105904783) (lf 105015105904783)) (node (lf 2007237) (lf 1022401787203895308) (lf 2007237) (lf 2007237)) (node (lf 62129454063665) (lf 7969732108252646506510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 126452897726516) (lf 2214731791) (lf 2214731791)) (node (lf 11585104750433446281258) (lf 1144046255204073524) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 191321265094732) (lf 124807321747488) (lf 191321265094732) (lf 191321265094732)) (node (lf 17114800375) (lf 792716001816215574) (lf 17114800375) (lf 17114800375))) (node (node (lf 1318945) (lf 1117019159478976519) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843875) (lf 1022431477776384068) (lf 843875) (lf 843875)) (node (lf 3449251) (lf 8191291202118238208026) (lf 3449251) (lf 3449251))) (node (node (lf 12416524453) (lf 9150566939844758159404) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1135032464785047638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579047833768) (lf 7231916387398939181068) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195197) (lf 6789194542823244169252) (lf 3195197) (lf 3195197)))) (node (node (node (lf 335879) (lf 3539315) (lf 972891874627551292) (lf 335879)) (node (lf 11216124826914795094032) (lf 131948911968308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653084887) (lf 1022405085873045518) (lf 135804653084887) (lf 135804653084887)) (node (lf 132506789224625) (lf 990869989521588238) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027071633) (lf 138550947823621) (lf 14027071633) (lf 14027071633)) (node (lf 12819325103) (lf 138552155930678) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1022435873675477028) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 972859988790181910) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 139654889267326) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9371981919621785370682) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041039229124) (lf 1022438076188426328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 7969741125347505913888) (lf 3162383) (lf 3162383))) (node (node (lf 12550774955) (lf 1135033561478119468) (lf 12550774955) (lf 12550774955)) (node (lf 1071978771065159878) (lf 8855464095949909688410) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941707) (lf 972881982512627724) (lf 1941707) (lf 1941707)) (node (lf 3342663) (lf 990896382632755236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 3473791) (lf 1044953873557291096) (lf 5033271307)) (node (lf 3959857203) (lf 1117004865827602484) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210438467608) (lf 1022408384944848918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007251) (lf 8560280120191559106574) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 4765294659) (lf 138553498271798) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 124807321878576) (lf 14967070935) (lf 14967070935)) (node (lf 1139548161054703836) (lf 8117504223624242528278) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628003282983) (lf 1026915279751790636) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 9371927886321861476428) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 5903633720499123699724) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162407) (lf 8117396142730743578656) (lf 3162407) (lf 3162407))) (node (node (lf 90673421184014633310388236) (lf 1008901980485500974) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206733) (lf 9371972933313251541088) (lf 15101206733) (lf 15101206733)) (node (lf 7315693645) (lf 6789077437138304417806) (lf 7315693645) (lf 7315693645)) (node (lf 3211609) (lf 999903582021730342) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9887797121270128132100) (lf 138550008184837) (lf 8191345275000580702288) (lf 9887797121270128132100)) (node (lf 11437512781245968597014) (lf 1035951066443415604) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961290) (lf 124804905009178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712114405) (lf 6789122477532624715798) (lf 16712114405) (lf 16712114405))) (node (node (lf 1810573) (lf 1117015860944044037) (lf 1810573) (lf 1810573)) (node (lf 125907840344261) (lf 8265060181606887161914) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 124807723647036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089209) (lf 8560009910810986151962) (lf 2089209) (lf 2089209))) (node (node (lf 1384489) (lf 8412634126500250615852) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 1135039061183823948) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 7305631306099873546252) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 7674728328156437577760) (lf 3424565) (lf 3424565))) (node (node (lf 26941189349415) (lf 8043699246124900122670) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470404365078690807826) (lf 9372026978707803340900) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8523751535) (lf 8117261024846317568014) (lf 8523751535) (lf 8523751535)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 303109) (lf 3506539) (lf 8191291218610912624696) (lf 303109)) (node (lf 8781505959783715651750) (lf 9150666020136072118318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775721031) (lf 1022413881831981068) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 855780695753490446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3288473613) (lf 16912539700) (lf 3288473613) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 1008908577555300406) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 1022435873407041568) (lf 15101305051) (lf 15101305051)) (node (lf 17114783959) (lf 7674638250666331865110) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319057) (lf 1144040757645852677) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 8855446063959214129210) (lf 5973286983) (lf 5973286983)) (node (lf 1859779) (lf 1022431477910601798) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 8560289133987883630618) (lf 3383707) (lf 3383707))) (node (node (lf 15637881001) (lf 8486511174787770613804) (lf 15637881001) (lf 15637881001)) (node (lf 14966989003) (lf 9150666042126304673878) (lf 14966989003) (lf 14966989003)) (node (lf 892971) (lf 8191147079233580695564) (lf 892971) (lf 892971)) (node (lf 3326269) (lf 8560081973902582349860) (lf 3326269) (lf 3326269)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 999917870841004092) (lf 79791760605869320014184452)) (node (lf 132503030849709) (lf 918836583665713204) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 1022418280012775438) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 972881982646845454) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1008918475777507404) (lf 1237015) (lf 1237015)) (node (lf 139650796044462) (lf 1080981565829988406) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510338139) (lf 1022413883576811558) (lf 6510338139) (lf 6510338139)) (node (lf 16712016057) (lf 936853186164686870) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274378863047984037892) (lf 94561624293420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 1135043458022441018) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 1022439175968505948) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 855780696961450016) (lf 3408159) (lf 3408159))) (node (node (lf 12550758563) (lf 9372026947921477763116) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065127054) (lf 9150621008329054142554) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958091) (lf 7969930265536739541004) (lf 1958091) (lf 1958091)) (node (lf 3457357) (lf 8191237164420267802660) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10403029131) (lf 837764092583575559) (lf 7674737355146901635140) (lf 10403029131)) (node (lf 12483715234) (lf 1008923970718318644) (lf 12483715234) (lf 12483715234)) (node (lf 12691900407449987383320) (lf 104463671779350) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023635) (lf 6493947550754970746902) (lf 2023635) (lf 2023635))) (node (node (lf 6107389979) (lf 1035947767908483077) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 138553766740022) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 1022435874480783408) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1720444884832141406) (lf 8560262110191096102934) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 88858040197222780681601030) (lf 138550008266796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663115) (lf 9150593979034708475980) (lf 1663115) (lf 1663115)) (node (lf 62129454243941) (lf 7231799293808627335180) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440941) (lf 891800691847692320) (lf 3440941) (lf 3440941))) (node (node (lf 95119232770189) (lf 138550142484526) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948553) (lf 9150666047623862812768) (lf 16174948553) (lf 16174948553)) (node (lf 16980517101) (lf 7305586271203111387150) (lf 16980517101) (lf 16980517101)) (node (lf 3342681) (lf 8117396151526836600880) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11611021453) (lf 1008901983103090734) (lf 8560280160873489334360) (lf 11611021453)) (node (lf 31339772813337) (lf 1144037459110920244) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 1022431474957811738) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007269) (lf 7674566193072293806102) (lf 2007269) (lf 2007269))) (node (node (lf 6375612443) (lf 1035953265466703877) (lf 6375612443) (lf 6375612443)) (node (lf 1630279) (lf 9150503897146556252218) (lf 1630279) (lf 1630279)) (node (lf 123710025179345) (lf 124809334456380) (lf 123710025179345) (lf 123710025179345)) (node (lf 2072817) (lf 855780696558796826) (lf 2072817) (lf 2072817))) (node (node (lf 7046766631) (lf 9371864818334892130348) (lf 7046766631) (lf 7046766631)) (node (lf 100344827885064449117683724) (lf 1144052857508446284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404901) (lf 8191075021639542636556) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424567) (lf 7969885240535582031904) (lf 3424567) (lf 3424567))) (node (node (lf 11142328842871013457958) (lf 9150548926545760272430) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14698602707) (lf 9150666050922397696102) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087)) (node (lf 3514795) (lf 7969930285327948841008) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p32140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c54c914322021b448a4847b01b219f425a86d7208216e42f685e5055a252412e9146a2931f8c38a885322020ae454d908b1471451e0a78fc5039a0b1c804509b8da22a6425b909aa2872a6453d86d10926450c0728a6f092a426c52b514389262a6453d86d122860ab432c86690dae122c2f58a6f092a295a8a1c4930b72423285fc6d1217d1ff60628ec48e371c6c3fe514187fa006a89cc0c502ba3a3a880d10122720d745375139a28613245315101a286298c88084c914dd440625c86d1228e440489c8a9b09721b4432f9140a20344e4880514781ca12428a2c6d12281450e89c8a9b0d3e12e4368860d22830ae4377444981ca29ba221c4490cbe110a89fc5ff0dbb1b1434786dca27b180c2e6513b9082215289cc4cb098a29bc24d8a7aa26f1b1434585fb0db9151e28b8546a267054c0ae9133151944d628e860922670c54350855aa2631184289511786a6445a897c193031a14e2896c51d0a4205ba895d0950db544a638f88190b5d1fa638d87e8a24f1b4436b5125909a1f8a891c36304030d8400d4167840243cc094818d0292059c3b58899223d44861ac83550035447e1af835b0035446615b82a6a187430c3f150fb8bda07aa0e3c8530e2a206c2ea85af034a27343f1884f0e3e208c40086d10c36071c29482b70c8243ea889c55f0a89444688c8854901f147c290801a8f7f20ac3df4717a2261b6a100c80f04022a3428e81670e2e06dc0de8949223e4444340868d0aa60c54531511182a6444288fc9cd045617dc0a9855d0ec51c5e28e85f70d8a1b440b381532242447c15382530cc228e434786dd109e215438f871710461dfc30d82790aba448a88fc5f704521b441538a390d1e0aac06c81310cd21984129851d0d8a059c0a988990dba215442c87170e361dfc3a1827904e602fc88f827b0aa60b4c0c9811702da088c04380c50222298c25c844aa247447c2a951218b9e174c2e6835314ad447e18a80c514c5203e889880ea23b423c41147638baa445430d8763220b2144411480f84022a34882880ea22f17bc872480fa206215c38c87690a3a059c4078949036e1b442e685ed1531203e2fb880ea20b440c42b87190ed216dc2e585f7101e252416381ea901f054c88a9104840317dc0a985170d16440c42a8717101e1514100855f0a362a12881c5f721231b1436e4201a1221a2c28b85f702a615142a3855d0abe0bfc542910302ce1dac4a485d50bee1b1436e884f10ae1c7c38c88230ed20804882c2b71399440e2db9102a1231a2c29f85f70d8a059c0a98899222e199c3349091026244140c781bd0446023c00d911d0e2e215436e511d86b6145c40785450a8e157c17f8a8505e60b9288bc68b0da2054c15391118bee1b140d181b7037a25244e6822b22221b72882c13102e943fe0de8222a1f711fc06c82ae8403059c0a9876b12920694115861d04020f0c874c08707751dae28d85e921c9059e0b38a988e3b1c743b5416782ce2264304861102e9059e87f910502ca273451c8167151a1a4c0c6819321f62a1428a85f302a6445c874854522371d9c88cc841101d43a688285f30b8216c40a9911521d2252288ac1a5045607fa882d1152209445e2ae855f21f62a12849d0930b5d44560fa88990c1205ca889c68f1471444687b81fea21f16bc3f3910d90562072885c08303e1442612c8296a20f06ac12c829ea20b18444e651038cfe14e2880c60d153543ee2dd85b121f543fe3018a92a1fb0ffc24446db8d8a1b6a87dc67b0a7143e64158768a1ef1da44158856a1eb0a2c01f87890e4f208439350f3831a04a40a650f187fe122a218c431086e19aa877d0ef1e76062c7a550ef830e06247ad50ed8252052a875c031036606d40b750e9831e06340f550e7a1ce3df41918f888427084c151812f0385439e19583271eed439636881b70b99438e30483530b99438601881910099437e24385cca1bb06cc2f790db86ae173286cc84b0ed9435e01983350099435628e86cd0d3a19aa869c33f0d7e18cc2cb475190961d42868c18d006204a40b8420b841600c40c781728f5f21243d7473f853e04543c6884d0e7d433e147804ca19b1b1434786e2a1970cfc02650b3906221043c7449b87f6126c36784d12165432630883c08f1721443c550c78d8a0964347829f215a1b72862d0b909ed430e38a8852a10b42142485029a05236a41b9902aa1431b4485050c18bda07ba853c5150ce6176485345378a3614da85fc2a9055619642dc86d6a17b1b3c1ab848e95c72b8c5ff86fd180142ee06f829ea173423c3fc50b7818a043a85ac6cf07fe135c859c35d091142c636783ff09ae0d7424850af8a360bec29e50ad90a642ae426878c97d7095c14b4ae398022b8c3378beb0bca19b4854c6cb173712d436b4ae39516300c26286830d8a1b7c427871f107630045cd86af05022b8a5cdc84f0e3e2004365844d089e2e6c33e83f9096a1b5c20c85cf0bca17b41738beb13661454853c13b0a55429636882a6a1470cec2cb50a1836e0aaa84fc2810d5d4276365909b8cfa17ac36b50998d8a1b7c42987150fc60d242ed90970c9611da84bc6c50bfe069436e90958b5e214c849c84d1035424612e8170a11f2144427508d8cfa1b5a845c68f0dbd422624786690559421e24790858806006a2c8c4a30911163e2c7804b0b21) (ReplayFast.packedGroup 6 0x46828a5c5ef229543f636790fca11b1b2c846512f8a3644ba87dc1b721f543c636790f0a1db0634876421380d6084a869c19f21a505b6018816c82df00c40b74171806205c20bac03102e90c5e01983168ddf1b343774173806205ca246c6cf0919122e367848a855f1b4415744918d9e1242244c6cf0911123e367848e8b231b3c2c841358a4204d2172c51f05c9156e28e855a819700bc0654091805a0242064c02f019114e628d85388a77146c29d45598a3a15622abc51d0aad155628e85548aa714742a942a98da20aa2155c6d105550ab636882ac8a7b146c29e46d78d961b5a8b6c6cf22d928e63678a38a25b00c4896470b8e16003a8ebc09100ce01a42e642e3862e147c171866aa3ab100400d406f8b8a170c037880ea3a717ec2a251d1805a00c411051cf8d8e1b2458c50f7a1ee081a0eac5d9027607528e6c4c509962ec28e5c6c70d8a2f328e4c03308851b8e2fe868b0dc5471e28a851717dd4716345868d1739470e8418fc50a4a41a28e0c5ff0bf6286a8dfcf790a4a3ca28cac01706be46528dec353077946ee33c83fb0cd546e6021801302993bce7798e83020e38328d4c7950f4646a28dbd08f100146d628b85fd0d2605742a251b3a23607fa3bfc695018a21043bf82748ef31de43b0c82b0ec12fae0d58beaa363131c36d51af84be19aa8d6c6c903560a5a8d5c24b03e546a642d9136a34f09a4403c80710561de23afc80510821d7a8d2d0f90f2120c642083eb106142ce8598650a34705e46685199807e466403c51a18c0215528cfc495223146764158806a2f317ec2a1472590721c9401f50d9a2f200fa417c84d105e1942397c72f21b208e28cdc03f00e646668c287228fb31f6441c91978e9604728cac3170781464e12b825914754646420877ea31f19cc8c6c841106320c4328518b90721f6239bc8490e6d462634585fb077a0eec25c82ff0dc644442a151878dc21e428c2c84b0e5d43d613890f4a30702dc0265181897a2e0a8bfc8eb00991c9e01f87270fb545e68bc872487a70ca406a84f508be0f4c8bec7d922f320e43e2475390721d4a8bbc0af009945d6127824d009944363028222a2131b2c25a908ca20b0a6c523847ea1fb0d7487e51018d9e123424585bf22ed29be0dc81b50035295e17182df0831291e3ca87a30fd5213e364908a8e3f1a5438f47d190821f422c8c3fb0b2120662d78619220a206240ec0b9009920463d187948f7708ec10f478d8476088a38bc7810dc320ac40846d58b5e44343c8436b8d9244220b3d17922ea2a6c0b3836b099629ba0b3d175153617dc36286e12202215c415881d22ea2a6c2fb836b14de059c52386c50b9e0d2454c85e50bda2a144a48515034e16ba1b5d1751536059c52386c50b9e16dc2da836b153217942ef85eb0bda1b543698a851526295c4a485f7034e0fec2c8848f0972036442788510ff2126c38b8a7b10a60f1c27b884d089a1e3414f84190536190c17387ba909f213c38b47bb8a2a20043dd852b03a60e128bdc68d099a1b6a1b5c3fb0b6e124c2da848909a20dac8bcca930bbe2a621b5ca7b0b6a124c2db848f01b2122425c91751536059c52386c50b9e184c2fb87090bca17ac2f68a8514ae252428a83c7034e1b84427885710a62144415884d1002208c40e878d0c3a16bc14d829f06d60734321852aa2ef197c37751758de62a628b9c349223144ce1f684bb08ed446636480df097e11ea880ca990bd6295a84dc0e522ad2e6e07290a082cf059c54c4a638d1617ec36d4a398b861994247481b86ba173238fc0c504f11c5632c825d08931064153c2ef0035071e30885cc82cf11244e686d1037a44640b386d10cb22e6a0b3c449139a06f484d91010da216c42d985b70b9e17ac2ef85ed0bca295c5498949150a17dc0b3871914de0d2440d81c7054e089c10f8661045228e486683b1109e156c38f8a8d1046157c30d41c781b214540b385f7089227340de86c522020a8451c90cd10a6071c38a855d0abe1f8c531481b8892455c4e647198da20394254908888931c6422485ff0d8a1b4454c91330e2a206c25a9173211944ce2ff86c5220244ca8b8c3d9077544ce42986e091330d4c1c947698676013238cca9922e244042ff86c50dc2214c38a881b113229bc36891730dae195432c82ad0b8206dc4a487010d8a17fc88086e110ae1c643b486d92136137c37f8a93222a44cc51c51738b9e17ac2f685e514ae25245428349034a14542d75171896a2a6244cc89922df12948b5516d86ae0fec250848ea2d71b4484382ad2112097489151698e4e00fa843c6d10b9606fc0e090868f0f20e43c351678332165a8b2c3ed0851458e2fb86daa2c320742d7515f8bc645761ae913ca2b7181410f42018da219a412e820109214566368848b0cd20aba8abc6d1037a0adc1555155837a17328a9c6d1037a0af430786ef0cc20aba8a8c2fb0725426e84d87011531453e1eb8512a27744ec3e8514d8da206f415e860f054e198437751498bde4522531c47f151a0fb42aa86a114c5452e0db9149810607ba3f0c8510fc1451e2ff90cca2871b14370509b95321b4484d8a6f09520394245848d0cae16dc36b509b9532450c88086c72136295c1a49147229211ec06c84b5217d452654c91010fc61c5442986ff15261bcc54d85f70dc1451e84d8a570692)) (q (ReplayFast.packedGroup 6 0x9d4139844d017e05749255269893a303c24984b316ee0d249348b3b04b24464935c7eb0fd2204442c88350b4e4332934c34908ca19e434d849d181e1a3c401885710a61b84892847b01b2455c5109099137a06dc85082ad05860974361855d236a2b8c30483150b0a05b42ad5267a22246d2932c6a10aa9498e349815d236a1c5e38b8272a4c316b423d51f7893a2f1425986f716ee2f8460591f709ba2e828fbc689018a0fb422791f7103d497e0e082aaa4bb15742aa51f7a3ee10a292dc25922cb037c14f85ad223143f63fa86ae957f020c2f78aa3836608ec0f749db84b21c7a4adc25514891c662e581ee8de3031434a9164893b1c64576895b13b61bc457784cb099a2b1c24e8abe93b72bb44ad871915a612fc56384a921f9256e576871923ba2bb43798aef0dfa2bac341870115a61c64563925b211a17ac2f68ab3092a0d244ad8aa3243644624adc95b20b2426415b89daa4b712d4576525985de106292bc1bf214949561fd924ca4a71c6c42252518c1a1bba927c69f0ddd49361ae8488a49318341de5245858e1bba91ec2bb0ddd43f626190fd157d48d61ab9238a13b095c14e4a378bda1b5a38ccaed213a12e49228aef07f6128c9268aeb0d0644242db85b90bda123c38c895b01b22a8c0d386df10a642ac14d82b1146d43660db90a4a13b48f484e43d1a1b20f4284ed09d0e022bb290dc7e910b21b7a84ecac709722b4c92284df2436124c24a8aed213a2aca90dcaef15a62b1c9248ab30692493457587090d0612d436b85b10b9e17942f68adb12b6486c23d911901b22a8c8ab909913b5486e3378aef07f21f9c3f4919d10b2298c57186a1062a154c90d855d089a48d2926c6fd15d9492e5718315088d492657692478bd612c484644b78bd612dc36b52458de62bb290dc41905ce486a921c6a1062a0fe42308440a25f1a648975241862a0eda91fc6a1247d442e2c0910aa47f0c548c4523d8cfa2bb291dc2b723dd48e62f78083073148de1cd81b5054d48d634186ab107648ce84786dea44f44ec214512f8b0244ba27fc3570bce0bec8f484ff072544be2a985590b62182c897922702d948c622686aaa45f0fec20c522d825a0522915c0e522d548a62f885cca44f04a429c5225868211b2911c6070d3a0ccc1a08552a443181c34e855b0aa6487e0c98598a43b193441a521b8a5604ec51b521987f2106290bc19302d94856098816ca42712d420c52118f460bb2907d12508ed483617487ad007d482e3378526a41321041dd52078f9a20ea250c3fb05ea128420c42f78bce0bdc29b52058d8a095c36d882f10a51d3e3f4874ea3cb17948f2520380ca0242900c19f0b2547fe33785610d5947f60db82aca3f7067c2cb51f9844608940dd8170a3ef1f443f251f58ee61c8a8f9c7950fc5442e2f3910aa3e31c8c3b98236893b127487e51ef837a42928f6c35d07f647ae2528488a3d30fec25082fb0831479e33f8536a3cb19ec29b515187ae0d4c2f384ab22a1478e2f39150a3c30f5c1a983b6a3bf090c120804ca3bb0d742c8481f892a0d2440f51db894247661fd8488a37712548dd51d784ae0a7a88ac5e72229474e21a846ca3770d2423b51ab832a05428ccc19d0b2546561248247009946261ff91798192112a8b0c0c9088944ce1a4847aa22b19fc885c2fb0a6d44163918773047142ee22786aaa11706ac14f50898fa2109a1dcc5bf0771421616f831697d7158435548518e161c4a426c6c52311212e00e919890931b24882473f8d921cfa420c02d23ad20fe00891948ec708ac3b148398d9e42121e9c0a507a520de3689088906b1b2485d48338a2e474a371c6c50dc520b636791ba90571b245f548298a2e45e2410c5e32355207e3639132902f17e488a480b8bde442a401c6c521150a6e364829a8a4f145429345438a2e150a09fc01f027d050600f8140827b007c09e42e980420ba2175c02105d501de00e807680e700740394075803a01d203cc01d00f1031e01380c6811700940454161805205820b1c02902c5057e014815e85db0084176430580560c12183c02b060d0c0e01583028dbf1b1436f45458a2e15123ffc84d10051ca642887288f9b214440547c790a21f323bdc8510ef51d6641087588ee320843b847b390421f1a3d4c8210f650fde41c83f68e1f20e438747a390721ea2093c7a3024d1e163d187848e8b1e8c3a247d38ffe1f4a3e0c7ff0f811d0e3ff8742900b20ac8b047f7905620a23fac841107d1dde42087768fdb210440247a18f421fd23d6c7a10f591f7e3d087de8f931e843e447b78f421eda3e5c7f7102d1e763fb879c8ee71fdc3b9475b8fee1d6a3aac7f70ea90d4642583508e1b212c38647b990961fb23d3c84b0f4d1e5e42587968e172124385475790921d5a328c8370ca11d3e41a86508e5720cc3284729905a19422d7c81f0b5d0fde3e583f686a31ee41a841278e9e049a01fc72b007d1c8e394803e8e431c8c01f47138e4200fa007c713001d1c46388800e8e1f1c3c007470d8e1a003a3cac7950f46216c36d51138bea145c88947e38996037c14c864f0d8a0a6c2d686490b4e1b6c429884d0fc611fa14bc6c9052d0a7e364829e85331b2414c429d8d920a7223dc6c708f511fe363847e88ef1b1c23b44798d8e11e223ec6c708f914a628a85288a57145429551a18a3a) (ReplayFast.packedGroup 6 0x4e769ce8d1d064634d28d1d39f234632f29d5c6350b1d4ea605493a780ba0242146d1690d521e2414653a580a601ca9d1c51b0a424b1a9c6d38d15194e8667d84f519f94e7e0c2817f19514e7619583271a2d4e6e04e80a518514e662dd85c3076d4e5e69a84f51a794e56993861aa7274e4c673817b19a14e4e0c4817f197d23be01488ef19a14dd619993749a7334e464f8ca309d2327269ccd391a5213ac6984d3989ea13b469c539183f6313a9c7cd2d0c2e338298dc5d126354e362af8a92a717146c290936497b34e245e7856b17b14e262b0856517a14e1e3c58774a70b149464c53838056009c6315381814644129bfc65d0cca111c1d18444a6fb4df427a84f31a6d4df669684f11a514dee28d852126f306640a6537789760fb423c47cb8f961c8a9bac51d0a3e10d418b438987124dce19b82fca6e309c4629536f807e1eb417651a9866e02d41c683e891e7146c28e80450086164a415d1a9105523be28d851d11d223bc2af88f2a6db05c410f536ba3ea08ca9b4d0f3043d4d9e19883c0a6cb065c0a64d259a4a34e42118c6aa6c7017c40753618fd6204414c467b8cf61b5a9afc0e300352c462fb868321212c1e26384bd160d2c1658284c116211c9e3938456a6bb16c42dc8222a6b704c412f5359a1e604a49abc5e90a6d4d560c88170825304a40a4525784ba495a9a9c55b242e154a9a8c53d033214da987c5ef03e14a1e337930e9f5f1a64943866a9b6336c47d781cf1fd94d3e31c82d2a69b02ac90142018cd2080241cc5cb037e070441c534b87da11fa87ed0fd10a94c06980883aa10f19a42408485210e0aba9a4c2550d2a1ca29a3c31522f14d1626c86ee840312441b18200a6870ffc22051b18d1a46c29a0c48522d5465e3929196a67f17a40f7533d8aba186299dc56b0d554ce6251908ca1c71474871533785ce149a99ac8550fea1aaa999c81110b64242857c67f215d133e26790f0a65f4c3429442358312027c039932f04694cc604f823300e64cbe8c2876ca65b4c34355532ba40e150a994c6ad264f1fd441348098a4e0dec3e08808a64b06640a853238bee174c990c3c70c310a5e0d38296a63f08a430d531d825205b298dc5f70d0615ac97e9090a6330bbc1725307a60e215a98bc7ff10494b069608854a62b15ac989c52926234c34356530f8ad6149a986c7ff10794c2e2f38393073614dc05a858d0b160132984c55f0a4d4c1e3fb861aa60b1064981c65f0d854c0684786daa5ff447436d52fda23a1862571cae317b14bee8da815d10261e1413c52158b0a48542ad52f987d24bde05783c0a5eb06ec0b5860b043d0e762c992690b310e561ce85b707294bce12e81bf05591eae3aa87aaa5e30514977c5e90a714bb60028074a5d7064414845498a9210ec18b43bf8b72172c1cc43b987720efa76ac02b004e3b52974c6070ddd4b9e17487ad0e694b96193884aa5c702e41f452e1871e0fa291ac4a72469476e1ab91daa37b18348de52df8b6216fc1cc52dd86421c9296dc5b70b9607aa1c7c387071e1732207c46d0cf21a643354405880a103c33552d986a60e6296bc19f05214b1605492c4a5ab19ac969c12d029914c6298814ca5a314cc2cc52cf8eaa1cca3a9c7530e6201ca966d08d0e11058e138812502c54b2e028808aa59342448568296a58f06540a652a7a23e4a9a006d169007e1cf43db80c7001a0c0a962c05d010912be1a984af24714b0e1ff8444a5831fd435652bf8982131c5d552bd8cde1a0c35688431076467484785270b36424295dc6c70d8a2f2a95cc72910754ade1948d3487a305e41e8457d8e461f2c2be52b59e8e401427a9000a5671a2c89b911110514ac63308669088942161979084a55f1fd442a52ad824a04f20f0c1e1029546065cc918117154aae8a190b909f145ce2529172a55319641565173a2e612d45e252a78c121732952c1071c094a8e3bb826a88b745a422d52a18d061b7a94fc8591005116e3ed845aa53b191c2d28476a537095413a5299818a09d28b9c4b522e54a2e3f587e91022216494552978c121a8418a8552a52b0d042cc5293827619cc294529184aa46328b9c46f22e54a3e2d6829ea51b214c8558834a517450c36f85a70c920a7a944c5ff22854a1e35c8552a50b06ac41a5283836607ba940c1b30b9949fe06f829ca4d704ec13451f787860eea8b9c493093a2f149408b3b04b2037c8b98c0f23ee11ec2d685a5106a42b486651f784b249aa8b9cbc5250212748fb9173057649fc91e51739676037c36384931442441c25684b30f262f845bb87e922e54a065e291f7093a4a042568c0f0d1e1b7c429912510aa4644249870917c22a5412a84b316ee0d2440f847b08ee2e8406c83eb0d3611942229157088202fc510827902ba0c546005281893a0ae430686ef24ff1a7c3fe8ba0a4fb430c23d527b82ba1c7a93cd11f0b991ff606587fca4ef0fe434d846522c149d62568708a4831824920512f8cee44ba939c5a908ed49c602e801aa47b183c91e526f889e1aba936c6930d122ffa934c6990ab547de25691f6943317fc50c495b84b2256a925c6950d122e7a8fbd1f709be124c24e8bc517c2303c34792691816200c42a885323221fd489290ab24b62cec25983f916ee0d2423d847701b219043279157144242644de81b7055a198454a82810d5e))) (q (q (ReplayFast.packedGroup 6 0x52de00c91ae8a4f176429354b581060efc8a4481b8c22206aa59c611076d52c66d283711b4552be98b8618a95b16a48c6511b83fe446c2a253958ba215ac9ca930ea4bb43e43fb81ff0c36054c92e54ab8aca2fbaa54c6070d3a1552a53c6c90fca1fac8c688110b560a7aa52c07b01f138467ca8e11021a3a1aa51c5b70b9607c2a50c1530aa9527e2e985d116d54a4604083949b4f40741b98da6a1b7178486d51a18d124a42751c6a12341389671281011d4552760598084a9373d2477481091ce9381e703810d1cf952667018e79021a3d9aa4bce0d1d0604347c8541da83a38e608181011c7138be7178f591cee04347004e2f9c5e3ac40828dd69df33bac7ac81091ced384e77c80fd1c2552566bf8d49021a355aa49c1051ba9524680481031d45523e0ae946aa91b159430d548b9fc2040c74a4839837a0aaa100c83904020ab2a44cc0b290f2fd42b08c00a90b15ac6025483826e09b2a40c69b08894c562e89314a8ff1dec41d47298e522002a3ec5b10b7e0e4aa3dc2e7250d502ea0582aca8f317e430d54778b023ae634c85549c6f38dc7b281011d71338e87c85d50bf20694402940f191e041467153f1a7e200faa3ac55d026e14e22bcc32b0af10c4e019831300354cae99586aca8e7157c60447cd8f9a208aa38c611043d48262e085c50b964822a37c56517e151b6305816b026a4c942aa5159a2b2172c246546b8d0a17d42b28545240e1ab2a34c53d26a20522907d1b107da131c9078852a8cf46743fb8529039a186aa32c3570106518e2f7839aa8c317442b5919d0fee4a1c1b88618a8bf06dc0f5545d8ad6516e9608b10a36705748d9944ca60f17dc2e88b110ad64c1a38bc15d0e2e51662b091b4a8af06cc2f185cc9093132c06f91430dbe169c2d28647109112be1eb84aea61f19cc2b59430a58f17bc98792c703dd4ca6994861aa8ab1764339856b28624c3494947ff8ba2157c3ff944ca8a750c4a28d2af162151362af91b4852f095c1588296a8630a0434486aca5c302d4970530b8cee4c2a207c51d081d4a9e28e92a68003009c000484d8a2e213238ac6690e295096362944c80070c7c00153d1833a50929a0c31b27a14ab60bc92ac9f5f14747d752158cc24852171c03305c54cce3479332801b035c00650b7865a50c23d3c09d0f4d2c1e26690b6960b2c1c58252fb8d264bea240c481268113fe25584fea3e7132c8f947638bf21d8aa27c259052d1b762fb86dca8570cb4a155183805e460aa08c19b28214f2e19393caa2e712e48b951ff898a200a28cc68523fd049e28c8126a8670664a19541b866e506a298c1990a614b460cc92d0a50f174494353af8b664eba2a4c3410a914b2e04a92ca83c306540f0510b8cee442a8f4c67f23d120ce345883290531a2c41451078d92441a9d3c0a9274d4c760c6931ca5d31a749745333a6660daaa26c517212a44da036c06d01cd38be08081031c5d512e254867aa893066c02654478c16155aa22c2fd002e0212a21c1950291116619f8637033a166222ac455007a1162a20c67f0a751cf620584170cd5031e3088090801b1aa414540038056108c000c00d0006000439e80c6a87f009c0688724a87b05fc292943b824a04faa1cc6770a7150de005808a8a97064c2a586b10b2950d630883baa86714cc0a65431831650be06b8724a85b178c31d542b81ae1aa422f400980421e8c392800905d150a60569202a84f17042e583c0a84b18dc97190af0b314886910858ea8471dc43a650cb833a432aa10c06d00d61732a0fc0b707d1507675d81051bb1506e1c5853505f9506630183530bc21732a0bd38704d55056070880ea82702b44205411832e07a2112c04908d9087611285c10439503e2fc8202a81b135456b467b8bca19eaa05c5b90dad502642d9142a16f42dc3a2885b2199500e2669402a80f0d5c5b053098ba24c22a02d163217213ea26cc3ff09b21222a01c803216e50063a18858a21b091488653ff85a218ea9fec1ab218d4fee0529196a7f346149f445798f9615e29fbd3cd062d4fd602893f4a15f179c85753f5812a01d20efc1df0b994fce199804ca7134e2457153f18f920f3a973c05327d507ce1b992e727d507a60f485b903e54f069e082eaa7df19fc0a653ed82924d5c0a653eb81420dcc03a53e980a601d29f3c69f09ba4942181c31d06054f960cf804ca7c712949f0c3fb091d1e9e8c287a727b94f7e1fd848a8a1f0cf4287846ca7bb0ddc174800b00e94b7601592dca7b704b412f53d9802201329ebc31d079d4f561bb807485c30b8417e53d38d361a6418b53d180560b5c90653cf833e16529e6c6090aa9018603080630b9904a60c68128a7970b5c2a08304a7930fe422540b1816201329e3c3a1075617329e2c33d0a1a0fa29e1c31b05ae0c0c17493c18f4e1ec29d3c611274d4b3e1d683b30b99084610482110b990e1e05a838700c60212956c077259e4ab2968c33b25a14efe21c80caa77b0d7424753bb82f204940a047a9833e065c29c40038f5245a40018302a19702e486547ff8a521ffc40653b9985213d46154d0b9a1613d468353b79a7a13ac6a253b580ca203a9d9cc8109ea31fa9d7c5c5275d4ec604b8c46a75f07c49d181eea75b185c64e50a98bda1954854539f86e6028403c4a858abe2dc2540c51b0a3a2a0454285651505) (ReplayFast.packedGroup 6 0x20c4383898704b226940d39406a9e7037c9fe5407a51a476e23786d929e6213a3d4c67f0f520a42891c55d2ad9261e41886892b5e1c1c5d889a50d9e0fec12584a5130e146c89194572a7e06ac507512391fa4b6c0a29122930f20c4ad787071762129434489a50bc6476c42b919d04960fec3678bd5130e283c0d98abf03d62d8409b95870ac2569c5ee49878a2a06ac4c3953f0bae501a8edc6cf226e53e45ee95a1141d13fe27f91daab5f20c434481a70e0e2ec4ad6c4a52af156ae24d8a70ab530cb422b55a78a3a206aad0c51d2a35261e0d589a912730d14a9f48318d1209643648939130e2c4442b885510a6467489292470cfa12d4884867b0bda20c4ad395a112ee467e1a4919eab432c4442990ab2b41569e36482590d12261c588885510ae467433e84b5106244242f6867b0e02569c4ce48318fea20c2ad3c9871622214c85589392b4b0964ad0c1a71069519e3378b1110a642ac42b85f70baa519a4c3d247096a442437f867b0bda56845b38979130e2952ad0c9392b4212f4427885321564494ad1c49524b5568688485ed0dfe1c0449c82591342069c41a881110b6567e265884eaa9f16fc1cd49a98d9217fc0d58804930f19bc12c828102760a5c158954f0f1d24e649c868904b21b244c38b1110ae21548ce87f50cfa12d4884867b0bda26a4418c5150cde20c4ace45e58bca44224c3c9871272442437f85ed132a551c42990ab052e29b2aa3c4c5109d261e49c89870bee2c4442b8853215612d488487010cf6173c2f695472b3e263aaa3c701175526a64c8952d14d5261e49c87010dfe2eb24c2c6712861251636481a70baa20121e5cb1110ae467442a868904b21b2428a866f260e517498d9287231a029c142828307960b64906493b878a0f243934939a48e1bfca2584a90e021a2412c867d22120fec2db85cf0bda1644a9f84b90b4e06ac0d3884f10ae21548ce87f723221fd449d959d133a25dc49c83c70c3215742b289a9128a1a2414086710d5e09cc22781532ada261249dc68907f654fc0d381ab0db20964aa3893b128e26ac3378689050250c435782730aba537c22781532ada261aacfc66f28cf519ca27559da50e4cecacdc2e7089a106299dc66f26754a063659280ab3319bca335597934a0a5c53e5595866e1062ac9c297152956464cc829714e1563e12c829f220e56360d3893cab1703144c55589818a2e1a2b8c57105d1561e33785d70a5156160d981eaab07113c27b484990921f8aac0c4cd170d2126408885b109155fe408885b0f261fa41f684c70db6169423f557d8b960882abdc4bd237555e61fd835d2a7d55de1e3931a88fb192c23e5575862a112aab9ca71133254b45e2557183660882ab7c3af0b9955b6350860b0aa955ae0238290aad3076c0f185ccaacf18042ab509fa13e252a9fec5ff27f9559694b8bc0a99b1aac30c844d29990d6603e83590731558e2f391212ac6006a99fc1b7267d127e072849e90531594414556385e20e4a94dc281253555862b2815d0ec54a063089280aabf069411581d6aabb50c4a3a826caab70f249b554a18d425282aacc259053d54263509508aa8f2f8caa389a0aaaf03dc0f455558a3617a440d55538c0e1a74a5054678ad6519aaa8c1b52865553e3bb8268aa9b12a4915478d8c1e1e32887c5170bfa443aaa5cbab14d22eb4a2a898eaa930c3c17254e18d425382a96d52d1621551e0d3953f84b2122424784b901b254fc36f5333834e4ccaaa2c565230f441c8c391b4aa87129ca7243ff87fe135c9a35541a1a2087a996c56b265a4a1aa9fd0ad053d4d1e3509346aa7b0574a5e50b38b5a16a48598834a94f096406f94a6aa7715942a155398d06458a861d0c3236154de2fb91b0a4e71b1c36d885524e6214a3afc75f03a954d61158ce6900f201c137538784ae069c09d829d270e09ba964c5ff03564b22a99d18d0fca11daa98c29d0f171e2c4004ce38456338aa97c0df0d924a14a53878f295a11faa96c85321560a5a844d08910a954ae25390b4aa5317040f755278bba14daa92c5e303dd548e2b09292aa4317ec2a350f7a1ee42425e7c56b179d51962539464aa3f1744402551d831e0942a8dc1b3103554668798220aa2f04b43355515815e480aa89c69f0cd5544607290b0aa1f12a485a550d89b649429a2c69f2689542e18a86a10c124d4aa84c31526a550962fd9424aa0f3cfc74c81011c3d541617f83c0aa070abca80c6610ddd53fe2bf9296a9fb037c265928b08f12e062668b80a4e746348929272a9f7180c1ec863aa9f317fc84854f7a11e2c42a7ac3e721c153ce8e68be8a8af1814a2b51558d9a183c8aa54f18afe18eaa77c5e107b24b62a76ce411d8604047b854eb87b253a61a98396a9cf06cc8a454e587b20d4c91c54e389e63ffaa70c31326a5537e4d585611365537603383c0a9b7528c1cd54d9857a47baa6bc6070aa54a062f690a9250153562f2853ca9a71a7c22054d181562102a67c55d252d13463df837a893f127c26854cd8786144aa65c61720b9532634d92c2a607195c98152998d2a4a62a63c32b079d531634c8552840b00a40128204a987196433086c2a98300c4019855aa91b17d4a4654bf82ba205aa5ec5f50aca1a142a254bb878648e2a5cc5650d0a1ab24f6c9e5252e27b2388c75b0e2113461ae84d10919)) (q (ReplayFast.packedGroup 6 0x9642b8829f01b212941fd93df091e12e42db863b07860e1c27c811701f115c636780bd106210760d181a7135e146c2ee881a87ef174c4be434b906204fc05e81f506960dfe34495ac869721543fa88570fee1efc34482590d92167c2d385ab0b5a06c40d389bd135e25f42ba83c70c3a4cc41c0837f09260b9c33f834b0f5246321a5c68907d6190420c844d213d0d1e09f88312aee233c1e540bd90620d1c3378671150e1a2441880bd068e19c493c83f6868f02f409f88310d120d1c20e834b0ae11c3e1d385cc8ae315c43448831094a0fec38783572a7e06ac4e7470f8d1212941fd870f0ae220c409f841d2aca215a387c5ad127115c64188689027e107442a87f5286215748c88259050209cc0a986af089e15c42bbc1ab2b5915c61408a1514024c3c28c95a6883b424442794f9238213041ff8a00869702f41a385e9069620c434483f7894a15dc4e7434b90aa1fd412c9572868f02f436781b32aaa04fcaa3834710aa1fd4418813f017a0a0412c8689232209cc0a994310aba1abc227834b261e08ec0d991db0c0a47443ae434b921e2e5cab6875d17de52e45fa4347836602f43679555157e02f411d81b30d9e04fc4188a8714b255dc54a85e303d604dc262884f1036215c28e919d151e1584ac340bd827e20c405e86410ce229c425e884f10a6449485591bb068e096494289ce868f2afc52c40bd827e20c43448259017a520c42a91910fea0d1c5038a71050250c413986af0aba057422795a117810d1e3448831027e02f4a418853215644942b8925a817b04fc27088312af202f42f481b3047607ac09b85711062096442a88530eee4494855951b2aba29c205ec57128ce071409f88310d12096436495ab11c623945dd8b550a2a175cacf9483140e215c42a92c927fa26a437091910fea463405e8347069651645e0841d056a1e641fb870f02b21c7aacfc13f09c220c4abc88310ae256ac5dd85150d120964364885523221fd48c6959f14e156ae09f84bd109e214c89290ab24b5569e5108ea3143510763448281286209d4357855d083a568694b8b86ab3f1a24140943104ea09cc35785190aba10740a98bc12ada2e1aab2ca87139e501c52c4571a8ce04fc418868904b215c42f495652b3e520c42a8a710fea55ce33f82812862157429c81372ae5567e4189467027e13842b895650bd209640d9823b03d629c409b82812ae62154abcd1cd109d55ce3bb826caacb04fc4188259097a1254427885510a61ddc8559565250a27f2ab2c5e9036608ec0f58a59026e5576140826c8ae320c4a33813f0d1209642b88bbb2aba520c503885710aa1b848c887f514e25164a1882811782157413a92972b1155764188689027e2eec14c8bc50bc6092c5aa84e104b206cc0f58a71026e0a048e6884f10ae21548ce91910fea561c13a85190aba5594ac445719062519c09f868904b21b2425e8495109e2dac46888cf10ae21544298515053246743fa90ab231a2ddc23a83f307ea092c2f1829f0346167c0d881af03d6003c52c81370f5a50c42b8852aa8cf12cca33551ba4b604faa79c5ef05f653c61a9839aa907213ca7c84bd140d519ea72813f09c220c436c86a50e114cde30094f0802f005c073528f8c760e4c2ae9336a4f317a4367851b2a3548c633f911505f615749188418a343036407c49878c0649e2248c35d09211f5e25293de8ebb178c12581b30fad133e367881a85332c4442a87f5263613bc99d413f9062096409f8b1110aa1ddc3fa8299099e0a04338930f2a5a50c42ae89a517aa17a433f8986899f20c453e8299899e037c267813f1622214c855912504b20a7c2d682990c82132c23f429984b204fc588885321560a7c0d381af036216ac14c93fd099e1a2442a919109fe1fd441886c9231a0fd41f983ed23420a04a1894b904ea09cc35785750ae603440b084570fbe1d728d0c2b50f32226c38747a98ce2252a27fc029004e09e2267c13f09fe133c2f4867f10622c4442a87f50eee0964ad582810ce25572267c4ad162221543fa919110621a2412c87a901b256ac140930f04ea2eec26780c5172d1ea641895ab04b22c4442990ab053e16ac9fe88550fea464434486c9050219c49879431234252e413a82730d5e28542ae8bef083a054cab68b9689ff12b4091861310621b643528293251e146c33f946701b203e4ab986cf07f613fc267848f258a16dc2e585bf06c60d843d4949d010a0b4c02082bf00360884098816b0d4619aaa33cb1110a642ac12c829f034e126c4cc528f96222154947952d28ce2a1a947c7f5135e4c3c4a54987a90614e240ad28f08fd1f5e0f7807b0e1b1b3c407881a8aef06acabc413f90621a2412c8987124a249c5f0849b178a048c256813f1442567c42a885323221fd489290ab2b2626f455f8b770692212426580df106a11fc0d881af0c820fd41f983ed0e1e1c343cc87d7056a0a04a1882750d5e0cb40608456827f1a2412c94f927fa215c42a885301b21ddc8c887f5215603e4ac989bd152a020c1408671286209b45bb82730d5e05fc196812506920574a038577027e1d4440a54078a2a175c4d451db8cde1a2414094310a3209cc13a855d1802054c062956d1741261e4188259130e1c1ca03824b0bc653cc50791db036621540f58777026e29f4140867104d953cea798986a80f) (q (ReplayFast.packedGroup 6 0x496c4d145ab8b5605748d281fe8af306cc3dd4473ab8a11cc56a9157141a15e45ed815d0bfe57044d190b110ae43e440b950917bd15e62bc8a7a8af706640a5457988e6455c50685ff2162215c8ce88552b82268c2bc8bd30a2a2b5434786c511f609543399293231a15742bd93cd0d422e3c1f6916f175d15ee2bc8bd30ce657044d185d908e6455c50685ff2162215c8ce813b0a564a4c1938ad504aa21548c890f90a7e1a3c97988f911ee054c0b690f7102e09e41398177011215ec06787ca8af329ec2bc95098dfe2f922bcc47315aa09548ab8a0d0bfe42c442a919110ae1fdc87c85230a7e1a3cae089a3034a4bcc47c88f717be175411588170406055404486092a122e3c062827504fe18742bc861aa1ef11cc56a868f22ae28342ff95c1134606940a990f6ab9b09740df82aea16311cc56a90cd099a132c5c790b1175d11ce23980e5175d572e0e78e88ab9338cc7ae95c782023ad2178c2f1073511ce23995c597ce533e3798be488e7132c5f280d9299e19ec5e980e12b8e29ec33995c310aa57044d185d90a2a1b1c15b8ad5141a1a3c12a9097231a11ccae255c78db211bcae488012b8e533ea6787e910b2570aae3c8fb24ae006cae089a30cf62f4c53d85d9027619ccae3852b223e137c17391d52a91572684795c2ab8f57044d18bd3029e535aae2d5c310a6449406c847b17ca0d249238b5eab87200c56a55c1a4b62f923ddc60f0f7556fe90d847aa99f124c23d834909622d7a3b1c153299e1d8a3cac64f0c8e1e5484555bda1da56ee2ad92c10aa956e62ae856b229e521aadbc2b927cd56d62b090baa9b717bca6d55b387da037c23f50bb8d0e42ea2a1c5fd0a852e8e94b8ba2a8a31a0ca2855abab5625a2ad8cb19017a2b2aa28d451267556be30183b6ab5b14342888f86ab5702f45734aed95da02f459d55a7a8c2483a957c6832a724abc99d55a3a52e25a2ad0c4c5109e4a244ee559f898a4a22ac9c0d9068a123aac8c22d07921872abcc5f72285503e0d2822b281d55b6062873ea5fb157c3cc449189b6124286dc60521b54b0619a81990b314246015802926412cde31d85b7076d2cd6055809096671a0c9609538966344748484b278aca157c5fc4b1daa720f1c8624b1386660c5a584c1bb043d2bee34d86c292d32bec4b4925b16692beeac88b3116122c4cab68b1d0baa55e457d83c7166a512c59386fd0de62ccc59b86830ad613142fb92fd22c5564637f8b34ab1f51940da82ef26bd5486125952496132c2459a521381ea1062584d521166e563c59986832ada2c74abc8afb0692125437f8b310bee484c90783f91611563e37e8b348ff71fec3fc9125211e55ec32386deab0b50840735579a48e2cd2abac06501cd55ce1ea804caadb1c0459a556589821a348b145398cfe14e2909c5d30cfa12f41e384950db6215c42c87bf0e360dec27b82e7089a484aaaac13304bd551e19b92f8aa7f0134199833d0771548e18583b8aa431bcc59a551b87f2119422254f9896a03e2a75c4df076d535e09d8fb8a9070d4c1ec83928e9f1b1c40f83ed0e9d519e2f781b71016020c17d814522420e6a0e3c1bd038d4cf63fb933ca86315744c25365869220129a9c5d92a45437636790dca1b71b3c86d400d83160032921c4d324854cde2ee9336a6431a2ca9052db8bc253aa949c5d9252520de0969364902b12a407282ad0cb2205441b52c9a1ae013401683b8a57308ecac25279808e166228cc349092a0e0220ec561083a14628d3c5d9252604ec8d3525b896a476e2f6908ca35b15845fb514f8d3a535a891c6ed1db9427e15889c49353136c9264939825e05d2418c31126a5206e5bb856b16d520562db86d68f53051496d47998bea18623aecf6f020238fa38ec2bb27cd16b638e82068b5709648d6459f89a6453a2c8c51525724cea2bbc6a12ae915c62c884a78b6e423220ed30d2b0d08fe11f942c85bf0b7c17e4347a156449440a413f8cfe4d5a05ec831027e13841a380bd2af10dfe30183ba817b214c855837f068e02f441881a704b220d4ac843cb8c9646ea1bfc85321560d1c05e883113320dfc06f958e86ff02f441883471332215434482590d920dfc4d785150cde46341f6898b07960a044a543cb8cde1fd48c886890a3209cc35689b702a6448a1bfc0bd106221543fa837f222a15744c2894a86ff02f4418813f068e266442990ab224a568c4be43478d120d1c0d395ac86970f1c2e9861c868f20c405e83470d1215dc49e4347827e551c42990ab04b21a2442a919109fe0d2c36485150cde46341a387f5017a04fc418837f034e252c3378689050250c413986af0a3215740a9844f136e3a8c4c5434787d602f409f88310d120d1c1b284a706ae54fc0d38877079626f21a3c0bd10620d1cac989bc86971b3c05e88310d121a941a58357083a068c0d389af0a36179c85791e9222a17340cc83410c0a182c2cb441d86ae129c1fd953e86970d2c05e88310ae210741bf45718d1204fc42b87f7017a20c4ad6859f0b4e069c4de932112f90e1e2fb8618869720c434480bd0aba0d2c253835707f64454a9f81a7135d0d2e2ae80bd10621a241a58571092609143028853215609641fd841d053e54fc06c85b70b9618ec1c380f905920e84111441d8d9e10722b8c34b048a18142ae88590e36214c85580bd027e) (ReplayFast.packedGroup 6 0x33d48bb8ae9144633a428d851d0a42009c13880cf198605c40ba8219041605dc0c98c4119aa340c04c88a115124aa42b191f095d3288c6748ae90a3a148413e9371198605d410c820b21a2310466a8caf019231740838c7726c6308c0e7805126614dc65118ce904e245de0648c5c95d300bc0189534911f16cc4479109126d223e43e85bb0b8a16cc28e85210a3e344c44793af145208ec57481ea911f1714333909f2476223c156509f9686427c54e4d139446146c28e852121521bfc0a786fd0b1e45dc68982c72a092fc69b88c8c943b147450e8c0895d343449388220943b21f428e8a1d0cce42a491d86ff0dfa25a48bb8bf090fb2ba428e852103ea05d49d695db02ba33141638b43198632fc2e28667055a57bc0768c1d03a221f2af7c6670b8a0ab42d995dd81da07baaedcae90a3a2484a338968aa6b31741388cc2a75b147429081f502ea146c85486ff0dfa45dc2c78cd11a26057416389b92a6a300a574cae9275a576c8548bf0a75b0a4c28e852103ea05d40ae93ac97e3146c28e8bf113721e2c5484ae995d21bf438195f0a75b0afc6624ae98a3645dc37f95db182215845fe4a23abce0b0c6628a2315d2057428e95dd2bde45dc60186fd275957be28e8a2315d2057437f8c0895d3577428d851d15c22ba42b0855f15e61c0c5774a23abba16ec16685c52bce0b0c10f851b0a3a288c50e8a170e061584af755dd8586577468955f3819231baaf8d3ad181d288e28d851d143a288c2af8a16abdf301c579815d144d57b604e9196abd357a464d5177a2ee146c28e8201235a300a95bd2b7065a0cac69452b7a56e34f2af5c321063e34f21c4c51b0a3e0e22af4cc8d0a82329aaf3c51d0a424d52af2c1d103a632aaaf1c37710954eb628d851d275957862928cb6abbf4e1465354678b8a199ca3355dd8d7e4b5aaedc51d18111e2e949878b052d57661a0819d141945ce28d852122e5575e65a8c1b06e632c2aeacc2506ea345aae9cc91039a3252a0ac51b0a3a067ca0a55d1984633dc1b98cfaa82b0cec2ca488f911e5052ae7cc191922073c645487d90fa5052ae2c1ef029530d66288c35020231c2ae1cc8b1926099464a55c186822832a82c5b30b8a07aca828ce6ab4301240238a0caaff32bc66a81cf184555b66708cb9039e30b2a8fccd3195a073c61055098306061c655550599e632f46818265039a2532a67c65d0caa18cc3615473830e028c11c546f871a0bf221ec51d0a3e10f418b5467a82a0ab29c2d385191550de07980e900dd4e869d08c94a7e712545e653ada8e62ff29c8ccbd04ca340a954c51b0a3a4aa29c7c01f268b060c8cb43858b8616cc1c2532186820e728d2c5210a3e4692954ca890abe2a42936c13b1979497e0c9912ca497146c28e923f8092011c2c951778a3a45da8d2d35f147145e625d8bbca2ef45dc2b5855f180d45de28d851d28de2fea8b9c195029545c69c78d42a2df329c9d68c90a26f32e42928d18a2234e4466850f784aa09ca858c33d22ed3ca65319111264130367948f47039e35f2605c5e90b0250e25ffc4bf08f52fce1eb83b894f70d7453d4beb8c1a0d4c1e04be78c0600cc016835322e12f6e3428bea9787181c34e94c0973f0ccc19e83b69673180c1ae86cf0c76504c1dd45838b065312590c02f0066112a108c21110812bae36f90ad21152a4e1a6847e86f30de41b78804943f00cc9f949bb8156248eab582d2909f0d4c1779548840f12fc2628bca8403081c59c89a31786248c1009173245508061038b3913462f0c49180e50401081e4d18bc3040e1cfe25290b4840f302c10388532156268c5e184a307f64ce42db85ed091e26ec06c81a7053e09645754207840e30345ed8b9f0982213a103c20701b22f9a103c9a31786136c103454784b255b2103ca93143e183439f8aeb13462f0c1ae81ab220e1e4487c86e1247e2ffc93685fd02ba081c2a380872a091cfe5cf8bdb0e7e1ff4575473f97b62e7c2618a93143e06ac1638aeb0196096492580c516421cfc0fd8ea497cf2f9c4d187d717852f9e4d184db17852a4e30789a317862f6c26d8aeb05764d145cf87fd89861ff24d1cc0b096a302c33d8bf31346496c4dd49a397ce2f6c60684bd13462ce4549884f909e2baa549c9a316722a4c84ac8550eee095c158867316eb04ec13749a397ce3034605867b17e617648588a1f0bfe069433e8c0b0cf62fcc28a8bdb17ce303425e86c7096e2dd41a49095134542c660581bd0cf62fcc0e28a9302760adc605867b17b6495c852814f0cb23edc25b849516e92f9e3798c0a97cb12cca334bdf8cc219a48bc4bdb98161c042394bd3807e1c943db873b286e0c122d5c5fd0b552ebe0cd8250971f17b40db92a90dad2d7e048920324bd2c8606281f50356096413c877d232242ac42a88352b422f0c3dd8c0c94f718341e049a390062baa47dc4c707da55fc1a3829f10a6169c36d48f9a26e444441947cb86620c5a3ddc4a507f626a2239cbe514f61eec3e58baf095211cc59082971022216c47d87cb11f22eba3e5cbe5299e2f9c2398b210d92491c37f8b5f17be0d242fb925b096a268c33d81a717a62e3c42b87ca971f1454a8f4ad58f1e49fa1c2c07d07350df61c2859d06f9283628e851b0b2923ee3798be691f3570c26690b5171d23de8ce92928f97440c3478ad48f77))))) (q (q (q (ReplayFast.packedGroup 6 0x21f41158a010592087a03bc0590e6a01dc61b44718d7e50521c4c51b0a3a344a03bc51b0a3e01dc19d82fd005a170c2d98521082a0e2493883988713147c28d80770822327c19d82fd06ca14746308633074a434c6628c190b26326c6498c91184205dc015831f01ae318a03bc02d0fb60cdc05783892892104464f851d074a0e2495495e918f6322c653865d0a36195464986c30d5201dc5f6813b15190e2663085c50b6631ec0f695cf194e14741d283370712328405785c30cca10449b8807718e2123c64990e12bd2264c2388c568fb731ec01685bb0b8a16cc28e85210822327c3ed916f0c7631f4407805d2b9e07b44d993550a3616cc28f95e9065e10541ac82fc8fb7327401685210a3e1f6c050927118311f6e63d92a9191a00a42088c9f194e32741958c8b030a007c66391690fb60b346498415285613bc6504cc78822327c06b82cd192531f66498ca70cba195422686a90d8631f263dc4152716324c6538c7b0cba146c290865508224dc464f86c30d5231f40f080f898fb16ec2d9916f0c76080263dd38b18c2306463d81c522e632440e88c9498f7324c208807698c7027c42540778a36147c19b82fd06ca318460c83891942327c9b88c7100a601dc398918b2856138c62bc3a91945308628d8521038a15ecae74739867605ba396c51d271a2a020b7c5c30a3616cc28f82fd096605ba21fc51d005a00c46228c4f1876150448e416f81e60e6202cc73500b205bc64d843f0746328c0868cf6887f146c28f832f05fa00cc3969363087e31c2396c5c30b6610541cc416f8e6a05bc39680870e72318c01794368e73041c0748c7c8e5b318404380e90c6f00cc037416f8e6a021c04540598e6a331c02c8d04811703cc07a8c7a80b3016404585c305fe16ec874408b811605bc31b82cb0582335a31bccd3058a33aa0b7c4112bd618dc28d851f066e0bf41b293f50e5a1cdc96581f5230a1cc404a801d004a14840b79183225a05348d187211a32033c633416f810e010ca1b408b8c6e146c28f833705fa0d949fa872d0e6e4b2c0fa8731230a025400e8025010e147429081fb011644440b7819102ee33cc68c84111a79022e19081890e423184074808b18c210440378031199a034462b463781d2318460b8637020e305231bc087011700bc037405985fe0cec02c8095013230846308cc5183d016628d851f06760bf41b282ff0c6e1cc439d93f5184231846628c1f183a022c02c8738983b07d40fd925f183930860438d148c6f0bfc043863700a2016468a8c610e7303a460b4637810e0bfc31b851b0a3e0cec17e8365004a022c39c918500ea345463086330a360cec28e8593240205dc0cc8c211836007c68c8411185534562dd85c3077518de0fa925f0c6e332c0fd8d0799ba0b14683463783ea497c19d8c61198a18dc00e8c1d03f6307a662c51b0a3a345231bc63703ea497c0128cbf198a0b0466081871a3210446664637804a07ec68b863719ae346c1608cd29a3705f468c841119bd346618f942e9a2f146c19d851d23320b2466b4d058a36147428f8c9d066e318417e8c1906ca0074028809500ea1cc43968737011607d4682925f191a07ec6488d158c6e4662682cca71a0a104464f4d058642009485b8c932716322c0c2943f19ef03246294cc785fe021c2dd85c323ed326669b842318d131ee2e1851b0b66147c1cc82fd008a50da21fc0870b76170c28e9085077a10fc4474c618a36147c19b946e883f3494630841f0842318a630cd21084a319a621c02f26c5309635e858e8e6b341462185011a0a310c28687350f93170c2dd83bc8e6b1cd4630802d276a31ec07d8cf719311cd668d8d17005a34146638d1918861384407804f00ba3094aea80a100ea1cd43e493d71a2a3476199843c9a3734142868c429a0b331caf74cf78246310a66ccb5501be2c02663c0f5193203bc63d8c4301fe13f468d4c438192310caf84cb18cba19940178033088d310e6218031198e010c0228d05196210e463095db26ea34542d9851d0caa1b5c48e84650a82283468e4c439a0a32c421c8c612bb634642d98655101e0e146218c9901e650dc61293af19ee1b5c1d48cd92baa25f2621cd05196210e46218c6097b32f642394d0581963184aed8d05147203a4a9a4d059962137c3768d04abe33184aed95ef8cca195420c55db81ea54d66218c98aa0b18e497153ad867a11b2621c0fb020231ec9b88c4297b3146c28e8bd88eb3033c138815f05161d643c453918c66163a658d3910b66195436b85c3272254146128d1b1a324eb463d84710cca122428d85212a6a053c6588cf703a62662a9ad3af2a0b346c9c88d19275a31ec23885c30cca12242d9865501e6326436b84e717614eb69b88c431a3603a40828c98a723346c07780f518f603fc64c5371805a4ed23e5c51d0a3e1f2a66cc1d303a232c48b98cd8a553063c106912ca4db014c04f8072a2ef175c40450d1841e480a689c19d0c6a164a0afc17d04e2057a685c227143a088a674d39119e5330e04b80a31879325e28e851b0b1e080460289c1164e49b25f8c5610abe0802447c88f01f603f46194ae9805a00c4113420b8416344c57a4a239a16325a50ec51d0a42063c0b848a197e2324a43ec87d197d223e6298107186d21f61388c588ac71474290819302e1082e43e8a1d111e) (ReplayFast.packedGroup 6 0x2641688c1e82c730549b88c1702120ea46174039813a00e404b8c13005a4ed401c809d012e304c9cd8c17075203fc6174039807205bc01dc02d00ba203a01cc059012e083c21e8c4505ae2a2c6108c4f0a42146c0f08c390a4a00ec0498039005e058c19e804d05d6063c3d28c3b0f5e4f2a0b1c20f0a422a2c28d81e1012e30e421e8039005e31146108c4f0076024c0b183dd18761d460c7804c87bb016416b852527824f2a0b1c20f0a422a2c28d81e1012e30e421e80391886311402c8c21189e14942e286670a3a0f741ef81632bce30ec62082ad279615043d889690ea24eec158943c82c7025c1078c4915163084627865d0caa1b0c5ec84f101ee312a01cc097188a01645458c21189e149432e86650a3630cc01c833d07ba3124223842302362e2a01cc097151630846278097186601642928a8b0072024c28d851d143a30ec9e585410f6a240c3ad944902c630fa21ec097041e0cc41d180f700b20b9c3328655184a10f420c4c25989a040c619420f841e00b49b149b38d1e096447d420f951601741d4820f012603fc4d98c78841f2a2c049820e98430cfc662420f8122083c6874a8b81462a2c66180a519ba308408183a919c9308662c8c43075231d407f8ce48ed305dc0c481850ed12a3628d851d1519307628d851d27212a363198c248e6b028c08e40598e6a104402c49b3841e0242479c51b0a424e4c0f091a28ed3171428d85b30a4257146554637815a4342238d3f90e41107eaf389b280b31cd420a805887a706240c08187197a4e2c67943d1833e1da21ccc18b030a33b49c58cb48117108c22b407786520f3c8be845680b3016439a851b0a3a147c045833b05fa0d949bd839918c203b404088f300ee28342c990d7005e00b401180310d4a184c43e816f07a634a465b8d21199a0c7400f83d087a70f4c63f80fb18c90e66045851f0e6a146c9bd833b05fa01642e185b3073218dc6628a8b08e2337c6708cab01aa13c42b1841f150305e465f441f8676331466f851d0ac6032465f937f18b200a4842841f19b511c6064873501160cec28d851f05fa4dec2d985c307322a342388059198a2a2c31b83650a3a4dfc43e90851502319c65b81cf00f21ccc3b98c1d19de51cc1198613020203ec0fa924b1892480c6404c1d8a3a434a546ccc50a3614740bb9509030205ec2c98cad29ea32a2540d3831502073c65c8c55196613c420f4a81a706212c03c831f230a348c3a484f1023911c602c808b0e6a0cec2d9851b0a3e0bf42e18399185630b42788470883f0c7c20f44718e6a0cec6628c1f26f6306c0c0805901aa2a2c31b84711826307461181cd0ddf0474a11823288e3016406a87350676331454583a5184e00ac18f91968117032439a808b066e146c28f82fd18c2171429084710dde4b1c0a746ef80b2025c28e873526fe4214540887d2706318431b86ef186230ac6168c15184e306c2788423030a1c9a377c73518c218dc02c80970a36147c19b82fd06ca147429093f50e621c940bb8171234511c628e873501164dfc8428c6100b2146c29086ef26e211c4396d3af029d1bbe02c873518c214749bf908515021bbc28d872d08e246e4037472d80b2027400e851d0e6a0cdc9bf90852706146c28f82fd06ca3184290802d015e006c026804f02ee1cb2377cc13182a4dc43774a8b8146027460f472d90fa1cb2540d5eb1a420cb4693487d81aa0334633472d8e42461403a8c150ddf03ec60b44718c6e4e0c6278c49189630e46098c33188a0cb406a84f1030a027420fc4230e4d022e02c873526fa4adc47987db011605bc540841f189230e443e86ee883f016439a808b0b76170c20f80d5019a319c017872c883f2a0402c873511e61f6c045816f083e4adc2388a8b030a06241668caa95171cd447987db1516009402c937d232d2a2e00f863701da31ca540c0590116313c08095f28e5b1cb403b46ef81aa007c37749b3805600a466449939932348a20fc73511e61f6c045841e91e7012c02180768fb7146c290814c883f01640b787db256e4df439a841f189e30fc61c818b003e465c43ec02b0046311419780768fb7035439cc0d319dd107e02c87350b76170c28d85b30a3e11c420f80ed07320bf4396c32f07751bbe0c291968c6f007c00e8c1a88e303f402c444182ee44b48d1441f82020324628416f814a4ec2045d37100b2045c016851f0a42006c02e80f880ef146c2d9851f05fa0d6440740598e6a01dc0458059083e0b3c220832f074a05ba220c41101e64ebc2d986550dae19742dd851b0a3a1484361814f05a2048c164844119d211c419b863b0e1218dca4395b9295518de28d8c9717f111c616481230b66195436b80f30cba16ec28d851f05fa05bc1d4847088830b44091865d0822195436185b30dae03cc2dd851b0a3e110419b83a905fa11c637794ef0e11110632e86550d8616ec2d992b70c760e2469e8d4319e6340c6938d3519ce30c406b81870056029c21fc1d106ea212a20fc0f500ed0e2628e8a810e5a2fc42b58a8a80b3022c03b805901ea16cc32a80e901e61b5ca1b8637087d022e03b87350712022ca1b863311e50e2639a80770e7201dc39a833b0712146c28f82fd08e219742dd86650b8a16cc28e8c610c660e942c9858f0752064c0cc86bd088207b4065841f248e262ca8f8ba11586)) (q (ReplayFast.packedGroup 6 0x316463383b90002137c1ae943527c203640728299211a22ea14cd08d111a4ff44564001a16a00b40198c590002423447341578cea1b5a000c1570002319c016803318b20ee425c88690dc61fa442c8a631006567c14c86110c12220a14cc29911491b8e633800102ae21fc016803318b20ee425c888508f60d2437148858da200b40198c59008200bc06c88851de6455c90482c905552216016802f01f6220607e8de290ff00b40198c59077212e4434887f069222043fd8c55078e22ec37f88b29103037c945911890ff22bc06f94fd2516498461e4869892a1b8e84688d282af000463388bf02ae23d437f88fc82af00b401983b90972055c3089435006a172c16391d085331a84a604157a16a2374008801310fe055c478860929c1055e2e985f706921b1428b86e310ae201447e81a523b621a2000c35323c60a64019802d077618242f98c5907260b9ca1a8be7216a319c1dc84b907f2313420d800102ae221c4408595aa7246dc943415787f2313402280430b2a4a2442b919d02ae240c943891882af4a2442b87f70dc246741fc8c4d005a1a2c4428157121922162e8855f2226186c0fd8e5682af4a1ca9e88a2800301140218595006600c4016802f11c222145718907134615848378e5720f23f6c77192bd063a026c0ae8157019e000214cc033005a0d4c1dd860918b20e4c173943517ce319c1dc84b9053223d443f88f10dc6215c8ce8041008601141fc91e3189a45fc9438472853300cc0168353077618245f38c6718e6247434583f923c631344878929053224ba639c02d006631648464c67926e3196016803318b24422631c033005e1a6c2328c6187f2111a62cc5b10b6e0eea107c17b23ea083a62bc6530cae111a62ac02d005e3b5c726810109f131466be8f8506e63de2626c033005e119434d84469893035406986ae988b357c1ba8ec8988713bc7c34c3f876a55ba61ec6470c9e4a3436f471183a249b20b0c0290e220582238c01d08e118c631885f09877174456f4c398646008405280d30e4130de00e80950e2530ce02480470b2d30ae19e9504984f02749f44c2586460cac8304c218d0e113c99d4c178fea46443448281130a09cc2ae9552907f019441f4b9583f63f52545c3c7103e12ec3f087f92b051f2e12a82810f95287606680d31bad24160de821e919707a40f7812b0299228616190d890e300841b98323241921ae2d885c103e121860628e99059a3aa22d5c1ab0b551f2e339926a8f6b1a1c3a7475f86ea3fda2c1c6010b051d6e12a843c8ea7215c3fb83868c5717dc30d4269850209541344629a5264c344c2454f8c8e458a2a6c4bd2a7114be1bb8dc4887b14548c7442583a23e721eec10b020e3a12175ce0f0212374216fc4b307290b2e77792a51cf5085606f936108f1078e8df8f92806f4a4c158875e806b00c401685cb0b7e089a003c029004a3b547498de5006a078c1658d6707ba00dc2f085e721da0bac7458ee503b63a940e7887110d6001c2928ed907163b320edc0ad2a3900de01a8ed5006e17740ed82151db200a474983dd006a00dc2ee90ed1d160b2c6b3837310c223040e785251d4a18ac772421580523a4c1ee8035006e17748768e8b0596359c76a83310c6218a416f8ea51dca3b340e7852510d500de0128de51daa00dc10a8ee5000e109210ac21507ba0b2c6b381e3006a00946f280291d26064c296852f1d9a3a2c1b98861039e3a940568250884b08541ee82cb1ace00d443888cb06e63b3429a8e8b03a63aea10ac3dd0596359c0148e931daa43b41758e8b1dca001c48288cb0a4a085416f8ecc87bb0b2c6b3803500523a4c76a85ef0bc617a41758ee507ba0cc410a8ed9000e232a1eec0350bd217bc0128de51daa0b7c76680371daa00a474980350bc617a41758ee50bde0b2c6b3800706e6232a175c193066a15342c942cb804a37940f193a8842b0cc41978ed906e63b320f1c0251bca00a474982191d89076e766813d865e0b7a01bc3a51db100d60128de5006a02340128de5006a02bc76c80a91ace02b4752804700523a4c76a816d02e64c74097854f0a9a3a2c0f68ee50c76073c0038870806b00946f28ed518da31ac01a83b31081001e00386171d4900d60128de500523a4c76a8c6d18d6085496740078c2600946f280291d263b546368c6b015a063c1068251000e4b3c87580291d2600946f280ad041a31ac6368ed5000e153c42040078c2600a474980251bca08340c780ad04a2001c1668eb0800f07946b380251bca07140028035006e1d4c76a800718da31ac0e281e3259e076c09e41e3838a078c09ecebb1d16099409e420f83f608ca0f0c407082619aa0b1c5b30caa1b5a049c039012603cc0768c710076223a049c03900b20b9c332865502c6027c04981e1242632420f0c1e101264dfc3e5803900b20b9c28d851d1842083c50e82cb18a6327c65395e91936108c5ca938b2709083e0f08c2101264dfc3e58039143a083c168865d0caa1b0c649851d193e329caf486a915c9083e50e82d1114107860f081628127058c04981e1814200e464e809f1a0d024e02c809302c6027c04a8c3d074a336c62c83a919ca10949e18377081a3382049c09300b20b9c2e185b30c724f14259839a82df016417395ee82c7058c61480a7183e00e41688c1882c700e460c81631826) (ReplayFast.packedGroup 6 0x260652f898e897712ec25e84c1130112ee4cd84bb13192af6347868b0d1a2af22d5c22b0b55117e194845e99b71bdc26f4b8195b22e045c984c91765335e1a98609077533362af8b5a99930bfc89741938062064c0264cbda18a55e2603c12d029d2bbe0d3955894d330f45774a5f898e260a52eca5f097a130452e4a5f94d2131c52f4c0394fe29cc25d8a669703132c5c04ba39b62109621281cd03a6367a212c4251b211d3e34a874e9713074c58ec52510d90946024804b04a12bce34d951a95df3eac0e78daa95d3073c6d64ad9898a130c25f8b88959b16e42d88ae89573008400f801d1b0d2a6e09481510482087a4f0c68f04e526c67ba85251ed526be00c825e935b39b40808df88afb1494193857c93570d2424a847a933b01c48d04991922a1fa4abd49778952259e1ae93e092af1314abc486d93c226c44368957135e1c0437f86fd133a26ac4d685f7017a259caa68991097a326c54d885710a61efc892924712ee0d242e983c723762c741bd83eb089a0b9c25a867d0831167e230859e953712544d7924712ed28f612c89db01be0d1c3be4a27869211fa4f0c6f3135d2586335841905ce0162498c153226920262af929281132024379808914792026380880892470c441dd480981121bcc9238a5b096a248c1a486ff0dfa0224379867b14fe2a6c5448a97092a0f1c4d184bf0d1219bc2eb856b0cfa202453382e707f21064226933b24a613da491c089102a1bcc53940898bca02223b2caef15720f1c56c46d385021a2435746298ba60f1c310447d8bf244a2044c6fd24b602220ebc9230109022625a86f3011226c437989c303ae491c4bf41d78ce61bcc37f89bf0ad6174440a899b06921c0433e89a7134612541e3898d101225841fc82e7261e1064422844d0e3612fc27b40898de602245fd92470e021bcc5b681d701b220545de83490ce21bfc5fb85d517ae12541e3847d142e48ec57086590cd20a043448629092a0d2423d87e70fca1efc3fa837b2b361aba314c4bf17ad11f62ea86c7034a17e4115861d104a449423e909283af1bfc3798bf7102a2ef48ab90bf142e2b8411582810e020b0c1638bd7092a3f7a044c0890c52423437981d70e0211cc37f82010d8e20542f586d316fa2bcc1a48495078e09543b290a705ce32f410387e50fc21fe427b844d08320fac1fc843d0d2a2e9a3b2c495069220043f08cbc8c53022406c81d70eca1bfc37989310c522bba498c6ff0de61c0433985150aba2fc46018aef04aa1a248468be30bd62de43a78ba28ecb15ac949919d10861fb441388010fc21764379820b0e024c3c56c8203157217ac1a981c713c1080e1a4849517fd075e37f88150de62f1c5e5856b25264674421930f15990226979814f25e6455c2ec813b0ce6145437f88150de633245e582011262289c57992bb034a17e411587ff04aa301ca858ba707da1a5406284c915261cac3b2877d0f9e46743b088b1102e080c13a842f0a52075c9fa817f011209fc96e8730999342fc8ab813b0dfe332424e828105860b2479180f92752384a664d1570bb21bcc2b592930fda46744138843130a278646289e0902b4ce42dc8814998f4be41db4cc58bea2a423ccc5d3078e1e62661c4bf237508f6046823d2ae132fe12b843c8aff15fca934cbd81b2081c23d4a198bf617dc50c408b81a20c7c0454c9b8d0612f436d4c99855a4bcc3338986992f0d242fb91b12b4e215a640c5a50b4254ca63ed3e7019511e6265847898f312f448a86df22861fa494e491f8bd250e248ac4bd10b21b7c25e88592af22454347849c922b1c0c37f84bd10b24a8448a8af0923729144b592931651245625e929e80c301840424911867e0fa247fd08507752316115947891631b1c9b248918106528c91c4863803e00744628d8310c622c4158889091db36f46c985411b99237e2ea8c7886fb0074010837c918b007400f8d891b1a108c6ac47bd899a031491387bc912b55f4a1a480784aa498a3dec4cd21990e0e48d83830de6247a1bec3c706f90e0e48d838311be1bfc4888021289623fc37e8915250e53dc40043838706246c92388c5092a1c04476438392360e0c92388c48ef3201c8534383912a246c00e8021069231f41c187bd0fda1de4295c01f004219cc2954c7d9236174c37f89108ef3179447f426f84de1de40ec4c7b894a48aa63cc01d003e557a3afcc790ebe40041b98ff88ebf0ddc3af4c799b3a36641b88d9698e70dcc6b24c6782f6061c7e74c5583a24412626c1d1039a352a61ec1d1039a362a613c6cd2a252a4e28a867304aa20ba40ec33d103901de2118076937702b44dd4a8b8bb2566253dc02b1a311d660be875891f71a3447d47fb897a1fea47ac5c911e9268e24a8a8a838f1b440e34037834e00da3cac5ff0f291bc626486f0910f0ac4443487f8cde21fa0edc20d03b50fce1f98a9288031004aa4484f8802213a486c4db14f515e615d85788f1b0aec3c64007804e001a483c5e1251d23de0dd946c91eb16e490448e18ce2514a46ec5f523651c5e3498716917f02749ee48af8ce6469a451c66f2659221e3399386910b19bc98a48838d06516a43fc68328b9000e068800290e30cfc9e8486980424d023c6c1b30f1900161b980090e6201d4002800b10e11b8e1b98c268ceb23dc42b42998bd6438a000c02d0066))) (q (q (ReplayFast.packedGroup 6 0xccc8e9406386a60eea01bc03700c61bec37b856f89ba159e23682f780960a4201bc0ed006d083618e8c24841315b42b9856717d905062b7818303163f1a01bc0630dda0b4c03186ed0df61bdc7ad80630de6104437b80f70826101c61993a90d9a1b9401d866b005a02cc11486ed0df61134309823b22ae0824120820d23be4b1450f8fdb245a39c4a5482f7258a0d9461f85cf006e05043a8c3cd19ca2b7a1e6d00f1d7e09c47e9414182822b7c4d8875082830f340a089b189e634620a0c9b1028203047ba8f6b186e3c9201bc473179e2f5401b8685291a4c9c99d4037933e29dc01b89689a333c3c07d8ec29867018c37682ca80c703b437d86f700c60b0c590c29100963f42031c6fb0de6104437b86cd0c2603dc209840700c60b4c69586eb0dce0ae483f8c33016a4f149d6807d1642203c00d8d19071d30ce8de86cd05d630cc7344d319a5a139c6984c339c5e0f747bc8df501a6061c30b8dfb06824894619807f0326368c79684ed09e63c72619c613077a15dc2db85c318660182031c6fb0dee0b1c0318f5b237a00b49d393a923be0d4c5cf4f5ba7ce4eb24d8c6130b1e26c47058f5a80c702cc37d8c2b00c6091c11d8a1f27520ee2755c0cd01a63aaa7e0c1831f8141fe28f94b680c74b14a4e806324913b66128846c9bf737b46fd4e699cd203ec07f8ed8a0c33d1c30b8f929ccf04a409f90f29b47009c6d14df59bea04047334dcf820a373a822c131003540962cb858f0332535278bc0a50656465a734cf17020639a2796c021014a3cb2738c0271ce1397e72f80ff1d49407e07d81031e21407675880ff1cc11bbe05186eea0371b3415c86e7235d3fe69ed866a9caf0c9c2928ff91cad3e9e004901b001538360c48181030e3e8c7d34005a1de184c00280cf1d1a3d4c9e280af1c5e1bb47a74005804e184c002800b203a4f140578fc9081a383280ec40d1f09002e01087250e620ddc9ea800b24193f26028801d0e4a1cdc398822b00e53d066b78f411cea439c7e48f42a0371cc49764f9f9f463e7a806cc07029e3e96290866a9f4705dc9ac8de49f3f060c0c58f9e9e5b0c8c8cb4e91839a21b2746cf3b0c2e3d6a6d2ceab201a408480b8fa31b4a407401380cd03a60c9c0c2809d2bc539f667b80e6986f007c292832726dd1cde39b8c369ce300ac0148e909b4700a40128dd2999b0f0c1ca901b1b4640641ba84f3199a2d622b7cfa5030a409209cc4f306e229445ac856f02723e9a0a0c3c321ce3a0c743901f028126c60c1818b1e591eae9d181952a2e4fb23a8c9b11e490bb60188750828339c47398e7d024a14941b881410f560bb270cc18303163a340808e18a03f39c473b82651cf134ae69593a8a0033bfc0838e989ff348443984ff7867604f41ce4fdf837606cc0a4428d83160a327edc3410d7a3b243844fd1a7ce11b25e7cbcf08e53f3e00a80e69873040461c8ea89f9b4f640734fc9819e0012705c5750ade15a45f64d99a7b202126c1c17d1e5d1cde39b92ca82bf04940af42cb8596360a6a4cd49013a02946cc4d499ade02847a1461f8c3e37fc04a8d6e812f025c70580a101363522705cd79012a382a04bc09d014a025c6a84e278202040c7134f9d805a02a40264f7987ba1ca25e7c565179d35366a694e32009353627a84f1200118866ff8e75021a3d2230fc09d012e3532090c1210099166e310859b0c3d2cc62fb8387157a2cc2791c5d510f53bd6a7883e89dab023405d4ec98b2e2f0c0264ebd80660cbc0264e8b9d1613cc27a907e9d1741e427890749cb7028c0538f88936b15ac2af89b49caf073c03c4e138202394a6efc0251bbd2c760e78b1c9bef026404f8d489bdb04140808ee49a8304046b34d3382023b1a146c32d051934be05a83e89a570b4c15d87089a1b1784a414d098bd219dc29b4c879a12321c27584ed1a1a10346954c879a1234cc27a84f31a7610346a04c0381f6321a52eca5d180534266848ca50d9e1b3436584c5097e2f32686c4ed09ce34ba684c2c91a12344427280f51a1934261648d089bd31b3436784de872f16cc2e18396994732842728ca29bcb37946f4818902f63f426f4cde51f9205fc7f14de582fa062c0c38fcc987300946ae8ebd1d8e3afc028818b27d6461461c4dd1871e02126e6c0d3271d37167f0901f0c2e409a3dec68d0f7936c622786f09b5b55345a94d97901229526c9c6a1088d326e25e927d19353646140815d13c1362e142827501a21aba0e3c2b7038e495c88f4d898ad61e2a6c3ce031dda041c73c4d839cca3bbc0808df285970b2c07e80fb1bb50f7617583dd01f603fc6f242eb9b060f741754d839bd2396c0868ef49abf0c8c002447d835611f26acc33707d1352e172801a9a7b2a4c42949b381be26ca69bc1b31a4b146c2f485cc9a4303840e082ab059203e2412d267227d0f2e36383c70692187441291250796424a68dc02d21613466099866a9a2f0cdc9714d1382560522687c6590cd210622dec5bd0b8e0eea111c06500d6088a683c033066a4f92682c60b28ed202624e828104010f7607e83dc8e5337b477481011cbd1a4628a82570d921a44394880899ef005412f4171826205c24c1c955018a260a677c0bf1de603ec0808df699d73ddc1bb8d7893031b6425d898099cb41447d985252089337e02583e894bf3ecc6da81cf1fdd) (ReplayFast.packedGroup 6 0x33bc4408ef2972b2e547f84e3d81f63b8271cc019162538c61a991e29bdb073c7934d199bda346270cc1bb26bd017e02f80849bf70e4c07b83969beb009c7694ddf9fda3cf40818e96872716cc2e183929b5716cc2e1839a854f44841538ab89a1717146854da59d0e3e540848ef69aa341dc0818ed69a97009c6ef4d4999de39aa220cc270882348253bca7720f134ae19390169a43397c08180fb1e0130ce6198e0d1f2e06147f14cd5a0c23e12666c04b08d92e565ca8e4083e34dd468a418f86a6518a0b8c18f02e107962d985c503e107760ee81e50b99328e2d985c503dd1c662db8718987316c4a944b658ad615945b24befa5d2183caa04b9f8256053a26cc5d10cde4cbc99d4005800a0b3c26c800505924f9a50ec67f25dd136637b84d8917f183c1104751a23e0eea26cc4d9000a144450e8bef08da143c022804b06660ce491182d105921bcc3a880f50826101c07980e9117e183c66a860f173e0e5430981510be230e46908ca31fde3334534894a9a43203c36686e5075e30fc3358133157133367f78a6913820924140902099472b7c6518f191db6042483d4c399a9233341248c3919d30a0480a4ccd95ae0f1c55b4b9f802a019c9b648bf800a1444112846d008a012c199833905921d4407a8413080e03a428780f3072a22fc37982d109b228743668091002a01a467b860d02922e7ca2086e50cd601646128ce9199a34d465a8b89185133a66a4861719d13356a2081291fbe087a3a8c0050a22089437982c908da488c19c83330096011428784d9143a2fbc36680f50826101c07980e9286e0e54306953f07763164372911f23ce19ac09881510ea235246958c390502092466a48bf9a42495c15585cb1571136637b80050a222874208813f01e6101c20986cd044a11b41688045009607a473388bf09b215e400a86e5012254fa6a4ca59078e29f2695cab7078e50320f3c49514e1077e0f381de99ab38c475981071e0d33366d5903b1f5640cc81c8fe7013e352261cc473078e2dea5f7c005164f0b2463e4b21826a2ae600d914105c929de193832120bd287635e9224917f4fbc9f647ab8d7a15da002c0c9000915be8ca82d287ef17541fb4249964e52145f740378ce64c22002c6f7000a29dc00286f70d9a184c01b85010dda1b9437484110826101c4d8856f05a64e8c0ca87ab0cd63f6c124922c8adf496c094900d0ab615ba01bc03705a600dc66a84130822001430986f725d215dc0ca93ed002a495c3dd80e68f5b012c0a845778682459a2b7d1e50682409201bc005006e104c20386e70d9a15bc80682b9275e3fe22b7c6e70d9a146c33582b927b513669f692d31f490e267ae8f251ae62e247b54139832205c2002c6f7000a0e24280856e812f15dc26c400587121bb428086f71eb60e2437280370dee104c2038411081a03e404b80051bea137428089b10c262c848a786ed08da011418c81390f76352a09cc39515721eb470581391f82369209cc1411c3204e466647ad943a34ac755803f0e4a1eb461c87311c9a391c45f8d50943b37ec61c8a1c9bf737ec6ef9197187213cc6f14dfb804e465c61c84f31c8101b60808e3c800b00dc1c484070822103407c86f70a0226c41ca86e90dda184c6fa8b21000a1eec26e846d008a352c1dd8c591a2a528c03681c71db1352e0329575075e495c6a54df58dee0e2428084111bea510204bc6cd1352024c04b866b005a01941d8957504ba0ebc6a54ddf8056377a6fac4dd2449368e77f80fb1d3136061d882ca9a5700ac0138ece96430d044d8922087131bdc1c48d2b0df62c826a4c3771cad34ae16183898df60e22672c2e700b20b84914417382ee05cc6f2486b90d63aaa619ce0d1f3d21ae06680d31d2a185c75945778146352226ccd49014e027c6bc4389881a1bdc1c48f5b0de61362002d0e70aee30cc30b8f771af239fc04f800489b30e2416986f709b20e2466a803710d5328e2af856b15c921ae4358ca30492091c11d9203143e0ee2651c411072a101c30992e90b1e17c461c8ca320a22f3c6988ce5005a0194a1487bb038e039a672ce4d09ce393a651c61325d2163c6518bcf19ca50a468cce590206379a672c6cd0c1e48f48a6865d284226a40734ca389e613b482c486b8c264ba42c78f75194621aca518249048e08ec50f92030781328e20883950c2617c46518f611eee35e45c48f2699474ba45e786cd0c26328c30687bb24a24f9ca1086611db253640734cd5881a00dc07c4c33a1de35247a08f3a984f309c07d80ff1dc9309e73781031e3d1bae0848e7e8aef439c7a58f7d1b023a1c72d80048883185c734438989b200dc37b8613080e103407c83890b1e15dc9124389880e104c1c4851d29524354098901a8713104455c86cd0c260ae437384070826103416381e905761bac9d693c9216a0e9473e80e70cd6005402c8093088205d46d18c271c5e034c6198cd507120824132872118361e9c65c4cd59bda313a619ce3918b9309eaef95cf10d9309602c81e9183e33546738b8919551bae15d82b90dd63094024833324060ee2612c46d216a039c03680650779136637d86f709b2104433f94410a7a48942d8924e89b31bec33f80370dee1044a20853d068216dc15c846d0cfe146c1fc8c2719ee103407c84d901cd2fb680181031d3d29de0cb82909363)) (q (ReplayFast.packedGroup 6 0x504479e8f631c0635c47a68f311ed20cb400e80d7041d0a6e329866d0aa6471c8e291c10db6125c42a88530fea42ac14d87a086f347b41bc87030dfe3e0c7f181a3036a03649af87950f3e3e0c0da935f0f2a03640d186cf06ba515c30184b90496178c0e286ff0c2614c49178a5701da032c4108d9d21e60534a199567008e05dc31d91c5238221041e186db10a64aac855900f0f361dc411c8e248a6306d40dc85308f432c3c4b495b5167d0de638186ff1fc603647c181a3036a4d7c3ca83790f3f2a746088ba916862ff412b8673089e0a7c3c787f50da62bd23cac67f05e648ba1bccf83036a4d7c24380e306f214c620b860304962ae407683a3104214c4a164497965a28543ca8a8686f33e0c0da81a30d9e121ca2b860301b212e412585e3038a1bfc309846f245e295c0768821286643cc0a68557167205dc1d4861f0d8a47148e091c70dbe215c42990ab201e1e6c3cf87710f4208e424b83791ade13c46cd500f8566475c15a50038d1a1a3c55d44e98bee430c23f44e589ca13a27fcc13d2a8d3f168ed83e70cf63fe427490011b9607440e9900923563f127fcd1db07ce19ec27290011ff213c46bf81d103a63d248d58f2a9ff33fe46e45001a11a177c92385b70b6223149b38d2e9ff307440e9900723563f0a65fc6c9197d3e167b08f5a87cf0f9c7c24ff19ee6415427890589fdf48fc4884fdf89e613c482a904b0752032c7ef4fed8cf248ba7e8c1bb21b53e2ea1480cb2b8e38ca7c2d03d1eca13ac8204f5ba07a3d9427a903889d313a47f684eb09da41c2274cf8b1f2213a47c24c4381a21cda272c4e518850f9e7e88f5a87cb0f9c1f2804c9ec33d8427884f3206d3ade2788e359d6e040471a457d830a15f26e0c4f51b813fb683b84f520f93f8e1fd896709153f7e2788e3f02023b027edc67924b1310e7ed8c431f193e0e367915e89cb138c27384e51f053f6e27884f320e53f4e40f87e912293f4627184e71ec53d867b184ef1ec13d6e7b384f1207d2c165828b249cc33d6c59146238c4639827e4c5e3227932ce02c8c3710d232ca7adcf5b17d12b4e5f18b1f017a2b4a7e3ca5112ea0a5c57b4efb9be607ec77d4fc18c4651f27d5c5e728d13b6e02c837706e230a2050ccb919e2060c02c8ca1185a3b6c0508d2c9f4b016417380831b553e8e2628eea96eb1ddc5ba4eeb852e42b49504e618c5a17326e8c0b51ba1282e50589fc9bdf39846f781011dd53e7e06f8bb09f2f1b7c42990ab2b2e2c8a7c3c341067a18ea7becf7d16ed390676181011c813df624a8bc49b3f028c04e8d9e9b3b36747a3809f1af93676051809d1b393de60a081291bc929de5e495b1179908361068a769cdf05941104339867239ba7bbc059064e0c6c6934f6b8d0619c48ff828121f93d6e05e8ad69ea70bfc9594f3590225022774c02d00660ee259bc603166d39fe2f094fa905720ac50747958f2a481270fc96f149225a45968a63236e429a6f6ca9717ee2cf43c589be9bc70c3c00d4dcf8c1e06f40b882269af3525c6f18ee1020239526bad0011c3d357e18993c8935b0c8c9f847afa23e52ca183c7af060d0bae1ee82eb135a040c6e7482b97d22c8c53e882b17b9309e6bc8ded1e851bae79a82711cfd11062208d21184e3ba46ba86170dd502860508d5e9da75074a4c48c58cfa3b4a1eec0d907b91f262ea88c483e307c43e44d0b8b76342a7a5c179287530ae2868c2a923f163448f440186b610027a0c5f924b9083e014820e8b2319bc2c84471813a11c2787cec31e1e042482c4f2792d2157c5964f1fab9635726f1c103020a378a757d30b002651a2725c02b004a392a6fac02b1be9171e2da85c7073530ce7d18c32826304c409681a09c5b3abc0808e2c92cf259c26f4f19a95e14a24c0c9810976269a783cdbb20ee372c1b990689def1af494a4b65a3024afc8bc8bd6950b2d945424ef3a20644743154eb181a603347584ceba09e532c7f94c5199d631426e1d4b106ea0ddc80b4dbb9de636ec1b88dc29de70dd41bb90649de316c42dc821e93ef25cc11589f69aeb3e547a486171f0d33ae6ba8cea9dd33ba477b86171de13b9677280a50146400a772cf49014e3e1a50ec14714393a367468f529db7034c0668eae9db339547c881011dc13b4e9238a3725893b3e07284de9adb07340e88d6c9d671a3436d913b0859396e1a98e5a9d570ac45804ea585420afa66bccd711fd1aee35d87089d2b00c409882a69d0f0c847e4491f828e247a713c033279a0c448224e11816e4f126fbc5f7157a369697f861c9ad317442ea886c94132af4a02499f941208ac4cf48ff86a64b7c47f83949aaf35a46ab81091afd2a165428b688a7b051429e4d199a3238424dac9b510d9309e6138da49b6740d41b98db28c43389c310461f9bee187a713ce2729263a92690cd21293539be19e8394933f21b42af899e9aeb0dd41b88d749cd706649694d139a26173229acd130a6a1732733c5e92b09282e24a8a069413282c2af8a089cbf480c1dd4e5ba8fa0eea61ad3ad08220e52447c88f186937de0518df69cb317bc0f74e578b62553a727c8fd11a612544734e4d892a2662723d35b04be04cc1104dff87da54ba6eac04508d908461d782109a9307ec3ac4cef867a0fa2394c72919de03f407d8dd499df37fc0838e74842b0fb410a48819a92) (q (ReplayFast.packedGroup 6 0xe8c1d383a9245600340a082511fda345c6ac82d3008e1ad435f855323f109461288d170e1219f49174251a6ba4b320a0d1ed07460e9c1d484b90196036401f82d304a21bf435a86bf028220b42a98253157a286436d8853215614c4a838b3b13e608ac4b74251aad6337c148403f84a24b8a006c389014603b48f683a3074e0ea425c80cb06ba0f0c1e8803f1fda345c19b8d59008e48ac37e81411c8e20b416186b1001905065d4909f15ea031471b8eb71cf1003641686990d021bf47f686a503ea036491580a30d9e1b7c42b885310b21b843fb90ab0e361d0c16a87950a6a4d7ca1c81bb026a173c0a9800d166220cc571400d90c6187c6a58305065a003471b8eb721de39e47018c431ae10036196861f1a960504877810f01a20034062845a82830cb427880d5028238943928e2d0ede0a34132823303a2363a182c4fb0eda1e2216ac2e719ca387c0d19193053d00fe0fa80ed019647b41d483a31a960e9c25c83fb01b20f0c91586cf0e1219ec884867d05860b1c2dc85cf245e187c7238221066e4dcc4b081290a960b5434086a310c614fc39b8417092e0c1401f84f108a638da01fcf81063e00fa229c4f10f2e0c7c83744178c3e352c20b832d060a00fc27887971c6d00fe30f90ef007d0c162298451174d00fe392803f0e761edc1828d772596382220bc4170c4a40f220bc61f1a96105c3248e811efe3d548778321019e2f4a324c1190202192220bce23082e31344a647378dbe215c42c919d0fee1c6c3a18737070e080424e80bd12351cde431861f0e6e1e241968d4b1c6e3adc877810f02223d7c0688bd28f1338d427d47378c3e1e24196861f1a961e5c877810f022203445e987371aed1e5e6a584f101aa05047128725007e1dbc3db8233060a07446de478989f61db608c876d0c9203140808e23082e31344a146499d42358c6f0864903a2014411a476d893a17dc30e86490202105c626893e8c9306246a58d631da23a1c6f0464382023b8a312ceb71ec5125e76f8e131f1d105e70b82651c55003619680d1000645a47a8878900190f8e59482011dd62a0a1c4c0a301da47b41d383a924560e221e8d22b057d0e268ed83890e123fb468b82d303d21ad49ed882c87131b3c1ae82bf061b08ec0d981e91a4a5462051d22b01450a6e0de82b7221908de12b8aea84270cdc19882e483870c6482584f31edd02ee03f80ba82670bf409e80491cbd04ae5808b7b017a2ada051c3fb014642f407694ee814704cc051824f02564f8407c8363010904ae126824f0146013412286ff0d9e50a402f83df09ca1c0c163862f0c4a18d424385cd167204ac75e830d23ce0c6427284b91ec2427c24b8fdf07122132099cfe30e06038c05186ff0d9e0d7430191ed053604cc0e18f5b213e03b476a821305860f42109ced51b3a3d6c38186ff05a607d425c860301c60364309864910a6216485587430426021c10b8219076204443868d4d0c4e3de42ab8e8b046e125c3b688ed0f2e074411a8055201d084e301835d082e1e8424b41c3a3da0d74367863307520f7c1f1862302560134109819105860872099c29b014604cc0e182c30633414c82684f51ee1070e15f82d2826747b4301835d0e06038c1fd86cf0c660e8c1d483df07c6188c09581c3019604cc097804d0aae084c16186a3172a19ac39e867f0f3639040f1429b8c060d7438180e301461b3c14d864310420c6407682c31daa0f461e892eb1de10f462e6863b0376341c1e88ab89043180c1ae86cf0bba1e5470c85cc8c87028c14d8f610dfe427c8f684b90c061c0c06c89d905a609ec324885510a61fd485588210aba18ec2ee864910aa190c3fa8b2d161e2cfc337868d24dd192636f92a10d1a2e92321c85510a61fd4855853111ee190c3248a6524de059a4ecc29b1ec21bfc84f91ed0972180c38180d905860c642ee93370c7647142ae86df10aa214c3fa90ab104320843218531149219c459f4821904223dc58790bb167d23de12b85309043299485d8a9886330b4c37f829b1ec2427c38180ed012e0c6415f441786ba0eec1868311009a4d7c0dd8e6e8633032c07691ed0972180c1ae80e301b20fec30986cf082e48bc173813d0776021c10b82190e1a39c431394471bca47143518e1f0dbe403483f919310a6216443182fd21561d0c18c829f0222069c6a681192209105e07691ed09720d7407186530cb2105c41088f726be0c4455c482186ba038c06c91c5092e1b7c42b88590dc21d0c84887a1010e085c10c81110e1a13c42798d4d0232189c8318dbf20ea319c193800a8f43180c1dd884d05fe1574794863b02a61e7e2dc82208a63422cac6829e892f25a44db8a8f1f46301214dd1ed0972180c1ae870301b20fec37f86cf0c660e8c1d483df07c6188c0d1804d0256084c13d82c321c208742ab95550d462584336867f092e12e4301829b0f3d125e84f8abd238e470429884970db61dc44298561215625a457391071435084e1698213034104ae095935f0f2a053a3cdca1713b227ac05e8a128ee31a0c98086ac8a632cfc51293fd15e10de633786ac8147092c8f68379038a184c7c18fe3036a4d7c3ca85311fd63d9481e84f501aa028c81c863307460ea48218e4b03120cb4882801d01da36ba298cf610c660ea41ef83e30496071407680cb1042187c0268eb721e6) (ReplayFast.packedGroup 6 0xfa4ade873300aa1dcc3ce8e0d04660acc15a81e703f207f436491d706de1b521c7c4e50dfe0b8619b867b248e42341f4813d05c216c497b4389894e139480081408633034406b8e76846b034c0668eac83bf0e247d68ae91fd1050606584a7046a129c0a080f90632003427283a107560e9402e80b515b2024410c821703be3c7471e8f9083bf139429a838f1ba2059431181df1ff2343c59043198282129c17541e7800e079c7428f591f2a3dec79580cf186d079e0038eb109e2419c8408c371f850506006831903ce129c0a080cb07ce0d9407682350a62007427282c3058e36742a581d1097601e483e90230e62061c53d8d79074a41b20a0c0cb094e08d407684a707ce079c18c800d0281163680384f11e91050656c84e507b60b1c161814105260adc901858c8c4b395c20c83c107fa4c0c2c283168b1b149c30f83650b1a0744310458d80f21ccc3ce82b28387383c2788e50828314d427283d90e120f541ed8fcf01ce19e49ec81411cae106441f85852605050603583d901b20e2ca1090e30c220bec0a7909f084a050442990ab038514d669d84f11949079e25384e503ce14d4070828d015e0e8404882b723de071c92b86690c5a006c10983e88a6b0034aba85348a97402480284eb1e8d14d625381e7051914c66e58dc709d635f2146c0cb1af1079e18c84a709ca0a341f3800d07a2079c56c80cb0a4e074411a82c7056e545431045279afe13c46e444a7801a137a0f3c4a70562079c52c44a79632125458044a1827a4cdc84243d19c9a25f218cc00d07a20c6400684df08a70b0c11a44178cbe106218cc31901da1c2433c84170706432c8ca93032b290e0e2f787190706452220bc319001a1c2433c80ed0786105c38c8c3909be1284872876b15b2032c2e78ff908324c0c2ae8911015e114c0518f7d1af1128626f81e918721c6433c957507820cc452b93d307d20c5c36180470b0212167e7814c88a72f345bf84951db1105e33c8d1721964c121e8c4df09c90e0e0dc92368633003412585e3063206dcaee431984960c621abd02321061aa483e43198bc603b40f781b901cd0c1625393e085db0f6c1ea90ce846b0c147f841658c2234da0a1c6b90d6219aa051c7532af101560249278801b3f8c00680550586015a02ac055001a059202ac055001a038c91582d30146179cab182bf03761c32051c00d00aa48d427284b91f0a48ac05183d1248e1c2411a92350c22139424280d909723f6c33c909f26be03b4250957903763b5402688591cde1d0c04384e50972044408a82d50a6213c40a142d5ab16257a11ac49d213e200c42b919d1fda0b9c22989bc8387252c47b896e80ab003402a8165858e015e0e1831909de13c47b64055801a028c02a83d10cf61c240768ed500ad050e95a853103a237046be40579fda1e5417c935f009a050c0b2858d0341015616983d105da1bf406580ed001a1394242848701c6036491580a30d9e015402b85f10e1a085ca1a813d1fd9015e30881f50dfa13940e281e9061a43cc9ed808707623ebc02b86b106ad015e20b8de51ce2025c11a8af500ae0cb416a8e8d19aa13bc37540579bca39c404b8383003a015c79b8f5504e23a0211acde51ce2025c27284b92af221643a18235065a044416acd4d01aa13c416a936a846b025c27284b90706007402b8a090c2e3d1202bcd4d10d6185c9b5832120d5015616983d105da1bf406580ed001a1394242848701b248ac051849d0c2207d43678fed027a50d404382170432173473885cf0be207140f493db105a3ebc3588ae31bca303c20b8517012e139425c86c5100617ec42b88590e86015419681111a9a035427882d5220901561c18055046a149a02ac05700aa2012176c0ed05a6003491580a305da0f42298c38303a2149a1c1cdbf1af613cc6e342ed89ca121c38492810c22121425c8f850d9e423433e85cf245e0b9c09e83bb04320bb42ad94470d02157496883830a620e2429a8d4d1e8613bc6064535987a13d46b6453190da14c44c689c3089e228a298c6df10ae46743fb9287264625ea1c1c201093a37b495080bd10ae467448d42ed89ca12e47c2858f0d460e0c80682ed0a622a144da83c7184e29a46a645319d163e242778f9287a30f4416945279a9a3d12176c389136a0bb220bce8b1f123e4c2778f8e8707080457183831002423c95091ad1bd90e0e1008417070619bc5f88526882f21b4a6f920a86af1ae40cc92d485db3a2c7c7400d801a0d5c9f0800d082e02e4176819b2ae50bb6006835723b2105c00680a30a9647a41ea924724561c2416383a3074e032c05c83c32196465417691df298646ac09a8557034612e411480d90a62427c7c585348a9700341d180e3054d14d673d8f331e9e09c457a45319432050442b88550fee46442988df70b3630ec8638f268a632864571849d12b6431c4f7927b1615125e6b48df6882f00341ab91d9001a03b41ab80a3082e0e6c2f58fed0e11114e5fa90a71529105e1d183a7001a0f6c1ea835701461b3c1c585cd082e433c1f1441781c648ac16982bf03760a9a1f1d2470e110e261c48d9b03a63e6a1c4c1d1039a36321c1c3e317ed00360068fe2860b0c1427584e31ee10c1682984e71edd0b5600e88ed07050a3605a805e84a7033c7404251957a1b7a0a0ca19228500361c480a323da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3422274c3ed09d11c365d2828115851a8e34686a28dd71a543ad46d5a22a1612351c68f0d4515560b685548d7325ec05e895089b315ac26c416b85fe05aa358d20729711616124948882d305a42c28eb88d471a0c5604675947602f454c464993be02f4512416b8c1605ac2ad463781b22baa312c7cd2919181e33f95268b9f095460b45518bce15422c6c7cd0c3116263c886071e81161e3048eb88ae319f4251922e8aa30bec33f94688a9715ac949453d84ae23ea1f3c65d07cd14d630789048a63054c2bc452781364fc2272c69504b2463225dc2fb2615129e23591de8943404c76282711fad123e6d9903a890f447c55c445f88e62f3c9c444539dda042473c413382663dca224c1351ddd109664280fb18d50d5e00e818703a20d5a1cbc05905ce0e5a205d087091d0f9e32a86670cca25821edc19702910f5603580e6877f20e45af43ad9e1a3b040838e3e871734dc0d9936886af029c11983c722090c1632a865d0d850b860c38c54856b027c0c3826e851b16242c3804c84df074439787108467029c0c3884a83fb390c78881071d8904ce09981c283bb0914a1441c3a03e39920a0cc39285904d60848e7a826703ec76240b381fa03ec6ec407981660774030400d82de01e400686fd08e604d40e18571211a173c8ed89810cf62d943378133160a29740d382b104ae04ec443899d04dd04d603c81c303fa003403c81350386038406c922b01121bf423986ff0cf6491c8ed80ed019608cc16182c702820d5c8208ee1264a10944c14233a11a16e42db85b10cfa1bfc92b90a50036343c52b82e1076d050615b92a110ae214c8928453028217dca30930713f208ac4ba413580f2070c09a81fd81f2032c46282ea82832e2c5d583e716b104d609a800d00f2476caba80cb01da3f3c06c86fd08e61bfc33d81c3248e42342e7814f08be129c2fb953910ae214c85581fd090e050476c41fd963621b414b8a7482830b1c7e38ba328c221b209ac079060a003403c91db0dfa1bfc06c82b480f3050403c8133a4562e02045d141089101e60a081c300f2455c07c80cb27520baa03cc1410386003409a90411f2241f406a808b06ca03b46e5809d023a1d248c293f500f239540e890090c6e4162045d07d1f22035407680cb1b963b8404e811d0e921d2c8c2918b011641b40fe8133056e4162099cf911b9602740658ee1208204cc4c1828d03a250a480441339b961b440e281b700e601e40288e5528520e941d992cf075a07a478385e9026507f60658dcb1f2241041469059056e50a41d29009094235440e8939f20d104d60a080e12456003427281350e2a48ea09ac527001a070c0a0922b01da07f427280e10da21c54119839525be0efc17a82ef05f61cf400d838b24060d4c02383b702a242142a8813487171c249e98cd68467050407680e1046509466bf8d411aa508ce06583db01220f541ed804d06a6050438a86d1038600343848be90cf2433c25d8233214a0b1c310862505ce0e2c20590e30286094468c8857133e46744d08bd1214e29e2293c00d028248ac07694ef09cb03645f48b9116c22ec434683ed0692486c23f436f9c863b140808f72846706fca138a57003507f6119814101da092c070922b03f9092e36882b7047648ec16981e90e3230e469b8836846703b40a081b722962f9496382c724ad07f60a081b72a4203640068a0f046600345f485ff14fa05040db91cb0da2070c12587090cf207f41dc8a570036139420c8dbb06de0fac5a28aaf0a4e2d620fec67917c217fc1e181fd1a1e10648a0836f293e4a244508857267a4c0a293c68d1a7a45ea0fecd1703d21c6461c876b03f9092e12587191f91139609e9085028a302a25dc67905f6179c757438fa7be2e020a0c00d03860e3c9ef8b231f3e05021c7c38f001a03640a0cbe9164629f412b8140871f49540e1c1c31d9e45ac26f41c392ce003425c81c323b61bfc37e80d909be0ad6239867b0cfa48bc17384a7056a54e442b919d071e4a1c53a952d10d9129e58f8a791342221c5e844878cde15ac2fb95391666215c13d87f7263e0b4a22fcb93164a2ecc53f8b6317ae1a1c1f68349197e1f9423f4453971a2eb45ae83e787da289a1d5c56b0ce90e3e4b28a41214e2c6a1c4c7d908bd0dbe2f4853c8387070c4b3430d95ee2d8c05e8aae85c718bc169423787161c3a0e1c00d09723b3c0e18236856b2c944d38a7f110e2f5a11bcbe920063e5a0e1c4df01da121c36780d9097200340e1861128ae0c34119c08717222fa45f08ad70bee031486694010229070e25c8ecf01b200340e141e7a8220a42099c13d03fa0eec09981e7240507f69b98d5903cf0064023814c83872e445918a7d17d2283c346823682832ec447d8b9080ab29f44d282b11645003600684a7028203e480084e4801b129c0a0800d07120154298838f09ca0f9c37f867b248e476c8468d0f0b6e16e40e1854b03a22604436828d015e24441f487ad238501561c784e507ce1bfc92391db211a343c2db85b90386015427384e3097635ec0e88f4480ab1bfc272924723b6343c84685b70b72070c2e785b10cfa1bf433d86cb0a4e3f1402a41c3858e4b8c01f90a5066255d486440558196139420c865f1a1e0f9c22980d905a601540579203056e55d202ac58d013e21b428a81c30782014419882e300e6) (ReplayFast.packedGroup 6 0x4e8c03784ad030a03dc163863903ca12cc01f83a91a15061607a84b500de4e8c02c82e7095a01bca33820b1bf603bc07b81f1058e10340f283191a0606141ab431994460152105c2cd00dd07c6015851b0a3a4eaa037c4b501ea103425680f728ce03bc0f8820b01de03dc1d4806e841700ac2dd85b30c760c642d985bb0c7617140f7802b0a364e2c612818b07a6199c38486ed10f211c463e887c83e300ac28d851d0b1e18cc2e285b301ee07bc290851b0af600ac28e858f0aba03bc0f8873913ae11c401486f9041623e444e896910de1e2c48041f18056147428d85b30b8a03dc0f785210af603bc9e78335083e07c423880c910f907c6290851b0af6158c0f8447193f2286402c80210e4227748c293a11426579450b44258b8a16cc0f5805905ce146c212431986321c221cbcc7701fe34021abc9eb00b20b9c28d95d113b21494460847083e327545408caa83170e5c015805905ce146c28e95d10a4a340c5428b668057016417385b30056062c022804106ae199428881f10dc603cc01541f186ae07c40c546e38e063bd235fc0f31de9062e01582d1031619948d285b306ae00ac2e2851b0a421af437b86bf01e607bc0a746bf805616cc2e281eb08ca336c5c080f30afb15f4680466581ea00aa2bec0590a3635146178b8919750d5e32a802b00b20b9c33292128317048c015416f8b8a146c2d981ed2ada21b2050cce1199e07ec625402b80561c940b786bd06ae00c40c5802f13024e8c20686bf06ca30ac51880ed1db60282292c059195e149468143578dc605bc015805905ce0d5c6158385870a203a1abc16f0afa0d5c37180f886af00ac371805905ce0e4c0b7846b232a0d5a0c5c85f031605fc660485f99e605f4668447180b2340c6118c77064e11c20f8c02d03e11c96360816e8d7f024c02c851d0a3e11944348b131a4e4e0c659402b82de00ac02c82e70e4a36ac076846500761afa42ec4c504151c96259802b805605bc23584650dc61c14381851d0a3e05bc58985bb0b86268497c91a519b5055e2e285b303d60164173851b19fe33846a18cb9226e3a42015c51b0a4200ac0a791b9194601ec407402b82de1af4360851d0a3e119458985b30dc6055c35285c50a3607ac0158357184a3b6c513866712f915f69b881f086af0d5c0b7402b941a01640108ca11a8633c48b88d231972034c015857c8dc710340b746bf8196223a333c1cd03a2306a1abd2c503e10c1602c831b0646347a0b7c66307ce03bc33183e702de0c14382851b0a3a0d5ca6784b31fdd0d5e1ab8667058e288a333c3570b8a199c15687050d7e1bf4163805519e91afe07b93ae86af27e42e28667055a05bc39c83050a3616cc2908a0d0d7e4e8407b81ef142615ec4eb86e3193a324cae18c8b2ba6324442e83568dc727e402c80212766297402981d300e61cc4252872510ca037c42f46bf82de28344fc8739060a1c1402c82e70b8a146c2d985211bf603dc0f7857b13ae277443388bd1126547caeb82652ba105be504816e884b322caef95d310d905be0b786e301ee4e2c35f89eb11de1bdc10580c9111e13141d48424946300bc016888e91df1c1407b938b0b8a199c28d82ad03ca1afc1668c25144e1bf402a46e3941228c49c580590a361afc3718a13274207944f5939717122972371c6fd271628c435f870513d600e40f285c50cce0ab44fc95e70e060b3402a88ef13b21b8a4f5c1e500b2146c4f54a5d996e13d465a4a318cc603dc1f34a2780b2146c6118caf163a340a50cc0391922027c60c4a1780b24e949cf8c7e94274ee460c4a0d807232740538c909413198c07783e693bb01640108721232e461464e8c7125ce3062371c059004204748cb874913aa461460f8cdd0dc631d24eccc9501aa33f24ebc9d92a120604656487d90fa275a39cc9dd0e72327a4fcc05906460c9469444ed9a7e34b42768ca093d7322c64a8c191712329a4eec0d701aa324a4ecd50919a5275e64f80d118a527560c0817b1951225630888949343011402083e8933f061c6c1499d8a822362478c9630d7225fa475c47311d615844784983808a010c50649819302324c0678c52930303340698c5a92c33fec2118e9e92b70d24adf48f79bd223da4a8c6cf21bd253661c81e90e321dac0a6494393ba275422789d6927f1774a34491b84e23ce247bd15d09bd23b66d18f3e919737bc4658e01020e39da465c0fd01f6375a435d05b20a61aa480848639e9e09c4799484d9c8a34cc7ba484b9cc604046f8483f9eba3ad407d8f0886331bb416942539c663ad40838f08825704ac5bf4235863208d41298f5490672a141e3845e904307a4aa881ee8fb30c546c947cda5b61054a77434388c60c2c1a147b7888e04f420c4185831606147d047ad8042007c7de4649945219244f947a1851a44523cac6830d1e1e523cdc32b1a55195e329865708891e5e053845c8f2b1a2c572431981aa0c623c4c6a11abd1dce816900b0d5240c23b6c46700991d4e2398a7f146202f4520412d980e04b47d545eda15217b222ec3290e4d083e194845c8133026410745ed836e17b461c87190b991cee2f788ca8e6f4c940cc85e71a25076609d85d903b11b4e22786d28b572cfc4e08201144a2bc42d58c048dab157436a47338ce21b4a388c6c50bfe0694895470f8ba23c622c5c58b05f2)) (q (ReplayFast.packedGroup 6 0x24c0e1844882c71a0c3564157898e13a20a5c40b22b104d677487ae825b09546c840cda42a5312050c6590259024e07f813480eb182c0b4406f804a2f4a02cc6891b15013e2e983ca805700ac939403d973e2a6a01dc6730d2100e63688c988057168c64040299416283a011c6611c4d002e32a85b30b860164173806f001600a40f8802301d203cc36b8a390736393a014c0390056002c0f8851b0a4200eca1b80f3275e519c0a78029075215f437c885c807700e4015800b0b7616cc9ff403980de00ec0b180388077002c0f281f100de016417385b3016e0cf435f403980de00ac011800b00b20b9c28d8521072603cc9d794671db625f40a78a591d56062a015c00b03ca008c079802b151a3b6a015c06f00b20b9c2e185b30056079400580f30736519c32a86d7275e0f9c0cc95d914b225f4755957e8047002c03781e50072350c01d861301d203cc0118c82807701bc01c8d430016016417385c30b6603cc1cd8c2d1c22082c1b98d2c8073002c037802b0a3614742c795d90682184c67093cf19e203a40798cff19060ad4616402385a201bc6168cff19c21da404f826e801700ac02c82e70a361474290800b008600c40198983004657a46538903270a052c854891c8047002c01780930056260c01980310046010c0f8806f00b20b9c28d851d0a4200ec475803906ca36ac7d288f30292046465940398072002c01d802d005e016418c8377007a30540808c12807b01bc005803903e2010402180451b3203b48548a391c9d00e600581f100560d5c01c841b1ba900ee005802b130600bc637802d0202313a01cc02b130600cc7bb802f012600c4011806f00b200846348ccf1a46350c066817f05ae15041838712801701bc02c82e7070a146c290800b0aba00e401d872d13d500ee01d806f234a028400585b30caa013c36b803c809f028401d84e70072002c03791a50aba079428d85b30a42195436b946701f24ebc1e88a5926e2053c2be8eab277e31040808c5c807700e40f8800b0aba519c9d78028807300ac0f2806f03e202840058039275a106c290851f003646942ae85b30caa01ec36b946700520f4401e8a5900763aac2738c94807b00ac28d851d092a2f241cb8bc08077195403785b30dae01649e18a591d5633e49ba8d00807307c4050800b0aba16ec2d9803b1db6082c18d863b059a4e8c4f58edb00b20c9c01c84f3073230a467680d31f4d00ee290851f00de07c4050800b003646942ae80590b6619549b1803b00f61b5ca33802907a200f464e8c9506e23aac52c403d89e631fc07e8c468053148428d814f0caa01bc2d986d700aa14945ea400b814207940f8802b00b2148428f8029275a055c65380390036013c0b78c3106ee01d439891850f461d2401e818509ce351461593750872339c7bb938307a6002a0c2c039023900f602c803d019a0ba463782d71a3a349a0b7d3630076322407e8c4e82af00ac60e802983ca02840f8802b00b2171428d85b30a3a148428f8157194e3274aec818506820f9c0c9832306e228349e78177033232346498c8b0052006c027816f1832573c0f6800b255a0a244bd416f80de16cc32a807b0dae574c4be415780b20b9c290851f0072055c9ce8d3506e213cc00d816f18621e9c3e183ce82df01bc2d9865500f61b5c20f8d0282af00e4037802b00b2146c28e95d90b1e06141a083e703264f3c0bb819902de3b6c0c684f31a62332c6768c2926ea00a40698156831b17142d981ed0056016428d8473117a2d644ba8a512a3e0a2409d8f2d196905be290851f003601bc8d285bb0b66171432a803b00f61b5ca3382210df205bc27983d119ba32d40e68cfa82df195403785b30dae147402a882a82af0c1400540a183ca07c4037802b00b20b9c65080a106ca0e4c6d593ad26c6320c0ab80fb18d1055e20d806f00b234749e18d22814301bc0f280a10a36148428f81f3185605bc00d815700f6053a0b7c06f185a07cc02c81e50142350c1938ca1007207c40108ce102de4e2c67880d30fb6011c0c68cef199e184c01482e119fd05be037805905ce44dc0b7441fa8ce01520f9c05900de07940508d43064e32840f885210a3e34b400d804f083e13b49ba8d2305ae07cc616803b1a29107e02c806f1a860c9c01c802b05ce16ec28d85b317b218ec9d182cd226e32e467888e91b990c6e01584730a3614745ac856116b502860378ca1007200ac02c82e70a361474aec858f030a0d041f38613279e064c0bb819919e2034c18d8d0d01410c6e037805906360c8c6918d2d26ea0e9468e8d78814301bc667802919c20164010910523e20714ab692c501410f9e01595c0872f15845dd4357996200ac4c18033006200bc037851d1a86333c691899313390c66015851b0a3a23344638561118507c60f2850d03ca147428f81f108c22c4a105c02b0a3a146c5428b6717e22dba0f8d3990a02079633183e700df03d4037802f005a03bc447406f896a01bc32e81f1095a00ac2dd81e501ea03dc9d7820a83cb18e40f241f1896a03d407b806f095a171428d85b30a4207bca33840d0632053c2e285b303de146c2128c250afa289c333886d03e2015218cc0f70b8a16cc0f7820b00563072105c06f01de519c256840d1a7201541cb8c9483e301649db84eb2bc107969228708830b00acad0406f80de) (ReplayFast.packedGroup 6 0x3ba44168bc310562106380893690573ba440c882b097200cc01886090aae1574a9c88550fea1c044568985113d20b625c891312321354269892111b21a0ca9c885523222294062929b112d20ae380892890331c04497480fa26a137a405c46105b11f5e07287d6900f381c08281031bb91f6e341933516211f1e77c901d020603ec78247c587f24d1a3dbc81f0d8e0d240d2910e810b02d404247af8aba1ae23c5c3530f1513b61a9872509d91e9e338866f150d063e041818e8f4700b40198ee917d62682276d11509da42ba3c5c5ef06091da659d8a95056226f23b2c0e9001916ee1ae91ed0d9e519491a85bb046d1cf625994e48e4b020c25994f282cf2a640b391088a9f12f43f388570a9e11da36bc6cd05761e340d9823b08a62fbc0f545df9ef639240808ecc8a8b042475a406d9eda01b475f44ef81be467c5238aee884b12d490c43738e02077e25a80028317291c8cf40038de6109433e86cb0dae491c2ef8003063210d423181df01f238440c541df8cfa1b5c2ef85b90b621b2c4628372831b44d490f9296831719f451b92470dae16c42db83bb08ca118c2ef872505a20b3c055804d03164d6c89a418b8cf6301c2c78173a6b60682001c67d2432151436b85df248e03e400180b71ab1000e06489770de619f490c854501f21b5c2d892470cf604f42db83bb01560b2416886fd059e0fe42ef8a37084a1f642c7818d012205cc00a814f02ea062c3b490510f16415c76390491fea029c001418b8316080424e8ad310d60f3424a84ef03be25e22a2d2470cf604f433e86d70bbe23148d48c58831b25dc379867d24321cf436b85df0cf6163c1fc9247027a16e42d88a37084a12e401e80c9088e1a049ae821f258a0ea40a980f9059e15140c58201093a2b4c4358495031a2de22a2c67b0b1e1da4828878b0eca17dc2a2478ba0b61e2c27783c703be23c23c5c47319d21d4a2a2c7650db6215c370854512d22b445728a351f4625623b4c67b08be26d454283c714bd1cf6923867b027a19f436b85df0b6e0b4468b80f9118a50d2212c425096a1bb485f4425896a19f4a058b8f0cfa1b2c330825d0e7a00440e08425217e1b5c923867b0b6203243a4843508c60b2407c92c506e70dcc62c474987f21eda39ed24704ba19841fc873d0036100418780c90822111a39ec67d0e4a177c89347399d7603ec7b344258d96177c212473794ae111a2d4c5a926951cc6259808a8e5b19fc00d82f3127d105e32984168e4b010402283e900011c8e19480d70e451c8630191a88e2707a461c871907151b8e19f819280c301842ee944487974ea41d083cb258916fe20f85bf0dc612cc91c46e3a29602e40db880b032a55ca35fc1a504563d022c6c5f90aca1634a9e46b1896646541c146938d261ac235cc46515f51ac62fe815d22351a9e1a387ce885309d435384288d5b03142bd469188d245d2335c4c91bfd199e2b2855f1655117637e88ac88572c644cc82b114e10b6601791c885af029c144845c81870bec259921880131bf4332868d0d8a199c00488cd0e02496c88485e508e61bfc4bd8b69098208048b1816710aa42543758aff07da36b2004c0090dfe1c045ae844f1ed62952004c009089e030c380925b12ea515452840c38e02030a004c68d00121c0406184c122c621543fa87330bca294a061c5e516b100262fb868d114617442b584d9255e4cec260884310761fdc3e383870c360c8c0538181079e1f143d1800905d2030c16c82d70855199e55a87010bca2abc37f8ab10982113c9578ab28ccb198c3808b4c8a6b054c11485348a2712b42894663969a1bcc5a686630dfe2d22331cb4f169a1bf45a285e5168e2aac5a584c52a7221543fa930f1499197607c93a90192220232ac69b0cf20fe413746398a2a15ac40c46258c9622c2311c7cf085d131e34691b1098e0fb484445cd85ce228a1d5c4ab0246167c25787010df61c143839151093628545038a21145224f45008a252a6e0eac4e745c590aa200a2e1c2b1139d16eeac7916c8b67011c90145af98da300c65240c797e6031c8f04191832251c22d1c0d92b7d15060d28540819b0c54066457d856e455c91d925701c2378c5ef457b8d124a6a2b1c55d0aca568a2a1c6b912c5150628b85fd0b5d14960d592850a431934458451f87f2534a28ec2b70c222412005c00b12a1146e00588f68a23002ca6844ed80161cda03cc00b00f108de005823689d7002c7e841438016050a274c00b0c45139e0058f82899f002c6e844718016399a108c00b0421071e00581c680c3002c0304453801630fa224c00b2ad1078600581e08873002c59c443180165612212c00b130d107e00591168817002ca104405801645521f3c00b21b90f4e005941287a3002c26743cb8016515a1ccc00b0e790e5e00594188727002c967438580164f1a1b9c00b25c10d5e0058404867b002c420431b801620b218cc00b08610c1e00590e4860b002c2e6426f801619aa11fc1ab23ad088614088068317062c100420b8bee17ec60041c38c0a08fa0b7c16f038507ce7148e1b04e2376a0f8c0592b5107b6265895a83cb178c0db803883872ea42648bcc831b02f457e418b978e2b1c05e8b14830b56ac604417f8d0a1594312854282d31ac4342816882df132cac041698bea54ea099c45301fe040c73140938266))) (q (q (ReplayFast.packedGroup 6 0x8f2345c6091061108e211904686bf06e41af83048cf7039c07c4663a116564ca034643a16a0022319d1231d8116fea7e864f22c916ee8c887408a170f0c96c45099b3e3d2404f8d7e8a0f17042dc80af067913f627e85090a16141c289459785e6006a000c0010ec9160e00085ba8afb0004348456f800231ea292c0010e61139e000872c89ab00042df44bb80021ac225bc00114dd129e000857c83cb00040f2448780021d42241c0010f411206000876c88bb000425344058002121a1f2c00109750a36000828c829700040a5408b8002022a176c00105d90036000800c87c300041f2438380020e0a1eec00115710a9e00082a6875b00042b741c78002071a090c001024100e60008038873f000440e40b1800202c21bfc00124550c76000935e85b3000424042c580024a9a12dc00123a90216000919480c700048ba404d80021c52022c001223d010e00091408037000400d40418002013201ac001219d00c64318e7a805f13849bb847b0692198a016c1031c09004672e81011bd5000601a80010022011402088e721361c1425b40138bee3692000c013006a0004031802d116626cc453402d8022010c0208123005a00bc15b803106dd00060008013006a02140ab4001808a0104000834907ae234a042c04102460004016802f0a060f72008c045006a22342ff804300261a3436d8853002222ec8558857008200041f0892907ae234c2e985250936239a008d125008200041eb804511a600d4009868d0086048c3628011005a00bc24f88e706920fb49a584ad01b20f7444f80f9074e0e7c45680850ed62a4c48740138026011446d4031800200c401682b7037a0e9c113406380020f8402040458e020102021c035099600d426684b9063a0106009803506fe0b64202845d005a00bc009837f006a1b6426f83ad00860a4c02280411f9a07f417582c1058a018c37e86a50062037c46d8df911f63bf47368f011e0a096c6a4445d86fe018c37e88e6875b0eb422e8062875b004c03186fd11b6018c37e83ad123a00d4017801306fe1b6426f80c500623a4c0ae8ec500c61bf424182b71175120e03186fd11190dfe16c80350002018c1d686fd123a0dfc2608a6310ae1fdc36783c3008201148f683a70e060fa449484ed121e107e2e892fc86ff018c00986fd11b5018e00984d511b6135403188fc85b3135447e406380c613544974063806a130434680010082011422782d9083e0dfc1f4924700c50dfe01a86d9002647b4252896701b2000437f83d906fe4a8442990ab113e475c14b81a309ce21ea20fc03500020f0c20f42d9889e00d4260868d00020f0c16c841f89ee48cc3fc42d98002120c01a86d91c9e2f9c3844063806a1b643844033a48e0022009c41f23da0b6426a88fd006a239c25e8c6305b2135447e8033005e107c221844d006a00041e180310022004c01693c90f12198425b923b111a018c2cb8e930202387216cc2d90001107e20f812309aa23f42c18117097200041e1863310b21c6c27c84d717ce393a319c8fd006a47fc456459789f642e4acf4583883e048c2c184d58002120e02080450905107e20f924709a613542c1c0350db2318c38444d580020f6420fc4d3083e036401a80010062004401689a109ae44d437f80e71c9e0a6c63188fd11ce24bc46991c10b05107e00082d9006a1b6426b8031101e00b401782cb097200041e18c6306e623f4473891d125e24542fd868b0fd21c24161863307b2232c4698e4f069211ec20f92ab0d5203f407d8de6896f22b445d80bd125d120e33e86ff096e0fa216cc50d0a060b620efc1df12cd107e86286da880b130425e88d4875b18241d643e39bfa041c77343ad806600c4934437f9c9e039445d431d9016126c46a4035806a210401a831d0dfa24da18ec035063a1bfc49b431d806a0004020804507c60fa201ac033002200b40178045006a1bcc37d86f90dee1e8c48686ed09ba039c236831d075900d637d86f9006a2f0c00083c3008201141f4860d083e1bcc37b89291e462474456888d0b1a24ba01ac2bd00690c7647e88db089e24ba031c88d123a05744564035806a2b342024001863a3ba425c8033005a135463280630b2e190c49b86830cf60b241618001115a124c37a80d90906239c1bf83452b7d1bd6016802f11960a0444f467b805a0a6c49b84b90002124c0208033005a0dfc47a834506ba0aac2d188e68c871be4031c8fd0d4a0104021804512521c245e186ed0dd23b2448e80630aca41422cbc8bb0df224dc05e88ac8b070d2464d453f91ea0aaa26acc6509aa24bc37b853e80c700cc01683c700c6234a29fc31d125224dc47e8033005a318c46d889f2aca215c429919d224a14fc46984b31cb60d4c71882e72472243c853887a8a7f318c46d88fd103e239c252800089ab0c7477484b9006600b437f892f11fa1bd42c18937123a298c429912518c6236c5f388d3103e239c1ae837e863b0c74380870712510c7638288191dd2134c021882b0a7e135438280450c26165c25c8a6310ae1fdc37085050a0213f42708829297a1594416948d0b36174c2e8831d11b619ec46b431d863a00bc42e809b079e1f0c3dc84990c863e4a416c033006200b41148895105a21740fd870111192176016802f1bce108c729482d8e02236a26acee909aa2102415c7070e0a) (ReplayFast.packedGroup 6 0x1e6c4648eb12701109e39883ed084e1f4442a86df16fd1cc65278aad05022d4a20bc50d2836105a396d0f303324b44960932101de105a0f0c1b72a4a10e42aa81e105560b2493a80f883c303240db9525267e07a461c90f32b76163c39681e70872155436880e905a6092c150870903c2144ca8a8d188e5b06dca928c39267e07a439690f32b751cb62aa81b72a4a4cfc2c24721a5a204f42ab443998720ae421c462f808e00644a644f38cf209bc20386c28873540486c43cd97d24fcc5bf439f86fa1c1c0318341049a0e7c1278a1f048a1be431783b90872137a1bec46300c500c601883cd09e60df22d9d2570e2616cc4a6400b81ca55540054715a85203e2348c75d1d811a2e6a78d5d020235ca315c16f0e022e022f6d119148e49fa2dfcc7910a642ac48a87e90b7d16b61f68a3c829f053c0d0433d8c060cf2272c4c5219911f612c81ab0bfa05748da918725f6204c08385ac886b1b2427243b58d9211f211bc353046d0e0e041838284230ed410842f98cfe0be2025c04b086909a633882688bd719bc5ed459980321a2a2aac6d10bd90d561aa93188a0f172428342e1813e0b82224c2bd1b9d0e2e224838a870712cc1c14211815a08422a6c46b008115162e583bc8a3b257c55382b1147512ee40a802e88bf03a485042f985f20a34a93443782ce2d0415889c2830b061460244358cfe0be49f69440884b40bc2a28f088777020c0f4889129b60cdc042439b810612ea1c6c34103324b221becfd51d8609c480841938682064a05ac5e70cfe0bec9a8911506a612cc1cd8899016a0cfc0204061871a0cdc05a872100c246a21b3d3bd19b507f606480f30595042e0fe8367021604246ed43679be60434732434f8bea4ca21a6c34d069e1c2a189c4c92b65082617390a6806712f41e38012805f082437987010dfe179437e80330b1e496c88484b50b6216dc01792f322ae42fc0a78175058e0b0c16481a1001a03e411293ad118a287c1dd422384563bca104c0330dfa02243ca841b0bca491c37f87010de610d42fb822308e6081c36d885710b21efc37087f70e360d9c189855f04122efa189c5d108e61e54991862b156a2dc41148825222627ec0a9851c841311cc7058a85106608242af849506fa13e427b891706250d9e3ca85f70db6216438d88570fee2ee4484890b16d212541a583c7264632f40c484f904120c4e08c811b08b5088e37e80890e0210d42fb80330f2a179492386ff0de6088c18986db10ae21543fb87f506ce1094567845f130a29d2212c6fd01121c043ca85f70db6216438d8853224a21543fa88570fee1efc92386ff0de610949918ab1130a294a212d247150a20cc2e98349092a13e428c847b022e01c406c94f886cf2d445d58bb50aca4c8a189c4cb0625088e21a8089044612e426584a706cd088e21a8089044619f42ca82e708490d9e1b38088886b00cc37e80890f2a1bfc38086f304022b8c21a85fb086e1584337854d0ee22024536454d80661bf404487950dfe10dc38084350de62b8c2f2858f248e153415b925724b6053c100866f0ac217ec3b8880914aa251c8188fbb0bae0d240e594248a9b1bf437f82010ac202242fd849d0db6215c42a86e10fea51644c289ca886f022438086ff086a17949238bb716ce2f4448a8349092a1fa423d80d922ae284492d909910d910d626584c517590c4e2628baa8447088c21b843b08c61bfc9238701081a42342d885b7198d088e365867d07f209bc12e822317be0dcc022841101c20f72111c6cb0cfa0fe41378463248e1bfc380843504460a84206908d0b6216dc16480f9118a34bc1de4223861e1b2c33e83f904de097400d816d8382038415540338bca00cc0b686cb0cfa0fe4350826f04ba491c88484b5058e16dc85f80c901c21d2400d831308220b920b6c6cb0cfa00cc1fc86a104de09742f292470dfe1bf488484b50b62088c0b68463096303243a442238066179437f86fd009606320b6c6a10b3249942a9816d06260adc1119156806719f42f286ff0e021bf437984b5211a16c4017940b25e642fc8ab8661059200346668ef70aa900be379870109be2e0484685b10cfa28dc37e80890d46179492386ff01b200cc2a6880310ae2154429919d0fee46443fa91250bd600bc25887150d22080453686ad17091a462fb9323069608ac3484715977229ac3568b828d2315ac5028167056e00f4a6b45eb88e6552c1a4847f26960fac5c6959d17151536351849d0bee1b6c42b8853233a44942a68349005e055c55d454d92a62b14564854b145d00be24a802e8963179492386ff0e021bf492d8997131e21b44b9957713290d9e5888857233a1a0c28a85d10cde15ac983931b250e14a4114813721f61c0492389f7078e0d9c5019097131d10c679a829685331bdc37986fb0f762c6459f8b230e3a2c3c227881f0fca1f443788aa6800710c4348829913d2271c00189e5089e3dac4e9446988d20102001c003086327d437989f2800727cc37f800305331c044f9400393de000c4f486910532215c2629538853327cc348856513d21fdc991924713c5000e4f4869113de27cc365841b12d227b435083ff0c120c5489a855d13ce153442b87f726460fe433e89e304de17ac258835305323a54218800329b91bd626e87c48d6312b4898469193e21bf44f9423d8c22)) (q (ReplayFast.packedGroup 6 0x1934015402f82c21bcc044800924b6179438081d5005e2f5c4d38d8914fd00be0048089005e1bcc0b0925b0bca075425a818d151221b412b82b1034e027401e8b9912ee113c06c829d0f1e1fd43998334813b2a2412b90b5013a2ef20c6c02f02c20024379925b0bca12d433e86fd03b2077c2b5866f078e184c85a899b069212548bb82e724321134231818d13721e6499385ea83bf1bcc92d81d902c200242b5802f078e179438086130dfa2634343844f13463084451899b108a0b9c8ee89770ae21c6c25c93ad199a560c0768ef70a5d07660b080090ad600bc1e380890de6496c2f2870103aa1b2425a867d0dfa069c6c481d9250e561c173813703be081c53389a3184229cc42185710fee4eb41e08628840f174c30990b5243229cc2318349031a331431c41df8de600240178161078e022492d85e503aa1b240d38d89221216dc2e993e314e60d244d1863914ce17d41b987c5152107662b5867d0d961fb48ce882710861e646108a9114ce0fe485a86a104de1f1473e837283ab25c45258b2f0a964674421930f1551058637f86f3005e022459e8a9724b61c042f289bf17c62fdc0b08bc712ee03644434161952e26fc15881a704ae02761a484950bd901be0818d54807b2ef44d18b98805f1bcc923802f0bca2db2017c089005e1bcc9238b02805f491c379802f0dfe2de2017d25b005e1bcc4bf8b570012037c0378a5a805f1bcc38084a9005e491c01e406f84ae152c0d382b12a6100f685a8664805f1bfc92d8009248e25fc5bc8b6314b6152c9868c2080131bf43798009005e491c5be402f8de61bf4004802f28962fec92d89c301122d0437f82010e0200f40b38761233a14540d382b1214e4a4c0ea81d90c2a0db44a2403d9682496c4e181a70f22077c0b3843701b24272004c02f095242d437e870108e6496c00484bb12da1bfc100895710a642ac42a919110ae1fdc017944b10da21cc25485f70d8a1bcc4c4868d007a0f1c1a59323083e25240c481df07f6095c21e80d90cc60a7c1f883ef036206bc4ae816113b500f692d820700131bf437f82010e0211cc25d8409248e002426283bd005e12a437e84bb081218440fa86ff04021a8c88188590e86214c85588550fa2215c3fb944b0bee1c0423986f3001202741e3834b045208bc11891ed221225dc0b380d9052e00f445a8b2b161a2a9433382c90ada0314a01800d022a0464226806f085900f60e2935d007a0ea49628a5e8813543c01743c181da29a21dec4c50baa17dc1de822b000610c44e643bd878e17dc1a5801310461a34847928913fd027625493230c8500be37986fd005e1c04239809d1796496c9238b7d092a0d245a089c3034e059c21b82570bd9027601786fd013a0ef49238b52877b496c37e86ff04021c0423984bd2af2081c37e85e5248e2da457f909502cd081e37e924712f5027637e86ff040217dc38084730ba60f1c10384bd122a092c1a487fb092a028c3f487c100420c9c907854f070211dc27b92ab0fee01c4325809d01aa0d2c45882290312068c0e4845b218221d2103c6fd0dfe080438086f3077a496c4cb82072af2214c855829702cd081e1038472877b1bf40178b16871711cc4aa80bd12c90cd656f83350dfe2b6a19ac33515c21bcc56f433587162a8456f8a3324b621b4a968334871712ec56f43358dfa2b72198c5db212d0c5e90c800c85c3069434942c18b9607040df83dc855b4c44905424b869212541e384d10a9d077e25181df27bd087e2d8879e843b495c4a6416f9df63bfa0a6c21d274e087a0a1c1b303de16d43894019803210343eb801902de10e436883350286092c07c80c9080e19e4232846b170205341b782a10d6609ba0a6c71918724cfc0f486d10b66480ca8a82a1008e53ac2078e390299050e0db8e59003254947088719187207a436882c9071642849a683bc803306dc99f81e9003220dc16081b7267e07a400c8837055a050c0b784390192144c57981e08033050c0b782e105920c5c064801885c307a492b82e121b10c5e0f481b725e60ab4170c94d0332530a0a1c16f036e050c170831729860b24852431783d24cfc0db82e1106e0b0616090a485c3050c0b786d105c2530c32a816f1872050c0f4933f05c243cc75c81b729860ab4a928e590e320cd4125951507820cc418b862f07d10cd6382816e85c34cfc0f488371141050e99f81e903320cfc0db95250b2605bc21c8e590da24b4c0a18121283d050e382814308121f14006401985a60a840b78705087206dca928719267e07a436880190332050c204800d08860cd49208592803305bc12581e9267e43cc38c8c391d724c0c1de816f0e3230e49018049008e0edc4a6801927a6111418b41e7803a0b820f0c0ef001905f60c3817d1f9502ee05d804082df06dc0f08661055a079c21c81e92a4a07bc72c85550e3230e499f923b0cbe49d4244872d019203a406c816f0032053402392031c5e105c6cb873121e61a0432f86531a322a1439086a10aae106433282ff089a13242134417882e34646bc8595153a2bd41408c108b2b16543a0ca7115960a045e4459589960d24128858502ae0ddc3508ba50b2a2e5a20bc809152905be32f927509121c24879872d1bca03240748681038a105c28986b1089a10441db82ff02de001c7838665084e409c6e28f591fc2) (q (ReplayFast.packedGroup 6 0x456c2e595ae86cf09bc2258cf704be0ecc5848090867316d42e48c8703de0152050c11f01410cce2048666858337a464342619dae31cc76540a1824602820b9c2c1055504a67f98f1120260ad46dc40a182521bdc09480f301d203d416882c908220b3c38186b30d7a098414c83950672171c77a804109e616e405082ab02e5098609486bd0e0603cc07480f505a20b242088cef080e0d9c2458b811e0e33ac2a9412981e603a407a82d1059210442368ccd0a1e489461a8413080e04a44b393df17023c1c3849527028205445d184d082530ccc287800524460b3c37c81290cca2984404838282531be416782d1135209849ab853b009614dc094801518b23bc4048426184020db443d88750f361d4c2a985e5091e0e0c13087b4821b3c1c268402d821a00b2293c41103c1009601285268bbf0d040204217900e177a099c1330e723c2a004c009042d1d060048740830b00240c2451d801214723d3c0090f4d1aee00486ba8ed300243b4442b801210aa446c00915d9170e00485c284170024105412b801204aa445c00914ed192600486488b0b00242c246d580121b522d5c0090b551c36004870c8ceb002433a48898012398216ac00905a9015600480548053002401443cd80120f32124c00904910fde00483f6910f00246724631801218c2440c009213d21f60048cd89037002440d487b8012521a43cc0092b1121de00491cc90eb00248e3487380124702437c009239d21ae00491ca90d300248c94867801224aa432c0091259218e004889a90bf002444e470980121c2242ec00917a9216e0048934908b002444448418012239241bc00911c520ce0048924906300245fe482f801224ca416c009111520ae00488aa9053002445448238012234240fc00915cd20760048aa690330024565481580122b0a409c009140d202e0048a1a8ff700244e747c3801228023dcc00917f11e9600489c08f4700245bd47a180122e923cfc009167d1e6e0048be08f3300245d8479580122c3a3c5c00914911e2600488b88ef3002445b476d80122f223b2c00916311d8e0048b868ebb00245e0475380122a523a8c00915ad1cc60048a7c8e5f00245ee472d80122fa2390c00913bd1c4e0048af48e03002459146ff80122e4237ec00918091bce0048af08d97002451246a380123042349c00916c11a360048a0e8cfb0024514466b80122e72333c0091751198e0048b428cbf0024604464d80122e82321c00917e918e60048a208c5f00245bf46298012303a30ac009138917ee00488788be3002443b45ed80122cea2f5c009179917960048bc48b67002460045b18012249a2d4c009147516560048a9c8b2700245324571801229c22b6c009129515560048a8e8aa700245bb454b801227f22a2c00916a9150e0048ab68a7b002452c452f80122c02295c00916e513fe00488ce89a300244be44cf801224f225dc009133112d6004898a895300244d244a3801225ba244c009136d11a600489bc88c700242f8444980122eea222c009142910f60048b6a88070024543436380122e5a07fc009165901be6ab836301fe01ba1b1cd6701f635aa1b0c09f2335052eae6814b06c20d8c00d42dd859e1b0438286f701920b74252800c812b1b3c201907e80e70324049405180a202543978072882f002420b4439810e243221bc00912bd109e004842717d2130c5d44427801213142668b90839f073c2138d95039a3612213c1d303a23e620e7cfa91fca073c6d4441780aa12fc215440f81c247f2204c009018a2bd21e0c13b0ce61de21a6d3db04dd0ba6306878a85bb135ca6441598ec644d2093c5ff034a04ec2ec85150d8a095434786db10ae215442d919d116220148c8875b0a564a4c85382dd09fe0fd419382e90f4a0d340ac8126877f119425843bd8a2e17ec458424b8ba6092a044c0891e9d0d3e342834e80131c04004438b98b20c44224418d8d8e063219dc33b24410e0e6e18da720310d3e2b2834e86e70b9c1e19287262e166a1b6c66f0ce22a0a134c7f50eee2614a3a826885af21fc983931b28a20a1c16b433f85560efc2e085448047008c2a9430d81be14f2156c2550ce21b1c34480c507da15ec3be91250b5220ba14fc68707da52b4189429d8d0e19c412b866a8533020c07c822f85a20e0a10dc67f0036010c179841926a211a210bcaed181d081e7548f4f0206404a0efc58f0d3a56ea05bc33f016e01020ecc56b0559075614c8002831b09641f690b306260fb4a5341618bf25642033d1530156024430680672a05027630790fe811338a40808ea880bb1a642ac402fa752017410d8217099d002692384bb24b6022401786d90dfa00241868543098a4a8442b919d0bca1bfc04e8a3f15f2152c57e409d817a3bac5164089897600bc36c86fd0012022404e81610ea6496c1c586ff2a5a12720b0c02f0012179437f83352aee127204ec089097600bc0048a2b153e19c492d85e5129e1bfc550849d0ad604ec2fb83c70e1d022625d802f001202f40448a41050212ec01786d90012179437f8b1b10fe2b4a044c02f001202f425d91ff10ae21543fb8777011217dcabb834b24b617944368a430ce20a0412a826d039a09aa044c4bb001200bc05e91ff0dfe215c8ce867d148a3dac226844f1616496c25a85e512d648641048b28807b02f419a402b8c96) (ReplayFast.packedGroup 6 0x1b6406282b722ae1d4c06580d9055a3b14100870509bd0a2e3568752849f13840904009893a0964149864d089e093c00485e507f60a2c06c8490851709640628695051610b417f830b0c7206ac1a1430b85fe0c2c23481a7068710e42a3430b818a1e342bc808702a604542dd89da8517130c06287cf0faa42ac3a2878521165564577811513b618e40d18469010e054c11d88be849f130c1f68db101be1a9a126d1eb01cd09160d2856c83bb4ea407c4063858e091431a824d00c60b449a7837d0e0e077437c8703049e0c2c1a1839303da105402b424580c61c0c17b41dd80c609341be82c7049e09140ee80c90c060f7c185828b18b216f447a8c6109ae102c33090a501cd0b8e0828e7a8583165433a878a849b0b1c29b857d048a093c1268b5f073d093638186f903da0b1c1688703049a0a44171934f048a093c1cf82c1067914de37c80cb0a6e0b1c168853b01de024a29dc537094a12b426f453785a21be4383800c8a6b150c31787bd0cc913e615b80088917122c3d241f9852607e2279c1d30ad907ee74781fb1bb511d61679012889712dc72c443386ce4942215c5fd26550526309814883af0324003407980f2075a204c53d0ae2125439843e3aaf24a8410043cfa3da2b62094c129205d0e4e8ab853e8713131402a4261854609821b6c795096a0ac42c9436b92d215541588488864712e43eb8b80854731141bb83711ac1025e04b83a90c3d07be11d81b30bd24ae40f78145043712b403f807b0435000625280012779078607481e081fb1404ad6401181fa0f8c07d801081fb39cc72e80fd1ba502ce6c380b3109504862528fe2809717a425691e7143a012c179812100360384a52428b87be548a116cf5712363a0a107cc491e2d07e644080bd0a3907b64448472839f02342a641ad8c96191c38841a98c96191c89541978f261d0c3f4878f0fa21bc49bb84f1032d062e3068367228904760c58834822305f4114914b0f46073c249837f022212543b64111839e124c1bf876d039e124c1bf84730df621ac0be81230ba6059c43388650d961bcc35185f9045a1b7434784cb10ae21544298859232244943a1811101b211d497980f90eb601ec03f87b90bd2086a088c34908fe0fcc32583f5116207e40d681a902221c2c3a3811c839f05f4114914b0de61e8c10784730df6127c0e786a30eda036434781ec841f184c270820f0eda2e6c15c8708841f452c3d183c70ba612fc13b82b92142036410787e70fc21efc3fc851909f201c408b836d05a509de27082718c261c22107c34917fd073e09184ad0cb9047608e80c101a604540fd8276832f0314261810e82fb1e9406bc42b06d6184c06b814989fa1c2206bc1c501ae05f41078149032e073c9d48714839f07140b3844b24ae0324a21808904ca04067928e89020238520cbc6132ad62eba0a4c20f02fa035c0e2850f2752073c24582d3032e495c0a4420f86d6184c091870882fb0b2416380c906d6184c38482c301ae05f479d8e75041e140c2808f431e8a0ca413893a901da1ca2138c0cf004e025c6b7801d03a63c8498e8f2f133e43d2107c2bf0c4234847a495150d6210220bec36b0c261c2427082c3057e1b4410786211a425244a4593a92406545415180d3012e011c5f68513023a1d2c3a687870f6605f46ad8375079e4f5ca6383231d3a3a9c74d83930a5a3bda0bec0d302062e8c98e8fcb02fa09c4145420f85860dac30987090a06140411a820f1ffe3a7c0808e210762134c4b087a0841f0dac30987090a021384052811d0e9a1ecc1078ea1200a040471193a90762366c7fe837527ad083e1b586130e121384052838881af0dac30984f308661c2428185010a0a0b0c16384e11fce3fa47ee8f3d014a035c08e874b2316083c20d80cb1d2e031437944f38c2613ca287c0c92a0d13ce3848fe505a2123ca148073107e134c065448f81925722219c2c9058e10ca225c2b10f3d10ee27e80f886d7123c1b5844b0875123e21d844b0d3a10ec14981c50c2616aa1b5c43b05261b2c0d2822b0baa071430986f30b5616241b5443b891e1e7c9f38167091e1b2c1b387a104561bcc12a86950c1a5434065876d018a218436383ed18be3ad421d82670e55123e15c82c70dda0b24365822b0866122e3cf844b8562059a21dc5d521f21afca5f86fc886703246ef442b84561b2a204c49f0c55101e26292aa87073a646ed8d5d1e3e01421b6d41104390d9e37d836d06ce1a7434f866105721d44397923b214a032c204868c86db10ac1b6843708660d9c34e86970d3e1984329843b089e2b9415c856f2476429492b8ac9128607041c1840688770d9c26186e50dce41521b6c66106d910ce002842b0df21272215c6e506ce1a7c37387fc881324e489c44078a4a2ad21c1c5db0f6d0db615c90d886cf1a5c34f86610f420ae486c84b50b2619c438683670df219321b3c69d0d3e19ac40a86970f421a042b285f50baa523ca3593290a6a1f0a19fc07f2a410ce633b86b8832716344b4414185ba1b0a086c563299901a603480a127ce11943844069819203d407480a108ca03cc208811f067e104c2038339021a064c034810a821b0ce41ca90f102822cdc303842b00aa10ec80684bf039e0432034c0a106da4f9c38480690866104c1b3436d8d3e10ec384806986da01a4ad7436d8122))))) (q (q (q (ReplayFast.packedGroup 6 0x47ea18dc70300110c2e316800885d3189c00442bd8c0a002215cc60300110ab630080088557178c00442a58bc2002214fc5dd0011089e1ec800884031be400441fb8c26163a0f9c7070011062e309846282ff18ec00441758df201e20b9c6710ff505c60648043027302742088400813f119404ec30f088d00a63468009027215bc014809f0aba4454222855f0139027e39091ff10aa1fd442b919d0da21fec4c286cb0caa097426a87fb099e154494984448053204c422882d001217dc20d854b0052174c1a483c70496153c3df87f707024c8c1a587fb013e062419387210bee47fc34792ab2b7e32f442a811901f646442bd845a827304e426584b90fae204a09cc0790cf902e634688131356152a04ed297101501e615c836724a2543404e86fb017205b492b80790272006c2498029054e0bbc1d180ed072904e615c80790df602749f38009000a1bdc05c81390d961f0c227868c827303bc829407982720ae40b682a90cb20aac2e585b921424f9c0659257001200141b392510c1a1bdc368852500f203e420a8d8102e504e608f80e901ea0ae40b682a9020e196400480050df6295c0b9804d1ab20e4a04ec2b9107203a4a6c82b902da041c33481bd229a183c37b86d1001202741d783b108a60b94002816f004605c409c8463072205b4045c65924ae022a09cc579047604e4169417182da0bcc083416f8a5a0cea04ec2b902da536430781bd0572089c04e8171020e19a492b86f7008a071c188802307160b942968458820f097400d40b9820e0ae416881f50192062c37480b901de05ba05cc009000a0ae4083925705a202e485082a9055603e432c81c10116527205cc18b0dd2002400281070572495c0fa82d10dee1bec0709429057a03b400d804309ba011405c805702ea11ca05cc0b90746084c10041758452121c47f82ff06121cbc04283f702fd05be36882ab059616e41e9410785720a940fa925706ce03a415581c10036041c2cc8174820f002414f822b054a03a415c81f5023e2d7c06482ad086e0b3c0b781f3020e07ea15ed25701c2006c1b38598855b0ae422f42a58572032415282cb053e1bec0fa83670dee038492b82d30866006c2cc800905ee55ac8fd884d0c2e01b41d1820184020fa2152c6f703ea26ec5af429f85720a7c287829f03ea0d9c36893a918fa23b407092030c1a49441d883af0092011c92b821d00360f7415382f3110e0a941cc429f83ea0a7c0558b5e853f03240748d74851703a429340238cc2008a015c6450055066e26485ac8323066c0c840338ba600ca061c67f0185093e255859e82c3174c0b0420b8d9a0ba204ec2bd0139067e0cf85de84030ff41aa41ad869217fc8a18853224a11dc32586470661049e0728120810312e41e740098012049c0d683f9040219fc857911505f612cc0618199068211942bb80410d4202042e3834c8403082c2f281270bda0a2c3cd8553233e0804145879b041617943f489150c521fac40881270bda037c24e82bb220e18e20d6c1270bda00240d68629049e18e426e87c50b661bdc24e858508f9093e15d8201801206b49f38628835b049c0d6888d040106b637b8629024e17b4145879b049e082c2f2800901be4a2c424919f0b7e154c24984650cf248643b482f50735049e00495b705161e6c127820b0bca002431489150fd2127409382b722ae495c06c80e11356006c4278552824f18a4145879b0c7217fc27288550fea082c2f289150fd21b4412780090ea60a7c06c89ab0aa6135423481ad024e09743218655222a50c4100429f85161e6c10585e50ea6095431c85ff09ca21548c888570dc224543f4800925e606b4a8585b302ba46d409689e10aba080413d8465298647f20d6c75305161e6c127820b0bca11a409386430aa2154c1a4957b0bb606b2145c6fb0c521c14100888d093a1bec314824f0e0a0f8c42a87f52322080427e8009051618e427c91ef22ae495c3a986590cc219a4070857b0e66006c05f844d0e6d0a2e3a986fb0c52093c38283e310aa464410080090502095409689e1126216ca127c20b0bca132c25f86290df61e6a105c00909ae1eec314820b111a080493b800884175444004414d84ae1b24338829e8013002424e4075829a050a004c64d00ea18a437d879b0986082c2f680090dee0802105c0750c520d9c37d879b0c9a0ae437b950d040217946d887d50f0a0a2a03ac37d0c9a133436c80c50d2a20cc2d8875304aa01d42d9820b14c6215442991910fa242ac13a871f24f609fc13e815b0c720d0c1fd849b0f36426c2f6824f000203642269559160e1ef421681b102360fbc1f8830110a101d6326837d0ea6133436c869500ea18e436f830b10a60fb485585e509361e6c2b7824f0bda036411f407586fa1a6432687530cf2133436280c50d2a182c03a839f055a0fac18d83df1d7234142ad855d0c864b4c17f840b0fda1f44949842d08d211341f3823b1fee555c20c440b899a17121efc75304aa13340a9871f232217121cfc60b04aa031434a839f02a61c7c3be878315261f4c3218cc9085d0e7e34c86951a0a156c32182ff1526188a1bec64d099a08043a986ad232221541f143438ea619342f283ed06160ab431c430b84aa133436280c50d2a1b7c42a91910fa21bac93d842f0c8633242d942ad8c9a17944d985ed099a) (ReplayFast.packedGroup 6 0x3cc6dc842506ea0744119847480cf1bec04982cf1e1e0b449f386f70402028403380a702123b1c7548ec10d52138c239410982123c4c7818f0d0d5210843d040a782164154762905d202633ac35483a508461e82033c093084a042c9f380a105a20b3c03380ab1e1e06dc0eb90551d8a404c7f980d1030e06648278329014e03cc21f8db88333080437d80b70dc60e5c0cc84a1077614720dbc6f704024ba40fd8093084a042c880806701561bec36684170bd21b5c306835f0121050e15581c3067903ae25c924d170101265ef82af0b82172c0de8507076d00b601682e31bb5011e0ab807900961b440db81f7008e1b0422d804905a60adc15093a903ca006416c831880930b249a680eb0285011e0db81f7008e0a84074804883ef08eca14404980960b4c14780ed0439011e0ab8079019206dc02590d92476228416382c924064ea4024804700324cfc61c81e901de0ec498e800d18ae0cc457d41e58d66116c13741b782ae06dc16382a101da039403c804b0da2006432a84de836f03a4064815700f24364334866124ae012c07080e5003605ec04e86c108ce0eb20bdcb8109be0dba0abc31b009504fe0a9875d0aba0d9a088c543025a14aa025c1b700960f8407681e48167095402c86ad0e4e1cca025c283033a127c09f80b30eda1bcc08884cb0aba1a3c24f876d0bee01e443586db10aa012c3dc82490eb60fb492187a0822304fc05986f304aa0a0c34784d50f46174c4338865033a127c3b685f7038a132c36d8ef310ae215408887f7232207d41c383c50792055c0c3827f26d5055e34789e104ea05ec060936a81670a0c09f86710166220c0598283033a04fc0ab856b0aba127c025844882af15cc2b5855d0d0619c427081c5099654e442a877723221fd4357815704aa4a644f0805908ae1f743aa8f4b04d902ce0fb8283027e19c40ce849f09aa0a4c0e2874105120a1c1408543016615742b5815780960cd2059c4cb2a7221543fa88570fee17dc34183490ba6048c4158829070e186c35583c507921c8c146936b0f3a490c0ab81f50566032c06c843b275202ca0fbc13f0ce20a0c2fb819d093e13540e282850e820a2414382810996150c414882b103e54e42e985170aca215c37087f7116252f41c3861b03ee0f14aad42859106159424f875d062e15740258248850701e409f84d50d4618bc33885d30506197c3898281291e0d3ca35867d0452054c15b8074850701e409f86a3033a01e426a862f0ba619c424f85eb10d606dc36887130d120a041418985107a20ec30492430cce0fb49a48a930b4220c499485e90ed608a43d482c4850701e42ae856b009620c210dc9850e25067603c8270827f01e413880790b2a17dc26a853d02ce06dc24f857104360d2433687a7027e483c25685e90096164c1fc8461248610641a68533033a07aa10dc0790b2a217c43185710b5209c4270821b080621fca2893072636325c14282830f2d086e26585f7219a21543fa919110ae1fdc34183490ba6086c32783ed00b2012c2ae83170fb60a0c146404b8cfe4bc4025413f827e174c03c84d50c8218f433887a70ae2165420483490b52086e2fb85e909964334429912508fe0364979804b0aba086c779413f89aa04fc338853c827f135429e813f09aa0a042a1413f85ea13541b4887f11062d442ae813e86d30bd418b855d09aa0e2c09fc67f06d204fc978840f0b2d0da62f482f509aa06dc368825d0a8a14f42a18281062e1594162852a843708a410d933e862f17dc265877085eb01e426a862e819f033c7588f5883bf077c117c22f0dee12bc33c84b3073611ac17a831683bf1c94201872502ce1e9c25984d50a2a15ac2e8837303be04dc2948801211e2afc5888a4b13a20da41da870f068a52ea0efc1670e4a1e9c25980830bde0dcc28581670ad6174409b85290fda209c879870f083e166c2f985f90452077ca7394a913910dce2b5808303d2536c448822906e50da62fc83548657105420240d38ec64a6440c40cf81a6033c0648e8482ab30e40f48d2526f1035639684bf0bd501de0748f2501de03b407480c91f6a13d406a80a502020ec46c28fb71f623a241ba807681af1fdc30e832b21f208143b081a511be205ca0780d702aa026c1078c8f1e762014142836927e111a634c855d2799118e999875088bf10dc25180bd0f490ee630a822b0cf90ba633c87ae80470ba401143198632137a184c01b06120ee409a8090851b4c8c49d8386832b0be414f828d008214e40ca817e87c70fec00040438086165c20c4075836601d21ebc22707ae09c2014c613005101e6309807882df184c0b740638c260f8a004c06300110cfe19f80088387070c004433b8c260cea0efc61303bd0cf619e800885f30be4004445b8c261aea22cd5430011114e39e800887970f2c004444789ce00220f2c1e5001110e628d800888671f34004440b890600221fec6130da90a36146800885370a6c00443e989d6002201fc613007d0f9e274800887c3548400443df87c200221eccfc100110f4e7c38008879f2cdc004439f9cfe00221cec6130f550e666868008807300e400443978c2624421c9c57f0011076e30981da872353fc004438b8c26206a1bec90700110d9e751800886ab5394004434d8c26428a1a1c39700110d0630993c48663184c1ce43278c26)) (q (ReplayFast.packedGroup 6 0x55842aa4025804a18bc100854300ee19940458545004a1eec317408b804a18bc0ba852f00d21bdc3d14077804a18bc0ba852f0a861bdc3d187bb0a8a21f403b871d0a9501de29e8259004a18bc94295450f1e173c2954073a61e21b202dc6790d360efa012c05b0d261c1402d854309fe1b643d1812b00960144268854b0bfe01cc58883f7045601bc42b885521f21fdc8c887f5281e187429e85750ae609543388059004901ce02d81f30d25016e36c805b0f4604ac028854b04ee14f42a1913f10aa1fd48c8868f0ce204444c286d305020ab42ae8665294243da02dc4e10a861a3c18d80732206151429e885504aa464433c805b00ee014400f854b0116024434c869b0a5649ec332409185861b0a045c54b0da2150c33c868f2206215c37088550d8a15748da852b0d32160421e875b07d60fb41378665010b0974a8540778a8614f4347910310a642ac12a852f052e13442978679215644942a284bd09c2150c43e89b30b7e4a141a380b90cca124c1f5823b0d3648640648c6129021d2419785e9123e0e8c1d89283016202ea039c31b00e601dc1ff852a80ef01cc34d80770cee10f42af84d71ea6462203bc0730d36016c0a0855d25660bfc26b934280e71b6433c83e300b71134235846501421a4c332956510b21d0c42990ab10aa464426086d90a7a208c27f85f70a860954039852b00ee15142b7852f024214d494c80c513b603641f783f104fa09fc759810f022a056c86383010236016c42840778a861a4cab288550fa21bc2039c5430cca14f436280730a8a0fb426386eb05fe44bc21e40738d32150c3498665098214f436c856f0a5e025414b84d1010a048408280c5063a0afc0b58eb280df1a3c1114061858600b2028c2b7003d011603780ef1b9635940818d7c80470b2400fc045003e00740398175004605b492b82d300361ad406486c103c2096c04e4023803a495c00f807302ea05b4072801b0046137c12d869b0192027a011c19524ae002403981f703b602b4a149443038e16dc03980652476041c33481f524ae007c352801d02ea008c25380cb06463b147eb8fb9024a1d640848206804701cc072801d02ea038426f401f803a05d400f82710011007e022802700e6007c032925705a626ec90181bd28e248ec15e81c700464d5200fc02705360114025801d00e605d4368925705a6065c0648101005a541cae4801f0302073421b816d01ca05ec15c801b29c20c3c200848700c2434c04b868b0706213411c805101821dbc96e8e3a808b03a40394027833a00760398045003a05b409181f324ae006c01382d30e0a140c06480c700da541c30b884d00ee0d6c304892280ef0bdc1934027804e1c14025402780e603b4039801d2852048c0649257032e0404247868b03a60b34048856c803b01140bb8241047648ec916866905a207cc92b84ad09c201cc368816d0036140c28082cd019208d4076808b0216007442f8077004e13cc6d0407780ee3eca013c183004e15b40e98db7065236d2013c01f004e3db4af68db4804f007c9fd8f711ae60dd40e98940803b08d47ae902b205a3ad46d4900b1f5202941948027003a4d12085c091075e0ec4108812905c9024608095c904ca0222022c123032a01cc0328705008a26ec048404582e2048c02280ad0482495c09e8134808b01cca8a817100e61c14a8a81bd0da20e1403283a502ea495c91d8669008a041a039c073095a01cc064810b22ae048c0ee410b80e6042c28282ca80e705d48ab816d0552041c330866900e62cd4064810b0336052c09c84de833703d4039d157033601cc0b695cd01920b2c1d8832a833703e49d481fc83331e9c0ec419787b6510c1694195819200b2063c9bb240501160048271008a08ec121813505ca031c179863082e31c140de812302e1064607482d282ef06f4382850502e30b4c0c88290827b0e9450f851282530bcc0c54109806a084c18440e1a4ae455c070923b0cc205c400d40d590ee0352082c2dd05a501460c0805081e73144783810304c103460ef856c8157202c053854a80d3132406f83ed0d0e09640c680c5068e1df43e78428807701e43cf876d00d202ac01d86fb04161bd423981a30f421bcc05bc0df032e5562055c76d00f21e7c0be87a50df61c7423987a101be1bcc0cb95a4807701a40558abf00f21e7c3b687a500d21bf4055871d016a1e843dc83ed0076059a055c0690d9601e43cf86fd07fa11f437940698f461db403486f2814f17d428b80df0ba60d241e382030fce1efc3fb88b1128a14641a58619035606c42b4933080d301e43cf825900d21b2c37d871d08e61e84277819b0a621e92034c1ab023a1bec2394067a92a094408181051a8d00b6016836e80a70b3c0494049809203d404940498126042c78780ab00ce048c029804900d20e3c221865715e60ecc1389219032a03cc219813c80d30124049812305a201a421240498126048c08580ab074212345c083a50092110c2328425279209c41eb865b06160f9c1e6833d03660e22029c09302460b44033810b1a22014c82a80a1059e1094053846504e20f5c1e58128814f01a40494053814e3b14068809305a23fcc788810b074a411c18f80b700a603cc6dc405383ae0074029836103a2109205bc177031202dc82e40a79d8a034404982d11fe6075c787904f0652) (ReplayFast.packedGroup 6 0x1b6403c8001005e21bc00180670f2a1e2c3b283ed045e1c9401d80ff089e1a1c2c8826309b1019e03387630db201e4000822f0e4a12cc01d8449031e113c34385cc80cf1b6403c8001157e037c02b85930f86095c8458791233a08bc01d872509660d8ca3d818e80af1b6403c8001157e015c01d80690e420a742d440578db201e401fc22f000100d608c8360805f0fe434f84dd000a4582001c6f7005e01e4245871d0dea0dac28e856500ee088400185c3099d00be03c836d005e1bdc245844f019600d2017c079005d00d603c851d00f20db400286fb00aa130c0628632805f1bec02a402d81d2094a00bc4df0dda01e4ae4801700aa00bc2598083005900be03c808a805b0b2c03c867b00d6082c04540178042137c376860d0dee00ec03c82cb1f9e00d46f4802d005e11c400b803f031e022a01fc0790966022a00bc017066e0bf41ea8236805f00b4348844f2b920b2c0cb84b5005e13c408094ed039a12cc01f9506806b572416586910dee01e43c68055032e113c25a802d006a13c408094ed03a603c4345403585961a44017c02f2a0e03b46b6402f859a21c404486a91ee900b60368057078e02b2010c0050062008428084de804300b406580a10042009c16382c3006200145c08271019e00d2016c0a10042032c175850d00b9009e065802c8043032c01880a100420b1c00f95750125008601880a1000a008436082c304e2052401380930a1a019433d80a9033e025c67540218062001431580a105a600c400280210a1a02bc1d0834104e2153425986bd07ca019c2d780f9053200ba033d51500a2086455f8fcf029d0086050802100ba3482010c0a105a6033c010805d0f8d00860508ee503ae00140c3808d04e20524270806701fa3e442088f7b00420dc44d6408d81421af402e844080cf061c0eb80a10e6a1d1c3ab840d0822017407c84411cd24ea40548f2d03ea08641c68ecd1fb2057c7df405d81de03b42088395017500d60508e2f0c42061c17587050d7a346401a80ed1af23b4c31082eb000e142403381d10516085c1bb92e4806b03bc175403181821af4002849b0d9e030433c83fb08d6049c018845d018e1adc01a826f011a0172063c0c1006211740508105018200c422e80050936048407186cf07f6049c063835d049a0e9c1d48e4703c9031e01880c108ba001424d83fb08d6049c36780a1018e08640f293db034215347ce8ed4818f00c4060845d000a126c1fd81270d9e079402ec6111c8d00c61fd80c10936001436780a1024e19e406381e50d6611ac15f907f26b64fdc02e8105018211ac05080050936049c15f83ad02420fec36781e526b6032c25280eb045250a4ae480550a3a220401883c3185602d424b40c785ba0306002849b04e102ee01280cb01e502e63c588490ae102c623184a8815b12cc01240ab837206d42e5867f096e0bcc1c9935707ba197c2ae82ff0d0a10aa053c6a30cce1cb422780a6814b0294351844d0cce029e2ca87130d5a51fc39940a5814a13841f140a58cc6000433385eb06361a8c034871280030004012809f0116198c39f85eb014a1a8c8cf80a70fca197c3fa92970aba086c2ca40a5804a022c331809f014a1cfc34d85eb014e197c18a80c918c102960008465013e138404582708003022c04f866709c2109c38986630d2a09640128595000211341f185eb079a467c0c682150fca099c3bf40018116165404f84e1084e199c38980c50cc61a5401283c7105e216c2e980010f021df43c187f7224a42ac38d87d3233e0a5c27d842d0bd6046c08c812101b2556488385a7069618640c4832126d500060458595013e138421386670e260314331869504b209d400085eb079a063413382148003022c333809f014a13841fd800108d61b3c3338713018a1a54331825904ea09ec4ed81530d7a079435989af04be55549fb85590cbe49ec33e83d108ba087c09881ce814b1c4c35180a5089e1e142ca88470e65027e04586630e5a02742d385a50bea197c24d85eb0e26490c33380df0626291caac409d81161cb4382808b0cc61c4c12c872d013a126c2f580df004a1a8c34485950502027c13a8273017e030405680ab0cfa5514921865e815b165433887130502096430a81f9282e5692055c1f502a61c4c351859505021a243968123095a174c0e281ef106206649878885272a0b9c421813702f21bbca3081e325ae08b204fc59501be1df43c290ab108e441cad2930f013e19f204ec08b013a199a04fc83103de185204ec6630e26027c04e40a58e261a8c3568594813f01a438286a2813b126c2f54097893618aa04ad21d1161022e3dd86fb011602543cc88190ec621e40658097089e1bdc01d40978ec6130c0028632812b022c04a8795102a1bec37f80250dee00ec2c980a7233e19ac2e787e4812b009437d80950dee00ec4d180690e0102563a889a30dee1bca045c6fb0e3a022c01286f50f76025443480970eba1cbc40581ab0239025e04a88690dee00ec26e8565000a147c17f81690ce205cc93185a881171eec9f38025012a0aec26e80250ba6022c3cc88130dee0f1c3e28819007616343ae409589ba174c38081d50dee0f1c3e2881d032600ea045c02501161a3437a80aa8117037c2e981ab0bf2022c8cf811d0a421f9a045c6f70ea200ec37a82812a8a155203bc56d0ff6))) (q (q (ReplayFast.packedGroup 6 0x4c3c581a71622214c85588570baa17dc24d801d00b202e201dc0bf000a004c58888532156215c2ea85f70936007401d878b0172069c02cc095151600948a88402807702fc2ea8683000a03ec2fb86710862134c42a87f510ae1fdc091810c803b15c421887648027132c24d87652a5a15c2002c0fb00a20dfc025817d1622215c42a87f72322001440c8813097655843e4875d0aba4a5c3b186ad0ae10016025805102fa02fc00e82c7052603ec002802509962c4442a87f52322215c3fb90f90d06138402c84990fde1fcc3f8918b0f3a1ecc01d80130ff61c840b987330d5a09540f88984807710dc2b682b30ce200ea009c5d50456503c3e480130136531a02cc4cb1622214c89288550fea1a0c091865d01b211e423d83eb0c82167491883ab00b210dc039856c80b32c4442a87f510ae1fdc87c87610d0617dc09184e111be08ac3e480131e8e08142ba820e800b132c025805102fa2c4442b8683017e03ec2fb81230ba60d2402c80050b46197202cc63f0ce205cc12288b0800b012c028817d017e007427080590586001202ccb1110aa1fd48c888570fee133c21b85fb0be215b40b088e10e661ab412a85750ae60162002c5d3009601440be8b1110aa1fd442b87f70d0602cc77981630f92001414087208167012c028817d162221543fa9191017e13842ba857301ae08ac0028231105a2114059872080b3016439340d7809601440be85750ba62c4442a87f50d0602fc00e82c70246138400980d70e4220ac4149097041e323a06bc04b00a205f42b28b1110aa1fd48c888570d0602fc00e82c70bee1b1409184e101ae1fec40586ad24861f0a07dc4ad017d03d62ae92970eb903b61b6844f091503ae24d876481cf124c0738247296a08bc07040e789aa020c24980e705a203e43928583090a0eea073c5ef0106124c38c844b05e21cea055c6790a49000e00180aa814f000c05340a58006029204bc003012d035600180d481cb000c1dc40e180060f5a063c003066503060018126817f000c13840818006020205dc003058102c60018120815f000c0f040ad80060612054c003101d024e001888a811f000c4b3408d80061922006c0030019022e0018ea48113000c1e6408780062202042c00310d501ee001883080f3000c15f40778006137a037c0030e2501b600186a280d7000c33e40698006199a033c0030cc50196001865e80af000c30a4055800617aa016c0030b29006e01280158da212cc152822707320d0c1ac82ef037e006a008c003002a1c04028868d0ea21cb401680550022132c8a3885710aa4674370919100ae11cc025945909521cbc3989293055a095414086ad0aba2784a5086fe80af0c6c016c0150e02000c028802d00221cb43a8868d01aa17dc866885710aa1b84a26872f00ca12a402b804a80cb000c3a8801100a21a3439685f7005a035486688570dc2513439790f9003e0b1c011822b102e503c0a98087226a203c065862080af000c34c872d0ea21a3c02886d100aa00b443580110e621d6c1f583ed0cf209bc04286fe802f000c00b4055805a1e6200bc02100190056016879900061cb40018751017a11cc33c868f052600b443580110a461454398831b0ba21b742fb885710aa214c00b875b224a08bc1f680250dfe22c434d846500aa0a5400a9133092612c202ac7510d1e47ca016c02d0e7e00c60018030808f000c252800d055600242b7843903660afc2b382d280870be4020403b84aa0a04951401190ba000c01d827100061cb43a8868f007617dc00884a90baa005c02891030d1a215c037822b034a43e42ae81ff297e054c2c3872e802f000c396870100aa02c2008c91f0bd200443808017157e06cc11d92b9250600940a2807f00f60f44001872d0ea21a3c01d910310a6449433b879901aa037c899854d0926010a00bc0030e021cb43a8868f0076440c42990ab0e6209543469285002e1e62008c0030e5a1d44347803b220621548c885e90e6209540288023003e1a341638047267e517c8fe807b27524c74083801102ba1cbc188912e802309e405f8010806300c41f1403b800600ec18d805103d900ee001872d0ea21a3c0168799053e1a342ff803b068a172c18d84731112012c25480d5034a1b7c1a9803910ae214c01280d9224a176c312847e807700ec15c8003053e0c6c18381ec8077000c14f82b9063611cc44486d1060a07040df8446805b0c6c00184730ade222200bc35d00061cb49f18637002b000c25c91ed01a9000e0018200800b1fec115856c80071bec00a800300f2001426e86ed09b6032c00b9575107d001600a8003000a3b4c099806500f247b407340058196001400a800300f21a7c06492c31da655d4099401580ae1bb402b80050dee136c01d8003059e1dcc033802d002a023c02b83b10dee0b440fd833b25ea1012033c02d002a023c02b83af07620ea400186f7000a136c01d860d059e1b342768165004a4b143b9806703760c140b7902880cf19fc07a8042802b015c01683af07620ea400186f7000a136c01d860d059e0b4408f86cd27522cd428888f5002a1dcc0aa806702de1544814802480cf0cec033402d80d2000c016406980ae1374065406785be062a02bc2c9000603a45938424805f3c6c7c680fb1db9000e3dd8003005e019c03c86fb0f321c0402b86fe80cf) (ReplayFast.packedGroup 6 0xb400b801900ae19cc00080690a2a00ac26a806f0022009412a874e8033004c000806907da1b1c00b86730a2a001409d801900ce0144037806b0dd61ffc9a4876700ca200440b929302a611a200cc0170026000403483ed0ce6145400c843500dd006615881a704ae2b52000c0170026001433c80010032019c0168257045e12cc2328057010e486417383c0803300040098017000a1b44028806f00d6007c163914b00ae03940d288dd00320192000c02b002e004c00e8001000a1b4432a825d08ca0144035806f0cf21a6c291805b003e0b1c048855d242e032407b8e6b256207a4054805701ca0b84032401d802654aca888000802f004c00b8001016a01ea00bc01300f6004c028806b000a007c163801d00ae069407280230ade01542fc86770e0a004406a8016803b247c99f858b00fe010200cc609019a195200bc04f004a442c85784b305f644541ce9219002d004e0148013078e00840124013809a006400984bb0baa00a44ab88570fee13142fb861d0456204c028801c8043013400c8013097600d40148021098a17dc259801d004600da009c0350066009404185ef01ce004c1e184b325b1004e010802909c217dc2038117002500ce0e28035003201343b18841106e0084014895710b21d0c38d88552322215c3fb8033098a17dc00283c726460d2c02c855d065a062422886790ae21b0c40c869904aa1c7c43c875d013249ec089811b26d5016627084fb09ee045c249800c809b00d4018403789c2003201ac0352a2200d4019802912ae215c3fb8019000a013425d84d5006d013601a80510032204c40c802912ae215c3fb90f90f9252fc07a403580320134a9580350ba217542248725097500d6026952b0052255c42b87f7003217dc02c83c300c6186c114803500e212ec04185ef104253a2038c5f700520134a9584c50032007201ac5f70052255c42b806300b20134a958365006a106c00c92970eba145c95980710976069c4a282db06061ec41a8881901b6431a038cabf1026209440c4063809a54ac0198019000a157494b875d0abe0ce42244059805200cc262800505d2028a026c005006600a44ab88570fee00de01282e9264500d600c873f0ec900ce13d80290032255c42a91910066106c01a857101a6095440c40358066106c018c02909c200c2019c035006600a426280190bee12ec00e82c3003d00d600c80350066206201ac02912ae21548c8800504f60064347803505da2afc91a88130ae21d8c87b815302ba44d43ae40358d1e00a44ab88552322215c3fb8005051e09ec00c85f7004a0f1c991834b0aba08a401985710ec643dc34d929702a61d7420f815d0892204c33b823d00ea1204048403385ba001200cc04d003200a44ab88532156215c3fb919d122a1f043f484cb0bee1b1402c868f00c61e243bc803700e200942e98349078e092c4c889ab264600cc1c08407197a0c940d480dd0312072401a40718f1600142328679018612cc11780ff2432082425140378f160fe400284650cf2124c24a9219004a032405a82e70fb203fc01b896880c70064014895710a642ac02c804d07f20014232867910ae467448a87e90b7e467cad28493004a034490c80e701860324173886d0fb200dc2444059922a1fa440e85bf233e1f8c01280e70a390136014895710a642ac48a87430fd2132c2fb804d01be16fc8cf8059004a045c073810f05aa10c4ad285a8809b0064026881c80b3138403185be809b0064014895710aa1b143ca878b07da3f4c3758025016a03fa014c02900090066002801900531c140084019803e008c02886d1000a138400c8349004a12cc00b84650caa022c014804c8033255c42b87f7003e008c02886d1000a19e400c869b08ca1954048808b04ba15749918025096602ac014c07d01f1006601489150f82255c42b84e1003e0b1c011846f0bee1b1403b801719c6124c259920f004a12d42e983c7070201c400c402989c2008c02885f700520164031c493002d01662df920f0f2a01443e1402b8e0a0012009c4b30019003e31f802a800b02fc2708005001e014404f8abf00ae019c036806f005a021c14b8d890f1e01ec33f85e704d1003e002806d017e01ac007809700de004c025805702b255840324013817e0014007809700d617e409184e1049e0272007c00500d617e405f84e1001e012c257809c801f001402c805500d601b402b806f2ac20194009878102b201b4007806880270014036806f2ac2019434490f90fee205c3e481530aba05643048069018e155c1f682ff085e1f543c2800f8d5a00b2002c0bf000a004c3cf807300c6003c42986cb2156025406f823f02cd01ce2658094801f01cc00280130f3e219c43280bf09c2018c42991252156059c12b80590eda037c41a830d03de0fcc1a381b1035e1e841fa800f08c21f7c22a924309a609240fd9080812b126c3b64073800a004c3cf85f70f4a069c02c876d01be431c3794059893602fa009c0bf000a0164009849b1622214c855912510aa02f427080bb012621a44158829029a4a1416b808d03de0cd2009c059002602f421b4059817e001402c953910aa1fd48c8878b103a1ab44c285630f29016626580ea807b02ec14b8985103900ee01e80fe802702fc0028013162221548c885f70076016421887950d5a207202cc0bf000a)) (q (ReplayFast.packedGroup 5 0x131400288550f3e214c8928cc30c82193c3bb8857015a0ef405d82812aba072c135401780020c6c3cf82ab002e4ae409b955d0175005e00082ab063600240468017015a44d4a85931d025e07aa00bc0010636005c05d400f800200a4009831b0022131400288552322215c04280510046012c979865d2a1612cc012800f0ada133c3d2812d0911003e000834900a221cc007919d063606b42ed87fb0d96202c40293530346111414f803880530004009831b0022131400288532156215c8ce8493092a0094073801b87320b9c0008009073e157418d80b5002a007401095a50bb2482c3cf401580020052009c81900020c6c3798011098a001442b919d00120ae400d8493092a009422980b506a6089c21b83350bb2004a00dc0010022131418d85bf103a01440258721086e06b400d4021800600ec3dc401d88be000a00cc7a50f7242543cf401780061e7c096881c800b000c401800325421bca001c0010636000400181f3014d000e0008005053e19fc00182fb09664d4420583df2521000e000800500060e4403240038002001414f80030aba00648f34003802e000c02b81a5034e01ac0288066802f00040128021003a000c02b806f03e61cfc0088055005217f400b4029800207cc008800300ae176c28b806f212620348da801680430d2439f8054803b1b24042856f00cd0066000800300ae001417d80250bb60b9c004829f00de0ae40f9873f02fe0044042805501120f0c1a4837b0f82150400bc06b00a213bc033400380020014001829f001207ac19f81470085000e000806f036601ac002802d063601b4338828100050016000807b003200942eb831b00da19bc0378689002e001400482ab005a0a0400e81eb026e43cc20e8065055a49942ae9312803b000403780050636012c033825900da005c03d81b3036a01ac38b950b00c9006600084530009005e000800500322afc00b81f30636029400840198002005c033806b035601a4002806f03e6004405b805508b20c6c05240178002055c002c0010636005c034806f005a095403d805700da0a04344801902a609cc3c0919d000a4a4a00cc001005a01bc03682810032021c028806b04aa1c5c03282ad0d12015c932855d25264674421837880330004037806d0d1200b4140825500ae1f2c45787750aba15843bd806506ce054c139401780f6006400b80550ade021a00cc07b002e015401680570ce601bc12a856f16ea019c3c7944e802f01bc34a802d0ce6095428a86c707da19443c286ad00da000418d40138cde0df2002c55d0ac24a5c03240018026001402a800100610016009802d000a006402b803f0026) (q (ReplayFast.packedGroup 4 0x1e000801305860b24007831b0022020406580cf000e003400d8225275a01749128c8702860baa003c001000e0b0c164800909261034077841501ee01140178d210f8e04cc00082b503ce0c9478a401b80020054012800f01960b2418d800d275a104402e80f3258a0baa00ac0010592003c18d8009054a12cc006841108da0f641e940138002004c007831b002a0b3c2b3800d002f129403b40158026003c03b80b1000200240c840138002003c004801305a6032c07480488027000400f80130556003c18d82cf0196018402985672ad6480c00680f11545004e00780cb00920004004801305a6003c05080ae80270004007831b00120b3c0138013044a33340cf8d1b143e0f3a009c00f00220204000800f0636004481780ed20a9003e39f800300020044262831b000a21548c887f500261a3c007876d0126014440985710e8204b487b813f1309003e000802900261a3c18d8011098a0014429912510ae467400482b9001e036423c82032b7e1904012859d068a089c25980b506fa0054010400f8002004c18d8011098a001442990ab10ae467400784b306aa006a007c0010636004401485bf001e1e7c00984c5000a214c855912510aa1fd48c88777004a330c320864f002e007401192970aba00f2011c001004a0c6c00e85db0022) (ReplayFast.packedGroup 3 0x1800103e5000e0078007002e001c0078005000615bc03b4005801e023a001c001000a009418d800f00260b240068ccd044a000c00382c300120044065807700f2011c0fa805f1b3a26c49d6841108264894021820d1bea1d7c6288c3302a204643d691f0800b005400940038002001c00982c9001e0c6c0048493001a01dc6f4808f0182038c15c807900060a940708899073e0fa400582ef06ae152415340038002003c18d80130592001c03b80470182124c00680cb011e333411284b90586009402f93ad0822000c05d8005003a010c1518dc30e1a006477580c51039)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32140 : (runProg 6 (evenMask 217) (s32140,get4 s32140 0) p32140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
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
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h62 h64 h74 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s32140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,Z7674,(R u1 Z5 1)⟩,⟨Z1152,(R Z5283 u62 62),Z1152,Z1152⟩,⟨(R u121 Z2123 121),(R Z5864 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6935,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4232,Z7846,(R u78 Z269 78)⟩,⟨Z1398,(R Z5403 u90 90),Z1398,Z1398⟩,⟨Z2322,Z6274,Z2322,Z2322⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z710 15),Z4675,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,(R Z5530 u62 62),Z1773,Z1773⟩,⟨(R u128 Z2486 128),(R Z6558 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7340,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z982 4),Z5157,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,Z5789,Z1948,Z1948⟩,⟨Z2694,Z6791,Z2694,Z2694⟩,⟨Z3577,Z7472,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,Z7721,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,(R Z5308 u62 62),Z1178,Z1178⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨(R Z2885 u64 64),Z6976,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4309 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1485,(R Z5425 u91 91),Z1485,Z1485⟩,⟨(R u106 Z2379 106),Z6334,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u121 Z3039 121),Z7233,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4708,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1828 4),Z5569,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6634,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z7399,Z3351,Z3351⟩⟩,⟨⟨Z1018,Z5174,Z1018,Z1018⟩,⟨(R u103 Z2007 103),(R Z5812 u62 62),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2726 53),(R Z6830 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3613,(R Z7512 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,(R Z7763 u94 94),(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),(R Z5333 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2236,(R Z6062 u94 94),Z2236,Z2236⟩,⟨(R u57 Z2917 57),(R Z7005 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4491,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1638 96),(R Z5478 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2407,Z6406,Z2407,Z2407⟩,⟨(R u128 Z3097 128),(R Z7260 u31 31),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z888,(R Z5076 u90 90),Z888,Z888⟩,⟨(R u68 Z1864 68),Z5585,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2623,Z6692,Z2623,Z2623⟩,⟨Z3463,Z7426,Z3463,Z3463⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5190 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2029 103),(R Z5830 u62 62),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2745 117),Z6870,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3677,Z7555,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4143,Z7801,(R u65 Z207 65)⟩,⟨Z1289,(R Z5386 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2269 106),Z6202,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2938 121),Z7177,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4636,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1692 65),(R Z5498 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6478,Z2454,Z2454⟩,⟨(R (R Z3235 u31 31) u64 64),Z7287,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z940,(R Z5101 u91 91),Z940,Z940⟩,⟨(R u117 Z1914 117),(R Z5691 u62 62),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6758,Z2668,Z2668⟩,⟨Z3531,(R Z7447 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z1114,(R Z5221 u91 91),Z1114,Z1114⟩,⟨(R u103 Z2064 103),(R Z5848 u62 62),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2782 117),Z6912,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3733,Z7640,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,Z7682,(R u1 Z11 1)⟩,⟨Z1158,Z5292,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5868 u62 62),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6939,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4245 u62 62),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1410,(R Z5407 u90 90),Z1410,Z1410⟩,⟨Z2342,Z6286,Z2342,Z2342⟩,⟨(R u57 Z3003 57),(R Z7206 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4681,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1792 103),Z5554,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u128 Z2494 128),(R Z6580 u31 31),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 Z3311 128),(R (R Z7353 u31 31) u94 94),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u4 Z989 4),Z5162,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,Z5795,Z1961,Z1961⟩,⟨Z2705,Z6799,Z2705,Z2705⟩,⟨Z3585,Z7477,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3829,(R (R Z7733 u31 31) u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1182,(R Z5312 u62 62),Z1182,Z1182⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨Z2897,(R Z6983 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4361 u62 62) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1496 u94 94),(R Z5430 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2384 78),Z6350,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3072,(R Z7239 u31 31),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z4716 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),Z5573,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2582,Z6654,Z2582,Z2582⟩,⟨Z3357,Z7407,Z3357,Z3357⟩⟩,⟨⟨(R u53 Z1036 53),Z5178,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2012 103),(R Z5816 u62 62),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2731 53),(R (R Z6839 u31 31) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3635,(R (R Z7522 u31 31) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R Z7780 u31 31),(R u68 Z170 68)⟩,⟨(R u96 Z1222 96),(R (R Z5338 u62 62) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,Z6082,Z2240,Z2240⟩,⟨(R u57 Z2922 57),Z7013,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z4497,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5485 u91 91),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u15 Z2414 15),Z6422,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7266,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5085 u90 90),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u53 Z1879 53),Z5676,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2647,Z6716,Z2647,Z2647⟩,⟨Z3470,Z7431,Z3470,Z3470⟩⟩,⟨⟨Z1079,(R Z5203 u90 90),Z1079,Z1079⟩,⟨Z2046,(R Z5835 u62 62),Z2046,Z2046⟩,⟨(R u117 Z2750 117),Z6875,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3696,Z7567,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4164,Z7812,(R u65 Z214 65)⟩,⟨Z1310,(R Z5390 u90 90),Z1310,Z1310⟩,⟨(R u106 Z2279 106),Z6218,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2944 121),Z7182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4651,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R Z1734 u42 42),(R Z5502 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,(R Z6494 u94 94),Z2459,Z2459⟩,⟨(R u128 Z3245 128),Z7295,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z950,Z5110,Z950,Z950⟩,⟨Z1926,Z5695,Z1926,Z1926⟩,⟨Z2673,Z6764,Z2673,Z2673⟩,⟨Z3540,(R Z7451 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R Z1123 u94 94),Z5228,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2082,(R Z5852 u62 62),Z2082,Z2082⟩,⟨(R u117 Z2786 117),Z6917,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3739,(R Z7647 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R Z7701 u31 31),(R u65 Z24 65)⟩,⟨Z1165,Z5299,Z1165,Z1165⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z5872 u62 62),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6944,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4277 u90 90),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R Z5411 u90 90),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨(R u57 Z3013 57),Z7220,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4693,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u103 Z1803 103),Z5559,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u128 Z2499 128),(R Z6592 u31 31),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3325,(R Z7367 u31 31),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z1004 68),Z5166,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,(R Z5800 u62 62),Z1967,Z1967⟩,⟨Z2714,Z6803,Z2714,Z2714⟩,⟨Z3594,Z7483,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R (R Z7739 u31 31) u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1198,(R (R Z5320 u90 90) u91 91),Z1198,Z1198⟩,⟨Z2216,Z6022,Z2216,Z2216⟩,⟨Z2901,Z6990,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z371 68),Z4385,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1505,(R Z5448 u91 91),Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z6370,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u128 Z3083 128),Z7245,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4725,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),Z5577,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,Z6662,Z2601,Z2601⟩,⟨Z3375,(R Z7413 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u53 Z1043 53),Z5182,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2021 103),(R Z5821 u62 62),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2737 117),(R Z6845 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,(R Z7532 u31 31),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,(R Z7785 u31 31),(R u1 Z176 1)⟩,⟨Z1231,(R Z5356 u90 90),Z1231,Z1231⟩,⟨Z2249,Z6170,Z2249,Z2249⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4507 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5489 u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u103 Z2429 103),Z6442,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7273,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5090 u91 91),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R Z1893 u39 39),Z5681,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2659,Z6725,Z2659,Z2659⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩,⟨⟨Z1090,(R Z5207 u90 90),Z1090,Z1090⟩,⟨(R Z2053 u39 39),Z5839,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u53 Z2754 53),Z6902,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3719,Z7586,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z228,Z4175,Z7833,Z228⟩,⟨Z1349,(R (R Z5395 u62 62) u90 90),Z1349,Z1349⟩,⟨Z2299,Z6234,Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z7188,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4656,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1744,(R (R Z5506 u62 62) u91 91),Z1744,Z1744⟩,⟨Z2467,Z6518,Z2467,Z2467⟩,⟨(R u128 Z3293 128),Z7301,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z967 u91 91),Z5114,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1935,Z5699,Z1935,Z1935⟩,⟨Z2680,(R Z6783 u94 94),Z2680,Z2680⟩,⟨Z3548,(R Z7457 u31 31),Z3548,Z3548⟩⟩,⟨⟨(R Z1127 u94 94),Z5232,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),Z5856,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2805,(R Z6922 u94 94),Z2805,Z2805⟩,⟨Z3746,(R Z7656 u31 31),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,Z7708,(R u65 Z33 65)⟩,⟨Z1172,Z5303,Z1172,Z1172⟩,⟨(R u106 Z2183 106),Z5970,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2880 u64 64),Z6957,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4304 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1470 u31 31),(R (R Z5415 u62 62) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u62 62),Z6318,(R (R (R Z2374 u14 14) u42 42) u62 62),(R (R (R Z2374 u14 14) u42 42) u62 62)⟩,⟨(R u121 Z3027 121),(R Z7229 u31 31),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4700,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,(R Z5564 u62 62),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6614,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3335,Z7386,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5170 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,Z5806,Z1974,Z1974⟩,⟨Z2718,Z6823,Z2718,Z2718⟩,⟨Z3601,(R Z7503 u31 31),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R Z7755 u94 94),(R u4 Z153 4)⟩,⟨(R Z1208 u32 32),(R (R Z5324 u90 90) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨(R u128 Z2905 128),(R Z6998 u94 94),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4415 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1583 96),(R Z5453 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2401,Z6386,Z2401,Z2401⟩,⟨(R u128 Z3089 128),(R Z7253 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z879,Z5067,Z879,Z879⟩,⟨(R u68 Z1859 68),Z5581,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2608,Z6678,Z2608,Z2608⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨(R u117 Z1059 117),Z5186,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2025 103),Z5825,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2741 117),(R Z6853 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3663,(R Z7536 u31 31),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3885,(R Z7791 u31 31),(R u1 Z186 1)⟩,⟨(R u57 Z1248 57),(R (R Z5361 u62 62) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2265 u42 42),Z6186,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2934 121),Z7034,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z599,Z4604,Z599,Z599⟩,⟨(R u1 Z1668 1),(R Z5493 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2439,Z6462,Z2439,Z2439⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨Z928,(R Z5097 u91 91),Z928,Z928⟩,⟨(R u117 Z1907 117),Z5687,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,Z6750,Z2663,Z2663⟩,⟨Z3503,Z7441,Z3503,Z3503⟩⟩,⟨⟨Z1101,(R Z5216 u91 91),Z1101,Z1101⟩,⟨(R u103 Z2059 103),Z5843,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2760 53),(R Z6907 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3727,Z7609,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4183 u62 62),Z7838,(R Z254 u14 14)⟩,⟨(R Z1367 u31 31),(R Z5399 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2318,(R Z6258 u31 31),Z2318,Z2318⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7192 u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4663,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u106 Z1752 106),Z5526,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2478 u64 64),(R Z6542 u94 94),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7309,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),Z5134,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1944,Z5704,Z1944,Z1944⟩,⟨Z2690,Z6787,Z2690,Z2690⟩,⟨Z3568,Z7464,Z3568,Z3568⟩⟩,⟨⟨Z1132,Z5251,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5860 u62 62),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2810 53),Z6929,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3758,Z7663,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,Z7675,(R u1 Z7 1)⟩,⟨(R Z1153 u31 31),Z5285,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2126 121),Z5865,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6936 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4236,Z7849,(R u78 Z274 78)⟩,⟨Z1403,(R Z5404 u90 90),Z1403,Z1403⟩,⟨Z2325,Z6278,Z2325,Z2325⟩,⟨(R u57 Z3000 57),Z7198,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4676,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1787 u39 39),Z5531,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u128 Z2488 128),(R Z6562 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7344 u31 31),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z984 4),Z5158,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,Z5790,Z1949,Z1949⟩,⟨Z2697,(R Z6796 u94 94),Z2697,Z2697⟩,⟨Z3578,Z7474,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7727,Z88⟩,⟨Z1179,Z5309,Z1179,Z1179⟩,⟨Z2198,(R Z5990 u94 94),Z2198,Z2198⟩,⟨(R u128 Z2893 128),Z6977,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4348 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1487,(R Z5427 u91 91),Z1487,Z1487⟩,⟨(R u106 Z2380 106),Z6338,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3050 u91 91),Z7234,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4712,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1831 4),(R Z5570 u62 62),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2560,Z6638,Z2560,Z2560⟩,⟨Z3352,Z7400,Z3352,Z3352⟩⟩,⟨⟨Z1023,Z5175,Z1023,Z1023⟩,⟨(R u103 Z2008 103),Z5813,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2727 53),Z6831,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3620,Z7516,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R Z7764 u94 94),(R u68 Z162 68)⟩,⟨(R u96 Z1216 96),(R Z5334 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨(R u57 Z2918 57),(R Z7006 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z503,Z4492,Z503,Z503⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5479 u62 62) u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u15 Z2408 15),(R Z6410 u94 94),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3102,(R Z7261 u31 31),Z3102,Z3102⟩⟩,⟨⟨Z894,(R Z5079 u90 90),Z894,Z894⟩,⟨Z1865,(R Z5586 u62 62),Z1865,Z1865⟩,⟨Z2634,Z6694,Z2634,Z2634⟩,⟨Z3465,Z7428,Z3465,Z3465⟩⟩,⟨⟨Z1070,Z5191,Z1070,Z1070⟩,⟨Z2030,Z5832,Z2030,Z2030⟩,⟨(R u117 Z2747 117),Z6871,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3690,Z7558,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4153,Z7803,(R u65 Z208 65)⟩,⟨Z1293,(R Z5387 u90 90),Z1293,Z1293⟩,⟨(R u106 Z2270 106),Z6206,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2939 121),(R Z7178 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4641 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),(R Z5499 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,Z6481,Z2455,Z2455⟩,⟨(R Z3237 u31 31),Z7288,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z941,Z5103,Z941,Z941⟩,⟨(R u117 Z1917 117),Z5692,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2669,Z6759,Z2669,Z2669⟩,⟨Z3536,(R Z7448 u94 94),Z3536,Z3536⟩⟩,⟨⟨Z1115,Z5223,Z1115,Z1115⟩,⟨(R u103 Z2066 103),Z5849,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2783 117),Z6913,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3735,Z7641,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3784,(R (R Z7688 u31 31) u94 94),(R u1 Z14 1)⟩,⟨Z1160,Z5293,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5869 u62 62),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2845 117),Z6940,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4247 u62 62),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1419 u32 32),(R Z5408 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,Z6294,Z2344,Z2344⟩,⟨(R u57 Z3010 57),Z7212,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4683,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1796 103),Z5555,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 Z2496 128),(R Z6582 u31 31),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3317,(R Z7359 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z990 4),(R Z5163 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z5796,Z1962,Z1962⟩,⟨Z2706,Z6800,Z2706,Z2706⟩,⟨Z3589,Z7479,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R (R Z7735 u31 31) u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R (R Z5313 u90 90) u91 91),Z1186,Z1186⟩,⟨Z2213,Z6010,Z2213,Z2213⟩,⟨Z2898,Z6987,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4363 u62 62) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1497 u94 94),(R Z5445 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2385 106),Z6354,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3073 u64 64),Z7242,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4721 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z5574,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2585,Z6656,Z2585,Z2585⟩,⟨Z3359,Z7408,Z3359,Z3359⟩⟩,⟨⟨(R u53 Z1038 53),Z5179,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2013 103),Z5817,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2732 53),(R Z6842 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3639,(R Z7525 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3868,(R Z7782 u31 31),(R u68 Z173 68)⟩,⟨(R u96 Z1223 96),(R Z5339 u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,Z6086,Z2241,Z2241⟩,⟨(R u57 Z2926 57),Z7018,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4499,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u96 Z1649 96),(R (R Z5486 u62 62) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2417 15),Z6426,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7268,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z5086 u62 62) u90 90),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u53 Z1881 53),Z5677,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2648,Z6717,Z2648,Z2648⟩,⟨Z3471,Z7432,Z3471,Z3471⟩⟩,⟨⟨Z1081,(R Z5204 u90 90),Z1081,Z1081⟩,⟨Z2047,Z5836,Z2047,Z2047⟩,⟨(R u117 Z2751 117),Z6878,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3701,Z7575,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4167,Z7818,(R u65 Z218 65)⟩,⟨(R Z1311 u10 10),(R Z5391 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 Z2282 106),Z6222,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2945 121),Z7184,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4652,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1736 u42 42),(R Z5503 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2461,(R Z6498 u31 31),Z2461,Z2461⟩,⟨(R u128 Z3246 128),Z7296,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z956,Z5111,Z956,Z956⟩,⟨Z1929,(R Z5696 u62 62),Z1929,Z1929⟩,⟨Z2677,Z6776,Z2677,Z2677⟩,⟨Z3543,(R Z7453 u31 31),Z3543,Z3543⟩⟩,⟨⟨(R Z1124 u94 94),Z5229,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z6919,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3741,(R Z7648 u94 94),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3792,(R Z7702 u31 31),(R u65 Z26 65)⟩,⟨Z1166,Z5300,Z1166,Z1166⟩,⟨(R u106 (R u74 Z2178 74) 106),Z5954,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨Z2859,Z6948,Z2859,Z2859⟩⟩,⟨⟨Z334,(R Z4287 u90 90),Z334,Z334⟩,⟨Z1447,(R Z5412 u90 90),Z1447,Z1447⟩,⟨Z2348,Z6306,Z2348,Z2348⟩,⟨(R u57 Z3014 57),Z7224,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4696,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨Z1805,Z5561,Z1805,Z1805⟩,⟨Z2502,(R Z6594 u31 31),Z2502,Z2502⟩,⟨Z3327,(R Z7368 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z1006 68),Z5167,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,Z5801,Z1971,Z1971⟩,⟨Z2715,Z6814,Z2715,Z2715⟩,⟨Z3595,Z7484,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R Z7742 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1203 u32 32),(R (R Z5321 u90 90) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨(R u128 Z2902 128),(R (R Z6992 u31 31) u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z372 68),Z4408,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),(R Z5450 u91 91),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6374,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u128 Z3084 128),Z7246,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4729 u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1853 68),Z5578,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z6664,Z2602,Z2602⟩,⟨Z3378,(R Z7414 u31 31),Z3378,Z3378⟩⟩,⟨⟨(R u117 Z1053 117),Z5183,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2022 103),Z5822,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2738 117),(R Z6846 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3647,(R Z7533 u31 31),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3882,(R Z7787 u31 31),(R u1 Z180 1)⟩,⟨Z1235,(R Z5357 u90 90),Z1235,Z1235⟩,⟨Z2261,Z6174,Z2261,Z2261⟩,⟨(R u121 Z2930 121),Z7029,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4508 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5490 u91 91),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u103 Z2432 103),Z6450,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3195 128),Z7274,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z917,(R Z5094 u91 91),Z917,Z917⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5684,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2660,Z6728,Z2660,Z2660⟩,⟨Z3491,Z7438,Z3491,Z3491⟩⟩,⟨⟨Z1093,(R Z5208 u91 91),Z1093,Z1093⟩,⟨Z2056,Z5840,Z2056,Z2056⟩,⟨(R u53 Z2756 53),Z6904,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3722,(R Z7599 u31 31),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4177,Z7834,(R Z249 u14 14)⟩,⟨(R Z1363 u31 31),(R Z5396 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2300,Z6238,Z2300,Z2300⟩,⟨(R u57 Z2955 57),Z7189,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4659,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u106 Z1746 106),(R Z5507 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2469,Z6526,Z2469,Z2469⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7303,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z968 u91 91),Z5130,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1937,(R Z5700 u62 62),Z1937,Z1937⟩,⟨Z2683,(R Z6784 u31 31),Z2683,Z2683⟩,⟨Z3550,(R Z7458 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R Z1128 u94 94),(R Z5233 u62 62),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2100 57),Z5857,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,(R Z6923 u31 31),Z2806,Z2806⟩,⟨Z3747,(R Z7657 u31 31),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3803,Z7710,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1175,(R Z5305 u62 62),Z1175,Z1175⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨(R Z2881 u64 64),(R Z6962 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4305 u62 62) u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1471 u31 31),(R Z5416 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2375 106),Z6322,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 Z3028 121),Z7230,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4701 u62 62),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1822 4),Z5566,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6618,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z7389,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z1013 68),Z5171,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,Z5807,Z1975,Z1975⟩,⟨(R u53 Z2721 53),Z6824,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3602,Z7507,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R Z7757 u94 94),(R u4 Z154 4)⟩,⟨(R u96 Z1210 96),(R (R (R Z5325 u62 62) u90 90) u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2223,Z6050,Z2223,Z2223⟩,⟨Z2908,(R Z7002 u31 31),Z2908,Z2908⟩⟩,⟨⟨Z384,(R Z4416 u62 62),Z384,Z384⟩,⟨(R u96 Z1588 96),(R Z5474 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2402,Z6390,Z2402,Z2402⟩,⟨(R u128 Z3090 128),(R Z7254 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z882,Z5069,Z882,Z882⟩,⟨(R u68 Z1860 68),(R Z5582 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2610,Z6680,Z2610,Z2610⟩,⟨Z3385,Z7423,Z3385,Z3385⟩⟩,⟨⟨(R u117 Z1062 117),Z5187,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2026 103),(R Z5826 u62 62),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2742 117),Z6860,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3671,(R Z7537 u31 31),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3886,(R Z7792 u31 31),(R u1 Z187 1)⟩,⟨(R u57 Z1253 57),(R Z5362 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2266 u42 42),Z6190,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2935 121),Z7173,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4616 u62 62),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u1 Z1672 1),(R Z5495 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2441 103),Z6466,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3232 u64 64),Z7281,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z932,(R Z5098 u91 91),Z932,Z932⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5688,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,⟨Z3505,Z7442,Z3505,Z3505⟩⟩,⟨⟨Z1103,(R Z5218 u91 91),Z1103,Z1103⟩,⟨(R u103 Z2060 103),Z5844,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2763 53),(R Z6908 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3729,Z7628,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z4184 u62 62),Z7840,(R u78 Z262 78)⟩,⟨Z1394,(R Z5400 u90 90),Z1394,Z1394⟩,⟨Z2319,Z6262,Z2319,Z2319⟩,⟨(R u121 Z2977 121),(R Z7193 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4664,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u106 Z1755 106),Z5527,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2479 u64 64),(R Z6546 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7323 u31 31),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z976 4),Z5135,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z5705 u62 62),Z1945,Z1945⟩,⟨Z2691,Z6788,Z2691,Z2691⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩,⟨⟨Z1135,Z5255,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5861,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2817 53),Z6930,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3759,Z7667,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,Z7678,(R u1 Z8 1)⟩,⟨(R Z1154 u31 31),Z5289,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 Z2164 106),(R Z5866 u62 62),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2836 117),(R Z6937 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z277 u66 66),Z4240,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1404,(R Z5405 u90 90),Z1404,Z1404⟩,⟨Z2334,Z6282,Z2334,Z2334⟩,⟨(R u57 Z3001 57),Z7199,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4679,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1788 u39 39),Z5551,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 Z2490 128),(R Z6570 u31 31),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7350,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z986 4),Z5159,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1950,Z5792,Z1950,Z1950⟩,⟨Z2701,(R Z6797 u31 31),Z2701,Z2701⟩,⟨Z3579,Z7475,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3827,Z7728,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1180,(R Z5310 u62 62),Z1180,Z1180⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨(R u128 Z2894 128),Z6978,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4352 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1490,(R Z5428 u91 91),Z1490,Z1490⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6340,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3052,Z7235,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),(R Z4713 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5571,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2576,Z6642,Z2576,Z2576⟩,⟨Z3353,(R Z7402 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5176 u62 62),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2010 103),(R Z5814 u62 62),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2728 53),Z6833,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3632,Z7518,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3863,(R Z7770 u31 31),(R u68 Z163 68)⟩,⟨(R u96 Z1217 96),(R Z5336 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨(R u57 Z2920 57),(R Z7007 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4493,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1640 96),(R Z5482 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2411 15),(R Z6414 u31 31),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7262 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z897,(R Z5082 u90 90),Z897,Z897⟩,⟨Z1871,Z5673,Z1871,Z1871⟩,⟨Z2635,Z6702,Z2635,Z2635⟩,⟨Z3467,Z7429,Z3467,Z3467⟩⟩,⟨⟨Z1076,(R Z5192 u62 62),Z1076,Z1076⟩,⟨Z2042,(R Z5833 u62 62),Z2042,Z2042⟩,⟨(R u117 Z2748 117),Z6872,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3691,Z7561,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4159,Z7805,(R u65 Z212 65)⟩,⟨Z1299,(R (R Z5388 u62 62) u90 90),Z1299,Z1299⟩,⟨(R u106 Z2271 106),Z6210,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2942 121),(R Z7179 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4643 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,(R Z5500 u91 91),Z1706,Z1706⟩,⟨Z2456,Z6482,Z2456,Z2456⟩,⟨(R u128 Z3243 128),Z7290,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z944,Z5108,Z944,Z944⟩,⟨Z1924,Z5693,Z1924,Z1924⟩,⟨Z2671,Z6760,Z2671,Z2671⟩,⟨Z3538,(R Z7449 u94 94),Z3538,Z3538⟩⟩,⟨⟨Z1118,Z5226,Z1118,Z1118⟩,⟨Z2068,(R Z5850 u62 62),Z2068,Z2068⟩,⟨(R u117 Z2784 117),Z6914,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3737,(R (R Z7643 u31 31) u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R Z7691 u94 94),(R u1 Z16 1)⟩,⟨Z1161,Z5295,Z1161,Z1161⟩,⟨(R u106 (R u74 Z2175 74) 106),Z5870,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6942,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4248 u62 62),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1420 u32 32),(R Z5409 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z6298,Z2345,Z2345⟩,⟨(R u57 Z3011 57),Z7213,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4684,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1797 103),Z5556,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u128 Z2497 128),(R Z6588 u31 31),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3319,(R Z7365 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z999 68),Z5164,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z5798,Z1963,Z1963⟩,⟨Z2707,Z6801,Z2707,Z2707⟩,⟨Z3591,Z7480,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R (R Z7736 u31 31) u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1192,(R (R Z5315 u90 90) u91 91),Z1192,Z1192⟩,⟨Z2214,Z6014,Z2214,Z2214⟩,⟨(R u128 Z2899 128),Z6988,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4364 u62 62) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1498 u94 94),(R Z5446 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6358,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3074 u64 64),Z7243,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4723 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z5575 u62 62),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2598,Z6658,Z2598,Z2598⟩,⟨Z3372,Z7409,Z3372,Z3372⟩⟩,⟨⟨(R u53 Z1039 53),Z5180,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2016 103),Z5819,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2735 53),(R Z6843 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R Z7526 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3875,(R Z7783 u31 31),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u96 Z1226 96),(R Z5354 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨(R u57 Z2927 57),Z7023,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4504,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5487 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u15 Z2420 15),Z6430,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7269,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z5087 u90 90),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u53 Z1888 53),(R Z5678 u62 62),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2649,Z6719,Z2649,Z2649⟩,⟨Z3472,(R Z7434 u94 94),Z3472,Z3472⟩⟩,⟨⟨Z1087,(R Z5205 u90 90),Z1087,Z1087⟩,⟨Z2050,(R Z5837 u62 62),Z2050,Z2050⟩,⟨(R u117 Z2752 117),Z6879,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3716,Z7576,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4168,Z7827,(R u65 Z219 65)⟩,⟨(R Z1312 u10 10),(R Z5393 u90 90),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R Z2293 u76 76),Z6224,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2946,Z7185,Z2946,Z2946⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4653,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R Z1738 u42 42),(R (R Z5504 u62 62) u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2463,Z6510,Z2463,Z2463⟩,⟨(R u128 Z3247 128),(R Z7297 u94 94),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z964 u91 91),Z5112,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1931,Z5697,Z1931,Z1931⟩,⟨Z2678,Z6779,Z2678,Z2678⟩,⟨Z3546,(R Z7455 u31 31),Z3546,Z3546⟩⟩,⟨⟨Z1125,Z5230,Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z5854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2788 117),Z6920,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3743,(R Z7649 u94 94),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7703 u31 31),(R u65 Z29 65)⟩,⟨Z1167,(R Z5301 u62 62),Z1167,Z1167⟩,⟨(R u106 (R u74 Z2180 74) 106),Z5962,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z2866,(R Z6950 u31 31),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z335 4),(R Z4293 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1455,(R (R Z5413 u62 62) u90 90),Z1455,Z1455⟩,⟨Z2350,(R Z6310 u94 94),Z2350,Z2350⟩,⟨(R u57 Z3015 57),Z7227,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4697,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u103 Z1808 103),Z5562,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,Z7374,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z1008 68),Z5168,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,Z5802,Z1972,Z1972⟩,⟨Z2716,(R Z6820 u31 31),Z2716,Z2716⟩,⟨Z3596,Z7486,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3840,(R Z7746 u94 94),(R u4 Z144 4)⟩,⟨Z1205,(R (R Z5322 u90 90) u91 91),Z1205,Z1205⟩,⟨Z2220,Z6038,Z2220,Z2220⟩,⟨(R u128 Z2903 128),(R Z6996 u94 94),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4409,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R Z5451 u91 91),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6378,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u128 Z3085 128),(R (R Z7248 u31 31) u94 94),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z859,(R Z4731 u62 62),Z859,Z859⟩,⟨(R u68 Z1854 68),(R Z5579 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2605,Z6666,Z2605,Z2605⟩,⟨Z3380,Z7417,Z3380,Z3380⟩⟩,⟨⟨(R u117 Z1056 117),Z5184,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2023 103),Z5823,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2739 117),(R Z6850 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3649,(R Z7534 u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3883,(R Z7788 u31 31),(R u1 Z181 1)⟩,⟨(R u57 Z1239 57),(R Z5359 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2263 u42 42),Z6178,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2932 121),Z7031,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4592,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z5491 u91 91),Z1659,Z1659⟩,⟨(R u103 Z2435 103),(R Z6454 u94 94),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 Z3198 128),Z7275,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z922,(R Z5095 u91 91),Z922,Z922⟩,⟨(R u117 Z1903 117),(R Z5685 u62 62),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z6748,Z2661,Z2661⟩,⟨Z3495,Z7439,Z3495,Z3495⟩⟩,⟨⟨Z1098,(R Z5213 u91 91),Z1098,Z1098⟩,⟨(R u103 Z2057 103),(R Z5841 u62 62),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2757 53),Z6905,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3724,(R Z7601 u31 31),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4179,Z7835,(R Z250 u14 14)⟩,⟨(R Z1364 u31 31),(R Z5397 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2302,Z6246,Z2302,Z2302⟩,⟨(R u121 Z2973 121),Z7190,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z4660,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨(R u106 Z1749 106),(R (R Z5508 u62 62) u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2472,(R (R Z6534 u31 31) u94 94),Z2472,Z2472⟩,⟨(R u128 Z3295 128),Z7304,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R Z969 u91 91),Z5131,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1939,Z5702,Z1939,Z1939⟩,⟨Z2684,Z6785,Z2684,Z2684⟩,⟨Z3563,(R Z7459 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z1129,Z5234,Z1129,Z1129⟩,⟨(R u57 Z2102 57),(R Z5858 u62 62),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6924,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3749,(R Z7658 u31 31),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,Z7719,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,Z5306,Z1176,Z1176⟩,⟨Z2193,Z5978,Z2193,Z2193⟩,⟨(R Z2883 u64 64),Z6968,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4307 u62 62) u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1472,(R (R Z5417 u62 62) u90 90),Z1472,Z1472⟩,⟨Z2377,Z6326,Z2377,Z2377⟩,⟨(R u121 Z3036 121),Z7231,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4704 u62 62),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),Z5567,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6622,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,Z7392,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z1015 68),Z5172,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z5809 u62 62),Z1976,Z1976⟩,⟨(R u53 Z2724 53),Z6825,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3603,Z7509,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,(R Z7759 u94 94),(R u4 Z156 4)⟩,⟨Z1211,(R (R Z5326 u90 90) u91 91),Z1211,Z1211⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨(R u57 Z2914 57),(R Z7003 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4487,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1594,(R Z5476 u91 91),Z1594,Z1594⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,⟨(R u128 Z3095 128),(R Z7257 u31 31),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z885,(R Z5071 u62 62),Z885,Z885⟩,⟨(R u68 Z1862 68),Z5583,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2611,Z6682,Z2611,Z2611⟩,⟨Z3427,(R Z7424 u94 94),Z3427,Z3427⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5188 u62 62),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2027 103),Z5827,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2743 117),Z6865,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3674,Z7542,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4127 u90 90),(R Z7794 u31 31),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z5382 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,(R Z6194 u94 94),Z2267,Z2267⟩,⟨(R u121 Z2936 121),Z7175,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4624,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u1 Z1677 1),(R Z5496 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u103 Z2444 103),Z6470,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7284,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z935,(R Z5099 u91 91),Z935,Z935⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5689,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2666,(R Z6755 u31 31),Z2666,Z2666⟩,⟨Z3506,(R (R Z7444 u31 31) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1105,(R Z5219 u91 91),Z1105,Z1105⟩,⟨(R u103 Z2061 103),(R Z5845 u62 62),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2780 117),Z6909,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3730,(R Z7633 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4188,Z7843,(R u78 Z263 78)⟩,⟨Z1396,(R (R Z5401 u62 62) u90 90),Z1396,Z1396⟩,⟨Z2320,Z6266,Z2320,Z2320⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7194,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4668 u62 62),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1761 u66 66),Z5528,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u128 Z2483 128),(R Z6550 u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7329,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R u4 Z978 4),(R Z5136 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1946,Z5706,Z1946,Z1946⟩,⟨Z2692,Z6789,Z2692,Z2692⟩,⟨Z3574,Z7466,Z3574,Z3574⟩⟩,⟨⟨Z1139,(R Z5256 u62 62),Z1139,Z1139⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5862 u62 62),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2819 53),Z6933,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3762,Z7668,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3780,Z7679,(R u1 Z10 1)⟩,⟨(R Z1155 u31 31),(R Z5290 u62 62),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z5867,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2843 117),Z6938,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z281,Z4244,Z281,Z281⟩,⟨Z1409,(R (R Z5406 u62 62) u90 90),Z1409,Z1409⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨(R u57 Z3002 57),Z7200,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4680,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R u128 Z2492 128),(R Z6578 u31 31),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7351,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z987 4),Z5161,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,(R Z5794 u62 62),Z1954,Z1954⟩,⟨Z2704,Z6798,Z2704,Z2704⟩,⟨Z3583,Z7476,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3828,Z7730,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1181,Z5311,Z1181,Z1181⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨(R u128 Z2896 128),Z6979,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4356 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1495 u94 94),(R (R Z5429 u62 62) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2383 78),Z6342,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3068,Z7236,Z3068,Z3068⟩⟩,⟨⟨Z833,(R Z4715 u62 62),Z833,Z833⟩,⟨(R u4 Z1834 4),Z5572,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2581,Z6646,Z2581,Z2581⟩,⟨Z3355,Z7405,Z3355,Z3355⟩⟩,⟨⟨(R u53 Z1032 53),Z5177,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2011 103),Z5815,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2729 53),Z6835,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3633,Z7520,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3864,(R Z7779 u31 31),(R u68 Z169 68)⟩,⟨(R u96 Z1219 96),(R Z5337 u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨(R u57 Z2921 57),Z7010,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,Z4496,Z517,Z517⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5484 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2413,Z6418,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7263 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z903,(R Z5084 u90 90),Z903,Z903⟩,⟨(R u53 Z1877 53),Z5674,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2639,Z6714,Z2639,Z2639⟩,⟨Z3469,Z7430,Z3469,Z3469⟩⟩,⟨⟨Z1077,(R Z5194 u90 90),Z1077,Z1077⟩,⟨Z2044,Z5834,Z2044,Z2044⟩,⟨(R u117 Z2749 117),Z6874,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3692,Z7562,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4163,Z7809,(R u65 Z213 65)⟩,⟨Z1301,(R Z5389 u90 90),Z1301,Z1301⟩,⟨Z2276,Z6214,Z2276,Z2276⟩,⟨(R u121 Z2943 121),Z7180,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z4644 u62 62),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1712,(R (R Z5501 u62 62) u91 91),Z1712,Z1712⟩,⟨Z2458,Z6486,Z2458,Z2458⟩,⟨(R u128 Z3244 128),Z7294,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z947,Z5109,Z947,Z947⟩,⟨Z1925,Z5694,Z1925,Z1925⟩,⟨Z2672,Z6761,Z2672,Z2672⟩,⟨Z3539,(R Z7450 u94 94),Z3539,Z3539⟩⟩,⟨⟨Z1121,Z5227,Z1121,Z1121⟩,⟨Z2072,Z5851,Z2072,Z2072⟩,⟨(R u117 Z2785 117),Z6915,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3738,(R Z7646 u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,(R Z7699 u31 31),(R u1 Z18 1)⟩,⟨Z1163,(R Z5296 u62 62),Z1163,Z1163⟩,⟨(R u106 Z2176 106),(R Z5871 u62 62),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2847 117),Z6943,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u103 Z323 103),Z4252,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1438 96),(R (R Z5410 u62 62) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2346,Z6301,Z2346,Z2346⟩,⟨(R u57 Z3012 57),(R Z7218 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4688 u62 62),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u103 Z1802 103),(R Z5557 u62 62),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2498,(R Z6590 u31 31),Z2498,Z2498⟩,⟨Z3321,(R Z7366 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z1002 68),Z5165,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z5799,Z1966,Z1966⟩,⟨Z2713,Z6802,Z2713,Z2713⟩,⟨Z3593,Z7481,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,(R (R Z7738 u31 31) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1195,(R (R Z5319 u90 90) u91 91),Z1195,Z1195⟩,⟨Z2215,Z6018,Z2215,Z2215⟩,⟨(R u128 Z2900 128),Z6989,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4376,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1499,(R Z5447 u91 91),Z1499,Z1499⟩,⟨(R u78 Z2389 78),(R Z6362 u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3075 u64 64),Z7244,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4724 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2599,Z6660,Z2599,Z2599⟩,⟨Z3373,Z7411,Z3373,Z3373⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5181 u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2018 103),Z5820,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2736 53),(R Z6844 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,(R Z7528 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z3880,(R Z7784 u31 31),Z175⟩,⟨(R u96 Z1228 96),(R Z5355 u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z6094,Z2248,Z2248⟩,⟨(R u57 Z2928 57),Z7024,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4505 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5488 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2428,Z6434,Z2428,Z2428⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7272,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5088 u91 91),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u53 Z1891 53),Z5679,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2658,(R Z6722 u31 31),Z2658,Z2658⟩,⟨Z3486,(R Z7435 u31 31),Z3486,Z3486⟩⟩,⟨⟨Z1088,(R (R Z5206 u62 62) u90 90),Z1088,Z1088⟩,⟨(R Z2052 u39 39),Z5838,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2753,Z6901,Z2753,Z2753⟩,⟨Z3718,Z7582,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z225,Z4171,Z7828,Z225⟩,⟨(R Z1313 u10 10),(R Z5394 u90 90),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2295,Z6226,Z2295,Z2295⟩,⟨(R u57 Z2948 57),Z7186,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z4655,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u106 Z1743 106),(R Z5505 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2465,Z6514,Z2465,Z2465⟩,⟨Z3263,(R Z7298 u31 31),Z3263,Z3263⟩⟩,⟨⟨Z966,(R Z5113 u62 62),Z966,Z966⟩,⟨Z1933,Z5698,Z1933,Z1933⟩,⟨Z2679,Z6781,Z2679,Z2679⟩,⟨Z3547,(R Z7456 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R Z1126 u94 94),Z5231,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),(R Z5855 u62 62),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2789 117),Z6921,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3745,(R Z7654 u31 31),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,Z7706,(R u65 Z30 65)⟩,⟨Z1169,Z5302,Z1169,Z1169⟩,⟨(R u106 (R u74 Z2182 74) 106),Z5966,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2878,Z6954,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),(R Z4296 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1469 u31 31),(R Z5414 u90 90),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R (R Z2373 u14 14) u42 42) u62 62),(R Z6314 u31 31),(R (R (R Z2373 u14 14) u42 42) u62 62),(R (R (R Z2373 u14 14) u42 42) u62 62)⟩,⟨(R u121 Z3026 121),(R Z7228 u94 94),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z758,Z4699,Z758,Z758⟩,⟨Z1815,Z5563,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6606,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3333,Z7385,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z1010 68),Z5169,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z5805 u62 62),Z1973,Z1973⟩,⟨Z2717,Z6821,Z2717,Z2717⟩,⟨Z3599,Z7501,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3841,(R Z7754 u94 94),(R u4 Z146 4)⟩,⟨(R Z1207 u32 32),(R (R Z5323 u90 90) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2221,Z6042,Z2221,Z2221⟩,⟨Z2904,(R Z6997 u94 94),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z378 68),(R Z4413 u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1581 96),(R (R Z5452 u62 62) u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u78 Z2394 78),Z6382,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3088,(R Z7252 u94 94),Z3088,Z3088⟩⟩,⟨⟨Z864,(R Z4732 u62 62),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5580,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2607,Z6674,Z2607,Z2607⟩,⟨Z3382,Z7418,Z3382,Z3382⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5185 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2024 103),Z5824,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2740 117),(R Z6851 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3651,(R Z7535 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3884,(R Z7789 u31 31),(R u1 Z182 1)⟩,⟨(R u57 Z1242 57),(R Z5360 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2264 u42 42),Z6182,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2933 121),Z7032,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u1 Z1663 1),(R (R Z5492 u62 62) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),(R Z6458 u31 31),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R Z3209 u94 94),Z7279,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z924,(R Z5096 u91 91),Z924,Z924⟩,⟨(R u117 Z1905 117),Z5686,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,Z6749,Z2662,Z2662⟩,⟨Z3498,Z7440,Z3498,Z3498⟩⟩,⟨⟨Z1099,(R Z5215 u91 91),Z1099,Z1099⟩,⟨(R u103 Z2058 103),Z5842,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2759 53),Z6906,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3726,(R Z7602 u31 31),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4181 u62 62),Z7837,(R Z253 u14 14)⟩,⟨(R Z1366 u31 31),(R Z5398 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2316,(R Z6254 u94 94),Z2316,Z2316⟩,⟨(R u121 Z2974 121),Z7191,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z4661,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R Z2475 u64 64),(R Z6538 u94 94),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7305,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z970,Z5132,Z970,Z970⟩,⟨Z1942,(R Z5703 u62 62),Z1942,Z1942⟩,⟨Z2689,Z6786,Z2689,Z2689⟩,⟨Z3566,Z7462,Z3566,Z3566⟩⟩,⟨⟨Z1130,Z5250,Z1130,Z1130⟩,⟨(R Z2105 u42 42),Z5859,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2808 53),Z6928,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3756,Z7661,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3808,Z7720,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1177,Z5307,Z1177,Z1177⟩,⟨Z2194,Z5982,Z2194,Z2194⟩,⟨(R Z2884 u64 64),(R Z6973 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4308 u62 62) u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1473 u31 31),(R Z5424 u91 91),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u78 Z2378 78),Z6330,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3037 121),Z7232,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4705,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1827 4),Z5568,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6630,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,Z7395,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z1016 68),Z5173,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2005 103),Z5811,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2725 53),Z6826,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3604,Z7510,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R Z7760 u94 94),(R u4 Z158 4)⟩,⟨Z1212,(R Z5328 u90 90),Z1212,Z1212⟩,⟨Z2233,Z6058,Z2233,Z2233⟩,⟨(R u57 Z2916 57),(R Z7004 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4488,Z493,Z493⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5477 u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u15 Z2405 15),Z6402,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R u128 Z3096 128),(R Z7259 u31 31),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z887,(R (R Z5073 u90 90) u91 91),Z887,Z887⟩,⟨(R u68 Z1863 68),(R Z5584 u62 62),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,⟨Z3462,(R Z7425 u31 31),Z3462,Z3462⟩⟩,⟨⟨(R u117 Z1067 117),Z5189,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2028 103),Z5829,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2744 117),Z6869,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3675,Z7543,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4135,Z7797,(R u65 Z206 65)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5383 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R Z2268 u42 42),(R Z6197 u31 31),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2937 121),Z7176,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4629,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1689 65),(R (R Z5497 u62 62) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),Z6474,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7285,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z938,(R (R Z5100 u62 62) u91 91),Z938,Z938⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5690,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2667,Z6756,Z2667,Z2667⟩,⟨Z3530,(R Z7446 u94 94),Z3530,Z3530⟩⟩,⟨⟨Z1108,(R (R Z5220 u62 62) u91 91),Z1108,Z1108⟩,⟨(R u103 Z2062 103),Z5847,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2781 117),Z6910,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3732,Z7639,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u78 Z268 78),Z4228,Z7844,(R u78 Z268 78)⟩,⟨Z1397,(R Z5402 u90 90),Z1397,Z1397⟩,⟨Z2321,Z6270,Z2321,Z2321⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7196,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4673,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨Z2485,(R Z6554 u94 94),Z2485,Z2485⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7334 u31 31),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u4 Z980 4),Z5137,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1947,(R Z5707 u62 62),Z1947,Z1947⟩,⟨Z2693,Z6790,Z2693,Z2693⟩,⟨Z3575,Z7469,Z3575,Z3575⟩⟩,⟨⟨(R Z1151 u31 31),Z5282,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2121 121),Z5863,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3763,Z7673,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32140 ok32140)
