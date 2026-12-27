import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s31577 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260709) (lf 720657308400746516) (lf 155653)) (node (lf 8412526040113757855876) (lf 138547525812308) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 98964100251700) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 1022407284762116108) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9597722763) (lf 3318163) (lf 720660606935629850) (lf 9597722763)) (node (lf 130304007577765) (lf 6641602572536254922782) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8855446063959214129210) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 1022435873004388378) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 86870478979102) (lf 7969840206738331500580) (lf 14161191059)) (node (lf 1482805) (lf 9372080983420424912926) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9371909873022863589454) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 666609712141336588) (lf 16175177905) (lf 16175177905))) (node (node (lf 221205) (lf 918836587491065914) (lf 221205) (lf 221205)) (node (lf 103916399583387) (lf 837765196256067630) (lf 103916399583387) (lf 103916399583387)) (node (lf 696397) (lf 1008923972329013334) (lf 696397) (lf 696397)) (node (lf 1024123) (lf 7969660050658608447502) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3326257) (lf 7674638249566820237332) (lf 1335435)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 8855446060660679245876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1022407284896333838) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 3285391) (lf 7969840201240773361690) (lf 918813498284261508)) (node (lf 34637904994343) (lf 837756397747126302) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 963882476215369804) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389500973) (lf 1130517866417356832) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517438318590189256710) (lf 1134993976576671774) (lf 7969930285327948841008) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 8043699245025388494892) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384979) (lf 1144027563506466894) (lf 14564384979) (lf 14564384979)) (node (lf 2023669) (lf 846753699786309644) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 112159112200268) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107757) (lf 1026916379263664174) (lf 8389107757) (lf 8389107757)) (node (lf 17114554575) (lf 8855446081551400173658) (lf 17114554575) (lf 17114554575)) (node (lf 1720444884832141374) (lf 7305604285601620901902) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 188423) (lf 3309887) (lf 8560262109091584475156) (lf 188423)) (node (lf 1400875) (lf 1144037459580928096) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 7600977394952135344186) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 1022418280415428628) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6789194540624220913696) (lf 6420178585566483398790)) (node (lf 1071953480082833550) (lf 963857187447930910) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 53331750412365) (lf 981896877006602316) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 1044959919260631078) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393365) (lf 1144008872278605868) (lf 8560262135479863541828) (lf 12416393365)) (node (lf 16510288050) (lf 8043744281021662281772) (lf 16510288050) (lf 16510288050)) (node (lf 103971162662587912732344344) (lf 1144034160575987796) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131109) (lf 8560009903114404757516) (lf 8121131109) (lf 8121131109))) (node (node (lf 87971601793166) (lf 1135019265344110668) (lf 87971601793166) (lf 87971601793166)) (node (lf 1432213954964602910) (lf 8855446057362144362542) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6510223393) (lf 8855464099248444571744) (lf 6510223393) (lf 6510223393)) (node (lf 3326211) (lf 792711603903922190) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384583) (lf 3293521) (lf 1044923081459761174) (lf 1384583)) (node (lf 1417261) (lf 1135033558861054054) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1080966172667183162) (lf 13893198019) (lf 13893198019)) (node (lf 909411) (lf 124808529051670) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 3473791) (lf 972865486348337184) (lf 9731956877)) (node (lf 11879686313) (lf 981871588239163422) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353741) (lf 1135019264605880396) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040714415) (lf 118753900298302) (lf 16040714415) (lf 16040714415))) (node (node (lf 120407194820747) (lf 1135002772535476270) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 1135001672419835948) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 131949449314388) (lf 6510305357) (lf 6510305357)) (node (lf 8121147479) (lf 7969822179145682452492) (lf 8121147479) (lf 8121147479))) (node (node (lf 29140078370853) (lf 119855827861588) (lf 29140078370853) (lf 29140078370853)) (node (lf 8338874188302428700867) (lf 9371783757939645825076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 9298240002412830916708) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 846758097832820756) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 8560009907512451268628) (lf 286739)) (node (lf 10847144904496058220550) (lf 1026938371845161046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 8265105214304626065460) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 1022420478901846028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3514795) (lf 6789140494130157486106) (lf 10403045515)) (node (lf 130304812884133) (lf 9297933719155262193694) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 9298185936127558189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 1022408385615937568) (lf 2056363) (lf 2056363))) (node (node (lf 46732801155093) (lf 1008893186875850782) (lf 7674728330355460833316) (lf 46732801155093)) (node (lf 33538930286629) (lf 6862999537914772619308) (lf 33538930286629) (lf 33538930286629)) (node (lf 46734814781461) (lf 9298140911126400680014) (lf 46734814781461) (lf 46734814781461)) (node (lf 16174948529) (lf 6124985642184786214924) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214764557) (lf 981886982274367546) (lf 2214764557) (lf 2214764557)) (node (lf 9224218816401005428890) (lf 918829987132964910) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101288655) (lf 1026938370838528086) (lf 15101288655) (lf 15101288655)) (node (lf 2072827) (lf 792711602964185102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3522869) (lf 8560117993903508357140) (lf 1597603)) (node (lf 7046832169) (lf 1144034161180262490) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 8486529193584326639668) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 124804099719182) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3457393) (lf 1044919782925123610) (lf 1171471)) (node (lf 34637770711055) (lf 837756400163045406) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1035940071327039564) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177933) (lf 1044959918857977888) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 810742499852582956) (lf 7674737348549831868472) (lf 1253401)) (node (lf 134702591025301) (lf 8265069181109560524844) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134471) (lf 1026938369496236116) (lf 14430134471) (lf 14430134471)) (node (lf 2056439) (lf 6936669403027247153164) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121423) (lf 981896878013235276) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 1144009971320127534) (lf 139100906021045) (lf 139100906021045)) (node (lf 14430101663) (lf 8486529214475047567450) (lf 14430101663) (lf 14430101663)) (node (lf 2089199) (lf 6493974567954688507918) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1368199) (lf 3195205) (lf 846761396367736854) (lf 1368199)) (node (lf 3959775267) (lf 1080989263820882020) (lf 3959775267) (lf 3959775267)) (node (lf 14564335817) (lf 918836586618650682) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 1022425976996937748) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7969786161343779700768) (lf 7600842271574514024582)) (node (lf 62125695688745) (lf 1035914782559600670) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 1008918474770874444) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 1022424879364341808) (lf 8523735119) (lf 8523735119))) (node (node (lf 14564139161) (lf 927837189676056622) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 8855419034664868462636) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 123153356161108) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389566549) (lf 7231862344203410636812) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805829785) (lf 1008919575154917454) (lf 10805829785) (lf 10805829785)) (node (lf 1548449) (lf 9298194936729743179822) (lf 1548449) (lf 1548449)) (node (lf 1843417) (lf 8855473106447699329120) (lf 1843417) (lf 1843417)) (node (lf 3178761) (lf 7674674275065304383502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3424599) (lf 936849882931986454) (lf 1384581)) (node (lf 33538124849165) (lf 1135039056419192944) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 8043744288718243676218) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 1022407285701640218) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 95666437472263) (lf 7674737335355692335136) (lf 10805715085)) (node (lf 1466419) (lf 8855446048566051340318) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 981897974504915022) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695761) (lf 1022435875957178438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 837756402512576650) (lf 918833288956182580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487963) (lf 8264952088618760306734) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389353557) (lf 139646433427540) (lf 8389353557) (lf 8389353557)) (node (lf 17114783975) (lf 8560136003903971360780) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 123154362794068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 8855355988668131672116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 1135033558257041510) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 5903651739295679725588) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3440941) (lf 738671706910261268) (lf 1204357)) (node (lf 15503515811) (lf 1135024762163740677) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8265123228703135580212) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 1022435872064864268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3457381) (lf 792718200973688858) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 8855220868584682405918) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1135009369001230394) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 846764697520144416) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 1080950779503951877) (lf 6936768496512700645414) (lf 810731505810817156)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 1008919574282502222) (lf 5704818709) (lf 5704818709)) (node (lf 958547) (lf 666609714825691148) (lf 958547) (lf 958547))) (node (node (lf 270349) (lf 1080966174076698682) (lf 270349) (lf 270349)) (node (lf 4094124085) (lf 9298077843139431333934) (lf 4094124085) (lf 4094124085)) (node (lf 17114603735) (lf 1080981566367072342) (lf 17114603735) (lf 17114603735)) (node (lf 2072701) (lf 891790796242731022) (lf 2072701) (lf 2072701)))) (node (node (node (lf 172037) (lf 3277113) (lf 7674692292762348781588) (lf 172037)) (node (lf 12416524455) (lf 1080987063388209157) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1035926878395613236) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1022435872199081998) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 25840603750411) (lf 3391859) (lf 8560262112390119358490) (lf 25840603750411)) (node (lf 91277957943849737030778894) (lf 8265060166213724373022) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893198023) (lf 1144026463994544204) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 124805576114212) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 963864887183458348) (lf 7969876248729490063420) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 963864884029325356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 1135024762163740756) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 6051252709085342334988) (lf 2056403) (lf 2056403))) (node (node (lf 34636696838159) (lf 1026932874287022156) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091053) (lf 963865985822670894) (lf 16980091053) (lf 16980091053)) (node (lf 1008926177661403294) (lf 9298194960918998990938) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 16980517089) (lf 7305631307199385174030) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 335889) (lf 3211591) (lf 738678302235164694) (lf 335889)) (node (lf 12550774955) (lf 1135032459349426276) (lf 12550774955) (lf 12550774955)) (node (lf 5302231115) (lf 8265069188806141919290) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 137999044263958) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3416479) (lf 8560118000500578123808) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 1144001175227105310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 8855464088253328293964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114734831) (lf 936845487771353136) (lf 17114734831) (lf 17114734831))) (node (node (lf 6107160603) (lf 981880385204600878) (lf 6107160603) (lf 6107160603)) (node (lf 1405189058262892568) (lf 8855446056262632734764) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1008925627905540248) (lf 1080989262411497556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 6936768482219049484300) (lf 7852433461) (lf 7852433461))) (node (node (lf 2617548835) (lf 113258624122958) (lf 2617548835) (lf 2617548835)) (node (lf 1450145) (lf 1144009971320422446) (lf 1450145) (lf 1450145)) (node (lf 1843361) (lf 1080987063925211232) (lf 1843361) (lf 1843361)) (node (lf 3293449) (lf 7969840194643703595022) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646737) (lf 3277145) (lf 114354578505750) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 138546787581957) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 9371909862027747311674) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 1022418280818081818) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 783713205641134110) (lf 8560262115688654241824) (lf 14027071633)) (node (lf 12550840499) (lf 8486529181489698734110) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1080977167783460942) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 1044959922616074328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 981886983751221386) (lf 1008905281503756340) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32439015923739) (lf 7600896323561772761134) (lf 32439015923739) (lf 32439015923739)) (node (lf 1024091) (lf 8486484176279750525014) (lf 1024091) (lf 1024091)) (node (lf 2023655) (lf 7969885229540465754124) (lf 2023655) (lf 2023655))) (node (node (lf 125906229436579) (lf 126452897726548) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342723) (lf 8412643138097551884340) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 1144052852273938552) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293463) (lf 693635710636474388) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 8560027921910960783380) (lf 1204359)) (node (lf 2751782949) (lf 1144031961552699399) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 9298140896832749518900) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 137998238924814) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 828746997992718362) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8043591150937750011934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 8412643151291691417676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 137999447212064) (lf 8389501029) (lf 8389501029))) (node (node (lf 98966248267908) (lf 86870479274014) (lf 7305757426680649449520) (lf 98966248267908)) (node (lf 93091568025198314593222676) (lf 837764096744439852) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 9371981930616901648462) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7969660049559096819724) (lf 974899) (lf 974899))) (node (node (lf 499733) (lf 1135009369739460666) (lf 499733) (lf 499733)) (node (lf 8389107771) (lf 9371873826633658515502) (lf 8389107771) (lf 8389107771)) (node (lf 17114603679) (lf 1144031961552978006) (lf 17114603679) (lf 17114603679)) (node (lf 1139548161054703804) (lf 5903651735997144842254) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1220741) (lf 3440955) (lf 972858889278570516) (lf 1220741)) (node (lf 15637749925) (lf 123154228772960) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 9372026952319524274228) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 1022405086275698708) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590043142) (lf 3539315) (lf 7674584212968361459744) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 927828390294700062) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 963882478497087564) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1022413883576811558) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 1080958477495304236) (lf 1044953867785797694) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 1080958476085788716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1035947767908483156) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 720652910354235404) (lf 1728691) (lf 1728691))) (node (node (lf 88521357615247) (lf 1080976068271767559) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 981880384332185646) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144034166482518174) (lf 1135026961187274842) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 139654890127584) (lf 7305649321597894688782) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 598057) (lf 3440975) (lf 87965091233814) (lf 598057)) (node (lf 11745452171) (lf 1080990363332509798) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 963872580610719802) (lf 13893214411) (lf 13893214411)) (node (lf 893027) (lf 124805710135318) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3359103) (lf 8560136014899087638560) (lf 5435957261)) (node (lf 132503030849709) (lf 9298122870339612098590) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573325) (lf 9298194953222417596492) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 1022424880169648188) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738707979) (lf 1080959577006932014) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515701) (lf 8855464070661142249516) (lf 1515701) (lf 1515701)) (node (lf 14698569883) (lf 1080990361923141716) (lf 14698569883) (lf 14698569883)) (node (lf 138554908639412) (lf 8560081960708442816524) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11476983971) (lf 117656670355540) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 8043618184630142189620) (lf 5570601027) (lf 5570601027)) (node (lf 15101206689) (lf 1144037459111116896) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 7969885230639977381902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7379454317793767374980) (lf 3440987) (lf 6051252716781923729434) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 139646903238776) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9298140900131284402234) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 84669039624218) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 918821194462494750) (lf 8560081973902582349860) (lf 1543675923)) (node (lf 1466531) (lf 9298194927933650157598) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 8265105228598277226574) (lf 5704933395) (lf 5704933395)) (node (lf 16175194321) (lf 6936615359831718608908) (lf 16175194321) (lf 16175194321))) (node (node (lf 4093911067) (lf 98964972961844) (lf 4093911067) (lf 4093911067)) (node (lf 94905178115550791936065562) (lf 8264979110216524578862) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402701) (lf 9371927891819419615318) (lf 8389402701) (lf 8389402701)) (node (lf 13872496543863466164280) (lf 6124985643284297842702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6641602578041397330052) (lf 8926462036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 963869282075836468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 1022401787203895308) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178785) (lf 6051252713483388846100) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 7305631310497920057364) (lf 548869)) (node (lf 1368103) (lf 139646903238740) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1135006070466052148) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229124) (lf 1022408384273760268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403029131) (lf 3375457) (lf 7674566195271317061658) (lf 10403029131)) (node (lf 103915728511117) (lf 6862963501421172195358) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1008908579166224442) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 1130522264061280282) (lf 1859787) (lf 1859787))) (node (node (lf 12013756563) (lf 963857190602063902) (lf 8560136017098110894116) (lf 12013756563)) (node (lf 31339638579237) (lf 783720898799976492) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 8265123242996786741326) (lf 14698569923) (lf 14698569923)) (node (lf 16175145169) (lf 5682263784414951669772) (lf 16175145169) (lf 16175145169))) (node (node (lf 4093861901) (lf 918836587625283642) (lf 4093861901) (lf 4093861901)) (node (lf 1126003273486450858) (lf 9297996778346138517550) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1024085) (lf 9298167937122211463254) (lf 1024085) (lf 1024085)) (node (lf 1040507) (lf 693632409685639182) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3375413) (lf 7969786154746709934100) (lf 1597579)) (node (lf 3825541157) (lf 1080983766262743130) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1008905280631341108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1022408384407977998) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 8560136011600552755226) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 8264979101420431556638) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 981896874993287244) (lf 14027448523) (lf 14027448523)) (node (lf 7315497005) (lf 972865487086747680) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777027746147745798) (lf 1144001175697211422) (lf 846777889176649784) (lf 10256777027746147745798)) (node (lf 103916265447573) (lf 918828890037256236) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384967) (lf 9372081009808703979598) (lf 14564384967) (lf 14564384967)) (node (lf 2007267) (lf 5903651734897633214476) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121435) (lf 112159246417996) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107381) (lf 1080959575597416494) (lf 12685107381) (lf 12685107381)) (node (lf 14698537119) (lf 1008926171352268890) (lf 14698537119) (lf 14698537119)) (node (lf 1720444884832075838) (lf 8559982882616152113166) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 319495) (lf 3350935) (lf 720660604922314774) (lf 319495)) (node (lf 3154485291) (lf 1144037459715145824) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 918836584202731578) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404901) (lf 846758100450377748) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 6936768493214165762080) (lf 7600770206283894702214)) (node (lf 1071952929991475342) (lf 981871586225848350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 9298140910026889052236) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 846773493613166640) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877013) (lf 810743599364210734) (lf 8560262136579375169606) (lf 14563877013)) (node (lf 135252279705766) (lf 8265105209906579554348) (lf 135252279705766) (lf 135252279705766)) (node (lf 103972048106303450790821912) (lf 1026943867054456916) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131093) (lf 6493992581253686394892) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 1144026464464650316) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 1008901982096457774) (lf 12685090977) (lf 12685090977)) (node (lf 53332287299617) (lf 1026943868396666976) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 7674638246268285353998) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3342673) (lf 846773490995822614) (lf 1646727)) (node (lf 33538393350181) (lf 1135033558995271782) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 102262635135034) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 127558583386134) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3506559) (lf 1044923081460006944) (lf 10805715087)) (node (lf 11879686289) (lf 9298140884738121613342) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 1144026463994839116) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 124809065988158) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120409073901723) (lf 1135002772669693998) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9372080991117006307372) (lf 12416622745) (lf 12416622745)) (node (lf 8389402715) (lf 1135039055815114836) (lf 8389402715) (lf 8389402715)) (node (lf 8523800679) (lf 846753699920838668) (lf 8523800679) (lf 8523800679))) (node (node (lf 55528894308389) (lf 123151745449989) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 7600977391653600460852) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1135032458745413732) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 81368021385236) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 6493992585651732906004) (lf 548883)) (node (lf 10847144907794660253702) (lf 1080981567239487574) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 98530627489893313900199942) (lf 8855401024664405458996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1022424876948422668) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3375461) (lf 747682204699901978) (lf 11476787339)) (node (lf 130303739076749) (lf 6641611579735509680158) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 9298194943326812946490) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1663147) (lf 1022413883174158368) (lf 1663147) (lf 1663147))) (node (node (lf 5704687637) (lf 1008893187010068510) (lf 8560172045895129923620) (lf 5704687637)) (node (lf 33538930286613) (lf 8043591158634331406380) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385285) (lf 9371927887421373104206) (lf 5973385285) (lf 5973385285)) (node (lf 8892402629997261095088) (lf 6493920523659648335884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 4093911061) (lf 1008908580038639674) (lf 4093911061) (lf 4093911061)) (node (lf 1126002723126591642) (lf 8043699246124900122670) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114603739) (lf 9298185951520720978006) (lf 17114603739) (lf 17114603739)) (node (lf 2089211) (lf 828740400520019982) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 846758097967349780) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 1026943869269082208) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 8855464075059188760628) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1022425976594284558) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603766799) (lf 3482023) (lf 8560181047596826542106) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 9297996769550045495326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1080976068271833164) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 1022408385884373028) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 837764097616855084) (lf 882808885621538876) (lf 1677910037)) (node (lf 103915996881045) (lf 8855364991469339918380) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650887) (lf 1035945568885194836) (lf 16577650887) (lf 16577650887)) (node (lf 2023651) (lf 693631312589963276) (lf 2023651) (lf 2023651))) (node (node (lf 17044242358287) (lf 1008918475643289676) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 8043744282121173909550) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114521759) (lf 9298185953719744233562) (lf 17114521759) (lf 17114521759)) (node (lf 2089213) (lf 6789122473134578204686) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1630343) (lf 3260741) (lf 84666556301334) (lf 1630343)) (node (lf 3959775243) (lf 1080989263955099748) (lf 3959775243) (lf 3959775243)) (node (lf 15638077641) (lf 9298077849736501100602) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461640) (lf 1022435872601735188) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1187857) (lf 3219847) (lf 828750296527601696) (lf 1187857)) (node (lf 62125695688721) (lf 1080950779504394270) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 9298167931624653324364) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735087) (lf 1022425978875985968) (lf 8523735087) (lf 8523735087))) (node (node (lf 972878685320454292) (lf 95666437783598) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 66524279119913) (lf 9298140892434703007788) (lf 66524279119913) (lf 66524279119913)) (node (lf 1008925627905540248) (lf 1135030259721961556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566517) (lf 7674584201973245181964) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829777) (lf 1026933973664432206) (lf 10805829777) (lf 10805829777)) (node (lf 12416589985) (lf 9298239972726016966702) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 1035951067651424352) (lf 15101272225) (lf 15101272225)) (node (lf 3211529) (lf 846754799432466446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3473751) (lf 972878680487821334) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1135039056553410672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 8265105217603160948794) (lf 1679437) (lf 1679437)) (node (lf 1007659) (lf 1022408385213284378) (lf 1007659) (lf 1007659))) (node (node (lf 11879456909) (lf 8926167047) (lf 7969885240535582031904) (lf 11879456909)) (node (lf 3959857203) (lf 1008893186003435550) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 1008919572671791182) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722499121) (lf 1044959921408114758) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 981871590588432522) (lf 98964972666932) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33539064422427) (lf 8855247898978539700270) (lf 33539064422427) (lf 33539064422427)) (node (lf 745557) (lf 1144052852273938516) (lf 745557) (lf 745557)) (node (lf 17114783959) (lf 936825693676224524) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274414891845003001860) (lf 125353251864660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 9372081023002843512934) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 6493947549655459119124) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 7231862348601457147924) (lf 1335429)) (node (lf 15503581351) (lf 1135024762768031830) (lf 15503581351) (lf 15503581351)) (node (lf 118211393151171) (lf 8486484157588052852788) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1044959917515800588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 7674638252865355120666) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 9297942726354516951070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 1144016568390189114) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 1022420480244023328) (lf 8389533805) (lf 8389533805))) (node (node (lf 83572884127876) (lf 1080950780913909790) (lf 6936804530807277813808) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 7600896322462261133356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 9298167932724164952142) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 7231790286609372577804) (lf 958515) (lf 958515))) (node (node (lf 499745) (lf 1080966174210916410) (lf 499745) (lf 499745)) (node (lf 68723570860085) (lf 927837186387722286) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101255839) (lf 9298239994716249522262) (lf 15101255839) (lf 15101255839)) (node (lf 14020088513050675347516) (lf 936826793187524622) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 303109) (lf 3309881) (lf 7969840197942238478356) (lf 303109)) (node (lf 15637749927) (lf 1080987064797626464) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9298194940028278063156) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1044959917650018318) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43433863667727) (lf 3424627) (lf 6493992592248802672672) (lf 43433863667727)) (node (lf 97318524510375) (lf 8855355976573503766558) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 8043744298613848326220) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484301) (lf 936838889090973732) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 981879285692973100) (lf 8560181066288524214332) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 981879282807242796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 1144031961552699476) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 6493974566855176880140) (lf 2056371) (lf 2056371))) (node (node (lf 10551816850933027127318) (lf 1035940073407561804) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 139100905971885) (lf 9298122879135705120814) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144037465285902494) (lf 9371981937213971415130) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 2072817) (lf 7674566188674247294990) (lf 2072817) (lf 2072817)))) (node (node (node (lf 598033) (lf 3260743) (lf 792721498568917014) (lf 598033)) (node (lf 11611234443) (lf 1135032459483644004) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 8855364999165921312826) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 124805307432982) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435957263) (lf 3441021) (lf 846764695037116448) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 8265105202209998159902) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901283135817486237712) (lf 1026932873280389196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 1022435874480783408) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959644179) (lf 1008901982968873006) (lf 3959644179) (lf 3959644179)) (node (lf 11511308765289616048152) (lf 1008900882584829996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123159866572952) (lf 125352379449428) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549861) (lf 792710504392294412) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 1135020364721520718) (lf 11208532131) (lf 11208532131)) (node (lf 103366442483872) (lf 9372080992216517935150) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101272273) (lf 9298240000213807661152) (lf 15101272273) (lf 15101272273)) (node (lf 3326217) (lf 936826793187852302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384601) (lf 3342681) (lf 118753161887766) (lf 1384601)) (node (lf 97318390292645) (lf 138547391594616) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 8265123232001670463546) (lf 5436448781) (lf 5436448781)) (node (lf 1941731) (lf 846761398985261082) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 810734803405406238) (lf 6936768495413189017636) (lf 14027202705)) (node (lf 12148170915) (lf 1026907584512950302) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 113257751412814) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 5460875833932270125068) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8043618172539877081226) (lf 1008905281637974068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665770) (lf 837765193840148526) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256205) (lf 8855419057754612645974) (lf 6510256205) (lf 6510256205)) (node (lf 2023639) (lf 7969930265536739541004) (lf 2023639) (lf 2023639))) (node (node (lf 99517413531813) (lf 131950321729620) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 8855364995867386429492) (lf 125907840311491) (lf 125907840311491)) (node (lf 134706081112293) (lf 1022395190134030348) (lf 134706081112293) (lf 134706081112293)) (node (lf 3326231) (lf 7674539170375017906196) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 747678906165018644) (lf 1335431)) (node (lf 3288670247) (lf 1144031962157006934) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9371927873127721943092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288167) (lf 1130488178395004942) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552835723) (lf 3359083) (lf 7969822186842263846938) (lf 112711552835723)) (node (lf 1433647) (lf 8264952079822667284510) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 927853681478058060) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 1022424878290599968) (lf 7315693645) (lf 7315693645))) (node (node (lf 47830836387863) (lf 1134993975837704197) (lf 7674692308155511570480) (lf 47830836387863)) (node (lf 101716973740197) (lf 9297996777246626889772) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419557713788998) (lf 9298239990318203011150) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 811059) (lf 8559955859918876213260) (lf 811059) (lf 811059))) (node (node (lf 499725) (lf 1144016568860000314) (lf 499725) (lf 499725)) (node (lf 4094074925) (lf 963865983540953134) (lf 4094074925) (lf 4094074925)) (node (lf 14698602703) (lf 9372081014206750490710) (lf 14698602703) (lf 14698602703)) (node (lf 2089087) (lf 6125012664882062114830) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3473723) (lf 7674728321559367811092) (lf 1351813)) (node (lf 12416589993) (lf 123154362990688) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1135006070466347060) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227529) (lf 1022407285298987028) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198713999) (lf 3252619) (lf 7969732118148251156512) (lf 113811198713999)) (node (lf 792729753094504590) (lf 8265069173412979130398) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16040714383) (lf 9298122895628379537484) (lf 16040714383) (lf 16040714383)) (node (lf 7584211047) (lf 1022420480646676518) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 94566926450732) (lf 7969885260326791331908) (lf 5972959257)) (node (lf 16577405095) (lf 94566053740588) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769429) (lf 1080983764853276756) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056518695862450) (lf 7305631306099873546252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805829787) (lf 112159112495180) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705567) (lf 9298140893534214635566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 1144034160576233562) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3457359) (lf 891800691847462934) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1080990363466727526) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 981886979388637242) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 124806381305878) (lf 1007725) (lf 1007725))) (node (node (lf 3288604689) (lf 3383707) (lf 882793492458749984) (lf 3288604689)) (node (lf 11879702697) (lf 8265123216608507674654) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 1080976068808933452) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911023) (lf 1022431477239513148) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008776339) (lf 1080959577141149742) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 9298185928430976794668) (lf 12416622745) (lf 12416622745)) (node (lf 14698504347) (lf 126451891093588) (lf 14698504347) (lf 14698504347)) (node (lf 2023543) (lf 6936804511016068513804) (lf 2023543) (lf 2023543))) (node (node (lf 8338730055520019054755) (lf 117656804573268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8264979113515059462196) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 9372081019704308629600) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 7969930266636251168782) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006739467) (lf 3473755) (lf 6493974574551758274586) (lf 1006739467)) (node (lf 103915460059277) (lf 139647037456504) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 9371927876426256826426) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1022424877887946778) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 927828393583034398) (lf 7674674287159932289060) (lf 1812127763)) (node (lf 1466515) (lf 9298239963929923944478) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 8412679181188222074958) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 639588117061419020) (lf 16175194289) (lf 16175194289))) (node (node (lf 270363) (lf 1135006071070359604) (lf 270363) (lf 270363)) (node (lf 94905178124557991190806554) (lf 8412553062806469427246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794701) (lf 8412724221582542372950) (lf 794701) (lf 794701)) (node (lf 13872496543863466033208) (lf 666610814337318926) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412490009117514285188) (lf 9060679764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 981883680853753908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 1130488178260787212) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178789) (lf 6493974571253223391252) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286727) (lf 3162407) (lf 7674566191972782178324) (lf 286727)) (node (lf 10846892702916925472774) (lf 1008923973335646294) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630151028807) (lf 1144013269855010868) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074085041039229092) (lf 1022413881831981068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476770955) (lf 3473761) (lf 7969714100451206758426) (lf 11476770955)) (node (lf 130304007577741) (lf 774706002963824670) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 9298167921729048674362) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859755) (lf 1044959918455324698) (lf 1859755) (lf 1859755))) (node (node (lf 14161240211) (lf 963857190736281630) (lf 936838887815757860) (lf 14161240211)) (node (lf 31339638579221) (lf 8264925065921484406828) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 8855419053356566134862) (lf 14698569875) (lf 14698569875)) (node (lf 16175145137) (lf 5903624713299868942348) (lf 16175145137) (lf 16175145137))) (node (node (lf 221197) (lf 102263507550266) (lf 221197) (lf 221197)) (node (lf 1126003273486450842) (lf 9371783754641110941742) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1024077) (lf 9371954913417183887446) (lf 1024077) (lf 1024077)) (node (lf 1007707) (lf 720654007852515342) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3424565) (lf 7674674278363839266836) (lf 1335443)) (node (lf 7046766629) (lf 1135026961791287386) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1022413881966198798) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891447050372) (lf 3408241) (lf 936833390257618970) (lf 918828891447050372)) (node (lf 34637904994319) (lf 8412553054010376405022) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 1008918473160163404) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177957) (lf 1022435873407041568) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044749778950) (lf 1144001175831429150) (lf 7674692312553558081592) (lf 10256777031044749778950)) (node (lf 101716973625493) (lf 9298077842039919706156) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667287) (lf 981902372551442516) (lf 16577667287) (lf 16577667287)) (node (lf 2007251) (lf 6051225687487578062860) (lf 2007251) (lf 2007251))) (node (node (lf 18144022421519) (lf 963882479369502796) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107373) (lf 95665565368366) (lf 12685107373) (lf 12685107373)) (node (lf 17114554527) (lf 9298167939321234718810) (lf 17114554527) (lf 17114554527)) (node (lf 14093884496544902529086) (lf 6051252710184853962766) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 581639) (lf 3547567) (lf 792718200033984534) (lf 581639)) (node (lf 3959791659) (lf 1035953267547095140) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 1022420479438716948) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 792721499508572192) (lf 7600842263877932630150)) (node (lf 1450033) (lf 1008893184392724510) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 9371927886321861476428) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 1022420481317765168) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416458905) (lf 837765197128482862) (lf 8560262142076933308496) (lf 12416458905)) (node (lf 16510288038) (lf 9298122878036193493036) (lf 16510288038) (lf 16510288038)) (node (lf 103972048137830297584074776) (lf 1035951066443415636) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 6936714439023520940044) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830175) (lf 1144026464598868044) (lf 6509830175) (lf 6509830175)) (node (lf 1548473) (lf 9298167915131978907694) (lf 1548473) (lf 1548473)) (node (lf 1585320401054597152) (lf 9298185957018279116896) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 828740400922951694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3424597) (lf 96761184387094) (lf 1187973)) (node (lf 26941055082509) (lf 1144040758250029158) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1135009369000935482) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 1022405086678351898) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3539327) (lf 7674728328156437577760) (lf 11879456911)) (node (lf 16174686381) (lf 9371927861033094037534) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966728) (lf 9372081008709192351820) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1974385) (lf 1044959921273897028) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868947) (lf 1144009971790233646) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 6862999539014284247086) (lf 1531963) (lf 1531963)) (node (lf 794715) (lf 1144046255204073556) (lf 794715) (lf 794715)) (node (lf 8523800663) (lf 7674692288364302270476) (lf 8523800663) (lf 8523800663))) (node (node (lf 55528894341157) (lf 123154228576340) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 918833285667848244) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 1144039658134372452) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 936830091722407956) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 6789140490831622602772) (lf 77978150488493595035746308)) (node (lf 11745435815) (lf 1080981567373705302) (lf 11745435815) (lf 11745435815)) (node (lf 98531217785703672605851654) (lf 963869284357554228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022425976460066828) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3391845) (lf 8560036932408750424090) (lf 13624270987)) (node (lf 130304812884109) (lf 783713202218582046) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 9298239979323086733370) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023323630321834) (lf 1130500274231050272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840614172431630340) (lf 1035914784640122910) (lf 7969885242734605287460) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385237) (lf 8486511193479468286030) (lf 5973385237) (lf 5973385237)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 270357) (lf 1008908580172857402) (lf 270357) (lf 270357)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 15101288607) (lf 9298194958719975735382) (lf 15101288607) (lf 15101288607)) (node (lf 2056411) (lf 846754799297937422) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1089541) (lf 3211577) (lf 7231970434992514236436) (lf 1089541)) (node (lf 11342766245) (lf 1026943869403299936) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1026919679140855860) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 936826794463068174) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3539313) (lf 7969930273233320935450) (lf 43432789811215)) (node (lf 91277957880799342247591950) (lf 7600977379558972555294) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730831) (lf 112158239785036) (lf 16040730831) (lf 16040730831)) (node (lf 16980484325) (lf 1022418281489170468) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 918828890909671468) (lf 972880879511126076) (lf 2214797335)) (node (lf 134702322458773) (lf 9298086849239174463532) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108004270019068102) (lf 1080981565829988436) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023635) (lf 7674539165976971395084) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870935) (lf 1008918475777507404) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 17114456223) (lf 8855473103149164445786) (lf 17114456223) (lf 17114456223)) (node (lf 2089201) (lf 6936696425724523053070) (lf 2089201) (lf 2089201)))) (node (node (node (lf 139271) (lf 3342661) (lf 936833390257324054) (lf 139271)) (node (lf 11745468587) (lf 125353252028516) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 927843783457488954) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461608) (lf 1044959918052671508) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1140973581) (lf 3375485) (lf 7674674284960909033504) (lf 1140973581)) (node (lf 62125695672361) (lf 86869472346142) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 9371954907919625748556) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 936845486160740400) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269787) (lf 95666572001326) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 9371927868729675431980) (lf 66524279119897) (lf 66524279119897)) (node (lf 123159866687640) (lf 1144037459110920276) (lf 123159866687640) (lf 123159866687640)) (node (lf 7852564565) (lf 7969732107153134878732) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813471) (lf 1080977169192976462) (lf 15100813471) (lf 15100813471)) (node (lf 1515697) (lf 9372026949020989390894) (lf 1515697) (lf 1515697)) (node (lf 1843409) (lf 9298194964217533874272) (lf 1843409) (lf 1843409)) (node (lf 3227913) (lf 7305757407988951777294) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253521) (lf 3490135) (lf 103358254252054) (lf 1253521)) (node (lf 90673421184014633310388236) (lf 1144046255673950320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 42336231399437) (lf 8855401027962940342330) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 1022413882771505178) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 774706006252159006) (lf 7969930276531855818784) (lf 14026940557)) (node (lf 3959840803) (lf 9298167906335885885470) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609906933904) (lf 1026933971449708622) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 981886983952621714) (lf 98965106884660) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576115739) (lf 9297969756748374245422) (lf 34638576115739) (lf 34638576115739)) (node (lf 8389353549) (lf 8265123247394833252438) (lf 8389353549) (lf 8389353549)) (node (lf 2089207) (lf 972854491232059404) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414894044227608580) (lf 125353386082388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115941660810297348) (lf 927840484922605620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1135039055815180400) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 6789095454835348815892) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 7674584206371291693076) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1135024762902249558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 8855419039062914973748) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 1022398488803180558) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5167521805) (lf 3424615) (lf 7969786158045244817434) (lf 5167521805)) (node (lf 8707709976289488486540) (lf 6862999530218191224862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 927853679062138956) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 1130506871300915232) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 1080950781048127518) (lf 846773491130138672) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 8264979109117012951084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9371954909019137376334) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947))) (node (node (lf 4093812749) (lf 102263507845178) (lf 4093812749) (lf 4093812749)) (node (lf 4094124077) (lf 8265069182209072152622) (lf 4094124077) (lf 4094124077)) (node (lf 17114603727) (lf 9372026971011221946454) (lf 17114603727) (lf 17114603727)) (node (lf 16980549821) (lf 972855590743359502) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 565253) (lf 3359035) (lf 8560136008302017871892) (lf 565253)) (node (lf 11879653541) (lf 1080987063388209159) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 1080962874669400116) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 124804502044692) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81604190059559036492267526) (lf 3473779) (lf 6789140497428692369440) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 918821193455861790) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893197967) (lf 8265105227498765598796) (lf 13893197967) (lf 13893197967)) (node (lf 16980484269) (lf 936838890701586468) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 1008900883591462956) (lf 7969930291925018607676) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 1008900880974118956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1008926169741606996) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 6789122472035066576908) (lf 1859795) (lf 1859795))) (node (node (lf 10551816850933027127310) (lf 1035940073541779532) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1135011022429913260) (lf 8265123225404600696878) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144037465285836958) (lf 9298239996915272777818) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 2072801) (lf 7969714093854136991758) (lf 2072801) (lf 2072801)))) (node (node (node (lf 335897) (lf 3293511) (lf 828750296124751894) (lf 335897)) (node (lf 11745452195) (lf 1144039658604183652) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 9298086856935755857978) (lf 6107553867) (lf 6107553867)) (node (lf 1080992018976014504) (lf 137999446966294) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214731789) (lf 3473789) (lf 7674692299359418548256) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 8412679154799943008286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461164236816) (lf 8855473095452583051340) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194287) (lf 1044959919931719728) (lf 16175194287) (lf 16175194287))) (node (node (lf 6107389979) (lf 1008901983103090734) (lf 6107389979) (lf 6107389979)) (node (lf 1405189058262794264) (lf 9298167914032467279916) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107586587) (lf 1135032458745249876) (lf 6107586587) (lf 6107586587)) (node (lf 16980549813) (lf 7674638245168773726220) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476967587) (lf 1144027563506122757) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 7600896326860307644468) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 9372026976508780085344) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195149) (lf 972855590743687182) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646745) (lf 3359067) (lf 127550328651798) (lf 1646745)) (node (lf 97318390292621) (lf 138546787581959) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167947789) (lf 8855419042361449857082) (lf 5167947789) (lf 5167947789)) (node (lf 2056429) (lf 1022420479841370138) (lf 2056429) (lf 2056429))) (node (node (lf 7674638256168252850316) (lf 837756401169678366) (lf 7674638258362913259556) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 9298185920734395400222) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1135020364117213262) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488242360368) (lf 5903597691702104670220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214813717) (lf 1026919680013271092) (lf 2214813717) (lf 2214813717)) (node (lf 94905178124558541550665754) (lf 7896044228741662457902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402709) (lf 981902374564741206) (lf 8389402709) (lf 8389402709)) (node (lf 66527500640313) (lf 666610811652964366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125906229469349) (lf 131950455947348) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 927840487338524724) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 1022398488668962828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408159) (lf 7969687075554907602964) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 6789194534027151147028) (lf 1597575)) (node (lf 3825541159) (lf 1008926172224684122) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 8412724202890844700724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 1022405085873045518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 3391851) (lf 846761396502233114) (lf 112711552868493)) (node (lf 26941189349415) (lf 9297969747952281223198) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 9298086866831360507980) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315693613) (lf 1022425977802244128) (lf 7315693613) (lf 7315693613))) (node (node (lf 47830836371475) (lf 1134993976442454046) (lf 7969840213335401267248) (lf 47830836371475)) (node (lf 103915996995749) (lf 7600977387255553949740) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788950) (lf 9372026966613175435342) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 679987) (lf 693631310174011404) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 927853682350473292) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 981880382318870574) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114554583) (lf 8412724223781565628506) (lf 17114554583) (lf 17114554583)) (node (lf 1720444884832141422) (lf 6936669404126758780942) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1613957) (lf 3522875) (lf 7969885233938512265236) (lf 1613957)) (node (lf 15637815465) (lf 1135030260326170720) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 1144013269855305780) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 792714904921833492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113811198697611) (lf 3375481) (lf 747685503234785312) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 8855364983772758523934) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781587041621250719886) (lf 8265123241897275113548) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 124805710331942) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 7969930296323065118788) (lf 5973155865)) (node (lf 12349489318) (lf 1135001672419541036) (lf 12349489318) (lf 12349489318)) (node (lf 66526426865689) (lf 119854821228628) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007157) (lf 7674566187574735667212) (lf 2007157) (lf 2007157))) (node (node (lf 10805829775) (lf 112159246712908) (lf 10805829775) (lf 10805829775)) (node (lf 69823216607263) (lf 9371927869829187059758) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510288977) (lf 9372081016405773746266) (lf 6510288977) (lf 6510288977)) (node (lf 3195139) (lf 7674593210272011567118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187975) (lf 3178833) (lf 936836688792256534) (lf 1187975)) (node (lf 12550758539) (lf 126452763656294) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1008908577555513402) (lf 14698520779) (lf 14698520779)) (node (lf 893003) (lf 138000520839190) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3408255) (lf 891800691847708704) (lf 5436088337)) (node (lf 11879702673) (lf 8412697169198452523038) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 9298239989218691383372) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 972880880249536572) (lf 17114718415) (lf 17114718415))) (node (node (lf 120407194820755) (lf 95665565057029) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515689) (lf 8855473077860397006892) (lf 1515689) (lf 1515689)) (node (lf 1126020317460381850) (lf 1135033558256894036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8523817079) (lf 828739301411323916) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 119855693643860) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8855274923874838855732) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1035953266674679908) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 720657306387398676) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1812062219) (lf 3490139) (lf 6789122479731647971354) (lf 1812062219)) (node (lf 103915728511141) (lf 1144052852743716988) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 8412724206189379584058) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056431) (lf 1022431474957811738) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 927828393717252126) (lf 846766894060372004) (lf 10403094675)) (node (lf 12550824099) (lf 9372026940224896368670) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 8486466157483194499150) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 7674485122781442850828) (lf 16175177961) (lf 16175177961))) (node (node (lf 1812111373) (lf 1135006071204577332) (lf 1812111373) (lf 1812111373)) (node (lf 103916399648939) (lf 8486340039101441851438) (lf 103916399648939) (lf 103916399648939)) (node (lf 1024097) (lf 8486511197877514797142) (lf 1024097) (lf 1024097)) (node (lf 13872496543862660726840) (lf 7305577264003856629774) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 8412526037914533249156) (lf 138546787287045) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1008905279020630068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 1022405085738827788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195173) (lf 6789122476433113088020) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 7969714097152671875092) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1026938371710943318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 8043744285419708792884) (lf 56630687899719) (lf 56630687899719)) (node (lf 8707908163813707907236) (lf 846753702403866636) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624254603) (lf 3490145) (lf 8560009910810986151962) (lf 13624254603)) (node (lf 103915460010125) (lf 8264916051025648255006) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 9371954898024021098554) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056395) (lf 1022407286104293408) (lf 2056395) (lf 2056395))) (node (node (lf 945853788618653843) (lf 981871589245796382) (lf 1044925280483262500) (lf 945853788618653843)) (node (lf 29140480991253) (lf 8412499018511429255212) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 981897976518230094) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 6051198665889813790732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 499739) (lf 963872583764852794) (lf 499739) (lf 499739)) (node (lf 1126003273486385306) (lf 7600977388355065577518) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101288663) (lf 8486529212276024311894) (lf 15101288663) (lf 15101288663)) (node (lf 1007675) (lf 738668406630432782) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3473717) (lf 7969822183543728963604) (lf 1597587)) (node (lf 3825606697) (lf 1135026961925505114) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1022418280012775438) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401540) (lf 3441009) (lf 972862187813453850) (lf 918828891648401540)) (node (lf 34637770743823) (lf 8855274911780210950174) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027448519) (lf 1026932871938080844) (lf 14027448519) (lf 14027448519)) (node (lf 16980517101) (lf 1130522264463933472) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256777031044682629126) (lf 783720902088310828) (lf 8560136028093227171896) (lf 10256777031044682629126)) (node (lf 134702591025317) (lf 8043708252224643252268) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 1008923970718318676) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 6493947545257412608012) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121431) (lf 963882479503720524) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091067) (lf 1135002771931168814) (lf 16980091067) (lf 16980091067)) (node (lf 17114521807) (lf 9371954915616207143002) (lf 17114521807) (lf 17114521807)) (node (lf 2089207) (lf 6125039686479826386958) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1171591) (lf 3178821) (lf 828746997589819414) (lf 1171591)) (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 8855355991966666555450) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 1022424877485293588) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842271574581174406) (lf 3506553) (lf 7674638256163890004000) (lf 7600842271574581174406)) (node (lf 62125695688749) (lf 1026907583170641950) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 8855446073854818779212) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 1130506872374657072) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 14563942553) (lf 14563942553)) (node (lf 16510238886) (lf 8265123224305089069100) (lf 16510238886) (lf 16510238886)) (node (lf 123709622509721) (lf 1080987063388209236) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566565) (lf 738667308863750156) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756950164884619280) (lf 113258623828046) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1548465) (lf 9371954891426951331886) (lf 1548465) (lf 1548465)) (node (lf 15101272273) (lf 9371972933313251541088) (lf 15101272273) (lf 15101272273)) (node (lf 3383707) (lf 7305739393590442262542) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3359063) (lf 101159230963734) (lf 1253509)) (node (lf 33538393350157) (lf 131950456012912) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 1144016568389894202) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 1130491477735243802) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 86870478536709) (lf 7969876233336327274528) (lf 14026940559)) (node (lf 8855234388183685070992) (lf 8412724190796216795166) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8265082710607389065360) (lf 963883575726997582) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856716849) (lf 1022431477910601798) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120409073868939) (lf 837768495663366196) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638710399003) (lf 810743596075876398) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107603021) (lf 138546787582036) (lf 6107603021) (lf 6107603021)) (node (lf 7986798679) (lf 7969840193544191967244) (lf 7986798679) (lf 7986798679))) (node (node (lf 88253503491431971867082756) (lf 123151745449991) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9298240003512342544486) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 972858889278242836) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 6936714443421567451156) (lf 1138821)) (node (lf 11745419427) (lf 117656670634070) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022431474018287628) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3424613) (lf 6936768489915630878746) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 8264925058224903012382) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 9372026955618059157562) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941613) (lf 1022418281220735008) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 1035914784774340638) (lf 7969930278730879074340) (lf 99516071190675)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 8855446074954330406990) (lf 48933972254741) (lf 48933972254741)) (node (lf 958563) (lf 6936642381429482881036) (lf 958563) (lf 958563))) (node (node (lf 4093911053) (lf 1026922978548154426) (lf 4093911053) (lf 4093911053)) (node (lf 33539064504365) (lf 918829989548884014) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101255887) (lf 9371981935014948159574) (lf 15101255887) (lf 15101255887)) (node (lf 2056379) (lf 78069486501902) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106501) (lf 3227961) (lf 7305757411287486660628) (lf 106501)) (node (lf 11879653543) (lf 1035951068658057312) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 8855473082258443518004) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 1022431474152505358) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863553039) (lf 3359091) (lf 8560226083593100328986) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 918821191039942686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448463) (lf 1135019264605585484) (lf 14027448463) (lf 14027448463)) (node (lf 15906676941) (lf 1022420480512458788) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 94566926155820) (lf 1044938474622795836) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 9371873825534146887724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 117655797940308) (lf 1777753) (lf 1777753)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 34636696870927) (lf 1026932874152804428) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091061) (lf 8855401021365870575662) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465285902542) (lf 1035947769116541018) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 2089185) (lf 720654009865863182) (lf 2089185) (lf 2089185)))) (node (node (node (lf 204817) (lf 3162439) (lf 972862187813158934) (lf 204817)) (node (lf 11611234467) (lf 125353386246244) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 8043708259921224646714) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 124804904730646) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 3391869) (lf 7969822190140798730272) (lf 2214731791)) (node (lf 62125695672337) (lf 1134993975838146590) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192721) (lf 8486529206778466173004) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 1022431476434206768) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959676955) (lf 963865986695086126) (lf 3959676955) (lf 3959676955)) (node (lf 1405154423310975000) (lf 8412724198492798189612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 119311374549144) (lf 1035953265466703956) (lf 119311374549144) (lf 119311374549144)) (node (lf 7852564533) (lf 6789194529629104635916) (lf 7852564533) (lf 7852564533))) (node (node (lf 1008894837821472912) (lf 1080977167783411719) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1515681) (lf 1135002771931463726) (lf 1515681) (lf 1515681)) (node (lf 15101206689) (lf 9371981940512506298464) (lf 15101206689) (lf 15101206689)) (node (lf 3260681) (lf 7674692289463813898254) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384593) (lf 3178841) (lf 1044938474622779414) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1144046255808168048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448837) (lf 963872582892437562) (lf 5436448837) (lf 5436448837)) (node (lf 109412288176133264657432618) (lf 1130500273828397082) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 783713205506916382) (lf 8560226086891635212320) (lf 11879587985)) (node (lf 1482931) (lf 9371954882630858309662) (lf 1482931) (lf 1482931)) (node (lf 8855446076609772716176) (lf 1035941170838667342) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 1044959922079203408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 981886983952621706) (lf 981883683739484212) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576050203) (lf 9371756733043346669614) (lf 34638576050203) (lf 34638576050203)) (node (lf 745549) (lf 8412697199984778100822) (lf 745549) (lf 745549)) (node (lf 16577781975) (lf 7969876222341210996748) (lf 16577781975) (lf 16577781975))) (node (node (lf 99517413499043) (lf 126452763508820) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 8265069185507607035956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678058756990325784612) (lf 9372081028500401651824) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277079) (lf 6936669407425293664276) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 7969732111551181389844) (lf 1138823)) (node (lf 1384489) (lf 1144031961552699397) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 981883682867068980) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 124804099391502) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5167751181) (lf 3457383) (lf 8560081968405024210970) (lf 5167751181)) (node (lf 8707709974640019669132) (lf 810734799982854174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 8043708269816829296716) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194605) (lf 124805307678752) (lf 7584194605) (lf 7584194605))) (node (node (lf 98966046916740) (lf 86870345056286) (lf 7231970450385677025328) (lf 98966046916740)) (node (lf 93091568025196665124454420) (lf 8855274919476792344620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 9298194954321929224270) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 7674512144379207122956) (lf 974931) (lf 974931))) (node (node (lf 172045) (lf 1135009369605242938) (lf 172045) (lf 172045)) (node (lf 68723570860077) (lf 9298086850338686091310) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101190303) (lf 1135024762164019286) (lf 15101190303) (lf 15101190303)) (node (lf 16980484285) (lf 1044913185855029262) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1155205) (lf 3391803) (lf 936830091722735636) (lf 1155205)) (node (lf 12416524453) (lf 1080987064931844192) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 9298239976024551850036) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243881) (lf 1022401787740766228) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81605370651179753903570950) (lf 3506547) (lf 738678303980027936) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 9298077834343338311710) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 8486466156383682871372) (lf 13893165199) (lf 13893165199)) (node (lf 15906480301) (lf 1044959919126413348) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 1026915281966759980) (lf 972891874627551294) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 1026915279752036396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1026940568519524436) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 6936696424625011425292) (lf 1859763) (lf 1859763))) (node (node (lf 10551816850382935736334) (lf 1080976069681348684) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 34638576082975) (lf 8855419035764380090414) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144037465017401502) (lf 9372026973210245202010) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 1974497) (lf 8560009904213916385294) (lf 1974497) (lf 1974497)))) (node (node (node (lf 598041) (lf 3342663) (lf 846764694902669334) (lf 598041)) (node (lf 12550791339) (lf 1144039658738401380) (lf 12550791339) (lf 12550791339)) (node (lf 5302214667) (lf 9371873833230728282170) (lf 5302214667) (lf 5302214667)) (node (lf 909421) (lf 124805575901206) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3539325) (lf 7969840204539308245024) (lf 3288473613)) (node (lf 11879702701) (lf 963857189729648670) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 1035940072535146572) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 1022420481854636088) (lf 17114718439) (lf 17114718439))) (node (node (lf 50031738740763) (lf 1026916381478387758) (lf 50031738740763) (lf 50031738740763)) (node (lf 11511308765289616048152) (lf 9371954890327439704108) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696388194831515674) (lf 1144039658134208596) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16443547829) (lf 7969786150348663422988) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013838499) (lf 1144027563506122759) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 837768492375031860) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 1135030259722158176) (lf 15101272225) (lf 15101272225)) (node (lf 3244301) (lf 1044913185855356942) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646761) (lf 3391835) (lf 972886377069330454) (lf 1646761)) (node (lf 103915460059301) (lf 138547525812344) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 981886981401952314) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 1130506870898262042) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 918821194328277022) (lf 7969786163542802956324) (lf 1204243)) (node (lf 1532083) (lf 1035914783767707678) (lf 1532083) (lf 1532083)) (node (lf 5704933443) (lf 1144027563506171982) (lf 5704933443) (lf 5704933443)) (node (lf 16175194345) (lf 6493893502061884063756) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214813709) (lf 1080962875541815348) (lf 2214813709) (lf 2214813709)) (node (lf 94905178124558541550600218) (lf 8043618181331607306286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794709) (lf 9298140915524447191126) (lf 794709) (lf 794709)) (node (lf 13872496543863466164312) (lf 5903624714399380570126) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229502117) (lf 8053751813) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 9298086853637220974644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132901) (lf 124803965173772) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490079) (lf 8559982885914686996500) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 6936768486617095995412) (lf 1204363)) (node (lf 7046766631) (lf 1008926172358901850) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8486511179185817124916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941351) (lf 1130491476929937422) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 774698310208405636) (lf 3457387) (lf 7674692296060883664922) (lf 774698310208405636)) (node (lf 26941189349391) (lf 9371756724247253647390) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 9371873843126332932172) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 1022431475360464928) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256524826167014998022) (lf 1134993975837704199) (lf 8560136023695180660784) (lf 10256524826167014998022)) (node (lf 103915996995733) (lf 918828887621337132) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419007622332438) (lf 1135020364117508174) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111830139851395718072385586) (lf 720652908340887564) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454295) (lf 927853682484691020) (lf 18144022454295) (lf 18144022454295)) (node (lf 8389107765) (lf 1008901980485746734) (lf 8389107765) (lf 8389107765)) (node (lf 14698602655) (lf 8486511200076538052698) (lf 14698602655) (lf 14698602655)) (node (lf 14093884496544902529086) (lf 693632412101591054) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3162431) (lf 7969930269934786052116) (lf 122887)) (node (lf 15637881001) (lf 1135030260460388448) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 9372080995515052818484) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022413882368851988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113811198828687) (lf 3408249) (lf 8560036935707285307424) (lf 113811198828687)) (node (lf 1071953480082866318) (lf 9298086841542593069086) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1712209) (lf 8855419052257054507084) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 1022435873809694758) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780629) (lf 1135001673158066220) (lf 8560226106682844512324) (lf 10805780629)) (node (lf 135252279705766) (lf 1144008871808499756) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526963769369) (lf 1135026961187029076) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389599349) (lf 7969714092754625363980) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579279) (lf 1135019265209892940) (lf 10671579279) (lf 10671579279)) (node (lf 1432179320012783646) (lf 8412724199592309817390) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510288929) (lf 8486529217773582450784) (lf 6510288929) (lf 6510288929)) (node (lf 3293443) (lf 6936768483318561112078) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253511) (lf 3244369) (lf 972865486348091414) (lf 1253511)) (node (lf 6862972516324592599178) (lf 126452897874022) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980235) (lf 1035930175722389562) (lf 13758980235) (lf 13758980235)) (node (lf 892971) (lf 124807857881110) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3441023) (lf 936836688792502304) (lf 5436219409)) (node (lf 16174686383) (lf 8855419026968287068190) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 114355853721662) (lf 17114718383) (lf 17114718383))) (node (node (lf 102815008776331) (lf 95666438078510) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515673) (lf 9298239971626505338924) (lf 1515673) (lf 1515673)) (node (lf 6510305365) (lf 1144040757645852756) (lf 6510305365) (lf 6510305365)) (node (lf 8121147495) (lf 7674674273965792755724) (lf 8121147495) (lf 8121147495))) (node (node (lf 29140078338083) (lf 119852807913479) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 9297996781644673400884) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 9298194966416557129828) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 828743699054903316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2885902347) (lf 3539291) (lf 6936696432321592819738) (lf 2885902347)) (node (lf 97318390243469) (lf 1144052852877934716) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8486511182484352008250) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 1130517866014703642) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 86870344761374) (lf 7674692301558441803812) (lf 12013707411)) (node (lf 12550824083) (lf 1134993975838441502) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 9298122896727891165262) (lf 14430134467) (lf 14430134467)) (node (lf 16175177937) (lf 7969633027961332547596) (lf 16175177937) (lf 16175177937))) (node (node (lf 4093861909) (lf 1144013270325116980) (lf 4093861909) (lf 4093861909)) (node (lf 103916399648923) (lf 8855274920576303972398) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389304397) (lf 8855446079352376918102) (lf 8389304397) (lf 8389304397)) (node (lf 13872496542763149099064) (lf 7674512145478718750734) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412526040113556504708) (lf 138547391594580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 1080962874132299828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134706081079461) (lf 1130491476795719692) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227941) (lf 6936696429023057936404) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p31577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204e4558812a25700dc01e84e1091d4046123915c912300e401b803b112123663c991dd11b13d1e7a3912e90b722ac42d4f478bd244aa72ac8351e6e05f483f483582ea062479447c78f8e20d2448d011216e06247a34827912222ac4134e51806e00ec16c824d0525225644788c310210e2e10c8ec0856b0ad41c541098212475a42cc8951186216270dc8ab11211f6601f88c90fb202da3e6c8bb0f9a016a70cce511c36067c70c4e51834a06847284e1f9cce387c0d58e54a50f21bc3f4c8c90fd122c646888b10e3d1f8e46587e2a50b0e4c58a52838ac64a0a3efc81f11021f7a65ecd350afe32f2941c56d0ad23292940c0f9024149f693e927fa4fe332c2b38d4aa4ff157c2b08caea4fb369466185731a7d49ee417881ca4f301241a352778e9e22ce46188b30e3d49d646487d8a4e71d9c28d886b0c1d1f5646587d4a4e301241a1526f872e0e4c494526d81e201e2515ca2b145a01e23e7c05b0f9e21c2935c04705851ffe45d87fe94af295452b8078a4d3080c1a1416f829201e20b6c16f003e05b2933c2d924cb1b5415f5263825e04f428e483d86ee20f42ab43df89fa0f7c20d4253a4a2157434685050a06094c127802aa4c30bfc17e920c907b20f4422887e90d3230c434514f8d7a1d948a7525f908a20f292ec2d70579496e16b82be912f22ac44b48d991b220d43cfc7830f3e1c641b95259a316233292bc6f1058a0af28f3c5dd23cd49563b186c30f39494e07280c2a4a31a0c39a855ca49f095c901524d8812183a925c25722cf1e3c1d391668cfb0bdc33e524989b612f2923c459090948462238078a2971e3c8a4838922960bf417f9210a48b1f3c02d51498f1e1a2c12d825d229120be45d882e9067220441952438c3a194244fc6bd0f3919be44f866ea4831aac912c4632449233e36a868c8f871f0c467523f89861bca91ec2f723dd1f1e3e388cd0f2548ee12b868ca4734834346487591b621d23d1c7830f4548de3c7825d02ce0e2291ac071246701d40e75231883243aa917c6c90f4548b62bb8c00910f1b4c8dd47c58f8a221a8adc78f22b548ae12e815f240545461a482c507a515363c791508a93152403a854ca4531e3c1c552278ee60d1a912c6d30d19488e2328461005548863c187630d861e7a309c5dd0c25487e2f086d908321dbc315521d88b247ea90dc74918014866119822d0c09485e2f085e50429453e8a7879c91371f1c44d866e90fb1f1443e521591a221da908c4692421484e04881652423119c015520f84a245a2906c45f08b600aa275c4eb10ed482e61187b5187548263178610a40f47a446f52058bc6179401552038f1e0bdc1c552018eca1e728ffc8cf11a222928fed14d114547ee35b91baa3f31af48fbc7830f3d47d6357868ca3e7177c3a986ad0c0947c612b82bea3df1dcc1a051eda3ba23628f5c2f7074e19f28f4c8c31129227644e866ea3cf1024309486b912e22ac43551d98f4a4764155467d8d0219f41c151e58cbe19b4379829f0935478e279851aa3c319ec33891e08f3b1e0c3ce51e18ea618128efc0c9018e022407180e5218a41940cf9090a3bb236c4664819915620628edc783048e0ee415887a523b3206445588e0a3af0d5402d88310f9f22843e751d585f60d028e9c3db08390ce601d822d03a607f2197c32f0e4e0ce204fc0370506027a8e8c10101fe1cea8e7c2f10705451e1778340822300e417782fb022143ae3b891468a431484292873aa1d343a4875842921d943a6215843521d1473601c814100f118862f086210d19472e3ab8332a393074c0fd51c786660cbc3ab82390ca10f7602583dd08b2106a8e2c049049a093c10a51c3a1ba10b487151c189620f7420d51bf83b2097a326c64d237a108420f84a707b612128dec43b087a1212326c4b10c9946ee3c782510d1946d60a4844d236946e622c868ca36f00dc1458481014546d6024823100f146ce07e8110a363089c1a751af8ab61a328d6c0fd028204428d5c78d233202848d4c24d0d6e469e22e868c8a5714ac294873aa34b10f425384eca3471c0c27751a18096110403c519f850e46628cec0fd064a04428cdd19901421adc1485199806e027a3fec8cb0ff9213e1e583c3222920de464884e8feb20dc46887f4a32f0edc8cac0b30369464e0b19186a3231e0c1dd917922ca1e928c7c4f30a62146a8c6c15d02c200aa8c5c8db106913ae3e188dc89cb139403884eaa31315dc6ac51878f1e09441d28386a2bf1a8c8af51858d6a0ec414a51838f060ee436582470f4645941bb51578bb61d3c34e9156a3030bc419b46038bbe180a8bfc7730e7545f63c6845d0ab945ee3c486b308ba1e64392855ca2f31e0c1dd814f072a09141bb5177873607948bac10b201d45ce0ab837aa2e30bdc39d516fa29a220a8b6c3f3005545ae3a586a1073a1e4a8b4c78f22cf0bdc1c151618f06459a8aac78322c21f1c4669155106e1f0c46e91678f421e8c38686570f2545561ba871322a9459646e916391a220da8b0c783106a23641ba87190f41457e04b8270a2bb0bac1b9515b85ee095c1c151598e420d028abc1e50be145561bb865f0f25454e2238652a2a30bdc1c2514f8cde237444ec8d11139453646d88d8a297157439c8388a293157428185050055451e2f086db042618aa326c3dd0845192e32580770c99) (ReplayFast.packedGroup 6 0x84c1a3530584864c12629cc530982311a99fc06d0225387e3658e1ea67b07742f6533b8db21dbc20c8624a673113432a533783ca1d3c2f65335877a1e82998c3bd26614cce1c988aaa6631b2c3d152eb874a4baa997c77b265b0d241a0532b876e429a994c75f11654c9e17c821491730edc12388b8a64b093414a5323849a0afa990c7570e754c7e126868ca63b0f3c1a0531b8a5612f25f4cbe909822fca98cc4550d9a127a957d2230d1921863ab92ae903f207c43053178ede1cea98ac08100554c4e299851ca62307dc302530f84ba0e1a986c62d0c4d4c2e1e4909ca613095c96f5307911e1dea982c0b30d9a0aba981c19f034641ca980c07700e6154a24dc45501661b3424d45b188b216c297fc06f00e6073a97ed2fd073e0e6c5af52fd986e0e8458752fb80da13ba97cc14f06e90a26144868ca59b13cc96652f783ee1ac430452f58d5e0fea979c3a90f314bc61758378a5df09141bb52ed8dc21a32975c25107054ba6178873aa5cf022c06452e584a24b7a971c08523314b860f78290a5bf0e8c8e752dd8ea222ca96dd1650f414b6631684010c494b5e8f6879283af075c0fc52d587b6106a969c79324b20dd2457c86d115d4b4636b87690c5618941198654a59f0fa4421805aa59b14cc28d52cb811a12f2964c8c1258f1ddc962c86711794b0e45888dca5830d24198529b8d5a4a6a95fc7410c621de295ec23f0ca54aee40f87caa573050408a52b784ae0e0a95ac08901914ace8e88114a5631f2c40f82d2a3b71a6c8ed52af83ee0cc2954c22b043a22d2951c1230fd21f0294dc7530c054a360449252a5030224061527381e2073a8ebc22723ad493611e864ea4130b8c1708078a3cb1d0c29d8776a3bf1f2c40f82d4a3b70f9c2f551d98a6e1dda8d5c24706f54676434851aa3370394063517387b6107a3ddc6310eed047608d811d0f761f028aec5330eed094e3c68252907b1e1c41e514f8f06453a808c6cd23c9387e3c191d89c3306748ef408d808e023246dc2fb253523462ee92729197386470f48c9806e46aa461c037233523063b3924c91771b2c8ed464d8096193245cc78722e522de3c192a8916b177495146c78f061b1a15ac78f056920d60c5883491571e1c80848a980824a02450c6ab2519224e355915c911b05048ce43778f0e0dda2f5c5db0bd5183e2ee860e83d300cc0f441eb806607aa0f3c03303cd0fae01a83ea87d300d41f443ed806a0fb204cc02f0131048e02081228243010409041278082049a092c0410249047e020811e821b00c408640b5807e02d205bc03f016d02e601f80b8840f010c103420980860822102c04304090fbe01a83ee83db00cc0f6420b8086082a206c0450819103e022840e8817011420547a18f061e82308c5dd0c212226468888c8fa3236c3e8486791b6224a429c8db10cd212e450884a901322844044801914220023eec8a10fb9211645088528fdb22ec3f64829908a20a240ac845102921b6444886c8fef22243fb466f915619ba44cc8ab1151223e46188c0904b230c412486591862192426c8c3111d210e421884c9103210c44c4873908621ca431c84310c5215e421885690832204420481f9102207a405c8811015200e44088028f7b232c3de4849919621223ddc8c90f7520fe464883e900b2324402471f91721c7a457c8b70e3d1f4e45a871e8fa322bc38f405b8fa6016a3e5c7d100b51f263e5805a8f831f2402d400d8f8200323dfc7bf00191ef63de800c8e3b1aec2ee92088cdb0eec0ab83750e3a1e0c1bb866d0e3219948fb92ad91ba21de46888770aad48be3c1922e86e71e1c1b9437b8f0e0dea1bac78706e90de63c383788aaf1e142ab45ed8bb617b22f7c5db0bdd17c62ed85f0a543011c950529d8bc64a72929c04724a544ae354912a87bf012c1ef5267849a499a04fc0eb013d48662ef9218a3a7012c8e952ab8d9248028e7c78f239d470602591c0a39308b48e451ad807246b28d9c039236546de07691b6842b012410a441f8096107a211c04b08451076025841c8837012c20d4421809610820fdc03b03f515763c6855c814b00dc05240a1806e02820edc5e503b50f862f183e0822f00e408b41138072044a062c0470189032602380c88c57178431540c7808e031a060c0470181030e02380c2814700dc05140a7806e029a08ac0390229046601c81188c0b177c30246298bc218a2313c5e10c4d18962f0862483f300ec0fc4201807608020fec03b03f907fe01d81fe87f300f41fc43f7807a0fda1fec03d07f90fee01e83fa87ff00f41ff43838f1e0e0a1c2c78f07090e1e3c7838687131e3c1c4516b8f0245aa303c5df0c0d18262ef86088f331e243cc44a5808e1292728c6ab1ca149463c69250a42f012490b52a9877a1b1a3ddc7bb00190236060808b011a1a32953c68504ba096c39d92a589fe140401552a38d861842252c0e7094a4a8604680c2a53f1a740f2826a8f4b0bdc91346c78d8e1d8c3d2529d887e11141f05293a52632bc2b58cc2a53749e40128215068d4a668028f77092a400a94bcf39032e400294ac017003205aa949c5810ade34fa3e3c7810f8d4a462c18a02a51f091c945c3b925154a361728298a5171b2c46cc78111b14a264c0857f130947763a386990f271e043c9515d85ca0944149462189421882897ce551fdd)) (q (ReplayFast.packedGroup 6 0x1e62a03c163070950161c69168a2e31e3c8b8540391be223c3bb540184a20e948b453ff8eae07dc9fec3ad06614fee17791eea7f30bd48e88336a7ef47dc3328372a7eb1de49f9c88f114d1f46334837111610c1618287d0a7e308e410053ef88124aac470885b092d4fb63c5876d1d2d4fae35e869509961bba9efc24506e54f5616286f0a5831dc439d516d8d7a1d7431c93d523ed2e86148829705c60282581c4d9248d25364a691dd071a0e841cc858316052d9e47088df1c36223c2f6877903ba4b02581cb03241e2dca4a6c693129a160c5b983990f261cfc5d24b07a7be23824a6c693129a0e343c985830e960e8c5b3494d8d26160c2b88585160e1e4c39e874b16ce0bc45d0894d12962e745c4914b02ca48dc35793e903ee07c48b693eaa7d30bc49f453eb88ba48dc246848501da4662583c5710b060e841cf8b6727d6483c58353eb85e21d5c4a6894b16062e740fb914b02ca4fa68c083310282044a9f3c1f70d620a42444c88911494e0e9c188dea7c718e42f693e30ef14f9631c85eaa7c7222445f533d9c364cf2456c81511594f8631785eaa7bf226437853dda29a1e729edc74b07261e4a9ecd1fd0f394f5e0a1854aa6231ac498853d5a3fa1bba8c4d1891b914f4e8e893c485530aa410253d1861a079a9aac41f08360f749aa53cf810203848cc80a1271e03049e6c4590dc24eaa9e5c6db05794f2628780f90219123e2478677090d4f1e17e825b07114f1609f8112a787183410353c18c1a08228dcc3fb07ee1abc8dc53bf8fd2201408f8205033a0a6c06053bd805e03643e045278c32149c20f53bb8cf21a2c24553b983c60fb2092c05900aa12540d8840b024a4ede42b87f2a76b143c1ea83e8a76701b42a853b181da13b29d7c34509dd4eb6338867f09154eae35b931ea75301dc03784ec8fb301f43ec53a7885a1f329d2c7710db6084c313539d8cee1a2c148539b86c20f4a8d1c6b508f31d543cc434588f21204346433d868a1cbc19e50dd847e4ce286dc13701f2146409145d38ba613ba23ec4ab0189015e212805721c2436c86e842921be468c23e51c38206020c1bf8170a1b7015c87091a3084a153c02b852321c142f6081873a9d331b643b886269d2f0bbc39d432d847200948e8832d0fab17ec0fe44dd8bfa195223ec5d30aa511de07e811280af10d421590df21ba015c0738faf08ee129c9cd4477886a437c02b80ed1e72039c7d780f3218a01bc21890db085643741ed843921c6109474b8e9908d611dc23e84dd083a182c30a861d0d1a42f43ea91c303a242dc9cbc5fd07f51f561308265216e17f40ea81fa80af416421890db085643741ed804b086a437c21c90e32346015c02c84251d2e3a649088233047208f485e90b7218a07449cb846b08fe11dc23e8f3904ca1f547d784ab0836107428a860b0c2a0824346880b01161fc4061819d02491f560298059054601ec3ea8204a73710e4871843121b610ac86e83db084a0fe42fe90b70bce10d486f8059083a4e6c305861d01da03cc85e8f39218a07441518265040e4e740f451c380a60164151807b040e1f5604c87d5100d468e21291a321c210ac21890dd21b60f6c1fd91a321c210c486d843521be1094036843921c610ac86e83db2386129c9d1c41d0c8613b29d0c08301414e7e047816aa737107432184e8a387468c870843121b610ac86e83db086a437c21c90e300b2109474b8e9907ee0fec26c85e70bfa17e420d841d216e182c3b7861d217a07448e1900123a2082440387fd03d60c0408b51c3a346438421890db086a437c23f81971e71468e02c84250292050c86590012346470c9cd90df085210bc21b90dd21b6438c8b984150c3a182c85e83fb0bce17f485b830d03a207ac104939d900a1fea9cdc5d3234615229ccc7e90245470e8d184252386437c9cc806d2736174c276539b89c215229ccc06d0ba6139a8e1c425085210bc86e92d521b5468e03684250a8e470c8d184e721be10a421790dd21b64e5e1ed83f6a387050c8e190db272e437c23f9296a72f10a429190dca72b0bec01551c38a8e01b403984250866109c21790e321ba437c8e193938e0613b28e1c41909b6194a8d1c42523864e4c8d190dea7271094214842f272643728e1c42521c6470c219939388260fdc86d5371a6e21f6a9c8c5f907f54e3e04080e101851e7e8a6918b0f3d1c6e38a871b271b47dc9c5d16506e54e2611a81fca70f488c9aa5385846e07ea908c03d2421002e922805b0fde215c091800b08154e0e447877890db21b4463538189f613cc69f537f8ec214dc28d537d8ef64dee3e888bca6f31c641b9537781a2033c863537580fa02da9b9c0dd01a63ea29b8c7ed023d404e01880350066404a9b7c7710c553ba621a8eee9d7f3ba475f860d1de14db627d84f31a814dae35087490f2530f69b58c3d0ea235a29b5c7430e8a30128b9c43b22e54da644788dea6cf07440f3536584fe07ea9b1c75307f612128cbc03d006e12223fac3b7048e465c3fa8376a6c31e3c17b917ea6bf050c08c535d828e152c9adc071039d4d6607480a6a6af038c06353558db21a329a9c08302d54d4636591f6a69f06ac7d7534d85ee0d029a5c22524894d261d3854ca50f4a1c2a15347984237040f28b50a68b1d743d04d91a68634b429d8d90a68714dc2988d60a683) (ReplayFast.packedGroup 6 0x53dc1808325203e4f24a7cd397222d53de02c8217004a07f42f385fd222e0f541f6850f293f514480f46018882107a1adc2fb20c6015410b80f7004a3b1476394f706361cec0fe85e70c02445c1ad851502461fac424949f00b2148c88c83d507da16041f5549f8fe621cc28a805900aa447428585410b7e17fe1e790c286b73b1c76282fb06b653dc39d8025042e0c6c0fe8601222e179c88f821f22224454831805900aa03dc00f94f9223a527c88c85ff023e06740d381b121863efc0718621896e030a2ffc025042e07f430091170bce17fc0fc8059004e3b1c3f588490a160fbc237847522363d4421e8279083e188420d549f87aa146409187eb10920fb4287949f203d53e688a81490a92153c224843f223644641ea94f90fd6212423783eaa9f3047c0d385cb218553de08094f5820a407ca77c181211d0d6e17d906300b2015410b80f7003e00947628ec7065a407c1ad81fd29de179c2fd85fd0e76445c2808105211e06b408f87eb109253cc88e850f02ea05f41f790c329e23d42a79c14929e90d6e7628ec7065a407c013830106360d6c2808105272e423c88b94f3223a53d6226854ea9e7418c02a80f7004e4f243f087e921b6047c88c81ab088252b47df54ef9d8a3b1c196901f05f6085c01281fd0bf61cec082908f109e53ba936c0190022110c93654f188d603a405054ef82ea430aa76c0e9233153ae0618fbea9d311ac23880a11ea1539e0d29062a9cb1dd41e79112a9c710a420554e1847e01e2a6fc8330fe153760df93cea9b73b14763819d034a4f3c7df4925810203840504923924a248c03c54af81fa52ba9d3c045274d5366008801900f1535e007801700f153568e8811286370c9c18d873aa9a701b4a68c0710aa5533e11f8650a99b0c8c8d654cb810a021c3465397888e4e5aa17c22d285d532624a80b6a98f0a8c05a54c583564dd2206c3d50c1a103204cc07b08e20262a61c0e12331530601b80e900f1174e22485d2a4fb109c1ea840b07d2212442851a38e7e1e4a1d9c3b3234532f6a60927d197a15d42bc8ca2a9834a0c93e5293a526160c2b8858519454ed62128071108e4ed423580a0a97f146409054bd80e601d430e8652a97708741a744dd888e1372a5cc7cb296f20cc1a754b590160822a59c07502294a8625a92a0a963088c1a754af8286044aa56c4b7083552ae10c81d103d552a625b9280a94f211492280030815529627684e70d521232a51c03508624912a50c07d0169527e1949450906b20d478181791e1d526e3aa875303f950fe34285df0bca3904050806f01d607f41484ed78a32398a756d487287d3906342949a9c7738ec7568ed7061e3902a4ec0cf1c5d526e14b9389052951fe3768e9e9a9f18d46a74eb7825603e408f4cdb8e561cdc1a34c2d8bc230b4a3f83e719b63aae3178cd6985b18e43188cd507ce3562614c5df0bc230a4616863518550e2e755838b1d6d1c16382864aa93304ec0998e4aa92f038404080c0a92b00ec01b8296986b1a1439b85df0bca1c8c14a8291288230d21a9d2450eea0d4a9c4c5df0bca4e22a49c1130665524622283faa91f1ad4391948d87621e6261ac33303f930c661a8c309c77523472283091c755236185830d1d5d0d4e4188352a91701cc0f981189d57089410f8eaaa913035406e8e0ea90f005c02e80a09dab0c94a3a4ec18102031275cceb91daa086c7604eb98452087c75c5459887e5162724c43f0aa538d672485191c695216337883b06f1520e71c81811cc945b6348916ca90304fc08c547f8bbe17846b08d539aa618bc6ad547d995a32a43188ca6a8f703f408b4c358c5e30d2a3cc0cd248951de93a80b4a8eb177c2f29446a8e751cc6df86391b9151ce31886351b8151c68c58822a8df007c050546d89561072a35c5e91d3551a60968120a8cf212c3f75465808a010472f54638bbe178469586311a51518639587350bc2178c29684a708395156a2f94551d49517e2e085bf1dd951762ef85e5047207f2a2dc5df0bc60feaa2cc5e10bc6148c20f545784660cfa938c72b0e6e49c2a2ac5bd1d3d510601c9440a8a71cac39b8340a8a3050408c544f888603b423f84eea89b23748b18374a89706340c88df4a84f512c6fe817b031a37e4a138df4a89706440c281971cca509c71c544382f6510a95dd2bb05a1512619c82bc82bb05840ae9204a88f08dc0fe54459d1e3a1c1868e38a8873a140c681911c9a384ca20c0fd287f020c902464f8bbe178403a80730c9d50f607984eca8771af43ae91f6a6231d5c98852438882490a943d28702451f3e3e78540a8731f2c41991b0a86f19c433c82be8a8710ac1ea850f081e150c4228870a86b0e8c2a652438466490aa19c3db07f550c64258870a85f074c0fc542d81d646629bfc4fb26fd3a4617b8771068139ce17e825b0705381e7398e0702fa05dc7218e91027e0452a15c6090472180a5c3c4cb098e2e1aa14c6b7052d4c3e0b3930ea84f050c8d953e58e824f92a12c6a909c603a424554238e120f4aa10c6a909b612f49e7848aa60f4c1c46f53dda7ba22f2a0fc2370401507634c863116cd506e96b879c918317744605419a332122aa0bc1b11f59505639c8559229248a2a09d20522e150469f986eea5931afc2ee86352591503e43388cca81b235444c86eea81718e43bb54098ea6))) (q (q (ReplayFast.packedGroup 6 0x26483140ab8c423efa04cd01f00aa007c00880270256043c88c8441024a445c04c8431085e447488d80a3218602ac8d0831b0fe2202c0fb8fbf09561074062860b0c3a0a6c105911083ef04ac218911d0022009c217911b0882028c86180ab23420c6c3f787dd0a4e014c00f80251d8a3b1c0c48f51236e07dc24884a109525314346908f04f2041408181f9264207ea0fbc011234211040128027083610742a386152746139c0fd8279068902ae217911b01da06247a840a3828e03c4a6c4099821e446409291170882407c09580410062015400c8025014602ac03680cb0f821f343f487d7064e07dc86194c101e2038c7a8911b1f7e026413081f903f60bd48e540ab8256010401880550022009401391a10292444c18d87f10fde20cc92280ab03fa0c041a7431b828e430c0fbc44101ee009c29194ad1f7e539c08f40ab828e430c22080dd019e446c7df84ab0836151c9d140a3821e446409291170882407c012911d0156179c05181f903ee17dc2f3850f088204ac020803100aa03dc00f80271d8a3b1c18d83ef108e21243f487c9065a09e405093550a2a048a196cf51052a0364066824d223611f47df431b803e11ac05084751ea107de287812b008200c402a80f70032032c3e0805b0fd2210c1f7831b03ee430a18dc06d298203c47a88471223507de0c48f5129b6047a051c0ab0bf6179c80f810f2232049488b850f025601040188055003e004418082f503ee4f2419987e5109649141f780cb08d6468405181451ea2035486140ab821e446409291170882407c09580410062015407b802503fa0c0417a93c90fc21f943f48805248a032c18d91c70666182c30e87252222041c08f820b033a02ac1ad431b8022032c8d0802503fa11040138ec51d8e0514861865101ba033c30c911b1f7e0c6c2558501083502b628c812b008200c402a80f7003e00941ea850f065a4f2418081fd0bce0fb44238849106e1fa405687c8865b1464020805501ee007c3f087e5106e1fa492280ad881652fc0658491015a071e0ce94ea821f043c2138125222d043e80f812b008200c402a810f223a1134092911707aa0cb402d8843038e179c28883ec838f00940e381fc865b007c00c8011019601e40a390c301ba033c88d8fbf095e030c0df94ee864f1134020805501ee0524a6c94f30196145495141c785ea407c087911d024a445c1ea844d025603dc7628ec7038e471c30582fb0a2a17242a442fb8246085e9db840e838f0bd4226801f0032004401294f3064e19449529316824b009c9cb410f804a009ca7c90db0fd61f8c09585432792179c18081fc80b304ac0208055003e112c223911b222e4ef49da8f5080ab009410b805920c60cec8898223045643cc88f810f088211342239119223a445c02a901f0fce0c040fe85e70a850156831833b222608ac88f810f08824464226911d0a32111c88b83d50896446c038805900aa014407b801f01fa423c09191150fde1fa40d68125108a1fe47df840b0922030c0de90c30b86071a087c33b222608ac88f822321e60874888906300b20154028821701ee00940138ec51d8e0bec07e8101065a423c390861b25820a6c3b98651083e44542f385f70bfa44640d6911707aa047c3f587ef10921f741f594a108d63efc15c89251ea20a5423881f92236043c07394d885f70cec889822b223e088c8798217004a009c7628ec7203e4e5c88b885103fa1f542f3834b05f61fcc9dc873b0ee650c29dcc33b0e5a47523f9c33b22260bec115911f20c601640138ec51d8e44742a191190a5618022a1c50f07aa436ca3383ec8697009c19d9113044643cc115911f272e445c80f821d2222418c02a860b0c3a44643f9911d0fce14641a585428fe7009c19d9113044643cc115911f272e445c10e91110c3a44641ea8025042e214430d860b0faa407c7628ec70fe6153c0a390c329ea1cec08293b8a9eb040c9dcc175211d1fce19d91130456447c11190f3004a085c0fe85f70faa07e410e911120c6016402a80f7003e00640088ec51d8e1454952840f27721cec42b829502061fcc8478121033e430ca4fc14729812146013833b2226088c879822b223e4e5c88b901f043a4444831805900aa03dc18082f5238e182c30e911907aa1f9c88e94310a2a103c42887e30a220432a18c54f028e4fe60c690c2a583009410a82fb25814ee68e2861b05f61cea439c617042a1b5432947e787aa016402a87e72792143c2f387e510960fb23f3c51900b201549e4850f0fc21f943f38837109621cc9fc85408be7007c8cc44b1a86215021add4a91f7d0cee7638ec506b643cc10c911106760bec00f8025002200640138225223e4ee430e8601254a1cec92185f90be61d4c220841d0b36163c25384b1090a32f29dcc35b21e6089488f93b9029211342e48552a77344649dc911ca7f3016410b83d50816103c1f4860b09821944225911aa77303dc83180550a32048c3f588490fc60d6c879821922220cec112911f05f64fe4a7a911707aa527c02c80552792143c9dc54f5804e3b14763844707f617e48e894f50e754fe61ad90f30432444419d8225223e418c02a80271d8a3b1c18093f90eae0ca480f93c9222e53de22383fa86b7418c02a80f7004e0d6c3b8833b0ee6444410f911f29e6447430091190a32048c3f587e31092) (ReplayFast.packedGroup 6 0x1d9439684f10386359c29b92ab11be238c43487c50a36171420484c71aba358c14cc6cf0c490a3e3b2872d0e720a3c6b186a909be12141fa8d551ace14dc3a092ab11be223c997428f8eca070c44f84c711c61f142e281f78a6e359a0f6c4090c5e23420f5c1bb0ab9049e2a58449088a1212056c5710ad6352a02cd24510e2151202ac6a50c09000e831800300e601dc02c851500aa04c40564121a9be047a02ac059000601dc28a807300aa02b62a7911c8157041485e405580b21454020800300ee015407b80270a32446420d80ad295a12442538fbf223610d4055908f01fa407c01892450f9a1fbc42f811f01fa407c001819d29ce07dc86140ab80b2146488c8027000601dc28a841b295a3efc24880ad01ee06ac9b8937480b307b486180590156444a02cc059223a04c407b81230fe220cc02c911d0262000c0398055069e0d541808775223e08e4879830d0232407a02cc1ed218601642ea9301000502ae42780030462444411b90f303a208fc88f805900ee015401380ab0fe2202c10493c10552182c88c946d1f7d02ae07b8123024e04ac0d6901f01fa423a02cd11b00b204ac80f812f222607b486180ab01fa423c07b8127035a213a055c003047e447c11b90f30462444403b80270fe2200c05591170bd252ac1809480815752041fb83fb06520266357860480b30104001806f00aa03dc00f802703d6407c07e80ff0202423c04c829900b202ac09087ef0fd249149de80331ea24664a4590f28157000c037801f033a06aca7540598532009c0f5901f01fe040404c80fd211e0104001806f00aa03dc00f8ec51d8e124402c9117015604843f787e90fba4914a5393bd298a00cc88c8f51233202847df90f3097212cc241827984f21a32055c49101fa423c020800300de015407b801f01564464a53820a80b30a64020805501ee016410541eb806201040018055004e0a3c400829900b2491488b8437223e08cc11c823f222243cc88981d1061a07ac2f394f68533034c7df80d91ea207b486181bd1d8a3b1c9e7428f8fde03dc09141f783ee01bc9d092ff08d616ec268420b8fde048a0f6c17b211e03f40c6901e821f074410240b7868a028202cc035085e4912001c05901fa423c001817b2185028e03e94c88133109421b8429223e44647628ec7085e10d488b80a32239000e02c8019027e000ca6080991ea1028e9c885270e75026607e8185211d000e001911d087e44642229117006a113488f80710146446c02c813f20c60f3c889812f0bae073c02a82988007109403880a322360164831804101fa423c02a80f7003e009c0988003223210ec88b8035015602dc28a80ad013102de01a90630262010402a80f702421fbc1a59244815706740d580aa8007418c09880a3223603dc28c80b700064e648318131084a082a05bc0590146446c0879117088e447c831851902621094038804100aa03dc00f80b710de1fec9de8f5123320984a4085bd060215143ba9113064a43cc17d863103d9043e83185190262109403880f7003e0f5414788370fd2043c205428f806a418c098820b808201541a587c08147016409f906300aa006400880a301e2447403c8131089610f488f91190a3202dc4159481060253941ab8359222502de83180f7273102b6193843d2236037406c80d321863d447df84b7037a4e3a02cd0630082016488f80b7223a10e4105901f0062015407b828f223214640c690c3015a445c19680cb254502b605b911d00b2447c21c901f015a43cc2f48542865b407c00f832d223607dc23f80a0865b016488f80b7223a082c80f833b00ea0cb219dc43900aa143419d428fa0c6007c1478071087a10ec88d911729d20d6c06e834b21850d6e05b911d203e143c0208059223e10e4105803100aa009492287c90fca21249e483ef0602179c2f481fd21e50cee020803106760d6c861433b81ba0cea1adc04100620d2c3e087cf0fd216ec454819d039d0d2e7628ec701b2034c7a88fbf037a4f3a147d01f031a0a3c861433b8b861f3a147c28f0a2a418c196c059223e02dc88e84390416407c07b80190a1a065c7a894c1028a444c3ba9286851f418c0208059223e02dc88e84390416407c0188055003e009c20d8491065a0a3c19d87cd10be129ca56911b1f7e539c86181970b7a3d44a7884d08677009c193432d804e010402c911f016e447421c820b203e00c402a87ef248a0c9e20d84a7295a446c0698fbe851f418c105828e816f407c05b93f8863712bc07380c2851f03dc08f40b78416016488f901f0062015400c8011028e028c88d843720c6010414791190b960a6418d94c100f23d4406580e3277a3efc93a849500f602dc0d891148637051c9ad4299833a06ec0de908f1f7e034c03e8495274e1f6c05b428f887e051c29185cb0a95028e22480a28417407c09a9113026617fa092c30d2961016680f805927f207dc00c81250a1a4472092c44d293d016680f805927f1026692287ef023d016680f805920c6026409281f7832e3d420e3c28f0cf20a62092c12b21e6015407b801f003253040749199028e05144618261223a444c186810d0fc21f943f4880126ce44448e2861d21b6446202cd063089a447409b8447222e110488c83d50896446c212807101ee007c28c8059106e1fa4a71810fa97e124424a81c68133)) (q (ReplayFast.packedGroup 6 0xa3c2058d35158a352c0f6845d07d6094c6a681b5173e0ef42388ceb06ae4ad4059814d0fba065c0cc8efb0fea3f2c074808318ba0e948cc4471824e0a3c20580ad1a6a352c12981ed08ba1e34310442191ca1e8a0dac28f0816352c09380ad1a6a094c6a681ed08ba27a40da842108e216dc243923525fe0f2c0a29437039e5304078848a890f1dcc22e9235067a0d0410982f706b6121c20e81470a5911c622e89e90e721cb42818487028a0d02210c6e108ba1e342cd8d2709421d946a386bd113e238444b842105820f2c19e44218406084c6a286110c6a35220dac2531a9a07b422e878d158a48d40e180a901c6108437080bd0bf605342cd8d2709421d946a3889f11c61fdc0da83bb08e231722fdc45d0f1a49442ae93cf095e140c15493bb2371108694083578aba13f42db425383da11742d082530aba10845cf85270b4211744f485fb06b6121c03686df08ba0f443d69437057e0d5c342808f1192122a2fdc6df04ae0f4415f44218b4233ac22e859d26ba349c1f58ac5246a0a6c05992b50bf617fc7ba85191efa108420d835b079e3a422ffcac508ba0fac2ce935d0b4233ac14d92b50bf602cc0a6878d13ca27a40e1819703321fd462e816702ca48142ff94250d521b4434691bb0702466477c45ff958a33ac0598d2713ca27a41ab83c91df23e3473980e90a3200ac15483db1f9917ee059814d03863e040cc87f51fa21db462e83c306fe0d02129c1ed0b4233ac2ce8d2713ca27a42fd81ed08ba27a4281848700da48d42d083df0ab21cd467583eb0f1a279456292ff0bfe2e7c36f93ab04a61eb46a483c9166a35143298d47074218d489945ff853602cc0638fa103023df22fdc4091a8a094e91a83df08ba1eb41ab825288170a3c2fd80ad0b0636941f5878d0b02332c09385f70bfe102c310c59b09421ee2205c5831bae376c3ae878d0b02332c5768d130b6e1b2427e855d0f72509494086210a1a042c612840b178a499c98487d68c4350949408d131bae1d7457692350c4251843f047d78fae2d523f0c6c90fba2f1436a82df27560afc5aa82570fad1f761de80b31ef518863549425029a344c3648dd70eba2bb40e1848b271e020c8cc879d24ce238c5e287f7077a46522ffcdd7147e28f491a92ff0b3a16846c185330f5a0d5c3ee825325aa106c3108485004617fa129c6d70ed217843c6862b25a21894357848509161a341f985f901d202148cc81d904a602ac01547dd9ba6344c6c18dd71b9a108432984090c6a450a3ebd191190912063c6848101064944a6542a985521212243d23525fe073ca6080f1090d128626d84a08fab1dcc2964487890e1f2697a848a8c43121c24586af286517fe35b94ec8bf702b42c185811b4a117466545f7828e53440e7428f8aee0a3a25cc4b90369152e34893e08943509435484a1039e12142a3c5e30bbe01d41fd4545913e45bc2e2452781c64a02147c57d051d12e63fb88e289671cb41a0447d86b2451a1f5c13f022611dc080855c86b7008c013850302d21572147c0ad1a7e15ec657845d024e0a3c2ae814d06b60fac0fb859b1ad633d43648acf0ee6359c3ae879d11ba458c2598d63284a073c0a2847c89671b943dc44a98e4e0d0223ec47d07764d34632447d8682451c17482f7180631941c8837487d70d6c6b580ad1a7e15ec657845d0f1a049c56783eb0b364d7423e8ba7077a3b8c3dc84a18d521b4c26d9421090a0f6c8de841f2866190c1e8870a88fb049c0568d3f0af632bc22e828f07d6166c9ae8d3106b635ac2ae8a0125fe1b8423e8d63284a1aa426d82df039e122c0a2808311920f2461a919888fb1d942bd8caf08ba1e340938acf113e23748b1847118ca0eec8bc8ee327562cf2238c2f707924ada1f5c35b1ad602b469f857b195e1174147855d024e070c2db8cf507d6358c26385c51106453444f875d1acd0fae67a80ad1a7e11743c68127159e509435481cf00ea051c09f83eb0106023c044848b081651844678ba687d733d456780c308162e9c16f86d5057e1a141f5440b81660ef47ea43eb8f1a1a341f580b3174e232412b8c65077640e40cb8f6c87d73e047ea8197077a3bfc4648ba686b702b469f857b195e1174147855d024e16742d0935d06b61eb467a80ad1a7e15ec657845d0f1a049c6b18357098e3bb41f586df27560f2489a819b1ee60fbe07483ed810646621f5ccf5159e4ad45d380b31fb50d6e0568d3f0b3a07de0fb8d30851f02b469f8a01024e2b3c4ff84fd1a624d741478d6b0b421eb467a8d63098e1564a0a8c65029e0d5c0fb90ac86af03c491984ec851f28044ff9415024e2b3c3c687350e5a1c949e98c65029e0eec2ac8ff103324c2a093c1cd024e02b62b280ac824f07341478127069734d4196c5831b49049e0e68127065a07b219dc7670a664b22196c45d03d61cb439c931c86531a4c9ed43278e7e506a0f6c5850b063292093c78d039a072451e8d4b147e1604665845d0b3e07ac6c1872509e21ce4396873527a616942d194151bb6344c64286c9064e14bc2a58127087e113433886a90d5e18946e98dc503da3732193c34107860d646eb8c250a660e440859032851f15ec2be85771a7e0a3c65742a98d6e4664247428f88ba07ac39687390b3e34c450089ff0392072c2d285a31ad633d4147807907be0aa411f83408553) (ReplayFast.packedGroup 6 0x124025862aa78f1aec9e354c183a60852a5fc6bb0c6a1d7c30854b18c6a1d7c3bc54ad8d5e181a5becb7116ea4cec5be53ff8bba4ffaa55c06d28dd47468e88116a953202c3df41db83ba0be40ed54a784b2095401554a3815605a2a50c4fd0e75527e01483f3265d45763a1915ca92750bc17c9226a9171dc431453af8e864eba9adc74326b5521635f9420a8ef1b84231868ca8db0f9c7df546782ee20d2847c00302ea06248478f5128af020c0b8543f84260d0a974d3a525d243aa8aec76122b922b645686f2a86702ac0b8543180e61952a15c58d06b5509634886390ddd508626186ee91131afc31c869107ce130c7df88890ddd502633388b295cb055457253ff8ece22ca9fec81911320aac378930d84064c329adc5dd0ebe4d6a9fcc6d70ed2189a1bdc78710f221fc459925f0cd20dea9fac44507ed0a5e33b868b052d4fbe01d8037038d4fa6011802702d14c4e3b09312a7cb13649f1c4590915469e35491a6a7c3025c351826ea7bf1a8c33753d3828211da9e8c19f20cd4f2622a8556a47f1afc91f53c78c6a1bc21c3c257070d4f0e6f68de10c62379a241c6391bd111ee23d84830d194f0634893e2a77b18e42f653b3a99602825d0cba101060a5a1c4c3ab241d06d60da83889fd73fac0c693b2a7731b0437853b5a65e4d741fb405b80b6218c26853b39fd6060483d5297a52e06340c88f109fd73fac0bd8ffaa75f1d84299877a882f012c20b802aa7570bdc8f787a5274708c410a539981da0fb2965c6810d0a1a2c965539184264f2a9c3c77126814e16048808309154dde14a8925264530e60858c38a6eb3b8c94080e727594dce15e925305854dc6a17861b0c09474e17e91d324514d9e3298604a3c350ac329860290e750bc43991e0a6bb4cbc03b844726b94d9693c802aa6c7486410a535d83f218129adc78509ea22c29aad219267b18148a98608a57b1814304844722a64af4a2b433b8e860cea997c609285607e2990c75d0eca34ba985c25724514be604180a4a5ef18e43a08691160e50ec16288e1267a0a4297ac2f125ea03f48c0938506654bd617893e903f601cc11b9492a5d308fc2208654a5c3093c97052d784261dc49d2833f0c5a0d243bc51c18c5a1bc20edc255041e076a1efd3a521d611041ef91c10ab94b562f089f124094b46583943b05920b2c47092d11032010c01f82b0a5a350ec4708e1b1f7e237c4478b070c721d749608777027a528c41891b0a593474c9e352c18c724afe9c1943aa5531e1ca424b078d7a1a44a1d8639160d4a9e121929ea4af1b6c9d282130c5a495a943c339052120f612686ab0d191c5e0ab87a30f4219943318717107948ce87593a50882106a8f6d16b23da4cc2443c6ab08c6221a25cc6cb016612e48fb51d3804200940b551cb8d361a4465551c9a7ea1bc28e3c09707363d128ddd3692875235e1ce8243058e45ac94f8815902a235a8dcd2d723ed46de9ed925926654686175839125f14656175838f27bd353e31c8d4e823b010408e516f81da4eba8a1c5e1270d002e020800a894310c425051338ece4b2288dc6b326c544663c792a69c33011c70c511380da11da105c13d0415444690b92c08a8710ac2a143278eba0c9a86dc673287d1f4636493ee8cd719ac3e8471b8cc21c6a424c1311091121e1ac84868147034c051440d88661032439c23310e542f62be81ec86b7119c1ad4ead806e3ab2831c13127913fc610f93c29fb7088c9e84fd18ebe4afa419c4411065094e1d4825289bb08e426e4fcd84324d9a7dfc69127c939063398e409f4306fca5448c18d8a23027b6c23526c93bee06993769df3037c9b948b58ec64aa2454c7631169223609588a8908b00e4446481b81a20b4ca3b881a81c303844224ee38102530a763c13f08ed3b1621d94329d8303847604c35888a516a467c75725ed230e21d92d490e310ec8e9465b807647222ffc6e1017e0b0a17ac2f50bfd15562aa8b350d421a5c32d4555919e352c3498d470cae233c6a586931a8e0b944618d430aaa500462e8399186a3b14438875d1a913b161dc8b9f0daa093415e4c3585d621445fe48cf8d1e230c6a187532919230e34886990cb7351c32cc7b31a9515562aa8d4b0cb6350c34886589107500462e465b8aaa352c3478753291a15546a58b350d2e19663d98d468aab1a4c6a385550caf1eb46a645558d32350c3508b350d26351c1018657280231746a4875d0e7e21445fe82eb072621c41dd83b9158a2e7c10992671a8a02fc675879d0cb6196432b865f11c2237c46e88971166458c309837908121554693859f1a6921c632b865f27192146177835927fd08ee226855282df08ec0b7423d847a195204cc3f701320fea3e0c43501be1f02427c0ed014d212e35987989093146407d8122908b02049c786e10181082e3ba83548017002ca5380010415210e02081310f9920ce30e841c9003039c25787f9837e4a023fac6e109791fce355870a8fcf03ac1f647e5a5a2192a3f0c6710d020a423ebc091011e1a32368c19d02d1188607884ee8bff0bcc01545fb8da61164258c6a90d19128625883e881cb1e3c974408d81ca0232243c2ef27f911c621e841c858301c49d942bb85821a0415d42af8d820aba205c45d0d6607ac3928798851f1ab4a044253a39e1d540dac6790f31049e09381c3015a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ba436491909b3f367c1965269865a49a4a64c7b30659513629984f30e862194447944d0a254e361dc86cb048e4e32a26d4db22b9504e1dd92db22f1502627e9360a2e345c419653738fae05a2996c14f077651348fb52698f56375291dc6390d221af4470921311322c345b482c70de1484e31c86910eba1d0c47088df1052386c447919d8bda0c0c3bc5171851e1ecc6e04d9f8f66368240fc22705a2207c268463f871e18fa414c6390bb61d743c1874311c2237c70d888f0a0e22ca3e9c62d0c6a4e946cf463f85d609143ae87830bb61a740f287d30e3e386c409882924be4cdc94f827106260dcc31f863d01ae0d341dc92b0a073196c19e4dcf85de0d6419f48b98406084ca5f8dce86f7055c3c388b906f620e46d2d4090aad205e46e916323291d5e366845111350da622a94c8865b160c51f8a3d06d22bb41968757207232123abc32d0b060da45768da5102e376c3ae83b90b3e2f146c184f30a661d5a770c2df05750da66d2858306d2205c6ed8a3f147a1d0c0ce83bb077a32145e2878f04ae493c196816702ca481477085b70f7217eca094ee1947e493c0b28a3d02ce481412b82f7033a1d743b984fd26c21d642cd8d132a96238446f8897111e4b5c6e68ee126e60cfc36a83492962374a770ca3f249e059451e8167240a1e3c101820f297e484c6e986a5247536962c18a3f147a36946428ee115da0cb481cd4e302c64522770c5831b4a321417b8369184a205c6ed875d2ab6238446f881902160cb477085491b0614cc99690390e5a504ca3d917c9dc350045aa8c2507360bdc6ed8a3f147a1dcc7708bc50d96090c8ce947b22e240aa8ced40116aa2f14121877305ee0e148b8c59b1a2602cc15883c524d13b8627e877305ee1e3c95b924f02ce059490291710f720f143ac86a5067e53f491d4da58b060da461288171bb61d743a182eb1dc20e4438d84f51b4a167c576955b225b45948d04ee18b060da461282eb102e376c3ae87830e8615246c184f30a661c6c770838f11662d5446f91f724421b2ca9f8dcc86d3160c1ac82ef102e376c3ae9551190a0da41dd83b915da2f148f78d8309e614cc19687578b46344c955950f233a237a1b4c5832aa232141ac82ef102e376c3ae87830e8647bc2a48d8309e614cc7708757178a1b2c12391f711be237444788b322c645741b48377072a2d544288dc50c6211f43b88dcc86d305ec1b490e1079244b23abc2ef0b060d648f78d830a66205c3dc84f32aa232146ed875d0e861e8446f88dd10ca223c8b192d722ba373431686311b8a21443ab86a50c062d541f18245072a144c0c08376aabb18c48ae555b8f42376aaacc6cb064d555e3528602aa3b223c278873926525472aaac20f067d554e36486a1064d554697282f708fa0e8c1ac930925be1c843b88e73070a4bd433c9363067914f63a1853d069a1deaaa7c6b72a9b0b5c149554b8d921e72454c631115155263558294aa570b943559267049a54aa996c88f265a4ebaa9dc631266d184e3618612a5170e5c12286a1251554de16b83d2a61b0ee49a848178eda54ec17b858328021eb45aa8dd30d2e0cb42d08d130d7e16746c195370dae169457693412a862f1440b88a7058e090c059930d0de1551e8ad8e7304294c3698682acaa770cb42d08583190a344c3d6859d0a92360ca9b85330b4a2bb4a9d814f178a0edc05990a7256a3f52aa2c24706f136fe31c8dbeaa431d5ca908334aa871d8429984f310d2223c28d92d922b954ee3b0853309e64e94a87862d2a76146a8a8c635296245443785541876e02cc7ea536b872e4daaa9fcbc52a7b093416b9390aa7721b48ae55398d2219baa9bcdd31a26360c19d8dccaa6b0edc88a536783f24d749b351b7876e46daa99c0e3018554c66d094bf1b3d2fbe5f78be6aa5f042c54d552d96f20934a3b539585f24e52a95d38f05292fbe61084c317dd54a605292f9010e1572a8ed51d1af9504e0f68581199548de17b92370a9a1db4a0955278f1a13f43b99526866f00ec01c8336aa4f1d5474b4fc1a18a41940d28fc0aa4b029497c952384ba480aa90c1f503e20852a8fc6d309b61c2a38dc7830e354d9635982f708ba538c0b1825d04b615742d1872d0a0614148cb9364a94f4944a53855caa3b4b5c5d654ed89b653b49f1551b845a0852a8cc6cb2a314fde35e8693237146a63c686d523511c6e38d871f1166497c46f93f68e3719a438d55198d922e5291dc6d5247520f636a883c865b02b4196551782ce059490254a38fae528aa8ac5a12465544e3c586df23515446321870aa94f140c28294a70d19465e035803d006e0194a529196a7c71aa426d93e2aa1f100420490eb1b99543626d84590911542e10194beaa13170489054338fae50ca5aec1951e452d665ac863116b9541e974943eaa0b18b431a93a51b7d50c611d844d2861540e36b8624a6f71d849bd915ca63f1ad4a47931eaa031ab430454ff807a00ec304531389e64c4aa7ec20f242553ee35494f988ba122a84ac175212953d62ee86c508aa19baa79c501020d53c63b8833ea9df190c9d253298bba4ca288cc773223153b677184bca9d7532c05254e98db21892a73c4370f99504e0b2855928255396085897ea9c7058c90154db8c5a0f8c30154d188a219baa64c6cd0cdd141e3bb85071f7d531631693a4a987) (ReplayFast.packedGroup 6 0x2a3e196863f0fa618142f38a1d068622245ed91672802095c2cf8b6924762a6c1de943a943b222430285e70fa60cb41a18a1d02162a3c574952e951f18fc302832d0e860eec5738a8f16192ba62cf87d2943b0cb43e98605111218fc3a18a1c951f1ad41d88ae8943b179c1a186bd0eba18e43728a1d0d6a0ec4577839105d64e3499692bd0b3e2a3a577c5e7068628741d886b515d20eec2cf8a9a95d31af497b8241049a4b445b44a1d8d7a1d7431c8691143a2c342cf8a9b15cf0eec8bc9165287528761c882eb104e4cb42cf8a86911318142f387d3065a22241a187ab190e309c8b3934928020e9c085825b28f645c45ab4889865a1f4c3d587430c0a18fc34886390bce0d0c613810b07220bac4138b570762523c3b986e50f12167c577888923a240d4815864b076e54f45e34889865a1f4c30285e706861eac613810b07221d0c31f86910c720bac4138b570762167c3b986e50e4e166c50e8d15111233348bd947b206640d486e8340943b0cb43e987ab0e86181431f86910c72179c1a18c2702160e44175882716ae0ec41b2859b06b634544448ccd22f651ec81a94f70a1640b21a1c77305de1d541ac83af2a4e0cc4a47865b0685225634882c7266e225494f4605865a1814a0083b1143a31f457385491af614cc3b087ab1b8e2ba460e810b07220bac819938d28a25204a9b8bbe95d30ecc1964ae78c0a500450e8c7d065a523c3e9863f2a4e30741c882eb0f56371c3ae86bd265a167c5734a1d8c0a0cb41d8828e90e71dc4a74473baa5a3142302c7d3065a181439d8b4f18fa1eac9a482f7074e4adcaa88dc702c651ec5df8c1d15ce042c1cd83bd20551cee3e9863f065a1d4c3568d7f143a1d7435e873b24d20e9c6358c1f17b51f761d3828e8e771e6c19687530d5a53fc2ef87890ee613f4a0491d10e7626345ed82f902164d7414783c70b3631442cf8aa306b64e549da846906ae1f5c9ba88730fba0aec5bc4a1d9afe0cb43e98a1d0f562b4e2a4832d184e321c5ab8d8502160e6c9a483a70a6651ec8194a1d8ea6177ca0487ab190d18163e9863f0e861e1c50e8605169e30741ca824505d62ba46e3875d0d7a4e349968bbf15ce54142cf85491af613cc299915d117e458c458837902f63b741e48ea28c0b0cb43c4863f0fa61d4c934838d168e1d743028c210c7e1af43ae832d0d5a1d4c90c810b15a6160465a52198b022f9a610c6bd0bbe1dcc27e859f0e761604174932d1561181631f8b470d7a1d74934838d065a1ab43a987d308ba527c1e283c7184218145868b43183f042c569d44d1821181619687d30eba18fc35e8c210d5a1d4c3c386e50e86307c08582eb265a4e346088825289a0c5c5698bad2a3a07742d1855d0c0a182491981bf22a6486415d4c1f8eba0cb43a986ad29fe1f4c4b98c0928262a6c60f8739272a05842ae4c1f8c7e0cb43a986ad1b3a237c447915d0c5a18d43028c1f285e53c26cec6bd18e71d743ce4c218d5a1d4c2ef83650f121dcc27e859f23aa1cec2ae82e905f205a4996938d26ba1f5c0448a8f10e60aea608c8df0f392d1e934832d0fa62d1c3d5858119992d1e1c6832d0d5a1d4c2ef878908ba527c3d583c707922d5c613824502160bac5a385491b0a14cca26883906f205342ae872d23a205ec8034b4794861d4c35694ff0bbe1e243b984fd0b3e474439d855d15de0be49ca808901064d743eb929710e60edc15d8bc6943b0cb4177875506b20ebc1988d7f20711f4e19687d31b3a2874639916726925004aa883a704b651ec5a38c1103fe45da50ec63f0fa6367431c86e5065a287435a83b118423044085839105d61eac6d3875d271a2ed495ed53d05ae09343258291206a0ce4a28833c98430cb450e863f0fa6367431c86910e861d5424381dd0f5617b46108da711162ed48a683b92875287631f87d31b3a18e4348832d0e862d1c1ca8a1d1822042c175882783ca4cdc4138316943b0bbc3aa8359075e40e419847d3943a287c19687530fa631cc8b3934928020bdcaa883a7223251ec5a38c111ada1524085839b0a6640ca3e9c32d0d5a1d4ca4687d29b3f4a9429647d3a4d218fc5748da70eba2d1c1ca8d7f18220bac9c68bb50fa6042c1228783065a1ab43a986e50e860f141e48d9f1ada1524279853322ba513445f883911620de40bd8ea29b3f367c19e82f92432084c9b35269851e0cb26cfc773244e4e1ca1792bc9aff0cb4687c6ad0ea60ebc3cc4c2186b20bbc31f86e50fa64e1c23e833d0ee6080c6b69531258a4572574c7ab065918fe1968d0f24d2367c31f8ae928021ecc6404ae9865a2ba43d98d7e96a316046224ae98c7e179c19694c919022d448b39551074e4d9412b825b18424d1c5748bc103fe0e6c1de90fca9fb1b4c26d94ed1b933b14242463f865a18fc35a83b129920ecc610810b1afe308417583910eba179c8bd879928f61c84393938d1782541c6e4864b0c6240d231fc32d0e86532451a8a3116a20e54a7e8c21021618fc2c0947109e2331c0a6917ca9fb1d541d785811096331aa38c2eb048a07941bc9471062d538e1dd9194a9b71b3c3b89542a2e307fc6e0c1e50736403a687c32d22e20e9c1d883af24d2367ca648c811b822d44610810b1a1d35fe2c08cc69a1f1ab43a9875d29b635fca09944d15d2237c95585a31a1d536e2cd859f1a1e)) (q (ReplayFast.packedGroup 6 0x41b243ad22f0f461e8492a8d110d961d946e58bc324623602331d14d10ea13ec3319200a3cf1b148f3558182163522a03d40729fb55246eb5407874e1eac6ec924b17860ef457582f7280e368c9d5c56b1a9118fe17b8773275653f431f557f8ea2042c18b525d8dbe4972abec083005552863c694a0a7ff4ffc6e555278b46168457583bb1bb1543eab18dd90a623662315d505007600e419a46278c56549c313513185de543a68bd0330a2244c231ecfb50362417a2f5cd1b297e345a1f2c3e50c7a17aaabdc7ad1a7555e631888c0a84315c469a48b98bb622e44519420a3b31d848ec54218d7e508245cc787117155de03780c0aaeb075412f5573829e0de2ab8c68b090955be2c18d64a59b1d8496645278372149a8ddc75d237555b61dc8a92a37746ec8b854218c725082ab5c3b9160d09c613880d704d555a606f80d904dd52dea5b87f0aacb1cf43939564aacf1cf439392d6aacb47bc1a4877b0b26558e29d832caac30eb4148543981be50e2aafc75d1b3a4da48b84377876e0ddaaadc3b90f4555262c18d48a6f31e8c3d0866526f10da612383689e8f3d1c87e52d38732053c8dc871925a554fe2dd87b895ef18bc57b553b8746501aa9bc5311b2d54c635e87a2aa5f160c6b4552d8daa469aa93c441047219529c8c257272150fe3938721287d54762ba832caa2b1ebc19655118daa0b7c385550f86b247baa86c0e30181541e54982c715115416390847ca7071d749c18d9c97331afc3608b989aa735446b086311ab1353e6a78d52aa0718d43178de2a427484c6ce443f887e107aa78c08902d15386172954899174ac411382290ef131fe22594e098bf317c63f87b51915317e2bb8c5e991753c464554fd86be0d02a78c58318bd53a6010802502e153468ae93692401532614187e69e6b3cd40cb8ffca93f18b4303549388b2136c242548d803e4bb60368114960b095c976466d877619b222dc45b1609520634e953aa8ef1674a8a546d8d5e527a8e9c25b23a54ade3c69476a34f1e348d3420b8456082a895c6a5256d1f4e1d687d2977f44ac5df4aa38f1a2a8a309c7630c255096354950ca63f1e2498f51db8e9a476a99bc69d266d50763a3941c96cf1d045b34ea385ae3a8aa08c06f0ca9502e5d98bc908122e5aa04c44909cd4fce3b49502a7cf0534a38487f90f221fc459925f0cd20de29efc5830b0232ea9bdc56b1b7930ae31a863118554dde2f086cf0e16532c172942ca6eb1acc23c53718d5a53fa321c6430c0d4d9603684e688f30ebc23c535d8c7245c49f99346a62f1aec31a9316a68f1afc26386ee9fab43840d28fd4a6332be431a8afaa62f50448f25305848e0dca91fc695247d4bde35f84c728490b6616c87f2a5b334d429b8d24a5a31b4c25e52c5898e1bca95ec6bd0ddd2c9634a8b24a56f1b3ca8852af992a166c65052698da64aba92dc4c9092d48ee34f94d0a4331e1c12286970cdd48360a78adea32f066c0c98f38a2e31d04a054c99898e132c64c4be389962f8a5e3c789178d45461269376a1bb1d0434d85ec961f0e541c88b0e9d4709341484dc7817e0b5c38bc6e1264519b633691650e2d35fe12686d505b20af2331c6630aad35f631a88c09af71b4c35484db078e1c2a322c6cb0c890a061c88b6c84e709cc140868c8c8b1b245cb44118c8a1dbc36784110c4931f68008193205531ae1639304983f1abc9068c1f0055308635d9150983f0fcc2424c1d8736090c16393e0981302cc98c4507911e1d0c2ed850697cf1164a7e4bc78dc24c7a283c50711652a8e2f08aa2862b042c1c8831496af00645ab4bbf8d5200f401b950d232d2da63388b68975b1b7c92d4b69a75a123422184ec96af017c08a4b4780da0b9a582c4df07e21212209c41307c12bbe0a281ce95d31c849b84ae7807a00dc2464ad3aa321e723e9c2d70fa5205e40b943a954713f498b4829905250ea54dc6310d3a209a547c02502d12a1e22886ef25b2125a50ec39d237122e612387568fa709349f345078e8618e4283473ba8f6045c17f83848e3b11449ef432d8ad60cb231fd2a5082e14b411d86248c0b1d4c3049493265d179e35e920086871f5c0b8432d865a18fc30283430e761c743e985e70d7a1d7431c93dd22b9179e2f38c6b1812459c9a49401074e042c12d947b22e22d0a3e9c71d0c7e1cec35e87830c0a1f4c19688b90c721a442ed915d111223141758e1b113251b47df86ef17ce0f8c25f86b308ba121245cc6050c7e18e41a1873b0e3a1d7434885e70dca0cb43a18c0905d6042c1c8938d104e2eb45a186b507624af23aac2eb11111c7631f873b0eba0d0c30286390d220cb43a182ef0eaa0d641d7833103ba17b44458e1b06820cf443388c50ee2080c8ae871d1af91cee1a1832d0e7622e43d58c8728022b4a45cc2ef06b25544643876d06811cee39d8787068618fc30286390bb60cb445c82eb11121eac6c248898e86222245cc7ab184d2226279937a8e7718fc30286390d220cb43a182ef0eaa0d641d7833103ba17b4445886706b211f419e876d0ee2074c11688b904290d0e31f86050bce1f4c19688890eba28741a18a8f0216484ca1d873b0b3e179c551934928020e9c739947b22e22a1a39dc7892a960ef454d86b5291e500439d4a9b82162a6c9a4947b074e179c8ad8e7322e22c1254dc59b18a1) (ReplayFast.packedGroup 6 0x1cd4756855d1c163a6c09f80f103d6073a705d57d1c8e064c0c88ed91c16533493894409d5b55f47238ead1d36373434183ea9d5b3734abe8e470d061cd4339855d090a064407e8ead1c15206e152881a9b9b177c2f095a51b9a192c77295950bbe1784a394dcd9b9a549c3d986830ce649fc38184849b9b5694a938ee50f66177c2f085650ae237343188dc4a4ff4a0c93f55a5aa4e15942814809901220c2ad1c7030c954c7639587372639549eabe8e472a4e56541a555a18af615f466155959b3e55f47239527a91e567474d95951c16549cacfc17b1cf55656aca959d8ce61c8c1e48798ab3706147054d6d9ada15f46bb559583223a6aaa3c0472a8d56262f085e32b2955f6ac49452a42f17942f180372af90ade11782b7242d566603981faab2f20bc092c135024956261e7818d1d3518fe11f863ea7131cdc391823506664e2210ec21d0409561e06780db1c495526318862f11594c2eaa4819f0342385a8ffc6f123fe53f2935d30b009219ec342926b26171cdc98555838c5625faaa4ce5303563872aa3c0390bca178c04480fd00552b960a78ae4aa773964731860d1cbd549ea20805d07d953cea798e9c9dd33ba421c84371dd93ba67748ef0a9e73a243068ea8a8ff17842f1841f0b361072a36d40728d735342c18ddaa80f15f42bb8d6aa7ff382c708850f1be94c2e9f0930aa7cf492475453e182b6057c902427d84fa3b4a9e4d4d723314eae6fe8e8b04ca3a1a9c5c23304294d86226958aa5df08bc90b52c780e201bcac543c385be0f0a23fc47f07f14926a358e869d9301cc08c46bb8d761afc68c427d9c7e143c76442358bbe179413e823503f548f6754947f1d1548ae24583fc8c231d7c3a08631258e18428bfc39f064d40bea698c39889213b2118c2310a05295e61c8d64912b090c44a47a594ae250231fc44b2b15105e6b28d690c72355a1e1c6d523e108c61968d4c842348ac3d29131046240bc17b93871bda48f43b9927904220e142d483c30b2607040628071082e0464a7944178aa6105a108c23102b637b43d282110ee60bdc93c92a50b2600ac20b902f270e18fc2a9867f253940be6f6877305ee49e491e87a5029240bc0af815b082d41b62b58d6284631e9491e8231078a551a309d255240e184a817d23d028205246f687a504621dcc17b9279245240bca79825d082d367e2be80ad0aee34fa0edc32d03b5105e3b98211082e367a817d30b04b608526f6c52912a3456c302c3c5247914a601c803b0b3e5004898860512862544493857112c20e9c294894b0ea6042c6e0895694af019c0328039007601ac4bf8a5722ee280a4b7c32d13c9181630294010b3e24cc2b5892e8c0b44c42cf8605073625bc2b5896a9bb30e6c4bd46059bda48f41d3916700ce01ac1e787b30f6a0f3466485530c0a0b1c88e90c30b7e3762302c9f30aee28ca294d131280200f48b386790c0a47ac91e80130f4a08c410a921700d61dcc9b087b30caa14a26f6d23d078a00dc01e859f22d219e4345848d252537664f28581135514a629486249baf4e548bf4dd18da6012c02384592491372e22887d08f771d7c3dd4c738d9231ca6e1c6d70ed2530a046c6d308c61e3438584bd0b4602326d1c39f29f93606178953a9ac3160c6964d4989b2123a688c58318c112e61de84b899931a2c33c8ae69907116423f83db0979308e1d3884b0e4e0e0a5e1c6b50f3122b645685771ac12d4e1ca92ee915b22b42814aeb872e09141dc8a3b8d96236250ec6a1143922b645687b51bd92396101833c915b160c6b0487589f64f2238dc6950d820b1c45693e08a0755246eb958703b73524a038c830e3655246eb93ab1b46565c9ba8c2305d60eec575859f1b020ee45e187870ea213cc3d98dd10d7a076c8be95272b12140c91993ff11bd076e472871b2a92375c9d58da32b2e4dd4611810b0ea2501c64182eb10ea2d4c1ca824507722f0c1dd8aeb147628e40a6947106f2370c41c946d104a46340ed831691cb55246eb93ab1b46565c9ba8c2302161d44a038c8310ea2d4c1ca87250ea645f49f38dc290eb501c641871b07722f0c1dd8aeb2a92375c35a83b11b8e54f46888d4910ea16046644875a756368caa48dd71a92372ca038c8326ea167c8bd8c2328f63604326839102161024817471b9a9255246eb95970e361d44836471baa92375cacb906d2756368caa48dd72b2e21d4425838d2b063764a038c8305d61c6c6c0859f15d646848b2938a90eb4eac6d195972b063764a038c830e4a54148be8c23029a0bac1c8837524be239443a5597999216046a45583aa92560aacac43d083d564e3b291f6ab230b1415d558f8e261e4a8f3c76723cd1c6e27987650e354b7627a92dcab1b0b1c91f55398bb654e23e3c7c706f10dde1238376ab1717842ef8650a717501c64183bb10e9236646c958b0e264e2aac5d1f70e1a2362ac4d2010b3e3602ac3c7ab1bb1560e3d58dd6a9fb1a4c3c9525d849a4972a03d40729fa153212dc2fd04b648a2ac0d4cb013d501ea03940116a6560cac28c230736561c8d694fd2b0240aaac3d58729fb0e9ca7e5587a756368ca008b532b065614611839b02ca501c87e9123061a045c815558585ee54141ac83a30661560eaa894012b060d740fc81d522ce53f2ac1d401285e0cf2836d37518453f2e7e590d3034a))) (q (q (ReplayFast.packedGroup 6 0x16ec06b80cd02b2013c029800b0bbe17842ec8e1d1d163a741df82b707aa1464a79840f196e361c41b83e710de1502190c217028a036400583e30d0619cc2448e611dce3bb428c8eed001611d42858ca0842f051406b80cd01b2562471783211d9d05160ac8dfd028a383410b847f0baa135210bc1451c1a05646fe821728b206f46f980d31c1e1356ac484ab887a5182250c13f039d085e0a28e0d0bc2178c2509589042e108a250c1451c1a51640ac8dfd0bc2178c91a841d28c2085e25b8e0f01a637ca0a2c21700160f546fb81591bfa013c1f184ab1be606f426a8e0f028a150c2dd85cb27fe38442378519094105160a294528a8705646fe80cb039d13560ac8dfd095637cc10b88011c1237e2255c2171bea002c0ac8dfd07c61a0c33980d301a2383c70285cf077e384c24684ab0bd238041e593888957002c28885df1a8615ec6534217842e11fe70780df1c0a05641e88dfc842f05646fe82171be6034470283678796514a10bc1591bfa032c09f81bd0b9e073a0acc05300160354067847f02b252246f983bf056e384c70182b51c1a0f543068df7100237e407d819f042e0d9c20793b728d10d9e15a8e0d0a2a146470885c708924f5a10bc15901aa37dc0299489019e37cc23f82b71c060efc70982b51c1a18344008df9033e0d9c00583d5008e032c6fa82170a323844224816e842f085c44643678016177c2f0803b148a17a4700415982b211fc1908c2882b3179423f85df1eda033c00583bf02b238cc71085e906ce12ac26a80491c5238c471581c300161cac39a85df1c2e14b428c8543034e385456a944103811356067815909560d9c715800b08fe0efc71985e50bbe3db471085e91c4618341e68e311c66177c2f08e270eea3772255c0cf02b20d9c715800b08fe0efc71985e50bbe3db471085e9006e032c2f084490956388c3068a4702dd12ae024816e86cf129c238416f82de514a15ac4ab08e105664008047006e0204902847f056e0efc2f285df1eda0134065873706ce12bc062829b056a135423880f700161a0c39a85e11c9e395c72c8e5f2a7607441ea8ff118be15740ac880688e317842f1847089ab11fc1b383bf1cc5056600580350bbe17840e885e90f7a05646d443bf8896028a1b3c367033a12bc9c743678102032c1b384af01890d9e2f2847f0bbe3db40408047006e481415b805105360efc3f88367101639ac0878e68877f03dc027811e86cf11fc14d8081013e0adc2f285df1eda01443f8884110160efc1b38eb1021e3af21dfcebb021e3aba1b3c367077d11fe06d8cdb2b0e011c0c6817b1c7e5104736438b8bbe1784ad1423f885a4912005cdcd186a002a11ac5df0bca3ae47b6838a8017373467e800a80b308fc908400b9b9a177c2f1867300161a0c915400b8016373423f805901ba036c6148ecf0102027c0c98eda80b3373426a945b00e2018c2ef8ec5046a11fc005803d288601642a3c17b031a38da02cce4529321cd4774945f0e56177c2f083ed0a5a5194a478e350a8e160c6c58d8d142218cc31880589c6b39140c68e349c8b06347254547a8c634ba26ac54708ee13526b6c5df0bc218e431a8a4689ab151c08c84d500160c8c0bd8d6c89ab391411a8dcd08fe19ec39b85df0ce6179439184d50e163db4723833089ab002c0bd800b046a373423f8e851cfa13540c988ad1cea1bb47368e47813e007c7234e458a8e04626b6c1931ce9151e2a38dcc99b7036c06a8e04986314643e74c2f8d860c9a614c0dd293921c66a286311a85217e1968bfc90bb3bc476b8eea80174c7400544d59d023a143ba8e7089a3178461484d12a9218e461742359dca3732005c00b1b9a177c2f18e1d29ee33f475482351d0e08940198e9f086e30d4752885d1d1648f406f84d51086394a26ac0df10be30d475285bd09aa11ac23989251bf921761e694528fb33a2c190c2b719b508d675483211d1e33f42ef85e5186a3a943ba87d927123db411a95471bfa3a4c0c18e648fb319ec339923d0e1622b2190d4751daa0c8474981991c711c1e11f91cc89a317846188c2888773bbc24a8eea8147177c2f087072499002e0548dcd0d061cd4005931d1cca391423f8e9f01a6157461a8ea50b7a10d421d846b0fb23a7424a84d110ba49d498580a28fb3034c05485e110e21244268885d26161f6221dc47f1d3e02a433d86830bbe178c1fc80710876029c25e8e9d291e35b2722ce65030a37f2704c3c91c8a05fc0be8e089c8b37d40c18e449adb125464b4d138aca35b2681ce7b1a0615c46894e7b8afa15946844c979cf632742b88c969cf715bc2c28d0887fb177c2f183fc88ff177c2f1844308fd002e6e6800b19fb110ca2d400b9b9a002c0dd945b0ba248d267dc0e9039d002e6e68c350152373433d86830bbe002c76284bc80173a7c75284351cf638e409b80d31b9a1cac39a85df0bc221c474e84950a5a394c28c8cfb19fa3b94754863300153b962ef85e329ed3a6e71c81971bf939ee6e680fd1c8f516c03a81129c17159c2bf8ae29b9b3734abe8e471dca382c07e8e7b02f6176474d4e0baafa391c9e28e9b2b3e55f472393c51c163a6a772cee51d36382c772959f1d353b963398683090a55f472383eb1d8e4f149498e7b003e523c052959a9db31cac39a804b0a593ab602393149b9b3734abe8e470d06) (ReplayFast.packedGroup 6 0x4a8a23fc2f7270d11c6364941a887b18d4522440f944618e4510440d8bb649da1f4c1e5238d0f5634786990d2653fc52443cb807200dc89743bfa1024d3c82c42078d6e0a4a04ad29114f901f603e8a03012a081a1a5c039006e539417dcf0f1ffe05dc7f7409580fa0bec04f806901a602543d242fb80fa280c1e282fb0602085c10343218272409a10bc3c714f2280c033806b0f6a29042a9956329ca085a17dc97f05de560a10bc039006e00ec81190171e3209942ba8941076229f203ec217064201f417d89c713f2019c0328037007a01ac1a5858b0b3a156c2a989e513b2529429b848f134213047b9847522790d2e17d89c713f20534008800f002a01ac0b989dd0b56166422a89d9083627943b084fb0a6e155c43c88690a36102487589ee85f7004400785ad0b4205ca03ec2170642004400786d1077e0c8410b80670022003c00a806b069605cc2ce94770a9e240c20f890d0b420bec299807d11f50d2e10b83210022003c2d2817080fb1b1401c8037007600f427984091ee2443481e913b20ee23447ec812b1d6e10cc112807d0fdd0c86190834b077f0efc3d58a72877f1ebc2ba8a3886db10248f1434b8f5a085c190806700d201ac1a589910eda1ebc2a9896f2ac60db40698a690af226dc0ac86af29fe1c9c9a0436d8f0e1d0c01c803d00d201ac32a8a49274a176c52c875f0c6247948209141216244e445f850906da22c21a5c3212a2a0c8400a806900d615d41a586530caa034ca3b855f14490d2e190857500ce01ac2dd85530a7600e401e834b0c724104288914086ab09a4494434b8b761e2c0328037007600f403593a506961a3c34a86970c0e26bc49b8a51291e4f34276848e86971eac034806b14c229443af931702b2132c4df4337931e034c4cb43218f5e1eac4f2857d13fd0ade9d289ee842f0adc10b42fb80ca003c2d085a501850ade8ad82b585ee09f63b6821d878a0d0210bca0304ae459c103c58314f906e6361861082df176c44d880f253d056601d803d0d5e194c30341478ee6541417794a0828b0b5c9f740d38ea64dc2056c2ef06b218aa051c3b10129027ea8282ef066d025612686b52929020602480470d1619fc161407d805e00fca3c40538dda10dc9584051a6be5414a6a404f861a40d2006c159001a4c74729400d801a514a026cd9f015a0d2a006c3cf012a056439a87370bbe17940698e6501f602040ac80d31cca03ec0518095009e014c02880cb00161cd439b800d0032007c08380a1233211ac0268e8b01a2387415a8e9d07aa0adc743807d0896027c74481d10e0e3a3c0a293bf053620ac4238ec106aa0fa426c951c828b056404a80a301a6399407d800d0e6a1cdc08380cb003e46640268e8b01a2387415b8e87003201f404f8e8903a20ad474e8261009e0144747821d277e202c3fd87f11f9a2124180935f1d4901f60ac800b07c64f9c03e409f889608cc8e6945280fb1cd4341855d0bbe160c2b88d36809b007c732809f04f900360ac8e65012a00dc06585df0bca051470e80d100fa3a2c7b683bf1d0e0134006804b2b1210f40b78366809b17942ef8f6d00160f8c1df93e71cca051498580370cf6178c02492ef0056493c0e08aa5073205547498add05061204427400d8016056474e83d51d52013402880351d1253cc0e8800d0f7a215c403840d015e081a069c09502b2002c1f185df0bc217940698e9f028e485c0a28049009638740688e8b1eda0efc9f394f3148d051e0ac809501fa06e470e80d1028e3a2a0dcc15901a6200474f41479c7253240cc8e9281a7056406940a382b2028c74f80d381a6037c3ec8e1c81470254065814707da523c0ac800b07c61cdc2ef8723014603f471c85111aaa0664749828727ce18fc19a94451805028e0ac85e1242e051403180490096298c70e94f301a2028c7454147812a056400583e30bbe19cc2f287230372085c0a28e1d01a23a2c7b683bf27ce051c1e38798842f06e40ac8e65012a032c00583e30d061cd434287370ce6007c0839199291e157417d832126be112410b93e701465582190c00b1d4a0d9c28595891a62146474e42fb82b2007c0659199056f0a1c13ec1871d25085e2ef8dab0aca171c6e241b982b2399407d80950e6a1cdc2ef85e501033a7c06980df1c3a3a2c04081451dc63db408382610372056474382b71d120744027805101960c047e693bf0ff506e6a289452828f399498585df03822bd20a2c0370bca178c7564095828a035c10b814706420d9cac482fb1d96396c06b8ed30a32033471281591d16032c04a813f08e1025606b80cd1c4a056474580cb00160f8c71f827d02fa0254736927d0372124494042fba8a60514066815905f60adc1e58e1c85f7514c19083bf028e0d9cac48159009e014c028800b08fe0f2c7528e8929e63a741ea8519081e0bec42a8009296911fea2981590796394a1b3c72b0e6a12ac2964321864205120a3c145028e0c8606c81591d3e035c1e88ece828f085c0a280d7019a032c19083671c4a051c238c1bd039d0d9e1b383218892085c0a280d7019a05640658e1d1d1612bc38484ec842f051410b85c701b205642eb8e9e842f051406c81590e561cd410b852d0b1e11c42e88e9e842f05140ac8217064215042a1847f0b9e394a2a1c5cf1d49150600583e309ab1a0c339848c88ff)) (q (ReplayFast.packedGroup 6 0xeec70d88131132209444780ad11de250c1758707059a0b3c1f2895702b2079499b863b0626042418b43e580fa252c181803b007a1abc1f2860712be18b43ae956522ba253a383c07d007600f4378929f0c5a52b44ab45998606190c30886930d7a00ec01e928b058e02b44b3859911ae23544c788990d5e470430346438e7a1d243a383e513d5175601b803b04a20e94a1443038c221e943218707077a1f643a486e50f0601f40328039007601a43fd87f111ee25a4a008ded125a0b9c4d285d5058e0e848b5876509e6407c71e900b11a60f14459830320391fee31987a48fe318443d286430afe1f6601d89a12b0a50044b5892f0f8345ac40a8c1c8e0f18442c2870711ba54c2383d1630f861c1a321c07d0c851e9603e86430c221a4c944874d87321a661dc87a48c8716144a3463f874a071a315d26f251d18462c285830e9a02b43e089a1125e184403e80370076252c1dc889313091846308807d0c861a644b5894b13d618ac4f7922111ba458c31f94011309190e4b5803700761d2c3ec864311ba1f0c3c9838d052e2efa3ecc75d13f11f062c189f28f7b0944a4a47a5848e28ea3a6c0ad0e991d561cb88d88e9b1a842c1807d0e9a25644bb88ad0d960e74193474d8e9a01f401b803d12d645ac466914d13f2252c4d0875d25164cd4a12898511fe271c6f692ab13b11d3639f874b12f11c56352862a8e0f02b403e894712d218fc8b586d193025004496469b999245a2321c07d006e00f49a891f7128e1b24a1289488c7f0ee49994633807200eca8283a3230118ae01d803d0c85184635486ab125917a6236866e8bab042c4b4454fa31645341dd93788a7b1d942384507927a034c49b43e5807600f43578608879700dc01e892d1272123c25f92bc84e31af437841459426265c108891c814700e401b83cb1caa3ffc01c803728cd01f62a780a300fa051446a88cd1c36453492a861113dd05661f2888f048a1d743c182eb03ca4a7c29e850704e2322a051c07d028a23348a6925502b201f40518145119a45346ce88d3111e1cfc3ae85e90baa18b43bb862b29de27bc3db95628c57056403e8145119a45346ce85d50c5a31cc469888f13d629144e5915d2462281a0a2c0a3028a1a840ac873f0f260e348ad809f0b3117a603e81590eba1e0c6ce879d18e617544f98a590cc227343168771042611fc9188dcf1322282c3aa89768bab00ec01e93a514b229143528606828b0564051807d0a9e24bc728814513e60e342e5c6bd0d260c9a2a7c5830145150e35e82b78d26506a0acc0a3006e00ec4fc81591276093416b82930d6e15fc4dd415981461a844fc874900fa1e0c01b803d02b21e4c46a88cd1c3622648a6925514ba4e9410987710c5a373c4bc9337149a53bc45686bd0bce227c92b86ef141e1c5412086790d1612fc918889b0912274422889ba82b30e341ce809f12f1028e2a18159056e028c49680a3125e153c2b589328a87056415b8037007626fc49e824d2a9d05662a18a73056e26fc03e815911be172a0acc54313fe29cc15b89bf015a25ec03e875d0e8600ec01e806900d6213444785e905d24b5c530948114a2056435786070f6e17522f4c54313fe29cc056897b056e26fc2f48997111e18ac085838d104a095c03e875d0e8601a4035831703ca0bdc52885cb25ae177c0ac88dd14c21b548d3935b144918ae2a189ff14e60adc4df85e922b6265a2f4c0ad12f601f43ae874304c21e0c01b801106ca09141c782eb0b96237c46e916306f246540a683bb123a0ed4703856b11662894279859f1425175631691e51479172e01b803d1b3a31cc534942513a5153e3598037007a153a2a1c0d3056e00dc01e854313d626bc359856b1442153e22e848c8a87153c2a185d50bd21ed403e95632abe027c2e545e9934225aca82884a8bab150c2e7c039006e00ec0f28dc10736065c7a245438a860ebc2a787b503ca25ac03e95632abe172e3d989768a870ebc2a785cf12d6172c0cb80d3007200ec034806b0f6619542a190188b9f0e9c2a780d300d201ac2e78985021617543d986548bab00e401d87b3203218e44c845cf871a1d0434e82eb0b9e26840858827153618b49d289b28b9f0e9c1c68741006e0044007803b007a1acc2e7848d08ba065c0c081711e49173e01c8037007617522a7c039006e00ec4fc874d0b9e25e40f2854f071a0e9c4ca810b0bab51c40c28f068a9f173c4bc839b13f200e401d9174856f153c2c089f901a627ac2ea924b130a1a6c3a0807d0eba23ac14d802d0bd2238446f8e1b112e226444782b70c2227bc3618631116a22a43d9877721ba043c4f9813d100a1bc43e086ee8c234e9410987712a7a18b46e7892f266e25aa2f4c07d0eba1e8463983bb138e168c47f42b78e8201f43ae87791fa218b415b45d58ade27722e7c3af013d153e2ea8a7313fe173c2a789ff14e61d0c2f4807d0eba00ec01e8e5114d23674aaf88df14a2223c358949f0eed175603e85d513fd17a604b893c8a9f27fc03e854f0bab15cc0ed454f94e627fc2a785cf8a66284c4ff85870ace28922a7c06700d627fc01b803d0b9e3dbc2b3854f0b0e28922e7c06700d627fc01c80370ace14445128f190b0e153a2e5c039006e00ec01e8f070a223d222ccd16b0f260e5c4b3454392ea18e44bb44ab94a218e453444818082) (q (ReplayFast.packedGroup 6 0x5140b7802d052e019403e806905ce00ec0f2850906a90a5e0698a4c805b05bc14b83a7005a1ad43de402d805a05bc14b83a700d2051403580d30caa1d7405681090d9601f4032803b05ce0c1419b893712ea0c1c1aac39b21e50c1e14b816f02121b2c056875d00d2051403580d30caa0e9c016806500fa0b9c182833712ea1d1449b8039007a0d5480f8ec3060e445a1aac039006e09a41878f0a866f00dc01d87410d2218e487c91c91eb2447c1848354860b05140b783a7015a0c12016c16f052e0e9c0a280ad058a0c0c016830592ee24e40b780d3028a173c524402d82de0b141818297074e01a40a2806b01a619540568109005a01f416385071252176c348863922ce4d24120814d060a0ef4476852902c624c44998663229e114c45183ca860b18e43a0875d007600f49608f470612441a14bc069028a01ac0b780d30caa1d740568109005a00e401d8305052e0b1416383030a0e24ac49487410c720ee423692bf06120c2c80c43058eba05140848991062e25da14bc16f01a61d740568109005a0a5c1d88305066e25d418bc39108d90c16034814500d605bc06986550eba042436580390e821a4431c8b070de247241dc88a712ce213402785ec852f0514084802d00fa019403482e7052e141cab5892a852f01a40a2806b02de034c32a8109005a0a5c19b89750772205a14bc03b0c722c1c87c83b903ca259a0b7c0ad005a25ec18b816f028a01f4032803b00d20a5c49e82e70a1237648794297805a29cc18b814514d204243658037007600f423984ab2876294447086b11132181c31686f10dea1a5425f9401137e265c2448305052d11ce01684728a1300dc01d8f430072402c1e4818921650c5e0b7802d028a29a408486cb058a0b1c49e93ef071a0e944cb83b9048e0bac236879f0e1a208c308831682df00b40a28a69021201f40328039007600f4034816f058a0b9c1e383cd065e25ec539875d0e8a12ac52886b10c0e52543168251132e0ee42368309257d12ae0168b0708e70ee4a00899686271adc244416f805a05145348109007200dc0b782c7127a4fbc1e483a5132e0ee494b416f82de00b40a28a6902121b2c539875d0626228c8a6943b266a0ee4284431388e600b40a28a6902121b2c3788313095511ce016814514d21a5434b89bf127a4fbc2ea8305132d0c4e37886f30c5a0f9423989be82df00b40a28a69021200e401b803b02de0c4c1e383cd065e25ec187830d1eb50c4e016803706260b1c49e93ef074a0eb41e2899712f60ee41868f5c862700b401c803700760c4c0e38f51127a0e546ec89972a0a4602189c02d006e0f147a7830d015a25ea0b7c02d028a29a4084802d007200dc0b78f0f0626265c319897b1bb20c2449e8f0d079a4fba189c03700720ee4788416f805a00e401b83c71e163c4416383b9127a0e944cb4145821200b403e8039006e004c034831302de1ecc056897b028a09940f28a510e2a27fc10a810b1e120a8478841458f6600b42cc81090a1e02b44bd8a730eba11b44cb8067007200dc01d806b0f6e0f2451e8891077a24740a28ded0a6e154480b8f4d031242ea308c10b13fd16663d9802d0a1e05bc1898067006e01ac539859904ca1edc4ff85532ac63d9a2ccc02d0f66042428780ad12f629cc3ae846d132e019c01d806b0f6e28f487e83bd123a05146f685370aa24402287c02d0f660c4c1c68611005a143a0b7c7b302de0e3401685990c23027c4bd4599805a05bc189850f860237620b7c1090d9600b403e8013007600f403480ad0f6625ec0b78a5114e61a9438a86070eba1d1430482150c5a1c84393846d067e0d243bc88bd229a4cd4284d201028911b6175938c82df00b43d980ad12f6042418982430d961e0c34e81e5253e05bc408884d22ae11b401c803700760f241e390b3201606247a1446d889e00dc01d803d21e63d14384870108da12244df43078f0625d452689eb061a0c1c3ae850f0a124df2189c02d06261ecc01b803b114224f2189c02d0f6624f4539802d006e00ec1828893132d0c163ae838d021200b49c682eb075a25ea084c10900fa00b44b083af013e042603e802d12c204243d98958821301f4084894a86070ec49f7410980fa250c03e802d12c2034c4ab86910d7a1b943a78039006e00ec034806b0606249c1d881c7058a257c32a81090eba18e48e4804f8612013a181c07d005a2584069895703ca042603e802d12c2034c4ab86910dca1d3c2ed8783007200ec01e806900d6257c32a875d0c724f042f690192216222c2848304805b01f430886bd0d260c0c01685d50212249c3198943073a0c9c4af4109805a0c0c32186110d7a0424163831287cb00ec01e94ac86271a4c01b803d091e332425f86f3114a1f0ca0294fc82131844181802d0c86042446e87c329fa0e3434d41098c220c0c01685d50212179c4984109860600b42ea807d0a524cc4476402d8606190c3088693005a042405683130c5624aa189c10906061844349831302b226141f2845d0ad226221f2c3030d6e2b9a189c0ad0b0625aa0acc3930d31042603e8109015a250a084c07d0c22251419488d511320c0c01689270d261af401b803d02120b1437984bf091d042635b803700763324149402d8606190c30886930d7a01f4016859911d2252c4a28397048a4dac46c88d511a6) (ReplayFast.packedGroup 6 0x376a033c69704860b1c13540658046009c0b8403d80664d2a01dc259017a024a01cc4cb0986314201bc2570579005635a81c7052a07540fe40138ae23302007c0ad001d00467db82a3217d003e007809500220c0c0328037007a01ac3d784ed0026123c4db401380ca01ac0088303012a1ebc276800f006e00f4009848f1375004e009806500d6004418180950f5e13b4007807d00ce00ec01e8069014600e43168639002a251c4d589af098e181c2a989a10d62558c173892d058e448200ac0950f5e004c05180390c7218b4032806b00220c0c04f8067002a01a41f28a51145604249f9841b0b3a158c20740a380ca01ac008830309da027c03e806700761a4c34b8961147a24f4263817313fe154cab1910e8073004c04a87af001e0c1c04f8039137e26ac9a388a50f8645ac19486d0807301940358011060602543d784ed0145004e032806b00220c0c04a87af09da003c01b803d091e2672007c0950022027c00789d30f5e15e44e4400f801e01f404f858512c1003e00980950606003c26184c10f5e28ca007c065060601f4034829705ce01ac008846b09d2003c062803700720a74132829f1df900e6351824300ca0c0c03e8069052e0b9c366845100d6004423584e9060e027c01c803b1da2408487a8ecd06220c3c44e871d114a2354379879314d1004e14b8303013e24e4009893c853f00dc7aa82a51ed50a5e04a8303013e0a5c534829f098228cc2c5856d14450a7e181830700ca01ac008846b09d2003c03e80c500720a7414f8f7f061e0c347e783c51f910a7e14b8303013e29a405989130af215b4519858d14450a76181806500d6004423584e9006e00ec01e910908ea3d2a14bc06500d60c0c008846b09d2003c03e80c50076130c0b98eb31d6a3eec8828695054a0a9c91f8757114505ce007806500fa00440628307007200dc01d81731efe0a5c0e39031079a0c248124297878e40dc152902082e70c1c187830d02e6449401b8f5f079206248664173806e00ec1e283cd038d004e261869500ca01ac181801108d613a41838039007600f43c0874b00261e4c0b9847522120c3c81d4173807200dc01d8f17061e3d2a009c4c30d2a1b34228806500d60c0c008846b09d20254007807d018a004c03488d5119a216c44c86f30dde18b40b984991c5a10043ab93f3053a08547de417389861a54152829f1dbe1d5a051c037007a123a016c2c7254d00461838303013e00b40088a7d14da028c4cd8329005a0044501802d00fa00444b280a31336091c1818a6d02e625041638307052e2904035806900ce019404f8a7d119a462c99983b712460e4c1758379029a07341da834a82e700b4008809f14fa05cc2be8a4082e7004401681731386027c016858514f905ce01b803d09b2116418940a3805a0c0c0088a6d013e29f418381730146290414b89410baa15e44e14297813e00b453e869300fa2594360916b11ae235452a88990de61bc4265862d07ca270a0b9c02d00fa259416282c702e62502051c02d002200dc01e80a31a92270a051c02d06060044536830701465004016830314da027c53e86930f0201f44b286c1060e019401b803d00d20b9c4a0839d048645ac76191171ea217a446a40a3813e00b453e807d12ca0e943e08940802316b40518011001e1db417b85a106820f140b5854c82e700dc01d863e814716b419b82af058a027c03e80370022003c01d80a312c2265c48e82c7076e24f40e38169029e027c48e87af079228f40e29080814716b415782c50dba0c1c008800f0f5e169c2d0829702e60f141e793ef060a028a19bc303013e29a43d785a1146615d42b189dc855f169c15786dd060e019c03585ad0b2a168414b83c5079a15449f783d5066e242448b8903079623b21ead3ef00ce01ac2a8807d12be254c4a78927079714dc1ce911c866f4fbc18383cb066e0c14a9a43cb802245a49cf854c86ab06a40d89052866f4fbc033806b0aa20c1c4ca898b130e0c1429b911c852f1db4183830300fa004c0348341067a1c9c17b821507aa0a5c19b93db11a60d548db89171206550c47f435580fa257c4a7954312950cde2ba8984855f027c03e80670022003c03589610b5a247415783490b4e284c539876d06821ebc2d082f7147a15445128173132e14dc0ab932a855f027c2d6830314d20c1c04f891d001e01f403280c112c21b0436e85950b42169c51e8a25142613ec53987450a6e1d843bd88c5117a231c40c889910a61f142b0937f0a3a26fc2008459097a12fc37985c50cbe06940d382ae860f00b44bf87af12e2027c4bd857512d50c1604f839f1bb224f2181c7ad012b00b404f8094852f25bc51c42178d2222e2084c109087905be17b8346813f1eac04f40d38c72225204fc02d013e0ebc10b409f81a600b452a8a790e821ecc53686390d2201f44b286c100d201ac32a8039013e25fc0b7894106060b141e686f1114e21342f6804f809e449c187902882df01f4032803b00d2098416381e505ce43e20a2d50527d9042631c863114b100b60b78297005a02b44bc83b10d6a52541288995072204240b78297005a0ec435a949504a226541dc80d3149a051445686910d0209049f782c5015a25e4365846d11561d6c3b1883b27fa297214bc02d127604240a28297005a0b1c4564297815a00b44bc802d1276)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c9c948e9aa0a4bca46cc073168d234640c8c6a918f46848b2959291731d948c848b7826a04e47ee48b582aa2a9a437c4cb10dd22c62fe93f0915748846a248a988b2229636c84bc9143012419e489da2ca54c244dc049046601e2449cbc109862e52448cb5118b921be2618b2890b300e46298c80807300e462284c71881215e1328f6690ab00d4019802f1e91214e86590b7061a4002426d4d729b205c2424cb65077a2a52178c3b716dd06d6a8282f1075206d23d0c7650f41210642487b5108121265ad8583166d21064208b4e908f0eec8aa48418aee2cda179c2f303f5145e3b091e9111e4ca430785170eed20ee17f815b070920de3a0884d111e17b43bc81dd06920cc220bd401074e1ecc14788370f5620ec6ab8d65167e105c1cd889522b62ea241dc7b50f5615dc118471b84861c6a41bc7ab106e55446024837906e1ed43d58573046120de3d588372aa22faa41bc7ab26ea1ed461385771809209e03a92fa9047530c52f42598426096240bc7730ee245ca05bd4cb016d0f561c983d4902314dcaaf4173898605ca20ac57703b50b0e177833080a708a402942598db24dbc20a80bf058609643839386901f148c2d74807827a52e20f8c1f126c5201602194a9021d1fee8b984bc8fe30b1c9dc47d9814a029c00f933e8f83020c0b447bda4b253f23d2c8c1240e4aaa3cfc7b514e2160c4fb437787320dda3acc1ad025e07d4a6f91b08eaf03f40df8168801f003c9354751801e4f823a7c00f1bad1c7600792688e2b003c60f4707801e4e5237ac00f23191bc600794a68dbb003c88c46d1801e48da363c00f25a90bd600782f48d73003ca21415d801e0572351c00f28291a7600791428d37003c9524663801e482232fc00f24c1190e00791488c7f003c8a54633801e488a317c00f240918ae00791b48057003c0154079801e01e2308c78f0f1a05b22f4c131186107d6097811e80ef01cc03b81130232009c0fa83fa8317062c84745db8f0a4b722eac6bd29a10da63c283688b9f160c9bd450f8da6143a283c6890a0d00f6022803c8b331e3c58244738aca5682232c74b1b450c563a8831484331d04239403b88ca00ea087c219021d15b63b6847c882713fc20945678d7a2e6222dc6a908b50396a8280e4890f54142434331aa0a0cc2199d50506650b6ea828758841b0b6c10682ba8ac35414a0e454baa0a2d9a1bdc3b706f514a6a8292f48a3b19fc5b4450f88b253b2284c6a917cd141e33c92ca89d31afc92d44e7aac64b62255c78124750c56175831489331d94a0944738eba4b0221ecc2d00150f961268bac87ab1f0c8b182eb27b6197c1b94337801e545c9284313808e012c1f2831308e616cc23184bd0fea1b4c36c8489066e28dc4ad8a0d23120ef436388df11ba223c8b1857d14d60f541c68377074e264a1bbc14f06ed0f5614789f514ce5574525433787ca0c4c239804b008e16cc2448463097a1b6435c87f5093212ac19b8955145e0f5451f858313d10f5650288b711c2386c3b2843d145a0f541478973071a11b41d3898c887b18bc2a583e3090a26b48ed89e8866f0f94239804b008e16cc2318499003a018c2be843d090a0cdc2bb8a00887b15ec21e44b18962298a19bc3370ea60fea255c3e508e6012c02385b308c612f436c873d095628bc2588a63066e15ec4da44b18aea27c2255c3e5062611cc02580470b66122423187f5093212ac4aa88b711c2204c2588a3f0e9227a2258c7130e1a1cf402e80170f320e349c684b1131a26b41d5941889631c4c386873d0f320e349c6898d07520eac4b98c1d126912ae025804707ca0c4c23985b30912118c25e86b9093212ac2be857b0e261c3439e89c10f320e3499683a7130512ae39e83370aee15f4500433787ca012c02384730b66118c24c848b10960ec419b4489921615dc4804473891211cc1f2859b095615ec4d444ab891211cc2b0855f1345122623983e5135a166c50f856713d111ce1f2859b08e6287c2b589e888e70f942cd84730912158c2af8a00891327842ba8a2688e70f9422c804700961264245805d002e0074031911b09121e62189c3e5148611cc2cd831288e712c4255867f008e012c1f2849908e6271424286d914ca1b4c5378a4300be017403080630b7a170453d91530aa218d40e790f0896312ac33f804700960f9424c8473138a121436986d9143629945378a4300be01840318a7b22a6154431a8537228912ae521804700960f9425e845908c627142b08a28893319c433b84bc89130ec48cc44738af6290a21ec5771345103e0d481b120b90f962da85b700be012c03184fd0aa61f521eac3cb076626348c8893487970ea4147434b8eba500caa5433780ba005c8cc43358092011c19e83cd05750c4e2b28a28862350b48954307897612d43464305aa0a0cd2181c3032ac6140c2988ad686072b14560853715990b9e0079395244d0abe00791d524710a9e25280c7018613b4273808b0daa12c214fc00f18fd00f6216803c8027004c6dc856f19c1004e2c28012853b213c050828529950a5e204937e852b01c4037865282e71d8435f84090c6a183c42c849682130cf49938340815b1cfc3a48d3c81471cfc3a5921a813f2b0c2c18ae2812b00c40178f0480a3050c028407d8d221d8429b935c80d71afc44c885b09862a1a034c5850af6) (ReplayFast.packedGroup 6 0x1aec2c1857119d1190621b8640844725dc859822321810ae615c91be818b1954325806f04664f2c06249bf831a26fa507c4830b0a26724f8c287233e01bc0fd499d933a27c2505d38f292e24947718459178d281e8fc91fd04e1281633886790579280e83d90870dda420a4b8c9712199272e2be8565177511ee501847b1396061c7f44a0388f6272c7ff49c59326271437689aa93a3064c0bd8e769327264c4e849ff8f8226824fcc7e7134127de3ca87b88d731ae475449bf83223c524a2c945137e3c8c0cb8fe8937f06140c08f04937726ec4df90048ba7260c2fa86ed0ba626ee0c689ba8ba7260c2fa86ed137e25ca144c289106903c607885d293eb4f64379411182220d0241dc83b286a0452402c18110091fee22c93ad0ff6123a4f9cfa3054642324f8ceab19a527be07e817093d751bc9e249e5889a4784325409f813e15ac2b88ace932f32141c88c248d7733d42b58d088beb265c35d900881b717d432540cd81b6033217ec5850b062aba01cc039048e224a0afc15f05fa00aa1bfc08306fe05a224ad0af1f461254855447b8332272c0c0907e820f30d423d409b8136041c4f045b188ba16c24f0c6b704f61a324a9ca9d15020e5c54a4945831a05ec0c88f0281b7036c4a24195832a3cb2402c19703323ca21dfc3bf12a507460e8880492530c34494437b89f60dea4eec9c113a33cf40cd90d4906b274441a900493b3112427749d3a8ba0a4a4e8c18d02f63fca4e6c1a703523e324e5c18d032605ec7f7431d863a075a2afc5750abe2b8a4e4d0df20ba06b484149c7a18a06b483d49c5938a064c0cd8f32938b430c0c88f5093871164359848a8f9330d43414023891e008c22f87c89383064c4e049a5830e066c7914993832606447b24983932606440c68f0a8d0719cc341848485e70bcc199432f934a4362144cfeb0dda0a22179c2f3065d251e1778332921b50bc0eb833e820f1cdc39a8106906b060484147fd85ea0cca17dc96f1306130c55d41e78082251a086c0450082416a07cc83505f624345ae8fe880131f8c3fe810d001203e40f39050938306440bd8f28937f065c79e4937831a24da4ddc1911e2d26de810817f2125264e4c98ffa9367026c04e82a8935f236c3e049ad84ea0a1434649ab935606440c98f6893573d040cd90d893530aa405049a39346064c0c69034934b430c37690d4934743640cc90089343268c4d0819903363c124d1c193031a064478749a19e6e065c7ff499d8c7218d46674289851225a60c6817b1fed0a264b98181210d03664b480d884ef09dc144499b849a4b9a3bfc6b709151df63be870d0efd265e0c681911e35265617783049327065c79946bb832e3d02145c6bd0d7509e61458278931f2a0c1c98a889317247428143098612262c818830d21fd0c2e4c790048613262c185830920292646349869716492636349940d1319120ea8184831bbd263e866830d217126363a594fc931743ec812830f224908e694d844d0471035e0188035005e3c4a067c0cf01ad26260d381a51fa5251e0228946930f089c110900c81b303647ee812f1ff926164c281a3033e41924c2d091034e41124c1c96f156126063728bef098e2f8a067c0db019d035e06780df01ae3cf24bfc031006600bc783497ba7ce4eac42049799f6e25e4830496792ce2bcc31a8af092f306c487141af9fba40040d88f7681ab03540d749678c722bda317c6792ae1041e083862e8473194c32582392a01103e7c9840f20e10efe06d8966835f0efc0d78f990362410a4b9c9732009254e4a9896692d304cc4b449778442089c85a495381be254a4bac223045643e24b9cffb0dda40224b8d0c10dda43424b0c04112c125967e281a71f15258601f8f84921708ac1a9432191da0c82095d04f034e429a06ec6e512c2259428140d9826a04cc095905481ab06bc48581a9034e3e0a067c0cf01aa03747aa40cf9e66036486340cd819e3ea40668f3292df132c2638aac92d73ecc20790de92d304e40968fde92cf3bec77c8fc292cb18d46df4961923a18e464c495fa04217047fd49418b7e542249bc941126e3dd201ecf871f2e00f47c840cf81aa033c77b495b889a15424acc6930e7e47fa437c86f1639255e33a8687091522de09788b692ab1b6ca614137826604da49cd02512723f92449c6e5170e224c5c6495381a23eca4a7c6531b8601e24a5c5c10b7e45124a4c2651081251e01f8f90928b034406b8ef48bd301042f44137826e04ac82f4943825a04ec7f34941834a06a47f1493d834e3e5a49dc1a5035241d211fc045047d24e67f98759206d0d4e21c8352926f069c7bd493585420a947bc475981f61d62499c6a9292524c601a92ce8e671ccc3948340925f0f3c8f7492d8f161e342d941839e7e060c842492b8456539a494c12b296e3ada36ec2f70db9249e0ed8d46906b0bec0c78834923b22b426584c71935245e3b7852c922743ac91988c300524cba0d5cfad20fe06ac82b490d82fe060c78242fb9caa0bea485d04b210206947cf41af921606bc0d181ad1f09242e1df81a1033e3e3a1b9c397048a1a84ac783728b33003c2cc4909aa0a17843b88e9692070934358c5df0d621a323aac2450ea923fe3508aea91f703f49a948f783aa07e2477c22b006204d49d348ed826e04ec09e8ffc91d71a0c33d84bc8897)) (q (ReplayFast.packedGroup 6 0x209a530c5771a9d25064a08a61218d29ee22e846309c929e61c88c5494e712b42db4a6ba7d21f5c11c4a698afa15dc5d349738332064c4b946098afa1822530c5bd2191296685e8a6a92bf03b49d0494b84aa1ee2485c07128210d5e1ab89688997084c19e441989961062464ca590b7a16fc86f4887aa0a3a5a326c94b21de16f487842698d660fec246426784ce3d5c13490f684cf099c1318f4c8c7f069c0d48f948a130b1c5d444e3827a242a1fac12f20bd0fce1f9853b0a622ec21f9cba50a6e2e6a12ac78d04aa28f427185b707e60fd4354831129f1066e0c9819b0b7a3cfa271c255147a0fd426d85b687eb095451e863f07e6554451f43f3910e16da12aca6904aa0f6e8be872d0a0a2982188c6a90da6142428794cb0622193212aca6908ba138c354848529f21e349c294dd07ea0b7c36a8255119229bc38586f500e201bc1ed83f321d619421fac78d09c629a435494f929ba11742428a270f660fd41f687e7222629bc2d188c307a6257c1d08399073e0d64584495fa8da06640c98415253233d21fac78d09c629a435494f929ba11742428a2705ca027453783d327a6116c2be82e507a61ecc1408a51088e0fd43f987e10672066449a895e88b70b941e986a925c24e6c1b186f508b601e2537c6a9090a4fa42db86d30f1612f4a7b912b0c9929b61ac83d294d715dc2bd8cae94c311ec23e811689c729a426f84e314c129a63d9857b0aee299e2be8cae94cb0d643fe4a6194a2508a52fc397073a2f5a52ec68d299655d252cd1370b82438252acce10ae6359a528c35f06ba01e2526c3a11611292612f81d9067929165228aab077a2e0a522c3bb2ad9290e3ae93dd0ef11916322875d260e1e72140c2811705290686d80831c8128fea3d92f9134128f60b1863e94770bac1ba4a39aa1e34cc29b85311ad128de1ab8dd484ab0954a964373a2c61f0c1b9469f8d3e0c9a519c4e309be01e2516c07526c9289e5138a2b8b7e170489a4a298f1a4902513d0d70b7a4352512c5711b4d0a9e281832d0462155462e82a71a95288e2e08fd3034a41c237fc6f90dfd288655a857315991d4634287370ea248a250fc57d0aca36d2508c5650af632fa4b4ccdf09823472265c9690776132a4fbc9f705420a947cd49f79f3e0a8c8454935926a406c1518f7a8c5f1aa4345825d0c5e1234271919893cb122c37c868c88eb002c23a846f1c1d1c761dd919522ca4d12153c699173d039e07382a68dff1bfc346444d8d861b24a8c90eb1a19109e22684490e1510860058433084e3baa1bed25f08410bfe17f837d0e3925a655383b91521259e3a58bfc913b1e0c3b192c324a91e2e354951e8ed7548432d470780422a3a304c5771ac5132e1de8b7e888b2acc2608abc8833323c57e83b717990d5e1ab889d098e327a008c3c700210d5e265889c8643106445442898a060cb4652423ba6322bfa0ebc73f2371041e27e917c802300443398723088a1b941e481070b3a1ee4a4781d6820f11141e48011009a0ebc1d3935f02da041c2f086e50bbe192c4b389691d51004600884450dca0f242ce87b913ee1e5c1d881d7875e0e9c1ad859d0b361b94a69902f26be0a2419083ed29f24fd41ab823b28622794039860903ae2a8a1abc6e5205e174a190d4d306ae4a8406a4289a6be166c372902f29a60a241f694f905f626ea144d35f0b361b9481784fd22fa0bec41a42398e0e0d02008c01102bf1eac0264107a6be251450580d48117022c19e409b8a060cb45624011802211141e486e50f7227dc3c4879707620ebc1d3816d089a1b9411d94d328624d7c03986530b6a1b6490f942f0c1225149718107014d0046222801101361e2c3b5805129a60f242e9828902da0e941f6409b87921b943dc83af074e4d7c0b682888023004422283c908921b942a9943129a640bc0398143104e1abc32984590db2169c3dc8789074e14740b689448023004422283c908921b942a9902f0286169c3dc83b1074e05b406a8ee312890046372902f0892154c41384592676050c02f807329a611141e4855f0f121e541d883a702da3fac04d89450dc20384a2791990a8e08e40108967042a25a4008415b82b6057a099c13306411fc63c294f48eaf1a5c3f842b981121d5a045c08b057127ae07489ea86ff040c1bf49798eda4d324bac22712e9250e09f8cfa88c304cc4a1441388c2104a157c8a1055d25de126954c927b0eec96945618ebe1582029c0df00a51bc63c686f0913b34542618ccc86ab3f041aa8f89034e3ea21bac3bb06e9157e2af8aed15b615a4562455f8abe2b0c2b18ace8fbf25e449d893c8a3b532c4bb4375913a0dd2222c3c5143e11141e4851d0f930ec477181c0888b11142cf8cbd0f920ebc9af444594221f2424784450fbd284650887c8943f167c0264a1188921f7e0a185528f930f2428e89448173034405c87df05a114761e4851c8c9f15942bd857719451476a57859f0a4a16a428e85218e4e47ba28ed4d314221b942d587b90f121e5c1d383b1075e01941f6851d27ea174c226823b0c9e01cc29081d70c12195228ec7c90a3a50ca50dd1c323dd284e78f81971fb928462d486e5205d278677a81971eed151e2a385650aee2e722a3cbb50ad62e7a04dc94501364b8c8b78547290525de4f091988553116415442fd85fa2adc2c08ace8d77) (ReplayFast.packedGroup 6 0x50d414f43ab87562f0a42bcd270b06360a423d30d108b459412a4827878e11ea408cdd30b06351a319c63322291d6684e902b02fa3d8a027d0a3224e447c8379103009e1d623fed4730a051c8e6d0856f198d1bd645082388ce7118409b90068a771104a5e889a83ef07dc29d9536846f08dc19e464999e614dc6734579846e07e22b9c6490ae615e4698853714a9192625d86488cc701d403684ec871f0e3c4e44649994214ec65c4647923a14ec29b8d2d098e339a31fc63f0a7614c4606463f97f214dc600444592de1112095c12b210a43840d6905e8c7b240c12694488c673d1c87e89491ec501e6324864700f117fe9b183388663010401f8f9485670cc44a941d983b20acc12f45e38c7e18f229ec6790d021c2a25dc5370a6232b21cec045007e3ec21c7c38f0346067c838438fa14a069c82641a18342067c7c6412ba60604aa198c98f071e0e7455541f380b21c8c3398799009a01642f185e524a21bd42db800b07c607cc198868327321352198d2510e6e1cd42ef85e52a52268451f93d308ee566419841f380160f8c39186730f3207cc49987b883e7494439186730f321ee452086850ce62e840f9867b29c20b944af93a10e1601c4ac54333810627ba0a5c3590665016602c814b0f660a3c281832d0462249c2aa84a31a8512d631c854a89471d0431c86bd1b3a4e0c470834911324f541e9414b8296013222dca251bb50fc652883d287c33cdc0c2907e87b718b4521414b829601641ed82a883df045c23d41c786b207bc161414b838e052c51e804c8297052c02c85b707c21ee21b1c35920720b0a127c8d907a5071e02c81c702961ee41f8824f0b5e4f8c65e424f8f1a156c0b0824f07a60cf41b182df0df646fc34643f18b6e0f869f182a886c71c041e941c7809a50041f0814b00b21e342ad82a90d6e1dfc2468443038e0b94331943d06c6168c25693e926e61f5c07e87fc838f26840e38325864a0f4a1f0c14b062351ec4d0429d8ec236120a5c04d02960a743f38a6c853b500414e406980d2333214ec14b00b20aa404e829d08b61ee214ec0830f824fa407e8a6482971e340a592f927320a7451e85b706221ee214fc29f07420d162c18b34853f2d541cd8c24853b052c9cc87e725f21e34a6e855b00b20a74a36829f0b461ee435484850a06076c461844d1a961554193429fa8da0534537829f0b062d546c18c8515da374c35e88b88297500402c946d01e6052c2d181db1a96349c2aa8bfd19d61d2c29e414b80b203cc154946d0f1a05342db93cd0296160c6c18c8515da30945e28a450d96231a079c0f30b06265a154c1ed199616046a5429f9a96317459a83970297052c562429d853e0a741ce9284853f30945ed839716190a765aa838f1909066e68b850b0a1a40b20a5cd4b18ba211c6a640f39a9631741c98bfc817306648034059853e1e2402c85b30b5e02e4079814b037e12ec25a85ff0335052e02c85b3038203cc5138a8700b203cc05c83cd0b5e0a7c04183e101d60fb40508bc302960aa41f88721047103ce02c85af095e16cc0e080b9053e01642d784ad09461ecc3c480f3104e2682079c0f30539098e0988632817301641318a270b6602e40df85650aee064c0c384e7210902e62d981c11282289c2d784910b6606741e988c90aca15dc0c9819901722114273900684f303b41a2884e84c7016414f85b307a616bc25784ad094612440ce81c104f2204413185650aee139e2738d3c84c7432486b826321c1204602c85af095e16cc0e085bf032606440c68f6707c240ca13cc28f0f1208dc13c8015283e07ec12994e8802b0a3c1d9801484f3020c0768279233102e613185bd1f6602e485c42639f6a42ec05cc2a50442098c05c4633827a4152096c139025a41aa133c2672202215c88e45ff935a3b8a14ec29d135a0d16971834487c316bc07e808302e239cc31983e10bfe1c54a3d92e50a5117fe07e92f927424b9497643e1895a4e648fd895e853f0164026414b87a6052c3314291a85e23dc2ff4255877246aa02cc25500b2252c147917b0aee15ec6508cad194e32ac4088cb08337289c0cd89dc80b30954535894b00b20a442ad829f147a059c0b282531ce616dc8d6802b1522268214fc291079a289c1478a8f26ea2a548d68a8307da242c4b94291a732093e9e989a080b3252c1478a6b04aa2f0c39393d3079a4bac4d0855b053e289c46483e10b46232451393d313422f0c39392eb079a1c9439083b30d6a0a3c1af835d068e0ce43f08291263e093c8e286f500b2230c92189b312e627fc4b48a3914ae40fa4ffc9ff18c215cc62349ff87220ee45b543e181064fa42db8bc7083225cc48594f713510a7e2ad93d313420f345e187270e4a1c841d986b5051e513c07691a507c20a7c53e86f4853f268407691a517861c9c97583cd0e420ecc14789ff0b6e2f1c14f4a918f1a537497c86b3184612143408c8280b30f84312890b00b129f61279287068d0a7e1af835d002a236c076829f10e529ae5358a7d15220f4a54ac6b329f12a4651387e7150d2a3e51392f9150f066c4c94a83961e2c5c1cd8bdc94d7252c12a8a7b07a629ac53e93990b461394a1e86b30886123253ec94b178629ce39084a894d7252c1e9825514d6209c4fc4a6b92961e345e186b50e421c9c9758a7314d5209e23b947b26ea))) (q (q (ReplayFast.packedGroup 6 0x5ca14fc4fb2402247464b41e5851607943b3860e83cb0a2c307829f1b7a34240f28cc2853f18dc14f8d0a8c6f25244cb81e51981184e5a58bbb1a1213a4661460f9b5e36cc609917f1b6117ae18b8b9c84df1a5c163824304dd175646e818710ed07be0f787b5001d119e6028d691a8233dc1c884668a37177444e44eb89d615bc2c08b9c89d72e2c2b58b8888cf1d8423344e989861c6a262c6350ba9120e24193c289270e441ca8b10880b15bc67243698eba1d94637433b8e921cfc63142058ee208120f7c00f0b2e07ba12cc5831735086e3ae8316840b255412c41ef801e1edc00787af03de0cec1b48d951b3631c450b8a191a02363c14583991b3217743c086930e7e18d43af94fd12b2235446988971132223ca5f860f0dde52c43bb821b080a1324249813d0f9619bc4058247049208121b4c33b001e0da42c6895286d30cec0f788b91ac20e641b48407093f160c69744078e7e53f4466914d24a90da62c18d2a867707bc27584071bd6348c6f78df1067635aa05ac4090d8a1d9c2ee84fb08aa21d443d887910b6225c434849f092e13a4460851b0a3e1ba4262863710860da43f887db049602d2203c1ef09d655bc2038c5718be324c19d8c66853f1a4c2b8829f1b75101e2f58399080e1e9430988d48f4b0e642c194fd0e7e35a2309c8971afa54ba2f5c5831abd101e349828b0f0234644eb89d51a421d9c39f863512b21e4c46a88d3112e22644478517297e183c3778407296113ae0f7861309d622b468d8de708124aac46f8869259a358a275c61303de13ac62a8c5f12d23242275c1ef0c2614642f584eb25561e9446e8635242a21d46dc44eb9b6237a443a84eb1b3917ae68f8d9d11c2237c46e8897242a17ac408820306b20cf2309c1ef0a32184c45685711a0a36b4955840911be21a49668d3a8c270a2c4e48c5f12ce184a4e4c6930eca0e642b880ad2835265e3b289491a0d259e3d28635095114662c6800e83df003c0f7858d0a32366c2b88d788a3314644a9cd77124f15ac69845198a3215c46b945198a3215c463445198d260e6434c89270d7a1dc49d282130c5a15c46ba875d0e7e25643c982c511a6373ca9e8a05111e1464ab38912924f15c45d548b98b0631620f7c1ef001d225660c8317177521fe46e87c3129912a62c18c6288cf13ec0aa887f10e907be2e581ef08ce35ac2b5858d1b79119e0f78467191a2f7c6328c910ee2484c6ce810b1912237c4479543275e19c41a484a92899215e61d8317179d119e0f7877108ce4aac46f88dd242a21d442b858d0eca306469f83172a861b6c5dd48578b1a36e2233c7650f0633d45fb8d1f02160e44175846724664e94a9e80270c5a0ed408b8e431111210644787450d2218e48ce840c90231d943c18bf71a12347c3a282eb09f605546d241ef8b9607ba309cc4d0ad2313a2e5c77108f907be0f785710b1a160c6a041ef83de172c1cf858317ad172e3b280a30b961b24a0d86931a21172e2c18c4c83df1d940e683990ae2163430985cb246654f40138065076a07ba309c399062e1a643498c148b972edc2e58bb88a334ba426544679a464e345cb4345873e0e645ea429f9afa503c8d1429d8a060cb45cf400f853a1eac007429d801e140c1968d4b0b4a50820a5c15d2351003e007814b082e51ac007c29d0296003c14f86a911d201340a58d81001d0a7e14e87b30296003c6c08cbc801f0a743d9814b053a01340b191931172168c0078d83168633e435086c9064e140a007c5a302c622e48c982a9053e0d1400782572a590d163b28ad311ba1f0c4a986a10dfa1e4a14fc34516a90a760a5829d04a60a7a15bd3a3068d0a7e493829f053a052c15b83a70fba140c0ed8d4322b62ff459a86390a8e0e6c44a43898c724cda15bc29d0712052a015c46908ce00aa14fc14b053a02060b1934880570204015429d82960a746c0804c853b215c408829d053e1d944a986bd0dfa0ada14ed4010297259c0a588410a0608c40ed829d1a4e34d428c87b3124d14660aa823103b6140c4cb8d9d173e23742b789c922c6329459a9375072a09149788bfc80d71a5403541e58986372a0a5c8410f662104281832d1a4e0a741188787124e265c5cf89c9166a0e54122814b26ea2ff46ce82eb0e8a237c46e916306f205348be85a307be13c49948d4482972104281832d0462349c493829d132e2e7c4e48b35048a0e542a48ca5012e052c5fe82eb1b3a238446e881322c6457c1bc81dd03ca05346a185a307be47cc6758d450c5a1e920a5c503065a08c41d7835905de052c8a387d90ee20cf47908f671a8a080c28c861293930cb46e3953d19d625a46a249978462140c19683b92876238444b831717fa0d648a38771067a263ea858d4490ff0bac3a2887e92df1dc4486487f8f0e21fa43ac15510e925a631a87a4908321044b3cc8703b63172420c8411bb6254e0ed8d4a92971dc41098dce908308c4281873f053a076c4a583990f7221046a285550d86506a420c73f0ee253bc10989551afe096442088cd229a349c9558cea908347743c986a11081252e1cc82a6880f1ddc10d813d05d6101ca1c49498d261cfc35e941a8dfb1d244b3462b85321bf42f0936f05321f5c31586f4923b115495641d983b20cf2213c08b03810a763ae829c8287050c21385509207050c72448b9a30e) (ReplayFast.packedGroup 6 0x10248f3814b093a010c10187db01520a8c3e682bb12b9052e44b885b0812479c24b849d08ae531a0a0c141052202fc00985771805050605f801302820a442cc4141817e004c1f487650522050423985770bd6144c35485bb0a9201342748a0114d2049c0f9845d0daa0ed40a586f08a274aac46f85771ace1d1444791d90c5a358c2b393a50a2517ae95588df111e238444b876514aa1d1429b91d90af61dec3168c4b06920c5c5c893a519b223948f345998aee34c21bec3b906fa4c122b3c5e711c2226444b885b098e1b246ae851308121f448f3849d0cba080c05495910de514262bb8c66828302fc0a08567002505060a080130aee004c0b18a010d4615ec8be8cae88e7004c2bb8cf487d302fca038012852302fc0a0420597521b346b28473258905062be8012817f16b40a085090bd61ecc05f806701a715dc5fc40bf80ce183c2d183e90d6618dc069871b0aca35cc3a48d9d017e238470d8205041a0e241488d6f0ea64cf2069c39b0d6611643ee83a70b3239cc39d81ff0e3e15946b98d6f01a62eaa38fcd8922ee34ba1f4c5a30c1e019c1f4871b0aca35cc3a48cb3040a35c431a93eb114645346ce471b8aca35d21f4c6370fba0e9ca928e7303fe159465983e91add18de2b28b408c1f019c2bb8d328bd7019c28485a30c0d142603385a30dde142430787b300ce168c2bb85651a7a14dc31b85eb1a7518de2b285770fba1ecc69b955f1a7517ae3a285370eca179c46f888f0aee1ddc31a85eb040a34e2307c5a30ace019a2cbc57d0aca36e22b1c399149914262d180670aee15946a044739aca142459f414182821ecc30781410da6019c1728dc708e637443c5862d0e36168c3af85970eca158c3a291d9117a45343ce86cb1395158e3b286370ac631dc18b8bb88e371d4490e447380ce168c239460f82821ecc03385a3070d0506307871b08b2019c2d18141178e1c7ca00875f8ebe1594603475f8aca1d266348bab043635d238fc459178e50042f5c5eb0ddf15942bb8bfa8bd71d942bb85650bab17ac62d44e789ce34f48b88d368283168c30780672802371c0a085d50ddd050650f87650bce23743e1871f0aca2f64238839902811c7e2f388dd0f861d94232856508e1183e38d845900ce168ca00860f178e1c7c2b28d788e3f0ec461e871f0aca306a38fd36d0b7628e42a487490f0e0e441758edd0ebe1d8438f857724be35045d481552a891d7e6dd856b1ad11d262b28c7a8e37019c2d1864e8ddf22b4605875d0ddd1c3e2bb857b255d1bbe6368317175d1ba62bb857b17c91b163b2857718c60c5c5d2463790ae3242309c5770af632c2307d53f00cd181e2dd8d128bab15946038d7717561a4c0ac940118d1165e2b2857d1831159e2dd804c8a27144c534428185020e7c1cc8b648a271d94274c5770afa300c18b8c64892712ac2498bde89570e6c1c8839f163511c644a8c7888bf019437a44058e720f76396821c870f15f42b28dbc853f4e9469c428ba3fa4aaa137cf4f03224302127c8c3090a117c1ee8071233107960f2819102f63c9a0f2d07b030a3cca0c0c181031a05ec7f64181a0fa06047fe41739e6a06340c88f0c80cf003c3da802d801e165c009c00f0f5e07bcaa8800f03de004c2c694010f6e00b403392fd0ae205cc22a824f03ca1f2a127cc3f07362d8a0f2c4fb0baa179a0b9cbf707362cb2033c00f03de1edca0080130b1a00b40338571124d019e3db857120da16342b880670b9e35aa033c4fb0bce238446e8813242a019c22a856b0aae05340c28b3d04de493c5d340678b1a1aea016c02d00ce2d2c1cd8c1880cf0e841cf8b0a805b00b46bb85831a4900b6238802d0b9e3502016c6bd0d764aac47088df11ba204c44b889910ca1f0c0a08b4b1b72306434b8d7d0c1e00b45dd825724ad00b63a280670eae00b40ee862d1b561abc3038d3f27020f8c299810b0a25050635e869308ca0c9c60b4013801e07bca0087b700264b7c98494351b0209040a686e9028213ec0b981e508aa155c43d887d1132238c95585711bde2d8c5e9958d19c907960f283a11a360a7c69141e596560a7c597417385160a7c38d857116c613a46724141828205cc0f292ab1b7a0e845a641e591c222640f28b4b1776330cac68db483cb0e842c28b2082e734241d08b26828311c42b3875f0c2626443b28c972556506c19388e10e1e12ac6604013801e07bca0087b7039a05cca928013070e03e441d8141049d004ea00858d0f6e0e3400986370dde493c3624013878a0f1c1c6858d0f6e079420280130ae215bc66e40138d7a48042b888e1112e15bc0098c9d1afa3a4466c41e588e226440f2878127221d220b9c00f03de05cc3d247cb981e0e6c5a244058ae2101214fc6bd053d1e96a0092f9039a1cec4d047819b7a1614662417383de058c0a6800f28021edc1c683c7078a0e040df86e90f4a0a2c2b881730f02159c14f84048f4b1e944568b491b6a36dcaa98d048f4b264474881e48f031b6c15f44e989d22f4a238c8ad169236d46db8d050ec21cfc35084708ebf2ef46858cc509d22d323a4c61313221d9435e832728361d2c60b471b8ae2348a374c6e90c6d1bbe2b88d928dd315c42b78cba8d8b15c467f8bb3197613a45a246379aee1614659428b8ae2346c6f786c9053d05ce145829f1bd633946918df108a6)) (q (ReplayFast.packedGroup 6 0x72c5e1828f067a0ce439c82110ee60f4429685a9037a4694a1b864f09d6070c22b8308831707340adc013031612740ad85a906f9056e0ad849d059a251423d8ee307620132166c1c102b751ec166818b0102004c4d0939901da164c1b685a9234a4ec461c852d00c613fc280945702b64baa1b6c72117861ee2166c49d0026062c16685a9205d0b360098081031612743dc83a700ca53a43ca878906ce0b340b8801907e50b36040849d0f720e9ca7483b10316004c1b687950f2e16a49d481f909ca0194048848d08860b3404c436da7320ec42c987b88317004c0c583df08e60f840e085a906d911ce1ef831103161f9c14283cd07be127404080130f7214843cc43df878e062e0c583df134208941f0c9c1134a0f821efc3df078a004c1abc357022d0f7e24e801307be0044197446d865a351a1efc49d0316260c4dd8013065e1bb42fa82cd878a1dcc10e833d0e7210c4296418b80260b340c5847b022e51441abc0ff23dd0cbe19785770aca34ea197cd470ad63682166c18b0f920afe24e804c8317020c24e808100261ee4239828f044a062c108806529d20c3c5e194d3260252444d4949b273908968d683d28317127404087b908e60a3c04180130a2a08945e182110e421c94a2b94e90a5a03dc0df8ec507a60efca23939d202626cc4d4890b13460f7c0c5832f017d089624e80810f7211cc14780130a2a3b8c97c83ed077e1acc038806f00da242c10887990926268ca2b8065223603dc1fd85a90d1619fc1ef9013057e0b340c5c461092e120411482250316402a166c49d0102004c28a819d0a8e0d5c16690d486af115c51383570ddd115e28181c304620cb43ae835708da3172185c4570dde16f4185449d8b26004a197c973065d125e0c9818d1fc1124ea74884d013a07e2239c013078a286a219c03100663fe21f9c69b0e9d0c3e04194d323310b3618782cc826f04dc33981311fb90f7e1f983df228a10cc89e44678c2e0a52218c53b0c3a0a52204c40921da10c48724409886a10bc87343f3886a0fca099c13311da102209ac8ed0269115e80390bb1252417a21cc0310066403a131c4930956158a09dc13b04c505de86b81772141102e1ab807c8813433c09ac1350272401a0c4ceff03123ed21f9c42f086e45021f4cfdb1f710f7e2188439227d0656020803f1f1906260c48f8082ff51441e9417d82fa26dc49c817f03290c3e802830f217105de0bb8f6686fb198c08c435787220e6c1ab436d9dc60b5c7604357962a2a0c2638b12859f3b14296417da13e40c40be8f64859b401482e90e5111a43b43f587e320c50a8e2638308840b0d5c51b41c390be140a0a5c045007e3f1a0a0c4350f9d01f603e8bee81a70d145fb40bf94221c8a040c5ab002501f62dd898117d101de0a58c4280871d9c1b6401380261ecc021800f0f6a004a021c077008615942bb8d2480ef146403b80430aee34ba03bc04301a6004c3d58043017e01dc2bb8ce680ef010c03b84c70aee34b203bc5bb0a92010c00980bf02821acc0b18077010215dc62c8d3313b634b41c882eb0d924c84639807d03e60df447083b10f2a0fcc44c8b3125ee1a5c6949347122618d46954141808603e62bd85771941010e03380f9008648b207cc0130f66004c3d5806700861bbc0338043002603e40a084c70aee2ffa0a0c5bb0a921d8429b86e902c615dc4b68c0500fa2ffa03bc3c90815010e00987ab002603e403380bf0282010c1488077082e14242bb846680ef1d143b085bb18e6237c447857723b2159469d862d0c6a139c69c87dd274a1752021c01300ce16ec2a4814101f202fc0ce8077115a131c2bb89fb1ad21d942bd8cad02c602043628c6307220bac03e85350a72010c59d83b1291e102c02c40438eca227c46e916311c2226426386bf048a1a5c1bc86f3029a0b3c16683df008501f644f88e30f8a16ec2a281c31c8a016410683b1054501de00980670b7615240a080f9017e14dc3a280770c261acc0b185771aca131c03e91331aae357c3a9828f07620f2459f8697041a0a8c442889912260812106d03f031a43b203bc7450ec2019c29b80130b7615240a080f9017e31cc46f888f0aee476431680770d6608341d8948f0f32102c02c87210e4e49e2106c08102c61d1463988df111e1dec1a488e30f8a0834151c4bf0b8a05ec0c8818d1e324e647fa420d82c611743598c7311ba458c4708e1b29f2121477183e3054631845878b3905d60c5c122915717460de46a8820d029a47cc8be872d12190a8e2638545031a40fa03bc7610a6e31cc46f888f0ef60d248ec862d0af616ec2728cab098e01f48998545194e32a40c9818d14561ab43a991f30c0640fc1d8807712dd0a462b285771a79052e6588317171105063d9801281f3004c3d580f900ce02fc0a0857717d9050605f806700260504359814b0f6615dc67b8c4d19e633c43b283170e8a557c2f38b9319da237c3a9828f111e0ec43bb89130c6a33ba0b1d47b022e14148be4141817e0504033414b8a6219220a0c57b0aee325207cc0670026105c3ee80bf01f22fd431f8bf12abe1ecc5f940f980ce16ec05f85af00260e9c39d85bb0a9239cc3ee80bf2326058c987917b03fe1ecc05284e501f20f3c1e883090c8e099c4378b2a8027050405f80130b7602a62d2804c8087356c162889710b6) (q (ReplayFast.packedGroup 6 0x3cea040c01102be04ec10289a107621aac04786d308c61e3400987f30212020434289d281030984372898302e6089c06782d51042218c36987f313761aac9f189a1071a4fa42cd84910f1a4dcc5148025010201c407a82c107ee12dc15380f10af6134a040c0810a0d0816008815f00264fa4047859b0f1a1f040128019052608141f693991dc64be4038806f058207e40f983b50d66491ca2d83fb0ea647cc9b380ab0c3222a2102c0130022023c0af82930f8200642cd820505090a4e3e080190b360abc14983ed05821ecc1da805885270abc36984630f1a024c14942af80160f8c49993a112be2494038947f11d50a4e3e080190b360a162a481f284471ecc1da420587621ee20afc011011e04ec23d8463080a15720a5c18d1e01023e00880130b6e13f409d878d0296156c04787b9050a26841d887970f2a4a5c102902f09ca4ea44008541091a110c111942f0576057a111d3e907f64cf404c89170ede1854a51415f8f1a057c18e8aa30dc5081624589bb040a21641dd8222831301c488d884a826f5244167408f8022052c2ad80130b6e04ec3c686e50f660a144c189a102e60e341da8227252e098408492b5054e023c06687030df20b542fa881d105e082c0c493010a4a148c3128136811f26841da81090026023c2db418983120a9453441098d561b546bf808512ed023e4d083b500260c4c35593e902120a4c04781ba82130ed408487f328ba09da084c6cf0ee60cf41168108850b052c00985b700261f0400c808327d206ea0a5c011002616dc09d814b0f7225141e984fd0762041ca944223888a026a0a5c7b30276088c008403f81e2001616a91df103a1ffc022803f000a052c1f48f7c81e303c42044223802616dc111938f1289088e00980d5020e0bf2110c223044e261c11081752111063e2e19095204504eea3d818e825b04ec09683f5219d063e0088013022e2d5c013801f0202063c2ae425186fa0ec48bd811729560462100c469031f118c0dd85b6830703f43e0417984022aa2077c0ef094105de0bb8183031e05e4797423984723cbc0c89084847305ec0c28f3e844b46f420e420182aa2b82074c0e915dd057e47b91f5040103ae009945301bb0a14075892d276616c44d64011802600440af85b280770a3449680930b624eca008c013002217dc008803b01431eac09340858c7a50ba01dc01101ba1ecc009923507a20f3c0508621010a16d497f83c902da0a3c18983ff0caa104c99d8773007604220bec01308322a0c31940a1810a004c2da89c3094e1dcc0be8340810b1e2400985b525fe282c07481cf00be08949ac80a10d6a1c5c010801f010a1a7409b4225802616d41e486b308b21e6414787210e4a14b42538dc882b71ce425940dd824e0046009816d00222514a28801302da00441ab8944807700ec0dd4011802605b400883c528a211ea008c013009a282c3d587b302da03740ad83c707621e5c112801101aa2b2c2b58ade844b004c50585b50f12004c0b680d5013608e4112864e84730d9c2568278844b004c0b680d5013606047f58227248e20d411288b10c9a1bb419742258026026c41a81810b820c2a0adc0dd002605b423d40dd802601343d585b50f6603741be811702324d7c1d88027003e01d403680a108b22f0c1b6815b2235083e8ef81c9a5760edc17d408181020cf20ddc773047105fe12892e282b7469429640dd8e4a1cc4396873523a1019686781911ec1013e2de85c1219d004e06e80130b26167c02780650e021c2437d87b307a20f1c1f089a1236603f402f8cbd0a82255c24593bb0686197c1c140dd80ca0f4400985a900ca013c16f82e51d821f9c0e040658026167c03240818c3a4e2a032c06507920194009804f079e47bc39382bf0d4e1e62032c04f0f66004c1088773009e056c0df94e900ca02041e283b5043a0cf4399845f0d56499c393808f01ba17fc1494081844a2682032c15b037e013c00982110ee6515c041810308be01949c3943724ca499c0e486890d0a1a2c9cc92f900e202ac24295110bf2533a032c01304221dcc0ad808308be0d741a4945702060874032801905ce1404a74804f0b52164c040821508221b3c1f880ed02fe4be4354870b0c5a20cc3ea852f1a0606ec281845b0efa4da4639417f802608440ad94e90ee6020c22f835d00ca515c00c82e7042a013c081821d08220fc42c9809d1979056e00985a90ee6056c4a283e1078a087439987270e6e47420adc01303821dcc02789251dc63b0435486d502b6083c126817f078a1ccca2982ae82ff05fc23d437d8232045c03685f2868b0f141e789a0867306440c68ef286133d4c0c890c4816f03b405b42cd8df209e20e4d26725c649920ddc5970afa15941c3875d08e103762f086cf01b9062e867909b02ea409a0bec7390a59056e15d8d7f1dc504de3b9810881e3170c2178429227503763b982112865034e2308136817f0d1453c80d2809f004c2cf804e812709ec146868c809f013c0ad813f022a03fc4978012809f062c0ad808100261ee40e481cb079e0f441e487892b3a0a3c3b9821123de0cf445087270e720ce43cc8bc30ce219dc33c86b3014e0b3407885a9101e06ec0de80930e9e4a7444d8625017e013c184817c809f102c06e804f0eb10b360c580810f72056c1e48013079e47bc39387990d66) (ReplayFast.packedGroup 6 0x1a4188407780ee15ec2be8ab680d301a400183a7078a1ee44bc800280d3000c1d3804d00060e9c1c0878f0ab61bfca7d8a590551005600a857d0af62adc67283bd172100562818069002901de558858515d901a603483bd0d962ac434f8aec804f004494b81a90362284a00acb8d0b0a2f12008c33913c100160aa8aa88007004c0018015000a03bc03b801106fa0f82008c07700060f3400a801105ca009c12887b90b3a1ea4075402780060b8c16b8015000a004c077807726be0f340bb811716ae009c00f80c101aa06ec1814077a8f6005201dcfd71276438a00ac00307a2001423d8003002200144d0878d0026156c3e087e7020609fc13a82e5079a00542ce87a901ba1ac42f08e3b0e0a13444d14015879a0b943dc9159178500161e380038026001400a80e928a2000c01d800480a7187403b403f93ee24d415082a502ea3e9a01dc3c508f500e682481a51f39000e00a8013002200ec2d0938f0f5a1eac2ce8005078a1f0438393e9007e0fb49cc82630af20b0400181950872034c01c829b28ee0a544d1805321aa0634818403f800a0d7400a8013002200ec2d0938f0f521e9c3d687ab0b3a0f143e080190ab60f944d78081010a0b0403e8039807e289c01c809a810b020c9d08a5113521adc22391bd27e5020607691a50896189201fd02b031a434a01dc005078a004c00a87c100321c1c00885590ab64fa41ae835f00761ee401f828f03fa02041f6818925f102061478a0b0f82040c00c85590ab64fa45e186b50fc21c849918347135e02040f9852d0b3604dc2188485010a023c46489730831023e281832d194a0a746758c5d1a8e085c6a140858336289c6a68d430a0615542518d4681034ce47248624807700141af835d078a004c00a87c10206006400885590ab64fa43c6803b01020fb497c86a929a607cc2cd8773068e14b404282248103005400987c1003200141af835d00760f1408180110ab21e34355808103e6166c3b9952b068e14b446d80858c3a4dda040c01500261f0400c800506be0d7401d87b3078a040c00893e906921e342978e49010216dca958773135e1b3c3158aa30532027439e862d010a15ec2be8ce10c8a3392042c50300d2113452140818b361b4c4ad87f280fb03cc14080bf00fa0c0c0c980b880fb071405981991eed00fe07691a512be294422484d702bd00ee519895e802b0014a288344800b005405080048073140c196829d076e3172012c0c9291a031a002c025000a004400a85a10b3a1e34009835b24a21eac3d387a907a60e341da826101024e3c042809300760a1c1f2844f0b6201c403682c1083604441df80131fd620d41fb82211316216403e82eb007e0bec44980390dce1bac1db814f1cf24aa201fd013026600fc2364081928a020423486f4810b1e3453d809304f10206928878d0aba1c948e84005802a02841e98013002a00141bf827c800b00543d58081004a00442ad80150b4216743c683b50f5251ec3bf8261019e004c4c1817313764a5c113898b00fa0d3400285f50dda0b5440e8085125628d44e784c1137102165188911038a0252002c85902e6089c130800500e2109422084472502035c0f3820e800b21640b9822704c24fa420d80f10fca011421485df0d6209dc4cd897f03920012040c025002600449f480150b421e3427280810f560ed2040c5410d6e1e9c3d487d70de900963d68015804a004404280150102023c8bd8013246a0d6c31083130276056c2ae413b8026080203bc917114a16da00ac015002600941f7808101064fa404287b917861c8437a4015802600440428025027607fc00a8081029a1ee454a8013246a17dc97f817d0e0e07e403b85270b36088a0bec0130a0608c404d81c3112211b41c88a3a80ef1ee41478655152a004c9f483f90e0e07e403b85b70a2a08140be820b0dd20a8c3874205a86e29cc3cc40778f722a5400993e90ab6166c1028076844703e42bd85770976099c58f407780ee082e28182310386224410d829c80ef1ba407c86130af615dc3b28076840b50dc3fa8799287e107a00ad2ff079200520ffc0110ab6004c9f48085004a48d431083c90f720a3c1344015802a1ee20afc7d50b6d04264028f0f030a3fba047c1270049021601287b3024d02061e48025827600443c68013011e166c231815f27d208144c189a101021ee41d8810913762a543cb8795252e009437086d908321bb42fa864b0e0e4ed2012c013010a02240b48025041617842ef944b07fa192c0ff420b81161a32042c9bb00264fa425e80850bca17842ef944b07fa18040ff40858f72260c00993e926e61f5c34680250156097c06c829b05760214218862312fe47cc2fa843f0dda014c3fe8d9106610426008815f027608144d080810f720ec40478801095a129c07881090bca177c2a0944b07fa0e2c0ffc1ff12f504263dc89a100264fa44c187950f2e0334231878d26e61f5c34680ab004a097c15d80850212135c24683fb15d24d52084c97f053603643dc89a102e61e543cb8045044e4ed407a85f5085a4ac42658a610ff903d630d864a810304ec10289a104460814008815f011e1b4c09d84630f1a020440084a701e20984372898302e6089c06682d5103a20bc4d087030bea082c21688ef000a509c725400584c209dc4bf80d9000903c64df9003032e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00183c7075e1ee400880210ae608e2010c67f0cee050a00ac003075e1ee401480110cee021a008c0010006001c18f80e88003000c2b68011000e000c1d182b906560c8c01483af01ba00541e387330f721aa407e8001066605c404889e480031ee42fd86a90dca49940ce80030602156c2cf8161234e279437f800f049e466436786f7077e0b0432688c9128215f4000804f1f9244a4152940a800308a40f3809b017246c4152882b106200f43f4811f00020d4c11f8fd8802b000c1d787b900060ebc008800707460ae4014838d078e32f4932814d0b3e003c2bd808e8023000c1d1816d0ab2051400380fd00fa184400183a302da060c01483af00221ee437f94fa8023000c1d1816d028e000c1d787b9078e16dc30880030746001c07e802900fa0ae41d7838d0dfe49949688903054e00544644007800e000c1d780a900c9001e00883c7000d00460458002800f0374014800700ca00841e280111dc64994001913105de0c1401f85af0f161b4c4998c83272d00fe177830508ba15748d3872d0d9e1dac6e74011805203740038ee324ca0f14032802100060fb403782ef00220cf423e8305234e187ca6040219dc6000c1d792f9014e029442780210f72032c036806f00e2000c1e2926503021b947f5830122620bbc0078551060a04d446481fb01d644ac10a803e80cb0194001835900f5021e3c680c880f7000c1d787b901ba001c7718029010e01ec04185fb0f1a232c2af407b80060ebc3dc802901ba184403d408781ba001c00183af25f202940438cbd00061574396847c81170ebc3dc4011a2621ccc2fd85ae800f00440018945037e01941e283af0f721b940ce8173078e001a03dd1470e5e01ea008c02900060e8c1d780dd128a05b42ac83c5078e00440a287b8802325140b988b702da156c30893e90006541418087ad0dfe033c1898011011205a417a80ab00f70c143b9833d01421a9432d40118dca260c94b8011054a03aa014c07b01ba00a4771808b0382444c971407b8cf21a0434480dd005209e4a7595812996000c1d7856d0f7219e434584850a7a0f1403d81d50bfa27c203dc995000500a601480658ada000a014c029000601ec191808b074603742134029800601ec195831f0646022c34086890cf20e8c1d780dd0fae076434486790d0203f41a1859f001e06fc3eb868b0006541418087b90dca035c05f94f909be123438180550052097c23b81290576080c14d819d270e0194137830912ea0d3c415883f078215f42bb81f71ace35740dc8d5480cb033407580650afa07da014d5050052026205fc6890cf21a0407e83430b3e1ee406b86e50006003c0df87d70602034c4a08a49053602fa06bc6810cf2050a069c6890cf21a0407e83430b4628b423b40bf819a026c2b98064813702e4075407b811606740018945037e0f1c1d787b90dca001c1e28172800f004494b8983054a01ec11380071035022e34086890cf2000c1d180dd2a0a022c771827925c653ac036809b063e060c34480bf01a61e9ca6a40d38d161a043448083263616ca05fc68b0d12035c2ae409b800615b407680dd01164b8c00194d30d021a2433c958107460ebc1e287b90dca3b8c06a80d30d021a2413c83bf0cf21a2c18082ef08fa1dcc1828a5d0536026c181818b017e03ac0c790c881db037404586810d1219e4a7582791dc6532c3458003074654140b4848501561e9c34586810ee6205c25e85b68117000c2b6808a81d7089c169927b069d02e609c80b88117000c1d7808b128a0c7c026868b01d30f742ae408b8d021a2433c800307460ebc06e87d70e0e05a412f80f701fa0a6c3dc86e505be0f140b9808b00f7260c1139297019a009c00882d31036207403d87ed03ea052c78f40dd875a000a06bc72d29a903260a380a0811f15f46258ce523062e42034c78d235d000e00180c90e6e1a141c180c901ae01a43428737000648a4771872b0cf61cdc2f085e5299247c404740d7874a000a064c00300a6153404983a7000503061cd8a9c817f43b48568175207d024e04980530a9a000a049c003056a000c1d2805300d21e3c00993cf0f720b3412d831301261aa404192470da635ec28785fb08b20bfc28e84470c8601bc2d983210a5617e43284093aa460292041c5b5020e16da029c00300d2014ca0083ee80a7014c00183a700d2024c97c947b0f661f741f6890b0d660c3c9cc87e70f56004c3cc89a30e42020c76291eb0c4a1ff45138973115a46245ac839b1855020e92380830909024ea0080028107156c2da40538006500417b80530f721e9c10e80031ce601a404183ed00ba4e6497c804d02ca1b4438a82da80a701a4001940127320fb43f392f901061e3c00993cf0f5a024c02940598aee15f456740538d52500433e91690e161a2c739805d00de01c417b862f29a6016436e87730d3617e43288053068d024e034800328024be4354878f00261eb41c08605014101a600180690126153205cc12f027a417a050c5b3244a16da04ec09d035a069c83e409da0aa068c8234095930a271c8294093812601a4001825b078a493c7648080812701a41e48944811f0adc1a0407d8122156c0b54069800601a439b868507060f24a3d944b1d3501a603e80690006456c0098003079e4bfc7398080810b0e7c1d08a8081030cf4748821480fb) (ReplayFast.packedGroup 6 0x1b2c3c1800f18ba278c4f387a311c2237c70d85711a961f742818d430eba08644208b0722da46ec1a6822709f60b2c0a04097812e352c0078c5d01d6351c0358b9f077a056c46e87c308ca55445fe4097812e003c62e86b311d2000a075c00f18ba50043d98d4b00d62e7c1de86cb0aaa2cd41d085030eba075a04bc0eb1a8e32940358b9f077a155499888e1102622640f68d4b028a140c59a8243012e0b1c3ab826d160e18b40ee91f31a850516007888281d71ecc154406b8006003c9848c5c801f03ac0358bfd05de0d648f7800e81d703ac6a3806b17fa052c0a28b3510a2350c31c8502828b2b140a28d4d077603ac6a3953111ba458c8bc414b958a05146a683bb00d62ff40758d472a62238470d86bd02ae2cd400a8d4b0296140a0abc55510a2121c6a181dd0bda1d04281414b80d62ff41d781451a9a03ac6a38ac5077650ec46e916311be1d741778555106e350c428917916690516035856d17f903ae32b879b0cb21e441b285550732140c153873f0f26234c466888f229a01ac5fe82ef0a061d740a58ac525ae0eec455406b860201ac0098ac480d701ac6a587ab0f6635342818d47077644b4a1d406b82ae15549ed88cd229a01ac6a683bb02b501ae2aa93db119a462c8db8b9f0726055c3d68d4700d6051459a406b81d6329403585a119d5055e17583010aaa34d40ab815d1a961bf41c993db236e1f1c33688d5173e09146a68897166a1eb4281925d2a7a263c6a3415d9a6a1eac6a683910cd901ae281874509861afc2aa8393131a53f48db863511aa2e7c6a286df0ed201aa0add22f19d6166c3d08d268297031400741478422003a09dc695290900b609d802c81f3051c65d87b501f1052639f875d27ed051e3c893df1941051617582452ae5050e1dd83930a9e0f5446688dd22c103e607c8cb4825f4da48f2408b811602fa090c12f02420d4205fc359009d026605f8098827b1a843c9413b802606d40f7413990d6010a09bc0e5094a499a09acf2b034e3c72099c151116900160a8800480d305440aa8aaa8017002c03440538016014a049c00b012502de00580b68253002c959411f8016221a088c00b0a39040e005830681e7002c13940e78016039a077c00b028d0236005808c81db002c8d440eb8016544a074c00b256d0396005883c81bb002c07240ab801602aa06bc00b29a9034e00593ce8193554400940c5a262004a060c6bd0d86379a05fc39907422c6205cc6d505b1021604280c1151102160098084815316ec2c9802c814f0e6449e870d0e264cb2052c151029e31e2050c1a920cd026e1dd83bd17010266648839516c102465e883b71925023e1ac894681170eb40e34087847a0312037c42b0bd100d64fc847a802b1a843aa40118776231a006c03303a1002e0088015001a002c1f185d90d05005600685d7001a177c2f08015291e1ec42ec93590c9602e40068e13032e06147268ec71d09005604d800d80160f8c2ef85e10bca003401a80610092012c00a806f29e63aa45178a47249207eca4784b080df00d4032803500be018c00685530122022c2df89e8806b002c1f1806f0d0600d4224800d0aa60524a29406f801a021c01a800d0a92534c98093611d5201bc777940913b2166c3d98cbc80df002c23785c1051100d600685df0bc200d40378577006a02843d9800d0bc2177c01a806f28aa028400583e3011e24cc026925102ba0d9c3d685b6811f003401a80878bc2177c03785770af602fa01ac6b900160f8c01a838b0d0500d61c5800d28aa0a2423a82a9258e021a006c0a90192171c00a804b0b76002c2ef8ed9001a1384069808f10ba00d42bf83e70f62294a01ac019002e177c36389fb0c6227b2006c0150096012400583e30e5619ec05380a509aa08d400680a11ada142c75f8822801b1084006800b006a3bc473180991dd50326054800b07c61a0c06480d7290e11d206bc5df0bc226f44da86311361034e02580151db2023c42e80490bc226f44da80bf0a663afa064c047009623ac00583e30d0600547778e3308de10ec4cf40a98f6a02a205cc00b07c61a0c05080c90a1602e2064c5e10bbe2674668954919a902a62e480a8817f177c2f0947c817311bc77640a98f6e173400583e30d0602a42f085df0c964a4c92883370b1a060c23a86b9141e10f466840a98bc2177c325809101421ae2053c04b002a3b64047885d0bbe02946b6843d149d029676c80150096177c2f08a0d1496296caa4885c8143177c2f08d4f0bbe17846a9409b8ba2049a04cc50b0bd10246005850b0a22392a047c00b0bbe269c4ed83e71411022e7228ea4810f523c05340838b76164c0f7407b80c60174277406f8a060cb443840658032017c089405193a2399c0c38e94809f451c161833d0ee2546a01fc16d273e473a010c0010006008417282df06c60d64352950506c60b0c23e833d0ee207c201ec02f1e6100a61ac82c2804300045368002802b018c030958a80030004008c72b08fa000a000c3c90001001e3b691468003001c000872900060c7c10e400180220004001800700520ebc06e801500421ee43d385a50b56014400781c11dc608e430385370b2d008635481c11dc6279422e804c802b0044000800300520ebc00a856d0f7100563d685fb01050046001856d00060ebc65e80dd000e00043ec80150b3e)) (q (ReplayFast.packedGroup 6 0x329c8e5883680cb5544030ccad00be01740308c430d7a1d74029406180be500458f8697058e281c3ae8cac80bb0ef402e405f9956017c3db800e80bf1ecc533405d80262aba02acd0f188632b43ae80530d7a1ecc655405397ca0bac1c88013265a2aba025c05500a6012a02ac05f00a6012402a8c5a80a734f43d58d4100ba2ccc0298061075e2fea030c04918b60c04009871d158501761d8805380ba014c025405d80ba017e3d78d4080bb014c0248c5b0096015602e805480a71eac6a080530f6a003a029c7b31a7634f41478d370c721a443a0804918b61e1c4ef875d00a62fec1758d9d11c2237c70d8899111e10347df85ed27d64af48b883d903c6133c266853f1261014e31c875d05de152c6ce4049aaa201246a0806500a61532024c0131586017c5ce83bd0d962fec69e80791a7e0124030407980be2e74365801315860ef469e875d23ee238470d8bfb0fba34dc3d98d3b07120182032c3a317f60e9c69f805f173a01946a086cb074a2ccc0098ac3077a012469e40658f5e0e9c025405f80ca105c02f915a80a71ebc029405f9a7e01946a08079074a2cccabd80651a8234f49848bfb0e9645ac469888f0f5e017a03cd30900ca35042c8809280cb095c8b3847f1a721d8c3619401166634fc35092df17f61d2c8ad838d2835018e8ec936924a90186a008b3280bf003c692805f23b101763db87b51a7634f469f86bd0d261cfc03081cd00b901863db8d3b0f6a34fc69e873f00be018c34986bd06ca018469c953d0ee2084c5998dcf14be0c9a031c693118a22fc44c87c304e20ca4a7e82c517f60e3453640618eba1cfc34986bd0ef20d240308c21071a0c9a030c8a723d22394a5f405f8c5a18d414f405d927a2b0a02acd3f173a0ee43db88ff1a7634f40568b330d2650ec0ac88e117f6386c243885103ba4ef469b404b9a7e15f400740498e8a1d7450e40478d96556a01fc7af012d005e00b8078805b005c351401d802e190a00dc0ab007d005e00b819b0025005e0bf87ab0222005c00cc0130152094c0414017816e01540169295003201f400b81690ba202dc032858911fa006c48a805f0032007454a88f9098626ec4c983a9022900b603d80b70036017c02e806100c6011c016891511ce24144918dc30b16165405a402d8b7601ec01640478b7601ec01680b7009223f448080b70b12241c023856f11f1011e05b807b120a006c48a80650096011c4548919098a243a024c0b700f6241400d89150f36012c02484910b7224646ce88e111be225c4478d7d121e24040a5915d22fa18b43968628829702dc0aa890080f702dc03d80c50b0e052a0aac58111f1052e483856b12010446032831280f701ec03280b70036017c02e804b0032005c023806100c604446e1859d129e052c0b881c1122a2464487890711ea18d40aa84950315052e0ba8111800202dc02f805d00c2018c0628919124604440a588f482231d7405b805f00320cd4478831711e6044c047407b80be017406281ce80cb006c02e8063030e0624276817d02ee006c0c4807b0d66061c02e806309da11643c48019002e12b42cd85a902d6019423d81111289061e0c381898f6a05da0c3c0b7091205dc00d8013030e4dd403d4187802616ec12981ee816b243c47e8907016a05d447a417782fe02a40bb417f816e015602a892082ef006c02e806309da02dc0bb85ad0b42157a0bbc01b0f7102de0d180b700be01740ce8177039e006400b804702fe466406a92950ab2061c08a87a701b905fe0d1817725ca000a05bc1a30f1e05dc00d805f00ba01840318189290e4f240bf86b7034e02dc27641a7833a05dc189418982ee017402f819d039e00640c441a380be01740ce8177039e011c00c801702d2035205bc4ad016d007602f805d003a018403194872792446c1d541898226061a0bbc01700ba067400c85d1031205a402f806100c601940bb81868313011c06a4187808e009a0bbd4012791052e3b981888213076c007401b8f6e006c05fc57d029501562c1890080371ecc08494010f5a011c08483c30036015400983a3017d015653b8a7f008e04241e189630d9624fc024801b00c224841de817705ee0d1c4508a630e421dcc1a48359142a25f40fc95930e8a238470d948114a60f6c02a4109830e012400c8017008e018403187b3133229dc4b18109127e0b940d181691242053c3d6817714c6069c4be885114a6194431889f3212d069e53b821b14fd068e3d98109127e061c00d8013075a02fa084c7b30212066e1ac88a08213017400b8261233226641ca805f003204541da801302d204220cbc6bd13e906563b68dce831f2344470418b8b4e16ac47e418985ee49e20c3c049008e3b82097cd9d0eba04ba0c0c6af29f105f602f805d0b1e16a40e7417780960124367936e82eb0bdc3b6927882cb0eb498888cf10c20d848a941618d96564a0afcc010b0615dc905415d92d62624207415b8dc247c20abc5bd071d038e07184a08297160c0074147803e52ca073c4af01cd0516115823e827b2b9463d40eba686374a04bc503065a003a035c6a1027a2054135400f80d635343d58093001e554462e406b80d62b14007814718b901ae04b806b1a8e1ecc026406b812e34d40ce800f18ba01ac1d192c90ae2352c1d983cb0a5206d2035cbfd012e34d40358b9f077a) (ReplayFast.packedGroup 6 0x2d7a065c06115e9030e0308d62813f0184698406f80c233d2017c06125250096012894d119a45342f38258804b018435e8bb315262db43b28011010600945e7879d11be223c9d78ba6804b01845e780610692367446f888f174e01848ae86351d222f22011c061013d007e03085930b0e027c2c9858f0ba2009400f938f01a9007e01180250b9a17442e4858f0b26161c2dd81210472035400f80c324a601b4065802f008305ec0c88134805f07941f0851500de010409881131e46420c01781490282089c1e2907c829301840f283e1071a160c2b5929302324eec1958187040e2d2a089c06f030a06b479c404b8096399c0c28dfe8047161c2c9858f0b9a0524012938f02424e3c089807500da008c0614149804a174406a41339d0605ec75340a99cfe05ec750404b82f6012a037d043030a3c7a012c5870b2605b44a880610b0e00940378bbb0ad62e9a037c5870ae20552025c1911bf5008e0308023252500962e880250096209c2c9858702da0f1c2e8920f0069012e2c78593004a466c2e8858701aa05b407e939f078e45a2024c78f271e031c95a92e707c2251403680a924510096030804b2662238440c83bd0ba2163c2c387b7004a160c2b586bb02b236e4635875d1696012463c8317226204ca024c3a525ca1cec05540258f6e163c2e8804b077a062499888dd22c6164c2c380490ae20ddc037802501aa05241c6919711f602aa0a4c6051f9500969c792b5252e50d4012406f82da31d463b80d502924e3c8cb404980c2012c1de85d10b1e164c2c3804902da02dc84080d503224e3c795404980c21edc99888e30fee237490a88e110b60ef42c785870b76012435d8d6713fa358c0a880b308aa302424d82cb05921bb40db855700de1c441a541899c320d52025c0610b22161c2e78d6b00c2161c2c885cf0ae2012a093c12700c31ed403041879e4641fc132832b20f104e609c91e682ff13ec3b085dd115e0a5a050c0a120aa3eac0d890ca80bb474c02e408b82fe140c045857d15fd05fe0bf87b515fd05fe2c18acc82c30ef40c78160803b007490141538e8a0bac1bd4133826615c42b587b5180504ce3d78c1b0f6a306460a86930d7a50045ec8013014e2a6202cc059012d04862e88944823f0bac3a288b282130e643de8376813b027484c93d1219502864b281a5014103e603087b880f3554400140658af60192030c00300c204249ba80790af6014a03cc41500c301843d587b5026501862bd87ab00f20182045c7b50a060634045811f0aca3302045c18d03121ed42818a21031a05fc0af808b02fe057c6c080f9031a062c0c483af0f6622b43da835908fa1d6c8fc88dd22c6047c6248b2316a60e540a991230b4604844c584e520e1047e3da857b0a0503e63da85030af603e2045c3af011e1ad404582d7023e27ac99240f982fe057c1d7808f030e1ed42818189031606345108d8118920ee45c780f916461ad412682d7230a27ac08f40f98f6622b43da8503031606340bf815f075e06240c38a21226203e42f388e1102611f43b88cd70bba3604624872d06b20b0c0ee86bd0d2e0e54122921904d6113c16281eb07a506360bf937502bd062e0bf815f26ea1eac3da818d0a0506260c4817f02be4dd43da87b30f5655440a68503031606362bd8ce2831722b428186bd0af60ecc6248b23072a464438c8374831305fc0af9375075e06241d9847b0fb20f820c4c7b5030e06740bf815f075e4bfc1e783b308f20a3c33b83eb05e5061e3da82910a0505fe3da8301000505f617c955481c30aec07082bc82f305b42c4852681ff46b495c80ff070905de1e887b7004105d67ea907281bb16142c18052805b00b406e4171a7f6004a0b4c2c9059649120accdb502ab160c025408580260212087c725021d02a639380a882971d043dd4133821208c2097ce7322b6020204dc09b153e0bc45f0409b813621241dc8a8a81370eec1de80828123026c048400582f200140a78c76825354443dc411f85ae0c9475140b7814a02da08ac133241a31d205ac2a1016904461e2833c821f1cb406b40b780d22b8a05ad4bb1012043a056c881101902ae63e818d0332434a054c72f063e04a2049c691096900561dd80148107020c5bc857716e5020e04187b716fd020e04187b517062dd403d8092810702a45c280830f562e0a054c0a901061ecc5c140a981522dfc5c080ab16f231cc470889925ee2dec0418b83051e0ebc00140ab8b0e2ddc2b58b72815302a45b88b730b1215ac5bb40a997022dfc5bc80ab0c6a02a2055cb7917022dfc28a8b7d0c5a02a60978b72810702a40418b7881532dcc2b4858716ed024e3d78b84810715d45b9407b90fe179a023c845008d01e63da9375000501962bb805280c3184c3da8ccc80bf08b411b405da7160cf202ac773023d014e0298cb10f56014c6588a670f5e003a029c05306b20cf465680551712017c1018213195252fc8f488df1b39014e656875d00aa2e2402f86bd00a6310c12b916922ce0e344a48cae80ab32b402f8055195e01843168639194e01749888b1f11fe5544621405d80be01546578be500ba0e7c0a4405580c2017c6568639194e1f7402a406180be1af4030806518860ee403c83af075a32bc00a8b1e80f30184177806518860ee402f86e5195a1d74a1d88e111be22643ab8b1f10a2))) (q (q (ReplayFast.packedGroup 6 0x19c0d48765077a47dc470881904460744031820300f6061ca00811304860ac405981910107162408d407b8022063c116818b0346019c0d4876504460744031820306ca22ec0b680b30b120642033c22300cd018e031818b115a06540e3876d0022063c03d818500260d1c17b81870f5e07440d185a1032203ac008818f0352020c05983b702be0b0461c80c714463eba03dc1a30ec21db43c2834705d20bdc03d81870322054c2d681a880f71ebc0e881a30e8a05fc0bd86d727f2067c9b7406383461d94008818f014e182c0318013038e06a418b9335077a061c47088df280205bc70d8825022622b43909481033601eca00833d06920d748d683cf01821abc97c92968183071c456874504024cf40ee83190216030a03dd40104b6480c33c936706ba0cf2031c0a70c1600440c786cb03461d943cd807b0352554499a818711c2053c8c888471c36225c0898713090e21440ee819b045222b42f690dd00c655e42f7868f026a07440c883e31605029e0bd87711b9e05ec3b8816f030e00440c781a30eca0c5c0e340118346029c0d480c1038e03e40c5876501d2061c1dd801102f654f408992db29c500460d481c70d860042074c11b034603e40c580c108fe500412b817b115a05e40888203018614cc09c819101d21abc2c08134822304448ad4179822605e40e341a183a215dc0614179833605ec456806329020744445858910ce55e40c840f983b203060d0879b01f206940c886e1129603040d180a7035205ec3b39551030e0eec8fb88dd22c655440c381a90776252c1ac814f22f2044c3e983ad05ae4c8c114864b07a605e485441a5929603040d180a7035205ec3b39551030e0eec8fb88dd22c6238444b88c1045221448bc8112814f004c0cb81ef014e06862b6818a833f1004316937f10da47620cbd309002504160828733067a29cc888418d9b6615a46af41519f9241a40d290cc827b060c2c68332822b06fc95a40a5837a4d5a002c151029e0454052813d000a101c62f415f8bae152208ec18d0b02071208dc159021315ac2b880c2819b033c40080cc81af00fc0e040bb85ba02ec0ad403f807e16ec02c40b1a98a06e201ecab90b0607ca01cc1ab034200e2019c0330079029e2dd879b01f1024672e8e6f033e3a32031c7410c62018a041c4910536550495a9357025501863b895050f1a035a02dc897113252fc9e38203058a00da023c3d511ba0e4c9bc925922c10056116801500b6020ca00808b0122047402380a702be21440308c931bca1d1c084406180b6022c04180152802024408e80470e9a500425440478dca03e4045811d28020b2c16486c1035a07540a7811b02be214424381eb03ba460c00f80612b26011c47087131c3617b411481930161046e1c8801102350476a0086930d2206b40ea81eb029e21440af8197062d02c60ee81eb048e1e0c0fd86c10dca1dc40cb93510972238446e88e303b6386c40c953922c61fdc36c91ab0c4e1c4c17682030bda17c4158862d0c760f5c058933b00c204740d941978e32011a053c465236e2334649914d2a61020e02d8015280206d4349808b010608c40538bd080b7016c035c56d0025016e00c80ac802b005459d80150b06079200ac22d002a54bc0d64015802a08b413086970dca016c04c806b0d3203e42dd81610116126408dc66d00c2161c0e7406b84c2016c04c80150d821a5c0ea811b0b76058404583bd0ae201ac63b815f01de0da419d91b882c30314033411b845a02b637280f880b708b437280f9002a08b4aa8805b003e0182035c2430d820b1c34b916b0e96235c46a806b27ee206444c81df03c21d8c15587570de61904056820880b71b94009808b077a057c1cd82430d820b1c34b81610eca564c8f6819701f2281c70f88e111be07ec0fc81db086e16ec3168203043e204c4348e99183a55a40db805b0c1a162408d82050a3d01ee11a8066802b08b400a8083046e23348a68bd10d7a06d403d9551004a15c45dc82110b0e140a108c57d036901ee108920100c100561168bd10d7a06d400a808b018a01ec0304237929a06d211ac5bb01f108c60da87af0a0615d45d2422d8ada07663d78002814f1af40534061893e076202cc06100b104a60308128810b0184042415980c2056205bc061016d03ae03080ea8133018404c406980c201a2052c0610149030603080c080ef018403b422980c2120a112c0610565088e030860884430184154421b80c229a210cc0612a0d085e030823a842b018417e421380c232f2107c0611c15082e030946c809b0184026420780c24f7a102c0612701080603092fc83ff018448f41fd80c2246a0fdc06114e107e60308a7483ef018456c41f380c22afa0f8c06117ed07b60308a9283d701846f141e580c22d820f1c06119c1076e0308d1e83b301846cb41d780c22bfa0eac061192107460308dd2839f01846dc41c980c22b8a0e3c061186d07160308d6a8387018456741c180c22c020ddc061155506e60308af8836f01846f441b580c22f3a0d6c0611be106a60308afa834f01845e941a380c2364a0cdc0611bc106460308d1a831f01845e5418d80c233920c5c0611bdd06260308b62830f0184646418580c236d20bdc0611bcd055603083b48293018454e414180c230ca09ac06119b904c60308ab682430184544411380c2) (ReplayFast.packedGroup 6 0x52e201fc0d1044e00340d882a520a20b44acb881c807300e41e2804700a224942358013292e0a6c01f806300b200e40aa82830f5e1e3400f8069015212442dd8261001a172409984350122027406f881e80a3004c02840698f1a13640174063808e004c069805180b2012e06a800c807f013402c8013001a011c3c6803e808f0164009800d01aa0164025803900a20164009800d128a011c9af804d00c6058c110405182aa016400985cd128a046408b806d02024a842ae877f005d011e0738147063500e602c80470026003401c83e100a2034a02cc5d1000500860168020803f16d400f85b8808f004c1c6800d007a010e1f08051007f034c06a403d8ba2049a015c3d101ca02cc05383c922a1008e06e811c801f062416381a6801b00fc02c802d007a022c011802b0eba003439f8543152e003400783931541008e045803d00b2008c1c6802d0eba2524006402380b200ac016955115420bbc0068043158e214454288ff072e2a34203802280871d74049889e807b2b44015c5830019008e4a58ac8801f5004042400d81ae075c3ae80430f3a00340dd814f0602000c016800d03760bdc46f888f11c2225c007877303ae008c23f81b9297e080c19f83492aa252c43a28148804700340dd88e11132010c00781ed2802048410c86970eae1bcc3168109267600f426380970b0e008a006c02311ba458c06b8069001e03bc0a482eb04aa07b40eb875d0e8a237c3c1839106f219a4122824b11660484a9e81b903860e4417588df104a238444b8773062a55fc27c84f70692003402394bf005501a6007806b00d2072401680ef000501a61b2806880d701dc0eb81c30e86053446f882511c2226446e800f01ae1d740ff81fd00d619a403f866b06e209141b7824906d613d427c84f710521efc0e4880301de166c0a4808d007a0c54abf8131027608ac0f44077829a0d9446f800f0cce01dc007845108a600f42cd81c880d7070c4708899015e17740dc806b041e003c06b81d70eba03bc2cd8149007a04ec31693a5062e07b2035c14d001e04c4083806a815f238406b8783008605341b288df001e19bc34a8077826201dc046c1c301ae075c3ae878302920bac08f85db09e245f40e4407781de02da035c365016d010e00780d70d961b2436181ed007a48c40dc400f8386035c02186c303721b2c0f693a50c5a003c0a6924f037619840fb81d70f06457444488bd229a036a021c00f03ee035c0eb875d03fe07f4021803d2556238446f881910b62264434888f00d606e43b881c309e64c4c96693af22ba04dcaa180fb0802100c93181f50c5a1b6ca4587ef03da080c0b48145015e132480882ac80d701ac06b81f7008600f495588e1112e075c6be802c80d7010c01f85b6808708540e18043019607dc06b81d70eba30440eb853301ae1d74447814b22e204dc0dc404383ee035c0eb875d007e1abc0e180230b12025c90088df10d2223c8c7915d080218b4439810900d604a4046400f8046010c0dd80b111ba458c46f81f701ae075c3ae87830f1a01dc3a282eb07220c5c1bc81ed0cca0914090953d0372145c31681090236003a03bc0b111be223c0fb81d70292054c2e58109005a0162021d4010162237c06281b910d223840fb81d70242050c0ab862d005a025c29b8077007a010c0e1407780ee04d4085415783ae223c0a9d15d0385053eaa88148828706e444c889703ae35f40848697007a1d5c0f686e100b5031605881d703ee237c0e1888f275e0d2474840b181ae075c3ae80b1037649543ce81b90d9611fc0f640b181b602c40e180db01ae075c3ae930d03da0d940fb80c5028654f411241439296031206dc2eb0292035c0eb875d261a07b492a894b037102c605880d703ae1d7498681ed03ee20e41bc8245024254f406281c2816307dc06b81d70eba4e340f681c3111e075c06b87830e8613cc8ae93290161031627981d70e86035c28d81b880571e340be802b01890016372800481731b9406d400f8172003a09bd4db001d04d60bb800e823704dc00740f58dca03d2010c021001d044e3728466822354440074017802e003a087c6e51215042e3c5800e810f1b9404341098dca085a07cc6e526a903b637288d881d71b9414a40e9aaae003a046c08d001d0396076800e818f1b948a940c581ca003a061c6e509b90306372865281671b5400740a78d56003a041c6a5001d01ee37286e280d7136c007402d8f6e003a00dc06b0f5e1db400194350f1e00040019505005a006a033c21b0539018e0ab812a80771f7c01d40478ee64752008c731021d003e084800f02b20314077806300222b2c5ff839f008e3184a008b390d4216746b288ad2ab2020a023c06301de2ffc00881431aca1ebc05f400f80c60044033800f115a1ebc03d80a7159635945d18c6107764d1402388dd17fe0dcc177894b167235640b283ad0ac23542053c07b0f5e22b4aa894010107018c0088d6517462ffc59c847f073e1a846178d5880f71ebc00888ad00c62b2c6968d65077a1d849a888dd22c601ec630955128022ffc8f68b3880f70ddc008400f8446003c031c5830023046c0088587034100460d18011031e018c101822d03161d94365806703520ef48fb88e1103201ec0418191016622ec15881870482480a041c2230106074203dc011031e08b40c586cb0346)) (q (ReplayFast.packedGroup 5 0x9e00689a1292e016401c4015a8020094aa8800d001e0f1c1e28e91004e51eca4b83ed06aa03ac00a803a804f5544006800f00363a44a3d80270ba6012402e4025801a003c12d92030a9a09741e2801d810255dc06a400fa2b60f24a00924f04ae007400d8197003e02ec1f686e1004a17348ad838d08fe003c984878f007e26ec1e3815b13063e8408180f10d1e011401a802d00a61b9c46a832700b60632012c0bf001d007600780bf005a456c12b85d1249e059c0cb847f05ee5004984878f0b9a00341e383c5043a007419e8a73286e05741aa942f01f21bb407a803a803b1624771928100e201b48d9801d00d2021a007d15b07924c24927947b2612000ca00800f22b60f1c01283c5006d00967718024806f095c8ad93090026003400783c7005a0bdc00d878f003e009c37080bd020600dc00e834101ea1abc017403fa612004c8ad924f01fa05ac04483c7004900d698480130f1e034c3cf924f0036007c06685cd096e260c4dd80f108520d1406c91d702e5009698480130036056c00f400fa612004c007800c803b034c18d85d2801f01e401f806700d6067400d80492802161c00e8167004a003c1e380ed285a554401a4025aaa20092007c00f06a900960ce83bd004901ae2e8807880930124052950d0b1200049874049815a16240244067a61200fc0ce878d0006162400e81670b9a019c94680d32a664a0403691b31376260c37685f5021e01a60c0802280cf4c24001801d0b9a06740b38257007e50042e88067233250b407091f102260142033d3090006174400e947b004d00feaa8803e806b00d48d983e080a7028c3c940238b0e162c2c480230d7a18b406e8053040e16043b2879d11be223c8ae81e280a7014c04f806f051604ea031c5e302e9015e10583bd00cd005600a86ed02a21dd4106405182ba0d54376803a808f0eb41d28008807b3f2c01cc9cd00a1002601e8057002600e400483cd008e268401a87c105c20b5c0824057802600e40048611001a0f4c8d6834501a6015c02cc193033206ba02bc611001a268405580d3126e0146a0b90568013000c2e68013007205b40aa8009007e011c308800d13760f1c2ad858913061bb42fa8027022a1fe4075810f0db6266c3584047a8f600e201fc02d0005002e3d780008013004c01c87c101ee055414694c9050e09ec30880d3030609840b6800d078a03641aa80a1044e002c3d48937035e00fc7d78f851f4a0c3409280b5013620ac41687170db61fa400481230b0614340f88139028100fe009800d0072060c30880d302aa098414383c5014224dc0d7843312c253241aa822701b2034401f805710a6) (q (ReplayFast.packedGroup 4 0xf24010800b00320034001800905de0f1c1e283c9008e0874006838d0e5a1dcc3b880010b9a1724007816d003e0014017801d1dc6123c9f280b90082280a00ec16d0095003e0008009060200342c4942b0846003ca9480cf004e0cac00e812d00620ae4095809d012a10d41138041021a00cca5c4031819e0024180833d003a04b403180a106aa079c21a82270dda52e401d88550466031a013c0230ba5003e000800d22fa003c013813d1dc624da013c00d29f2123c05c85d305720142007c0012856162421180090602003400794f9019e123c05c85d312e20ae41958063073a00ec01984e2801f43a40048301001a04f477181af00c60efc1ce80a1001e0d5200cc019078a05c40f785bb000100960328096803b06741c7815d0c22034ca7880fd1375005600480130029006e16b807b01e50056001800c801f089c018880680075544001800f240609742a685d1078a493c12d819d0039003eaa880032aa200541e791ad001e0f140554015833a5544a00800f1d220cf42e8802d002a009c01282330035009e3c780d328f64a5a012c35500761734376815c803703ac06083ed00ea46cc94b4015867a0f1c117812e801f03240068015001e006c02b40198746004a00ac0192aa217242e6802d0ba2003c0128015004e03fc8d98073025d) (ReplayFast.packedGroup 3 0x1002a54141ac808f0052000c00281cd039615b419e805f015a074c027800706c600ac0264007827e020c00b80e9022249b49e24005802a000c000808f027e15b4002894324e6001c2d9801100aa19d4343848b0425001e00280150002023c001813f00c203bc93980e3128615b401287fb0b6d001600a85d10007000c2dd87af02c25544006800106b200b4014808f0b9a17240028611027a03f40b694f100fa15642c48909000e27144d5801b00c6028401e87750131001e061848f00450016021800c80070004003800d0006001400440078002004c002c35907a604d400380ac8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31577 : (runProg 6 (evenMask 217) (s31577,get4 s31577 0) p31577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h75 h78 h91 h95 h96 h106 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31577 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R Z7073 u95 95),(R u1 Z5 1)⟩,⟨Z916,(R Z4584 u106 106),Z916,Z916⟩,⟨Z1765,(R (R Z5379 u106 106) u124 124),Z1765,Z1765⟩,⟨Z2606,Z5974,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R Z7298 u95 95),(R u65 Z202 65)⟩,⟨Z1115,Z4905,Z1115,Z1115⟩,⟨Z1966,Z5568,Z1966,Z1966⟩,⟨(R u117 Z2745 117),Z6274,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4084 u106 106),Z7526,(R u65 Z422 65)⟩,⟨Z1288,Z5056,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z5724,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2900 128),(R Z6731 u75 75),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4374,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1481,(R Z5232 u124 124),Z1481,Z1481⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5799 u124 124),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6896,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3551,Z7112,(R u65 Z29 65)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5399,Z1816,Z1816⟩,⟨Z2658,Z6046,Z2658,Z2658⟩⟩,⟨⟨(R Z276 u78 78),Z3823,Z7357,(R Z276 u78 78)⟩,⟨Z1134,(R Z4969 u106 106),Z1134,Z1134⟩,⟨Z2004,(R Z5663 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2762 53),Z6328,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z515,Z4116,Z7673,Z515⟩,⟨Z1325,Z5130,Z1325,Z1325⟩,⟨(R u111 Z2216 111),(R Z5751 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2930 121),(R Z6754 u75 75),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,(R Z4474 u106 106),Z707,Z707⟩,⟨(R u14 Z1520 14),(R Z5271 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u111 Z2441 111),Z5819,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6925,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3611,Z7165,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4670,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5521,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6126,Z2690,Z2690⟩⟩,⟨⟨Z328,Z3860,Z7423,Z328⟩,⟨(R Z1180 u95 95),(R Z5012 u106 106),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2032,(R Z5684 u124 124),Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6442,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4186,Z7810,(R u68 Z586 68)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),Z5157,(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨Z2264,(R Z5767 u106 106),Z2264,Z2264⟩,⟨(R u57 Z2948 57),Z6791,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z752 u75 75) u95 95),Z4508,(R (R Z752 u75 75) u95 95),(R (R Z752 u75 75) u95 95)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5294,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u46 Z2469 46),Z5839,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3327,(R Z6973 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3694,(R Z7200 u75 75),(R u68 Z162 68)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨(R u117 Z1909 117),(R Z5547 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2726 53),(R Z6210 u75 75),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R Z7456 u95 95),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R Z5033 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2070,(R Z5705 u124 124),Z2070,Z2070⟩,⟨(R u117 Z2848 117),(R Z6581 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z640,Z4246,Z640,Z640⟩,⟨(R u96 Z1431 96),(R Z5190 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2350 46),(R (R Z5783 u106 106) u124 124),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3002 57),Z6834,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z875,(R Z4560 u106 106),Z875,Z875⟩,⟨Z1706,Z5339,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5858,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z7043 u75 75),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7080,(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z4600,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1782,Z5383,Z1782,Z1782⟩,⟨Z2611,Z5990,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3763,Z7309,(R u65 Z212 65)⟩,⟨Z1120,Z4919,Z1120,Z1120⟩,⟨Z1973,Z5575,Z1973,Z1973⟩,⟨(R u117 Z2750 117),Z6298,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z456,Z4094,Z7540,Z456⟩,⟨Z1299,Z5074,Z1299,Z1299⟩,⟨Z2145,Z5730,Z2145,Z2145⟩,⟨(R u128 Z2905 128),Z6735,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4390,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1498,(R Z5248 u106 106),Z1498,Z1498⟩,⟨(R u111 Z2429 111),(R Z5804 u124 124),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6905 u75 75),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,Z7126,(R u65 Z33 65)⟩,⟨(R u4 Z989 4),Z4648,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z5403,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,(R Z6066 u95 95),Z2663,Z2663⟩⟩,⟨⟨Z281,Z3829,(R Z7368 u95 95),Z281⟩,⟨Z1146,(R Z4976 u124 124),Z1146,Z1146⟩,⟨Z2009,(R Z5667 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2782 117),Z6342,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z4126,Z7712,Z546⟩,⟨Z1330,Z5141,Z1330,Z1330⟩,⟨(R u111 Z2226 111),(R Z5755 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2935 121),Z6769,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,Z4484,Z713,Z713⟩,⟨Z1533,(R Z5276 u106 106),Z1533,Z1533⟩,⟨(R u111 Z2445 111),Z5823,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z6934,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,(R Z7178 u75 75),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z4678,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1862 68),(R Z5529 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,Z6142,Z2705,Z2705⟩⟩,⟨⟨Z333,Z3866,Z7429,Z333⟩,⟨Z1189,(R Z5016 u106 106),Z1189,Z1189⟩,⟨Z2040,(R Z5690 u124 124),Z2040,Z2040⟩,⟨(R u53 Z2820 53),Z6462,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z592 68),Z4210,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5168,Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5771 u106 106) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2952 57),Z6798,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u96 Z790 96),Z4526,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5305,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 (R u111 Z2486 111) 128),Z5843,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨Z3351,Z6986,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R Z7242 u75 75),(R u68 Z166 68)⟩,⟨Z1093,Z4714,Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z5551,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6238,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3907,Z7468,(R u68 Z371 68)⟩,⟨Z1235,Z5038,Z1235,Z1235⟩,⟨Z2079,(R Z5709 u106 106),Z2079,Z2079⟩,⟨Z2871,Z6634,Z2871,Z2871⟩⟩,⟨⟨(R Z646 u78 78),Z4266,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1453,Z5201,Z1453,Z1453⟩,⟨(R u46 Z2354 46),(R (R Z5787 u106 106) u124 124),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u121 Z3036 121),Z6846,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z887,(R Z4564 u106 106),Z887,Z887⟩,⟨Z1734,Z5359,Z1734,Z1734⟩,⟨Z2576,(R Z5866 u124 124),Z2576,Z2576⟩,⟨Z3422,Z7053,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3530,(R Z7086 u95 95),(R u65 Z21 65)⟩,⟨(R u91 Z958 91),Z4613,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1799,Z5390,Z1799,Z1799⟩,⟨Z2635,Z6010,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3780,(R Z7334 u95 95),(R u65 Z219 65)⟩,⟨Z1124,Z4933,Z1124,Z1124⟩,⟨Z1977,(R Z5584 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2754 53),Z6309,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4105,Z7568,(R Z487 u78 78)⟩,⟨Z1308,Z5086,Z1308,Z1308⟩,⟨(R u46 Z2154 46),(R Z5735 u124 124),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2917 57),(R Z6739 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4406,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u14 Z1506 14),Z5256,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2433 111),(R Z5811 u124 124),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3158,(R Z6910 u75 75),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3585,Z7131,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),Z4657,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z5409 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6082,Z2668,Z2668⟩⟩,⟨⟨Z295,Z3835,Z7390,Z295⟩,⟨Z1155,Z4995,Z1155,Z1155⟩,⟨(R u111 Z2014 111),(R Z5671 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2786 117),(R Z6366 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4154,Z7743,(R u4 Z555 4)⟩,⟨Z1336,(R Z5148 u106 106),Z1336,Z1336⟩,⟨Z2243,(R Z5759 u106 106),Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z6779,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z722,Z4492,Z722,Z722⟩,⟨(R u96 Z1541 96),(R Z5282 u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u111 Z2449 111),Z5830,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨(R u128 Z3304 128),Z6939,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,(R Z7188 u75 75),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z4686,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1874 53),Z5535,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),(R Z6172 u75 75),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7442,(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z5020 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,Z5694,Z2052,Z2052⟩,⟨(R u117 Z2834 117),Z6471,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z603 14),Z4222,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5174,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2293 u124 124),(R Z5775 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z2956 57),Z6819,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4542 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5311 u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 (R u111 Z2490 111) 128),(R Z5847 u124 124),(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨Z3357,Z6996,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R (R Z7259 u75 75) u95 95),(R u68 Z170 68)⟩,⟨Z1101,(R Z4721 u124 124),Z1101,Z1101⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z6250,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4056,Z7481,(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z5042,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5713 u106 106),Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z6682,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4286,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1464,Z5224,Z1464,Z1464⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5791,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6864,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z899,(R Z4572 u106 106),Z899,Z899⟩,⟨Z1739,Z5367,Z1739,Z1739⟩,⟨Z2585,(R Z5872 u124 124),Z2585,Z2585⟩,⟨Z3428,(R Z7059 u95 95),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,Z7093,(R u65 Z25 65)⟩,⟨(R u4 Z973 4),Z4619,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z5395,Z1808,Z1808⟩,⟨Z2647,(R Z6036 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z251,Z3800,(R Z7344 u95 95),Z251⟩,⟨Z1128,Z4944,Z1128,Z1128⟩,⟨Z2000,Z5657,Z2000,Z2000⟩,⟨(R u53 Z2758 53),(R Z6316 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4112 u124 124),Z7645,(R (R Z492 u78 78) u106 106)⟩,⟨Z1314,(R Z5112 u124 124),Z1314,Z1314⟩,⟨Z2198,Z5746,Z2198,Z2198⟩,⟨(R u57 Z2922 57),Z6743,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4416,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u14 Z1510 14),Z5267,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 Z2437 111),(R Z5815 u124 124),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R Z3209 u110 110),Z6917,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3593,(R Z7140 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4662 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z5414,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,Z6110,Z2677,Z2677⟩⟩,⟨⟨Z306,Z3841,Z7405,Z306⟩,⟨Z1167,(R Z5002 u106 106),Z1167,Z1167⟩,⟨Z2022,(R Z5677 u124 124),Z2022,Z2022⟩,⟨Z2806,Z6402,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4174,(R Z7789 u95 95),(R u4 Z563 4)⟩,⟨Z1340,(R Z5153 u106 106),Z1340,Z1340⟩,⟨Z2249,(R Z5763 u106 106),Z2249,Z2249⟩,⟨(R u121 Z2944 121),(R Z6784 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z733,Z4499,Z733,Z733⟩,⟨Z1568,(R Z5289 u124 124),Z1568,Z1568⟩,⟨(R u111 Z2453 111),(R Z5835 u124 124),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z6952,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3683,(R (R Z7193 u75 75) u95 95),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z4694,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z5542 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2722 53),(R Z6182 u75 75),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,Z7451,(R u4 Z347 4)⟩,⟨Z1212,Z5027,Z1212,Z1212⟩,⟨Z2058,Z5700,Z2058,Z2058⟩,⟨(R u117 Z2844 117),Z6538,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z619,Z4238,Z619,Z619⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5179,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u111 Z2334 111),(R Z5779 u106 106),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6827,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4554 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z5332,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u128 Z2500 128),(R Z5851 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3382,Z7017,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3737,Z7293,(R u68 Z174 68)⟩,⟨Z1108,(R Z4726 u124 124),Z1108,Z1108⟩,⟨Z1954,Z5564,Z1954,Z1954⟩,⟨(R u117 Z2741 117),(R Z6257 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4076,Z7510,(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5049,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2093 57),Z5718,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2893 128),Z6721,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4302 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1472,Z5228,Z1472,Z1472⟩,⟨(R u46 Z2362 46),Z5795,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3074 u64 64),Z6888,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z911,(R (R Z4578 u106 106) u124 124),Z911,Z911⟩,⟨Z1761,(R Z5373 u106 106),Z1761,Z1761⟩,⟨Z2600,Z5966,Z2600,Z2600⟩,⟨Z3469,Z7068,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,Z7075,(R u1 Z7 1)⟩,⟨Z917,(R Z4586 u106 106),Z917,Z917⟩,⟨Z1770,(R Z5380 u106 106),Z1770,Z1770⟩,⟨Z2607,Z5978,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z206 65),Z3758,Z7301,(R u65 Z206 65)⟩,⟨Z1116,Z4907,Z1116,Z1116⟩,⟨Z1969,(R Z5569 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2747 117),Z6276,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4086,Z7529,(R u65 Z430 65)⟩,⟨Z1290,(R Z5063 u106 106),Z1290,Z1290⟩,⟨(R u121 Z2126 121),Z5725,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2902 128),Z6732,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u14 Z660 14),Z4376,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1495 u95 95),Z5233,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5800,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6901 u75 75),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7113,(R u65 Z30 65)⟩,⟨(R u4 Z984 4),Z4634,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,(R Z5400 u124 124),Z1817,Z1817⟩,⟨Z2659,Z6050,Z2659,Z2659⟩⟩,⟨⟨Z277,Z3826,Z7360,Z277⟩,⟨Z1135,Z4972,Z1135,Z1135⟩,⟨(R u111 Z2005 111),(R Z5664 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2763 53),Z6329,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z517 u27 27),Z4118,(R Z7688 u95 95),(R Z517 u27 27)⟩,⟨Z1326,(R Z5135 u124 124),Z1326,Z1326⟩,⟨(R u111 Z2220 111),Z5752,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2932 121),Z6764,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z708,(R Z4476 u106 106),Z708,Z708⟩,⟨(R u96 Z1527 96),(R Z5273 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u111 Z2442 111),(R Z5820 u124 124),(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6930,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R Z7173 u75 75),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4672,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5522 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2693,Z6129,Z2693,Z2693⟩⟩,⟨⟨Z329,Z3861,Z7424,Z329⟩,⟨(R Z1181 u95 95),(R Z5013 u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2033,Z5685,Z2033,Z2033⟩,⟨(R u53 Z2817 53),Z6453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4190,Z7825,(R u68 Z587 68)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5158,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨Z2266,(R Z5768 u106 106),Z2266,Z2266⟩,⟨(R u57 Z2949 57),Z6794,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z758,Z4510,Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z5295 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2472,(R Z5840 u124 124),Z2472,Z2472⟩,⟨Z3331,Z6976,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3696,(R Z7228 u75 75),(R u68 Z163 68)⟩,⟨Z1087,Z4704,Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),(R Z6226 u75 75),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,(R Z7459 u95 95),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),Z5034,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2072,(R Z5706 u124 124),Z2072,Z2072⟩,⟨Z2857,(R Z6582 u95 95),Z2857,Z2857⟩⟩,⟨⟨Z641,Z4248,Z641,Z641⟩,⟨(R u96 Z1432 96),Z5192,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2351 46),(R Z5784 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3010 57),(R Z6839 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z879,(R Z4561 u106 106),Z879,Z879⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5860 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R (R Z7044 u75 75) u95 95),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7083,(R u1 Z16 1)⟩,⟨(R Z942 u27 27),Z4606,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1787,Z5386,Z1787,Z1787⟩,⟨Z2613,Z5998,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3775,(R Z7323 u95 95),(R u65 Z213 65)⟩,⟨Z1121,Z4921,Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z5579,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2751 117),Z6302,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z459 14),Z4096,Z7544,(R u14 Z459 14)⟩,⟨Z1300,Z5080,Z1300,Z1300⟩,⟨(R u46 Z2147 46),Z5731,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2908,Z6736,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z664 14),Z4394,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1499 u95 95),Z5250,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u111 Z2430 111),Z5805,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6906 u75 75),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R Z7128 u95 95),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z4650,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z5404,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,Z6074,Z2665,Z2665⟩⟩,⟨⟨Z289,Z3830,Z7381,Z289⟩,⟨Z1151,Z4977,Z1151,Z1151⟩,⟨Z2010,(R Z5668 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2783 117),Z6350,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4134,(R Z7733 u95 95),(R u4 Z548 4)⟩,⟨Z1331,Z5144,Z1331,Z1331⟩,⟨(R u111 Z2232 111),(R Z5756 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2936 121),(R Z6770 u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z716,Z4486,Z716,Z716⟩,⟨Z1535,Z5277,Z1535,Z1535⟩,⟨(R u111 Z2446 111),Z5826,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6935,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,(R (R Z7179 u75 75) u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),Z4680,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1863 68),Z5530,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2713 u124 124),Z6150,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z334,Z3868,(R Z7435 u95 95),Z334⟩,⟨Z1192,(R Z5017 u106 106),Z1192,Z1192⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R u53 Z2821 53),Z6466,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z595 u75 75),(R Z4214 u106 106),(R Z595 u75 75),(R Z595 u75 75)⟩,⟨Z1409,Z5170,Z1409,Z1409⟩,⟨(R Z2290 u106 106),(R Z5772 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2953 57),Z6800,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z792 96),Z4530,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1649 96),Z5308,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2487 111),(R Z5844 u124 124),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3352,(R Z6992 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3721,(R Z7243 u75 75),(R u68 Z167 68)⟩,⟨Z1098,Z4716,Z1098,Z1098⟩,⟨Z1924,Z5552,Z1924,Z1924⟩,⟨(R u53 Z2734 53),Z6242,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3935 u106 106),Z7469,(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5039 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,(R Z5710 u106 106),Z2080,Z2080⟩,⟨Z2875,Z6646,Z2875,Z2875⟩⟩,⟨⟨(R Z647 u78 78),(R Z4274 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1455,Z5204,Z1455,Z1455⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5788 u106 106),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u121 Z3037 121),(R Z6850 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z888,(R Z4566 u106 106),Z888,Z888⟩,⟨Z1735,Z5362,Z1735,Z1735⟩,⟨Z2581,Z5868,Z2581,Z2581⟩,⟨Z3424,Z7056,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7087,(R u65 Z22 65)⟩,⟨(R u91 Z961 91),Z4614,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1802,Z5392,Z1802,Z1802⟩,⟨Z2639,Z6022,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3784,Z7337,Z225⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨Z1978,(R Z5585 u124 124),Z1978,Z1978⟩,⟨(R u53 Z2755 53),Z6310,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4106,Z7633,(R (R Z488 u78 78) u106 106)⟩,⟨Z1310,Z5104,Z1310,Z1310⟩,⟨Z2160,Z5736,Z2160,Z2160⟩,⟨(R u57 Z2918 57),Z6740,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4408,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1507,(R Z5258 u106 106),Z1507,Z1507⟩,⟨(R u111 Z2434 111),Z5812,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R Z3180 u64 64),(R Z6911 u75 75),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3586,Z7132,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),Z4658,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6094,Z2670,Z2670⟩⟩,⟨⟨Z301,Z3837,Z7399,Z301⟩,⟨Z1156,Z4998,Z1156,Z1156⟩,⟨Z2016,Z5672,Z2016,Z2016⟩,⟨(R u117 Z2787 117),Z6377,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4158,Z7752,(R u4 Z557 4)⟩,⟨Z1337,(R Z5149 u106 106),Z1337,Z1337⟩,⟨Z2245,(R Z5760 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2941 121),Z6781,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4494,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1544,Z5283,Z1544,Z1544⟩,⟨(R u111 Z2450 111),Z5831,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6940,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,(R Z7190 u75 75),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4688,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),Z5538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),(R Z6174 u75 75),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R Z7444 u95 95),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),Z5022,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2053,(R Z5695 u124 124),Z2053,Z2053⟩,⟨(R u117 Z2835 117),Z6474,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z605 14),Z4226,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1418 u27 27),(R Z5175 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5776 u106 106) u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2977 121),(R Z6820 u95 95),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4546,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5312,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u128 Z2497 128),Z5848,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3359,(R Z7003 u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3732,(R (R Z7260 u75 75) u95 95),(R u68 Z171 68)⟩,⟨Z1103,(R Z4722 u124 124),Z1103,Z1103⟩,⟨(R u46 Z1939 46),Z5559,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2738 117),Z6253,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4060,Z7502,(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R Z5044 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R (R Z5714 u106 106) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2883 u64 64),Z6713,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z651,Z4288,Z651,Z651⟩,⟨Z1469,(R Z5225 u106 106),Z1469,Z1469⟩,⟨(R u46 Z2359 46),Z5792,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6869,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z901,(R Z4574 u106 106),Z901,Z901⟩,⟨Z1744,Z5369,Z1744,Z1744⟩,⟨Z2597,Z5954,Z2597,Z2597⟩,⟨Z3430,Z7062,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7098 u95 95),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),Z4620,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5396,Z1813,Z1813⟩,⟨Z2648,Z6040,Z2648,Z2648⟩⟩,⟨⟨Z264,Z3801,Z7348,Z264⟩,⟨Z1129,Z4945,Z1129,Z1129⟩,⟨(R Z2001 u47 47),(R Z5660 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),Z6318,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z500,Z4113,Z7646,Z500⟩,⟨Z1316,Z5113,Z1316,Z1316⟩,⟨(R Z2210 u47 47),Z5748,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2927 57),Z6746,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4418,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u14 Z1517 14),(R Z5268 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2438 111),Z5816,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3211,Z6919,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3594,Z7146,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4664 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),(R Z5415 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2678,Z6114,Z2678,Z2678⟩⟩,⟨⟨Z317,Z3854,Z7406,Z317⟩,⟨(R Z1176 u95 95),Z5005,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u111 Z2023 111),Z5678,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2807 53),Z6410,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4178 u124 124),Z7798,(R u4 Z564 4)⟩,⟨(R u91 Z1376 91),(R (R Z5154 u106 106) u124 124),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2254,(R Z5764 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2945 121),Z6786,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u111 Z735 111),(R Z4502 u124 124),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1569,Z5290,Z1569,Z1569⟩,⟨Z2454,(R Z5836 u124 124),Z2454,Z2454⟩,⟨Z3317,Z6953,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3684,(R Z7195 u75 75),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z4696,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5543 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2723 53),(R Z6186 u75 75),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R Z7453 u95 95),(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5029,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,(R Z5702 u124 124),Z2059,Z2059⟩,⟨(R u117 Z2845 117),Z6546,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z637,Z4240,Z637,Z637⟩,⟨(R u91 Z1423 91),Z5181,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2336 111),(R (R Z5780 u106 106) u124 124),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z2999,Z6829,Z2999,Z2999⟩⟩,⟨⟨Z859,(R Z4556 u106 106),Z859,Z859⟩,⟨(R u65 Z1689 65),Z5333,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5852,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7022,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3738,Z7295,(R u1 Z176 1)⟩,⟨Z1110,(R Z4728 u124 124),Z1110,Z1110⟩,⟨Z1957,Z5565,Z1957,Z1957⟩,⟨(R u117 Z2742 117),Z6262,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4078,Z7516,(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5052,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2095 57),Z5719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2894 128),(R Z6722 u95 95),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4306,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1473,Z5229,Z1473,Z1473⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5796,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R Z3075 u64 64),(R Z6892 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z913,(R (R Z4580 u106 106) u124 124),Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5374 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,Z5968,Z2601,Z2601⟩,⟨Z3488,Z7070,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3498,Z7076,(R u1 Z10 1)⟩,⟨(R Z938 u27 27),Z4596,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1771,(R Z5381 u106 106),Z1771,Z1771⟩,⟨Z2608,Z5982,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z207 65),Z3761,Z7302,(R u65 Z207 65)⟩,⟨Z1118,(R Z4911 u106 106),Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z5570,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2748 117),Z6286,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4088,(R Z7533 u95 95),(R u65 Z431 65)⟩,⟨Z1291,Z5066,Z1291,Z1291⟩,⟨(R u121 Z2128 121),Z5728,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2903 128),Z6733,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4382 u106 106),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R Z1496 u95 95),Z5234,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5801,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6902 u75 75),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7122,(R u65 Z31 65)⟩,⟨(R u4 Z986 4),Z4642,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨Z2660,Z6054,Z2660,Z2660⟩⟩,⟨⟨(R Z279 u78 78),Z3827,(R Z7364 u95 95),(R Z279 u78 78)⟩,⟨Z1137,Z4973,Z1137,Z1137⟩,⟨Z2007,(R Z5665 u106 106),Z2007,Z2007⟩,⟨(R u117 Z2780 117),Z6330,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u27 27),Z4120,Z7691,(R Z518 u27 27)⟩,⟨Z1328,Z5136,Z1328,Z1328⟩,⟨(R u111 Z2221 111),(R Z5753 u106 106),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2933 121),Z6765,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z710,Z4478,Z710,Z710⟩,⟨(R u96 Z1528 96),(R (R Z5274 u106 106) u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u111 Z2443 111),Z5821,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R Z3237 u47 47),Z6932,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R Z7176 u75 75),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4674,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5525,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z6130,Z2698,Z2698⟩⟩,⟨⟨Z330,Z3862,(R Z7425 u95 95),Z330⟩,⟨Z1182,(R Z5014 u106 106),Z1182,Z1182⟩,⟨Z2036,Z5686,Z2036,Z2036⟩,⟨(R u53 Z2818 53),Z6454,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4198,Z7835,(R u68 Z589 68)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),Z5163,(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨Z2267,(R Z5769 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2950 57),Z6796,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z762 14),Z4512,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5296,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5841,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3337,(R Z6983 u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,(R (R Z7229 u75 75) u95 95),(R u68 Z164 68)⟩,⟨Z1088,Z4708,Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R Z5549 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6234,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,Z7462,(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),Z5035,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2077,Z5707,Z2077,Z2077⟩,⟨Z2859,Z6622,Z2859,Z2859⟩⟩,⟨⟨Z644,Z4250,Z644,Z644⟩,⟨Z1447,Z5194,Z1447,Z1447⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5785 u106 106),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3011 57),Z6842,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z882,(R Z4562 u106 106),Z882,Z882⟩,⟨Z1726,(R Z5353 u106 106),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5861 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7047 u75 75),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7084,(R u1 Z18 1)⟩,⟨(R u91 Z948 91),Z4608,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1788,(R Z5387 u124 124),Z1788,Z1788⟩,⟨Z2623,Z6002,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3776,Z7330,(R u65 Z214 65)⟩,⟨Z1122,(R Z4927 u106 106),Z1122,Z1122⟩,⟨(R Z1975 u110 110),Z5582,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2752 117),Z6304,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z464,Z4102,Z7547,Z464⟩,⟨Z1302,Z5081,Z1302,Z1302⟩,⟨(R u46 Z2149 46),Z5733,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4396,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u111 Z2431 111),Z5809,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6907 u75 75),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7129,Z35⟩,⟨(R u68 Z999 68),Z4652,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),(R Z5405 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6077,Z2666,Z2666⟩⟩,⟨⟨Z290,Z3832,Z7383,Z290⟩,⟨Z1152,Z4991,Z1152,Z1152⟩,⟨(R u111 Z2011 111),(R (R Z5669 u106 106) u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2784 117),Z6358,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4142,(R Z7736 u95 95),(R u4 Z551 4)⟩,⟨Z1334,Z5146,Z1334,Z1334⟩,⟨(R Z2239 u75 75),(R Z5757 u106 106),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2937 121),Z6773,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z717,Z4488,Z717,Z717⟩,⟨(R u96 Z1537 96),Z5278,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u111 Z2447 111),Z5828,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6936,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3641,(R Z7182 u75 75),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z4682 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),(R Z5532 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2714 u124 124),Z6162,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,Z7438,(R u4 Z335 4)⟩,⟨Z1195,(R (R Z5018 u106 106) u124 124),Z1195,Z1195⟩,⟨Z2047,Z5692,Z2047,Z2047⟩,⟨(R u53 Z2822 53),Z6469,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z599,(R Z4216 u106 106),Z599,Z599⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5773 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z2954 57),Z6801,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 Z794 96),Z4538,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5309,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 (R u111 Z2488 111) 128),Z5845,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨Z3353,Z6994,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R (R Z7248 u75 75) u95 95),(R u68 Z168 68)⟩,⟨Z1099,Z4718,Z1099,Z1099⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z6246,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4050,Z7474,(R u68 Z373 68)⟩,⟨(R u57 Z1253 57),Z5040,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2081,(R Z5711 u106 106),Z2081,Z2081⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨(R Z648 u78 78),(R Z4276 u106 106),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1459,Z5206,Z1459,Z1459⟩,⟨(R u46 Z2356 46),Z5789,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6851 u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z890,(R Z4568 u106 106),Z890,Z890⟩,⟨Z1736,(R Z5363 u106 106),Z1736,Z1736⟩,⟨Z2582,(R Z5869 u124 124),Z2582,Z2582⟩,⟨Z3425,Z7057,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z7089,(R u65 Z23 65)⟩,⟨Z966,Z4616,Z966,Z966⟩,⟨Z1803,Z5393,Z1803,Z1803⟩,⟨Z2645,Z6030,Z2645,Z2645⟩⟩,⟨⟨(R u14 Z243 14),Z3787,Z7338,(R u14 Z243 14)⟩,⟨Z1126,Z4938,Z1126,Z1126⟩,⟨Z1984,(R Z5653 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2756 53),Z6312,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4108,(R Z7643 u95 95),(R Z490 u106 106)⟩,⟨Z1311,Z5108,Z1311,Z1311⟩,⟨Z2189,Z5737,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6741,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4410 u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1508 14),Z5261,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2435 111),Z5813,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u128 Z3197 128),(R Z6912 u75 75),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3589,Z7135,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),Z4659,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z5412 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,(R Z6102 u75 75),Z2671,Z2671⟩⟩,⟨⟨Z302,Z3839,Z7400,Z302⟩,⟨Z1158,(R Z4999 u124 124),Z1158,Z1158⟩,⟨(R u111 Z2018 111),Z5673,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2788 117),Z6379,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4164,Z7754,(R u4 Z560 4)⟩,⟨Z1338,(R Z5150 u106 106),Z1338,Z1338⟩,⟨Z2247,(R Z5761 u106 106),Z2247,Z2247⟩,⟨(R u121 Z2942 121),Z6782,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4496,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1551 u78 78),Z5285,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2451 111),Z5833,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6941,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3649,(R Z7191 u75 75),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z4690,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),Z5540,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2718 u124 124),(R Z6176 u75 75),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,Z7447,(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),Z5023,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2056,Z5698,Z2056,Z2056⟩,⟨(R u117 Z2836 117),Z6486,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4228,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5176,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2302 46),(R Z5777 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z2979 121),Z6823,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4549,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5329,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z5849,Z2498,Z2498⟩,⟨Z3373,(R Z7004 u95 95),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3733,(R (R Z7263 u75 75) u95 95),(R u68 Z172 68)⟩,⟨Z1105,(R Z4723 u124 124),Z1105,Z1105⟩,⟨(R u46 Z1942 46),Z5562,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2739 117),Z6254,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z384,Z4068,Z7506,Z384⟩,⟨(R u121 Z1271 121),Z5045,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5715 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2884 u64 64),Z6716,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u14 Z653 14),Z4290,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1470,Z5226,Z1470,Z1470⟩,⟨(R u46 Z2360 46),(R Z5793 u124 124),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3072,(R Z6884 u75 75),Z3072,Z3072⟩⟩,⟨⟨Z905,(R Z4576 u106 106),Z905,Z905⟩,⟨Z1750,(R Z5370 u124 124),Z1750,Z1750⟩,⟨Z2598,Z5958,Z2598,Z2598⟩,⟨Z3462,Z7063,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z7107,(R u65 Z27 65)⟩,⟨(R u4 Z978 4),Z4622,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5397,Z1814,Z1814⟩,⟨Z2649,Z6042,Z2649,Z2649⟩⟩,⟨⟨Z270,Z3803,(R Z7353 u95 95),Z270⟩,⟨Z1130,Z4950,Z1130,Z1130⟩,⟨(R Z2002 u47 47),Z5661,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2760 53),Z6322,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z506,Z4114,Z7647,Z506⟩,⟨Z1319,Z5127,Z1319,Z1319⟩,⟨(R Z2212 u47 47),Z5749,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6748 u75 75),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨Z1518,(R Z5269 u106 106),Z1518,Z1518⟩,⟨(R u111 Z2439 111),Z5817,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6922,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,Z7153,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z4666,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z5416 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6121,Z2680,Z2680⟩⟩,⟨⟨Z323,Z3858,(R Z7414 u95 95),Z323⟩,⟨(R Z1177 u95 95),Z5008,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2026,Z5680,Z2026,Z2026⟩,⟨(R u53 Z2808 53),(R Z6414 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4182,Z7803,(R u4 Z566 4)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R Z5155 u106 106),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨Z2258,(R (R Z5765 u106 106) u124 124),Z2258,Z2258⟩,⟨Z2946,Z6787,Z2946,Z2946⟩⟩,⟨⟨(R u111 Z740 111),(R Z4504 u124 124),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1573,Z5291,Z1573,Z1573⟩,⟨(R u46 Z2465 46),Z5837,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R Z7196 u75 75),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4698 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R Z5544 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2724 53),(R Z6188 u75 75),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R Z7454 u95 95),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),Z5030,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2060,Z5703,Z2060,Z2060⟩,⟨(R u117 Z2846 117),Z6549,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z638,(R Z4241 u124 124),Z638,Z638⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5183,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2346 u110 110),(R Z5781 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3000 57),(R Z6830 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z864,(R Z4558 u106 106),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5336,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5854 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,(R Z7038 u75 75),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3739,Z7296,(R u1 Z186 1)⟩,⟨Z1113,Z4730,Z1113,Z1113⟩,⟨Z1962,Z5566,Z1962,Z1962⟩,⟨(R u117 Z2743 117),Z6270,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4080,(R Z7522 u95 95),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5053,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z5720,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2896 128),Z6725,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u14 Z657 14),Z4308,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1478,Z5230,Z1478,Z1478⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5797,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R Z3077 u64 64),Z6894,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z914,(R Z4581 u106 106),Z914,Z914⟩,⟨(R Z1763 u106 106),(R Z5375 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,Z5970,Z2602,Z2602⟩,⟨Z3489,Z7071,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7077,(R u1 Z12 1)⟩,⟨Z940,Z4598,Z940,Z940⟩,⟨Z1773,Z5382,Z1773,Z1773⟩,⟨Z2609,Z5989,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z208 65),Z3762,Z7305,(R u65 Z208 65)⟩,⟨Z1119,Z4914,Z1119,Z1119⟩,⟨(R Z1972 u110 110),Z5571,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2749 117),Z6294,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z436 u75 75),Z4092,(R Z7537 u95 95),(R Z436 u75 75)⟩,⟨Z1296,Z5067,Z1296,Z1296⟩,⟨Z2138,(R Z5729 u124 124),Z2138,Z2138⟩,⟨Z2904,Z6734,Z2904,Z2904⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4386,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R Z1497 u95 95),Z5247,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u111 Z2428 111),Z5802,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6903 u75 75),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,Z7123,(R u65 Z32 65)⟩,⟨(R u4 Z987 4),Z4644,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z5402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6058,Z2661,Z2661⟩⟩,⟨⟨(R Z280 u78 78),Z3828,(R Z7365 u95 95),(R Z280 u78 78)⟩,⟨Z1143,Z4975,Z1143,Z1143⟩,⟨(R u111 Z2008 111),(R Z5666 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2781 117),Z6332,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z519 u27 27),Z4122,Z7695,(R Z519 u27 27)⟩,⟨Z1329,Z5140,Z1329,Z1329⟩,⟨Z2223,(R Z5754 u106 106),Z2223,Z2223⟩,⟨(R u121 Z2934 121),Z6767,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4480,Z711,Z711⟩,⟨(R u96 Z1530 96),(R Z5275 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 Z2444 111),Z5822,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z6933,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,(R Z7177 u75 75),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),Z5528,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z6138,Z2704,Z2704⟩⟩,⟨⟨Z332,Z3863,Z7428,Z332⟩,⟨Z1186,(R Z5015 u106 106),Z1186,Z1186⟩,⟨Z2038,Z5689,Z2038,Z2038⟩,⟨(R u53 Z2819 53),Z6456,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),Z5165,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨Z2275,(R Z5770 u106 106),Z2275,Z2275⟩,⟨(R u57 Z2951 57),(R Z6797 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4514 u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5297,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u111 Z2485 111),Z5842,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3341,Z6985,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3716,(R (R Z7239 u75 75) u95 95),(R u68 Z165 68)⟩,⟨Z1090,(R Z4712 u124 124),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z5550 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6236,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3898,Z7463,(R u68 Z367 68)⟩,⟨Z1231,Z5036,Z1231,Z1231⟩,⟨Z2078,(R Z5708 u106 106),Z2078,Z2078⟩,⟨Z2869,Z6630,Z2869,Z2869⟩⟩,⟨⟨Z645,Z4258,Z645,Z645⟩,⟨Z1450,(R Z5198 u106 106),Z1450,Z1450⟩,⟨(R u46 Z2353 46),(R (R Z5786 u106 106) u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3013 57),Z6843,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z885,(R Z4563 u106 106),Z885,Z885⟩,⟨Z1729,Z5356,Z1729,Z1729⟩,⟨Z2560,Z5864,Z2560,Z2560⟩,⟨Z3420,(R Z7048 u75 75),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7085,(R u65 Z20 65)⟩,⟨(R u91 Z954 91),(R Z4610 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨Z2634,Z6006,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3778,Z7333,(R u65 Z218 65)⟩,⟨Z1123,Z4930,Z1123,Z1123⟩,⟨(R Z1976 u110 110),Z5583,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2753,Z6306,Z2753,Z2753⟩⟩,⟨⟨Z469,Z4104,Z7552,Z469⟩,⟨Z1305,Z5084,Z1305,Z1305⟩,⟨Z2151,Z5734,Z2151,Z2151⟩,⟨(R u57 Z2916 57),Z6738,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4398,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1505,(R Z5255 u124 124),Z1505,Z1505⟩,⟨(R u111 Z2432 111),Z5810,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6908 u75 75) u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3583,Z7130,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z4656,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z5408,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6078,Z2667,Z2667⟩⟩,⟨⟨Z291,Z3833,Z7386,Z291⟩,⟨Z1153,(R Z4992 u106 106),Z1153,Z1153⟩,⟨(R u111 Z2012 111),(R Z5670 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2785 117),Z6362,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4150 u106 106),(R Z7739 u95 95),(R u4 Z554 4)⟩,⟨Z1335,Z5147,Z1335,Z1335⟩,⟨Z2242,(R (R Z5758 u106 106) u124 124),Z2242,Z2242⟩,⟨(R u121 Z2938 121),Z6774,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z719,Z4490,Z719,Z719⟩,⟨(R u96 Z1539 96),Z5281,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u111 Z2448 111),(R Z5829 u124 124),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6937 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,(R Z7183 u75 75),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R Z4684 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨Z2715,(R Z6170 u75 75),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),Z3874,Z7439,(R u4 Z339 4)⟩,⟨Z1198,(R Z5019 u106 106),Z1198,Z1198⟩,⟨Z2050,Z5693,Z2050,Z2050⟩,⟨(R u117 Z2833 117),Z6470,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4218,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5172,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5774 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z6818,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4539,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5310 u124 124),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u111 Z2489 111),Z5846,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3355,Z6995,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,(R Z7255 u75 75),(R u68 Z169 68)⟩,⟨Z1100,Z4720,Z1100,Z1100⟩,⟨(R u46 Z1935 46),(R Z5556 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2736 53),Z6248,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4054,Z7477,(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5041,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2082,(R Z5712 u106 106),Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z6666,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4282,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1461,Z5207,Z1461,Z1461⟩,⟨(R u46 (R u14 Z2357 14) 46),Z5790,(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 Z3039 121),Z6858,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z895,(R Z4570 u106 106),Z895,Z895⟩,⟨Z1738,Z5366,Z1738,Z1738⟩,⟨Z2584,Z5871,Z2584,Z2584⟩,⟨Z3427,Z7058,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7090,(R u65 Z24 65)⟩,⟨Z970,Z4617,Z970,Z970⟩,⟨Z1805,(R Z5394 u124 124),Z1805,Z1805⟩,⟨Z2646,(R Z6034 u75 75),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z248 14),Z3789,Z7341,(R u14 Z248 14)⟩,⟨Z1127,(R Z4942 u106 106),Z1127,Z1127⟩,⟨(R Z1998 u47 47),Z5655,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2757 53),(R Z6314 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4110 u124 124),Z7644,(R (R Z491 u78 78) u106 106)⟩,⟨Z1313,Z5111,Z1313,Z1313⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R u57 Z2921 57),Z6742,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4414,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨(R u111 Z2436 111),(R Z5814 u124 124),(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R u128 Z3199 128),(R Z6915 u75 75),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3591,(R Z7139 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),Z4660,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),Z5413,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2673,Z6106,Z2673,Z2673⟩⟩,⟨⟨Z303,Z3840,(R Z7402 u95 95),Z303⟩,⟨Z1161,Z5000,Z1161,Z1161⟩,⟨(R u111 Z2021 111),Z5675,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2789 117),Z6394,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4166,(R Z7782 u95 95),(R u4 Z561 4)⟩,⟨Z1339,(R Z5151 u106 106),Z1339,Z1339⟩,⟨Z2248,(R Z5762 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2943 121),Z6783,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4498,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1567,Z5288,Z1567,Z1567⟩,⟨(R u111 Z2452 111),Z5834,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6944,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R Z7192 u75 75),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z4692,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1887 53),Z5541,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2721 53),(R Z6178 u75 75),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,Z7448,(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R Z5026 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2057,(R Z5699 u124 124),Z2057,Z2057⟩,⟨(R u117 Z2843 117),Z6494,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z615,Z4230,Z615,Z615⟩,⟨(R Z1420 u32 32),Z5177,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2321 u47 47),(R Z5778 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 Z2981 121),Z6824,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4551,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R Z5330 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2499 128),(R Z5850 u124 124),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3375,(R Z7007 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3735,(R Z7273 u75 75),(R u68 Z173 68)⟩,⟨Z1107,(R Z4724 u124 124),Z1107,Z1107⟩,⟨Z1951,(R Z5563 u124 124),Z1951,Z1951⟩,⟨(R u117 Z2740 117),Z6256,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z4074,Z7507,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5048 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2091 57),(R Z5716 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2890 128),Z6719,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u14 Z654 14),Z4298,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1471,Z5227,Z1471,Z1471⟩,⟨(R u46 (R u14 Z2361 14) 46),Z5794,(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R Z3073 u64 64),Z6886,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z908,(R (R Z4577 u106 106) u124 124),Z908,Z908⟩,⟨(R Z1760 u106 106),Z5371,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2599,(R Z5962 u75 75),Z2599,Z2599⟩,⟨Z3465,Z7066,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7108,(R u65 Z28 65)⟩,⟨(R u4 Z980 4),Z4624,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5398,Z1815,Z1815⟩,⟨Z2657,Z6044,Z2657,Z2657⟩⟩,⟨⟨(R Z275 u78 78),Z3806,Z7356,(R Z275 u78 78)⟩,⟨Z1132,Z4951,Z1132,Z1132⟩,⟨(R Z2003 u47 47),Z5662,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2761 53),Z6326,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4115,Z7650,(R Z514 u27 27)⟩,⟨Z1320,(R Z5128 u106 106),Z1320,Z1320⟩,⟨(R Z2215 u47 47),(R Z5750 u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2929 57),(R Z6749 u75 75),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,Z4472,Z706,Z706⟩,⟨(R u14 Z1519 14),(R Z5270 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u111 Z2440 111),Z5818,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R Z3233 u64 64),(R Z6923 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3606,Z7158,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4668,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z5417,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6122,Z2681,Z2681⟩⟩,⟨⟨Z327,Z3859,Z7421,Z327⟩,⟨(R Z1179 u95 95),Z5010,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2030,Z5683,Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6430,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4184,Z7806,(R u68 Z583 68)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5156 u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2261,(R Z5766 u106 106),Z2261,Z2261⟩,⟨(R u57 Z2947 57),Z6788,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4506,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5292,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u46 Z2467 46),Z5838,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3325,Z6972,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3691,(R Z7197 u75 75),(R u68 Z161 68)⟩,⟨Z1070,(R Z4700 u124 124),Z1070,Z1070⟩,⟨(R u117 Z1907 117),(R Z5546 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2725 53),(R Z6206 u75 75),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R Z7455 u95 95),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),Z5032,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨(R u117 Z2847 117),(R Z6577 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z639,(R Z4242 u124 124),Z639,Z639⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5188,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 Z2349 46),(R Z5782 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3001 57),Z6833,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z869,(R Z4559 u106 106),Z869,Z869⟩,⟨(R u65 Z1700 65),Z5338,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5855,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,(R Z7042 u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3741,Z7297,(R u1 Z192 1)⟩,⟨Z1114,Z4732,Z1114,Z1114⟩,⟨Z1963,Z5567,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6272,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4082 u106 106),Z7525,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5054 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z5723,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2899 128),Z6726,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u14 Z658 14),Z4310,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1479,Z5231,Z1479,Z1479⟩,⟨(R u46 Z2365 46),Z5798,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3078 u64 64),Z6895,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z915,(R Z4582 u106 106),Z915,Z915⟩,⟨(R Z1764 u106 106),(R Z5378 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2604,Z5972,Z2604,Z2604⟩,⟨Z3491,Z7072,Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31577 ok31577)
